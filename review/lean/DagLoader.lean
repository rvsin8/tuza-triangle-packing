/-
Untrusted loader. Each line of a proof file becomes one theorem `<row>_n_<i> : Refuted …`,
assembled from the sound rules of `GroupLemma.lean` and submitted to the kernel with
`addDecl`. A wrong file or a bug here can only make the kernel reject; nothing is assumed.
-/
import Lean
import GroupLemma
open Lean Elab Command Meta

namespace Tuza.Load

def nat (n : Nat) : Expr := mkRawNatLit n
def tNat := mkConst ``Nat
def tPair := mkApp2 (mkConst ``Prod [0,0]) tNat tNat
def tFin := mkApp (mkConst ``Fin) (nat 5)
def mkL (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) t a b) (mkApp (mkConst ``List.nil [0]) t)
def nats (l : List Nat) := mkL tNat (l.map nat)
def pair (e : Nat × Nat) := mkApp4 (mkConst ``Prod.mk [0,0]) tNat tNat (nat e.1) (nat e.2)
def pairs (l : List (Nat × Nat)) := mkL tPair (l.map pair)
def fins (l : List Nat) := mkL tFin (l.map fun n =>
  mkApp3 (mkConst ``Fin.mk) (nat 5) (nat n)
    (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (nat (n+1)) (nat 5) rflT))
where rflT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def rflT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def jn (j : Json) : Nat := (j.getNat?.toOption).getD 1000
def ja (j : Json) : Array Json := (j.getArr?.toOption).getD #[]
def jl (j : Json) : List Nat := (ja j).toList.map jn
def jp (j : Json) : Nat × Nat := (jn (ja j)[0]!, jn (ja j)[1]!)

def addThm (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl (Declaration.thmDecl
    { name := n
      levelParams := [`u]
      type := t
      value := v })

/-- `load_dag row "file" p q gs [m₁, …]` where `mᵢ` proves membership of a shape in `gs`. -/
elab "load_dag " row:ident file:str p:num q:num gs:ident "[" ms:ident,* "]" : command => do
  let lines := (← IO.FS.lines file.getString)
  let pE := nat p.getNat; let qE := nat q.getNat
  let ns ← getCurrNamespace
  let gE := mkConst (ns ++ gs.getId)
  let u := Level.param `u
  let msN := ms.getElems.map (ns ++ ·.getId)
  let nm (i : Nat) := ns ++ row.getId ++ (Name.mkSimple s!"n{i}")
  let ref (S : List Nat) (E : List (Nat × Nat)) :=
    mkApp5 (mkConst ``Refuted [u]) pE qE gE (nats S) (pairs E)
  let mut st : Array (List Nat × List (Nat × Nat)) := #[]
  for h : i in [0:lines.size] do
    let j := ja (← ofExcept (Json.parse lines[i]))
    let S := jl j[0]!; let E := (ja j[1]!).toList.map jp
    let node := ja j[2]!; let kind := (node[0]!.getStr?.toOption).getD ""
    let hd (r : Name) := mkApp5 (mkConst r [u]) pE qE gE (nats S) (pairs E)
    -- proof that a child record is refuted, via renaming to its canonical node
    let child (S' : List Nat) (E' : List (Nat × Nat)) (c : Json) : Expr :=
      let c := ja c; let k := jn c[0]!; let (T, F) := st[k]!
      let s := jl c[2]!
      let r := (List.range 5).map fun x => s.findIdx (· == x)
      mkAppN (mkConst ``ruleR [u]) #[pE, qE, gE, nats S', pairs E', nats T, pairs F,
        nats (jl c[1]!), fins r, fins s, rflT, mkConst (nm k) [u]]
    let allP (t : Expr) (P : Expr) (l : List (Expr × Expr × Expr)) : Expr :=
      (l.foldr (fun (x, ty, pf) (tl, tyT, pfT) =>
        (mkApp3 (mkConst ``List.cons [0]) t x tl,
         mkApp3 (mkConst ``AllP) t P (mkApp3 (mkConst ``List.cons [0]) t x tl),
         mkApp4 (mkConst ``And.intro) ty tyT pf pfT))
        (mkL t [], mkApp3 (mkConst ``AllP) t P (mkL t []), mkConst ``True.intro)).2.2
    let refB (S E : Expr) := mkApp5 (mkConst ``Refuted [u]) pE qE gE S E
    let pf : Expr := match kind with
      | "I" =>
        let ks := (ja node[2]!).toList.map fun k => ((jn (ja k)[0]!, jn (ja k)[1]!), (ja k)[2]!)
        let P := .lam `e tPair (refB (nats S)
          (mkApp3 (mkConst ``List.cons [0]) tPair (.bvar 0) (pairs E))) .default
        mkAppN (hd ``ruleI) #[nats (jl node[1]!), pairs (ks.map (·.1)), rflT,
          allP tPair P (ks.map fun (e, c) => (pair e, ref S (e :: E), child S (e :: E) c))]
      | "C" =>
        let cv := ja node[1]!; let m := jn cv[0]!
        let cs := (List.range 5).filter m.testBit
        let ks := (ja node[2]!).toList.map fun k => (jn (ja k)[0]!, (ja k)[1]!)
        let P := .lam `m tNat (refB (mkApp6 (mkConst ``HAppend.hAppend [0,0,0])
          (mkApp (mkConst ``List [0]) tNat) (mkApp (mkConst ``List [0]) tNat)
          (mkApp (mkConst ``List [0]) tNat)
          (mkApp2 (mkConst ``instHAppendOfAppend [0]) (mkApp (mkConst ``List [0]) tNat)
            (mkApp (mkConst ``List.instAppend [0]) tNat)) (nats S)
          (mkL tNat [.bvar 0])) (pairs E)) .default
        mkAppN (hd ``ruleC) #[fins cs, pairs ((ja cv[1]!).toList.map jp), nats (jl cv[2]!),
          nats (ks.map (·.1)), rflT,
          allP tNat P (ks.map fun (m, c) => (nat m, ref (S ++ [m]) E, child (S ++ [m]) E c)), rflT]
      | _ =>
        let cy := (ja node[1]!).toList.map fun c => (jl (ja c)[0]!, jl (ja c)[1]!)
        match cy with
        | [(x, w)] => mkAppN (hd ``ruleL1) #[nat x.length, nats x, nats w,
            mkConst (msN[(x.length - 3)/2]!), rflT]
        | [(x, w), (y, z)] => mkAppN (hd ``ruleL2) #[nat x.length, nat y.length, nats x, nats w,
            nats y, nats z, mkConst (msN[(y.length - 3)/2]!), rflT]
        | _ => mkConst ``True.intro
    liftCoreM <| addThm (nm i) (ref S E) pf
    st := st.push (S, E)
  -- final node is the empty record
  let i := lines.size - 1
  liftCoreM <| addThm (ns ++ row.getId ++ `root) (ref [] []) (mkConst (nm i) [u])
  logInfo m!"{row.getId}: {lines.size} nodes accepted by the kernel"

end Tuza.Load
