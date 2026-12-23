/-
Untrusted loader for `dag/split.json`, in the style of `DagLoader.lean`: each line becomes one
theorem `RefS …`, built from the sound rules of `SplitLemma.lean` and submitted to the kernel
with `addDecl`. A wrong file or a bug here can only make the kernel reject.
-/
import DagLoader
import SplitLemma
open Lean Elab Command Meta

namespace Tuza.Load

def fin5 (n : Nat) : Expr := mkApp3 (mkConst ``Fin.mk) (nat 5) (nat n)
  (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (nat (n+1)) (nat 5) rflT)

/-- `load_split name "file"` ends with `name.root : RefS [] []`. -/
elab "load_split " row:ident file:str : command => do
  let lines := (← IO.FS.lines file.getString)
  let u := Level.param `u
  let ns ← getCurrNamespace
  let nm (i : Nat) := ns ++ row.getId ++ (Name.mkSimple s!"n{i}")
  let refB (S E : Expr) := mkApp2 (mkConst ``RefS [u]) S E
  let tL := mkApp (mkConst ``List [0]) tNat
  let mut st : Array (List Nat × List (Nat × Nat)) := #[]
  for h : i in [0:lines.size] do
    let j := ja (← ofExcept (Json.parse lines[i]))
    let S := jl j[0]!; let E := (ja j[1]!).toList.map jp
    let node := ja j[2]!; let kind := (node[0]!.getStr?.toOption).getD ""
    let hd (r : Name) := mkApp2 (mkConst r [u]) (nats S) (pairs E)
    let child (S' : List Nat) (E' : List (Nat × Nat)) (c : Json) : Expr :=
      let c := ja c; let k := jn c[0]!; let (T, F) := st[k]!
      let s := jl c[2]!
      let r := (List.range 5).map fun x => s.findIdx (· == x)
      mkAppN (mkConst ``sruleR [u]) #[nats S', pairs E', nats T, pairs F,
        nats (jl c[1]!), fins r, fins s, rflT, mkConst (nm k) [u]]
    let n (k : Nat) := nat (jn node[k]!)
    let c (k : Nat) := fin5 (jn node[k]!)
    let r (k : Nat) := nats (jl node[k]!)
    let ps := mkL tL ((ja (node.getD 1 .null)).toList.map fun p => nats (jl p))
    let pf : Expr := match kind with
      | "I" => let (a, b) := (jn node[1]!, jn node[2]!)
        mkAppN (hd ``sruleI) #[nat a, nat b, rflT, child S ((a, b) :: E) node[3]!]
      | "D" => mkAppN (hd ``sruleD) #[n 1, n 2, rflT]
      | "F" => mkAppN (hd ``sruleF) #[n 1, n 2, n 3, n 4, n 5, c 6, c 7, rflT]
      | "S3" => mkAppN (hd ``sruleS3) #[ps, n 2, r 3, c 4, c 5, c 6, n 7, rflT]
      | "H2" => mkAppN (hd ``sruleH2) #[ps, n 2, n 3, r 4, r 5, c 6, c 7, rflT]
      | "H3" => mkAppN (hd ``sruleH3) #[ps, n 2, n 3, n 4, r 5, r 6, r 7, c 8, c 9, c 10, rflT]
      | "C" =>
        let ks := (ja node[4]!).toList.map fun k => (jn (ja k)[0]!, (ja k)[1]!)
        let P := .lam `m tNat (refB (mkApp6 (mkConst ``HAppend.hAppend [0,0,0]) tL tL tL
          (mkApp2 (mkConst ``instHAppendOfAppend [0]) tL (mkApp (mkConst ``List.instAppend [0]) tNat))
          (nats S) (mkL tNat [.bvar 0])) (pairs E)) .default
        let all := (ks.foldr (fun (m, c) (tl, tyT, pfT) =>
          let l := mkApp3 (mkConst ``List.cons [0]) tNat (nat m) tl
          (l, mkApp3 (mkConst ``AllP) tNat P l,
            mkApp4 (mkConst ``And.intro) (refB (nats (S ++ [m])) (pairs E)) tyT (child (S ++ [m]) E c) pfT))
          (mkL tNat [], mkApp3 (mkConst ``AllP) tNat P (mkL tNat []), mkConst ``True.intro)).2.2
        mkAppN (hd ``sruleC) #[fins (jl node[1]!), pairs ((ja node[2]!).toList.map jp), r 3,
          nats (ks.map (·.1)), rflT, all, rflT]
      | _ => mkConst ``True.intro
    liftCoreM <| addThm (nm i) (refB (nats S) (pairs E)) pf
    st := st.push (S, E)
  let i := lines.size - 1
  liftCoreM <| addThm (ns ++ row.getId ++ `root) (refB (nats []) (pairs [])) (mkConst (nm i) [u])
  logInfo m!"{row.getId}: {lines.size} nodes accepted by the kernel"

end Tuza.Load
