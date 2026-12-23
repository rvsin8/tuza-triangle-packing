import DagLoader
namespace Tuza
def gg1 : List Shape := [.one 3]
def gg2 : List Shape := [.one 3, .one 5]
def gg4 : List Shape := [.one 3, .one 5, .one 7, .one 9]
theorem a13 : Shape.one 3 ∈ gg1 := by decide
theorem a23 : Shape.one 3 ∈ gg2 := by decide
theorem a25 : Shape.one 5 ∈ gg2 := by decide
theorem a43 : Shape.one 3 ∈ gg4 := by decide
theorem a45 : Shape.one 5 ∈ gg4 := by decide
theorem a47 : Shape.one 7 ∈ gg4 := by decide
theorem a49 : Shape.one 9 ∈ gg4 := by decide

load_dag gap1 "dag/gap1.json" 1 2 gg1 [a13]
load_dag gap2 "dag/gap2.json" 2 3 gg2 [a23, a25]
load_dag gap4 "dag/gap4.json" 4 5 gg4 [a43, a45, a47, a49]


end Tuza
