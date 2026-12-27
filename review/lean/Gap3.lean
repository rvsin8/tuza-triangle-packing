import DagLoader
namespace Tuza
def gg3 : List Shape := [.one 3, .one 5, .one 7]
theorem a33 : Shape.one 3 ∈ gg3 := by decide
theorem a35 : Shape.one 5 ∈ gg3 := by decide
theorem a37 : Shape.one 7 ∈ gg3 := by decide
load_dag gap3 "dag/gap3.json" 3 4 gg3 [a33, a35, a37]
end Tuza
