import DagLoader
namespace Tuza
def gs25 : List Shape := []
def gs35 : List Shape := [.two 3 3, .two 3 5]
theorem m35a : Shape.two 3 3 ∈ gs35 := by decide
theorem m35b : Shape.two 3 5 ∈ gs35 := by decide
load_dag row25 "dag/row25.json" 2 5 gs25 []
load_dag row35 "dag/row35.json" 3 5 gs35 [m35a, m35b]
end Tuza
