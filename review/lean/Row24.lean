import DagLoader
namespace Tuza
def gs24 : List Shape := [.two 3 3]
theorem m24 : Shape.two 3 3 ∈ gs24 := by decide
load_dag row24 "dag/row24.json" 2 4 gs24 [m24]
end Tuza
