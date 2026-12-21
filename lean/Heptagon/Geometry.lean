import Heptagon.Elimination

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

def turn (p q r : F × F) : F := cross (q-p) (r-p)

def Proper (p0 p1 p2 p3 p4 p5 p6 : F × F) : Prop :=
  turn p6 p0 p1 ≠ 0 ∧ turn p0 p1 p2 ≠ 0 ∧ turn p1 p2 p3 ≠ 0 ∧
  turn p2 p3 p4 ≠ 0 ∧ turn p3 p4 p5 ≠ 0 ∧ turn p4 p5 p6 ≠ 0 ∧
  turn p5 p6 p0 ≠ 0

end Heptagon
