import Heptagon.RootLift

set_option autoImplicit false

namespace Heptagon

abbrev Fibre (F : Type*) := Fin 6 → F

variable {F : Type*} [Field F]

/-- Change in the six coordinates, in the order A,B,C,E,G,H. -/
def voltage (P Q : F × F) : Fibre F :=
  ![cross P Q, cross P Q * (P.1 + Q.1), cross P Q * (P.1^2 + P.1*Q.1 + Q.1^2),
    2 * (cross P Q * (P.2 + Q.2)),
    2 * (cross P Q * (2*P.1*P.2 + P.1*Q.2 + Q.1*P.2 + 2*Q.1*Q.2)),
    6 * (cross P Q * (P.2^2 + P.2*Q.2 + Q.2^2))]

/-- Go straight from the origin if possible, otherwise go via (1,0). -/
noncomputable def approach (P : F × F) : Fibre F := by
  classical
  exact if P.1 = 0 then voltage (1,0) P else 0

def triShift (x u v : F) : Fibre F :=
  ![x*v, x*v*(x+u), x*v*(x^2+x*u+u^2), 2*x*v^2, 2*x*v^2*(x+2*u), 6*x*v^3]

/-- Candidate group of shifts available over a fixed plane point. -/
def Movable [Fintype F] (z : Fibre F) : Prop :=
  (Fintype.card F = 2 → z 0 = 0) ∧
  (Fintype.card F ≤ 3 → z 1 = 0) ∧
  (Fintype.card F ≤ 4 → z 2 = if Fintype.card F = 3 then z 0 else 0) ∧
  ((2 : F) = 0 → z 3 = 0 ∧ z 4 = 0) ∧
  ((6 : F) = 0 → z 5 = 0)

end Heptagon
