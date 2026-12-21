import Heptagon.CountDefs

set_option autoImplicit false

namespace Heptagon

variable {F : Type*}

def pointTuple (F : Type*) : TWPoint F ≃ F × F × F × F × F × F × F × F where
  toFun p := (p.x,p.y,p.a,p.b,p.c,p.d,p.e,p.f)
  invFun | (x,y,a,b,c,d,e,f) => ⟨x,y,a,b,c,d,e,f⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lineTuple (F : Type*) : TWLine F ≃ F × F × F × F × F × F × F × F where
  toFun l := (l.m,l.l2,l.l3,l.l4,l.l5,l.l6,l.l7,l.l8)
  invFun | (m,L,M,N,J,K,R,T) => ⟨m,L,M,N,J,K,R,T⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite F] : Finite (TWPoint F) := Finite.of_equiv _ (pointTuple F).symm
instance [Finite F] : Finite (TWLine F) := Finite.of_equiv _ (lineTuple F).symm

variable [Field F]

instance [Finite F] (p : TWPoint F) (l : TWLine F) : Finite (RootTwelve p l) := by
  unfold RootTwelve
  infer_instance

/-- An incident point-line pair is specified by the point and the slope. -/
theorem incident_card (F : Type*) [Field F] [Fintype F] :
    Nat.card {e : TWPoint F × TWLine F // Incident e.1 e.2} = (Fintype.card F)^9 := by
  let e : {z : TWPoint F × TWLine F // Incident z.1 z.2} ≃ TWPoint F × F := {
    toFun := fun z => (z.val.1,z.val.2.m)
    invFun := fun z => ⟨(z.1,lineAtPoint z.1 z.2), edge_atPoint_incident _ _⟩
    left_inv := fun z => Subtype.ext (Prod.ext rfl (line_eq_atPoint _ _ z.property).symm)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr (pointTuple F)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

end Heptagon
