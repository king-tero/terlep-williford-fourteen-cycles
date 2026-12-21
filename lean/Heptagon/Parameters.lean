import Heptagon.Components
import Heptagon.Flags

set_option autoImplicit false

namespace Heptagon
open SimpleGraph

variable {F : Type*} [Field F]

private def neighborAt (v : TWPoint F ⊕ TWLine F) (t : F) :
    (twGraph F).neighborSet v :=
  match v with
  | .inl p => ⟨.inr (lineAtPoint p t),edge_atPoint_incident p t⟩
  | .inr l => ⟨.inl (pointOnLine l t),pointOnLine_incident l t⟩

private def parameter (v : TWPoint F ⊕ TWLine F) : F :=
  match v with
  | .inl p => p.x
  | .inr l => l.m

/-- The slope or the abscissa parametrizes the neighbors. -/
def neighborParameter (v : TWPoint F ⊕ TWLine F) : (twGraph F).neighborSet v ≃ F where
  toFun z := parameter z.1
  invFun := neighborAt v
  left_inv := by
    rintro ⟨w,hw⟩
    apply Subtype.ext
    cases v <;> cases w
    · exact False.elim hw
    · exact congrArg Sum.inr (line_eq_atPoint _ _ hw).symm
    · exact congrArg Sum.inl (point_eq_onLine _ _ hw).symm
    · exact False.elim hw
  right_inv := by intro t; cases v <;> rfl

theorem tw_degree [Fintype F] (v : TWPoint F ⊕ TWLine F) :
    Nat.card ((twGraph F).neighborSet v) = Fintype.card F :=
  (Nat.card_congr (neighborParameter v)).trans Nat.card_eq_fintype_card

theorem tw_vertices (F : Type*) [Field F] [Fintype F] :
    Nat.card (TWPoint F ⊕ TWLine F) = 2 * (Fintype.card F)^8 := by
  rw [Nat.card_sum, Nat.card_congr (pointTuple F), Nat.card_congr (lineTuple F)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem tw_edges (F : Type*) [Field F] [Fintype F] :
    Nat.card (twGraph F).edgeSet = (Fintype.card F)^9 := by
  classical
  let _ := Fintype.ofFinite (TWPoint F ⊕ TWLine F)
  have hr (v : TWPoint F ⊕ TWLine F) : (twGraph F).degree v = Fintype.card F := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, tw_degree]
  have hs := (twGraph F).sum_degrees_eq_twice_card_edges
  simp only [hr,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hs
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  rw [← Nat.card_eq_fintype_card, tw_vertices] at hs
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← hs]
  ring

theorem tw_extremal (F : Type*) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    (Fintype.card F)^9 ≤ extremalNumber (2 * Fintype.card F ^ 8) (cycleGraph 14) := by
  classical
  let _ := Fintype.ofFinite (TWPoint F ⊕ TWLine F)
  rw [← tw_vertices F, ← tw_edges F, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_edgeSet]
  exact card_edgeFinset_le_extremalNumber (cycle14_free F h2 h3)

theorem tw_connected_iff (F : Type*) [Field F] [Fintype F] :
    (twGraph F).Connected ↔ 5 ≤ ringChar F := by
  obtain ⟨n,hp,hc⟩ := FiniteField.card F (ringChar F)
  have hpq : ringChar F ≤ Fintype.card F := by
    rw [hc]
    exact le_self_pow₀ hp.one_lt.le n.ne_zero
  have hv : Nonempty (TWPoint F ⊕ TWLine F) := ⟨.inl (zeroPoint F)⟩
  constructor
  · intro h
    have ho : Nat.card (twGraph F).ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent,
        ⟨(twGraph F).connectedComponentMk (.inl (zeroPoint F))⟩⟩
    rw [tw_components] at ho
    by_contra! hlt
    have hl := hp.two_le
    have hn : ringChar F ≠ 4 := by intro hh; rw [hh] at hp; revert hp; decide
    have ht : inactive (ringChar F) + (5 - Fintype.card F) ≠ 0 := by
      unfold inactive
      split_ifs <;> omega
    exact (one_lt_pow₀ Fintype.one_lt_card ht).ne' ho
  · intro h
    have ho : Nat.card (twGraph F).ConnectedComponent = 1 := by
      rw [tw_components, Nat.sub_eq_zero_of_le (h.trans hpq)]
      simp [inactive, show ringChar F ≠ 2 by omega, show ringChar F ≠ 3 by omega]
    rw [connected_iff]
    exact ⟨fun _ _ => ConnectedComponent.exact ((Nat.card_eq_one_iff_unique.mp ho).1.elim _ _),
      hv⟩

end Heptagon
