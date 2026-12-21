import Heptagon.Access
import Heptagon.FibreLabels
import Heptagon.Generators
import Heptagon.HeadSpan

set_option autoImplicit false

namespace Heptagon
open SimpleGraph
variable {F : Type*} [Field F]

/-- The shifts that can be effected from any point over the origin. -/
private def shifts (F : Type*) [Field F] : AddSubgroup (Fibre F) where
  carrier := {v | ∀ z : Fibre F, (twGraph F).Reachable (.inl (overOrigin z))
      (.inl (overOrigin (z+v)))}
  zero_mem' := by intro z; rw [add_zero]
  add_mem' := by
    intro x y hx hy z
    rw [← add_assoc]
    exact (hx z).trans (hy (z+x))
  neg_mem' := by
    intro x hx z
    have h := hx (z + -x)
    rw [neg_add_cancel_right] at h
    exact h.symm

variable [Fintype F]

private lemma movable_mem (z : Fibre F) (hz : Movable z) : z ∈ shifts F := by
  have ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ shifts F :=
    fun x u v hx hu h z => reach_triangle z x u v hx hu h
  have a := head_mem (shifts F) (strip_mem (shifts F) ht) z hz
  have b := tail_mem (shifts F) ht (z 3) (z 4) (z 5) hz.2.2.2.1 hz.2.2.2.2
  convert (shifts F).add_mem a b using 1
  ext i
  fin_cases i <;> simp

private noncomputable def baseShift (p : TWPoint F) : Fibre F :=
  pVolt p - approach (plane p)

private lemma on_line_label (p r : TWPoint F) (l : TWLine F)
    (hp : Incident p l) (hr : Incident r l) :
    fibreLabel (baseShift p) = fibreLabel (baseShift r) := by
  by_cases he : p = r
  · rw [he]
  apply Eq.symm
  apply (fibreLabel_eq _ _).mpr
  have h := movable_voltage (plane p) (plane r) (x_ne_of_distinct p r l hp hr he)
  rw [← voltage_diff p r l hp hr] at h
  rwa [show baseShift r - baseShift p =
      approach (plane p) + (pVolt r - pVolt p) - approach (plane r) by
        unfold baseShift; abel]

private def anchor : TWPoint F ⊕ TWLine F → TWPoint F
  | .inl p => p
  | .inr l => pointOnLine l 0

omit [Fintype F] in
private lemma reach_anchor (v : TWPoint F ⊕ TWLine F) :
    (twGraph F).Reachable v (.inl (anchor v)) := by
  cases v with
  | inl p => exact Reachable.refl _
  | inr l => exact Adj.reachable (pointOnLine_incident l 0)

private noncomputable def vertexLabel (v : TWPoint F ⊕ TWLine F) : ComponentLabel F :=
  fibreLabel (baseShift (anchor v))

private lemma adjacent_label (v w : TWPoint F ⊕ TWLine F) (h : (twGraph F).Adj v w) :
    vertexLabel v = vertexLabel w := by
  cases v <;> cases w
  · exact False.elim h
  · exact on_line_label _ _ _ h (pointOnLine_incident _ 0)
  · exact on_line_label _ _ _ (pointOnLine_incident _ 0) h
  · exact False.elim h

private lemma walk_label {v w : TWPoint F ⊕ TWLine F} (l : (twGraph F).Walk v w) :
    vertexLabel v = vertexLabel w := by
  induction l with
  | nil => rfl
  | cons h _ ih => exact (adjacent_label _ _ h).trans ih

private lemma reach_same_label (v w : TWPoint F ⊕ TWLine F) (h : vertexLabel v = vertexLabel w) :
    (twGraph F).Reachable v w := by
  let a := baseShift (anchor v)
  let b := baseShift (anchor w)
  have hv : (twGraph F).Reachable v (.inl (overOrigin a)) :=
    (reach_anchor v).trans (reach_origin (anchor v))
  have hw : (twGraph F).Reachable w (.inl (overOrigin b)) :=
    (reach_anchor w).trans (reach_origin (anchor w))
  have hm := movable_mem (b-a) ((fibreLabel_eq b a).mp h.symm)
  have hs := hm a
  rw [add_sub_cancel] at hs
  exact hv.trans (hs.trans hw.symm)

/-- Labels account for the connected components of the full bipartite graph. -/
theorem component_equiv (F : Type*) [Field F] [Fintype F] :
    Nonempty ((twGraph F).ConnectedComponent ≃ ComponentLabel F) := by
  let f : (twGraph F).ConnectedComponent → ComponentLabel F :=
    ConnectedComponent.lift vertexLabel (fun _ _ p _ => walk_label p)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro c d
    induction c using ConnectedComponent.ind with | _ v =>
      induction d using ConnectedComponent.ind with | _ w =>
        intro h
        exact ConnectedComponent.sound (reach_same_label v w h)
  · intro c
    obtain ⟨z,rfl⟩ := fibreLabel_surjective c
    refine ⟨(twGraph F).connectedComponentMk (.inl (overOrigin z)),?_⟩
    change fibreLabel (pVolt (overOrigin z) - approach (plane (overOrigin z))) = fibreLabel z
    rw [pVolt_overOrigin, plane_overOrigin]
    have h : approach ((0,0) : F × F) = 0 := by
      funext i; fin_cases i <;> simp [approach,voltage,cross]
    rw [h, sub_zero]

/-- The exponent is the number of inactive entries among 2,2,6, plus the
small-order correction from the five line coordinates of the Wenger graph. -/
theorem tw_components (F : Type*) [Field F] [Fintype F] :
    Nat.card (twGraph F).ConnectedComponent =
      (Fintype.card F)^(inactive (ringChar F) + (5 - Fintype.card F)) := by
  obtain ⟨e⟩ := component_equiv F
  exact (Nat.card_congr e).trans (componentLabel_card F)

end Heptagon
