import Heptagon.Voltage

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

open Classical in
private lemma telescope_power {x u y v : F} (hne : x ≠ u) (m : ℕ) (hm : 0 < m)
    (h : ∀ t : F, t ≠ 0 → t^m = 1) (b : F) (hb : (x-u)*b = x^m-u^m) :
    (if x=0 then y else 0) + (x*v-u*y)*b - (if u=0 then v else 0) = 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have hu := Ne.symm hne
    rw [zero_pow hm.ne', h u hu] at hb
    rw [ite_eq_left rfl, ite_eq_right hu]
    linear_combination y * hb
  by_cases hu : u = 0
  · subst u
    rw [zero_pow hm.ne', h x hx] at hb
    rw [ite_eq_right hx, ite_eq_left rfl]
    linear_combination v * hb
  rw [h x hx, h u hu, sub_self] at hb
  rw [ite_eq_right hx, ite_eq_right hu, (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hne)]
  ring

variable [Fintype F]

/-- Moments whose degrees coincide on the field give endpoint differences. -/
lemma movable_voltage (P Q : F × F) (h : P.1 ≠ Q.1) :
    Movable (approach P + voltage P Q - approach Q) := by
  classical
  rcases P with ⟨x,y⟩
  rcases Q with ⟨u,v⟩
  change x ≠ u at h
  have low : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have pw (m : ℕ) (hq : Fintype.card F = m+1) (a : F) (ha : a ≠ 0) : a^m = 1 := by
    simpa [hq] using FiniteField.pow_card_sub_one_eq_one a ha
  have small (a : F) (ha : a ≠ 0) (h2 : Fintype.card F = 2) : a = 1 := by
    simpa using pw 1 h2 a ha
  unfold Movable
  simp only [Pi.sub_apply, Pi.add_apply, approach, ite_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h2
    simpa +contextual [voltage, cross] using
      (telescope_power (y:=y) (v:=v) h 1 (by decide) (pw 1 h2) 1 (by ring))
  · intro h3
    have hh (a : F) (ha : a ≠ 0) : a^2 = 1 := by
      rcases eq_or_ne (Fintype.card F) 2 with he|he
      · simp [small a ha he]
      exact pw 2 (by omega) a ha
    simpa +contextual [voltage, cross] using
      (telescope_power (y:=y) (v:=v) h 2 (by decide) hh (x+u) (by ring))
  · intro h4
    by_cases h3 : Fintype.card F = 3
    · have he : x^2+x*u+u^2=1 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr h)
        have hf (t : F) : t^3 = t := h3 ▸ FiniteField.pow_card t
        linear_combination hf x - hf u
      simp +contextual [h3, voltage, cross, he]
    rw [ite_eq_right h3]
    have hh (a : F) (ha : a ≠ 0) : a^3 = 1 := by
      rcases eq_or_ne (Fintype.card F) 2 with he|he
      · simp [small a ha he]
      exact pw 3 (by omega) a ha
    simpa +contextual [voltage, cross] using
      (telescope_power (y:=y) (v:=v) h 3 (by decide) hh (x^2+x*u+u^2) (by ring))
  · intro h2
    simp [voltage, h2]
  · intro h6
    simp [voltage, h6]

/-- The coordinates left after factoring out possible changes around loops. -/
def fixedIndex (q p : ℕ) : Fin 6 → Prop :=
  ![q = 2, q ≤ 3, q ≤ 4, p = 2, p = 2, p=2 ∨ p=3]

abbrev ComponentLabel (F : Type*) [Field F] [Fintype F] :=
  {i // fixedIndex (Fintype.card F) (ringChar F) i} → F

def fibreLabel (z : Fibre F) : ComponentLabel F :=
  fun i => z i.1 - if i.1 = 2 ∧ Fintype.card F = 3 then z 0 else 0

lemma fibreLabel_eq (z w : Fibre F) : fibreLabel z = fibreLabel w ↔ Movable (z - w) := by
  have h2 : (2:F) = 0 ↔ ringChar F = 2 := by
    simpa using prime_cast_zero_iff_char (F := F) 2 Nat.prime_two
  have h3 : (3:F) = 0 ↔ ringChar F = 3 := by
    simpa using prime_cast_zero_iff_char (F := F) 3 Nat.prime_three
  have h6 : (6:F) = 0 ↔ ringChar F = 2 ∨ ringChar F = 3 := by
    rw [show (6:F)=2*3 by norm_num, mul_eq_zero, h2, h3]
  rw [funext_iff, Subtype.forall]
  simp [Fin.forall_fin_succ, fibreLabel, fixedIndex, Movable, h2, h6, sub_eq_zero]
  by_cases hc : Fintype.card F = 3 <;> simp [hc, sub_eq_zero, imp_and, and_assoc]
  intro _ _ _ _
  exact sub_eq_sub_iff_sub_eq_sub

lemma fibreLabel_surjective : Function.Surjective (fibreLabel (F:=F)) := by
  classical
  intro w
  let f (i : Fin 6) := if h : fixedIndex (Fintype.card F) (ringChar F) i then w ⟨i,h⟩ else 0
  refine ⟨fun i => f i + if i=2 ∧ Fintype.card F = 3 then f 0 else 0, ?_⟩
  funext i
  simp [fibreLabel, show f i.1 = w i by simp [f, i.2]]

def inactive (p : ℕ) : ℕ := if p=2 then 3 else if p=3 then 1 else 0

lemma componentLabel_card (F : Type*) [Field F] [Fintype F] :
    Nat.card (ComponentLabel F) =
      (Fintype.card F)^(inactive (ringChar F) + (5 - Fintype.card F)) := by
  classical
  unfold ComponentLabel
  rw [Nat.card_fun, Nat.card_eq_fintype_card]
  congr 1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_six]
  have ranges : Fintype.card F = 2 ∨ Fintype.card F = 3 ∨ Fintype.card F = 4 ∨
      (Fintype.card F ≠ 2 ∧ ¬ Fintype.card F ≤ 3 ∧ ¬ Fintype.card F ≤ 4 ∧
        5 - Fintype.card F = 0) := by omega
  have chars : ringChar F = 2 ∨ ringChar F = 3 ∨ (ringChar F ≠ 2 ∧ ringChar F ≠ 3) := by omega
  rcases ranges with h|h|h|⟨h,h',h'',h'''⟩ <;> rcases chars with a|a|⟨a,b⟩ <;>
    simp_all [fixedIndex, inactive]

end Heptagon
