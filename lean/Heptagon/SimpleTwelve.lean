import Heptagon.CountDefs
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]

private lemma two_line_unique (p q : TWPoint F) (l k : TWLine F)
    (hpl : Incident p l) (hql : Incident q l)
    (hpk : Incident p k) (hqk : Incident q k) (hne : p ≠ q) : l = k := by
  have hx := x_ne_of_distinct p q l hpl hql hne
  have hm : l.m = k.m := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hx))
    linear_combination -hpl.y+hql.y+hpk.y-hqk.y
  rw [line_eq_atPoint p l hpl, line_eq_atPoint p k hpk, hm]

private lemma no_triangle (p q r : TWPoint F) (l k t : TWLine F)
    (hpl : Incident p l) (hql : Incident q l)
    (hqk : Incident q k) (hrk : Incident r k)
    (hrt : Incident r t) (hpt : Incident p t)
    (hpq : p ≠ q) (hqr : q ≠ r) (hlk : l ≠ k) : False := by
  have hn := turn_ne_of_distinct p q r l k hpl hql hqk hrk hpq hqr hlk
  apply hn
  have h0 := edge_A p q l hpl hql
  have h1 := edge_A q r k hqk hrk
  have h2 := edge_A r p t hrt hpt
  dsimp [turn, cross, plane] at *
  linear_combination h0+h1+h2

private lemma injective_six {α : Type*} (f : Fin 6 → α)
    (h1 : ∀ i, f i ≠ f (i+1))
    (h2 : ∀ i, f i ≠ f (i+2))
    (h3 : ∀ i, f i ≠ f (i+3)) : Function.Injective f := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have a3 := h1 3; have a4 := h1 4; have a5 := h1 5
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have b3 := h2 3; have b4 := h2 4; have b5 := h2 5
  have c0 := h3 0; have c1 := h3 1; have c2 := h3 2
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every cyclically nonbacktracking six-step incidence array is simple. -/
theorem simple_twelve (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (inc : ∀ i, Incident (P i) (L i) ∧ Incident (P (i+1)) (L i))
    (hp : ∀ i, P i ≠ P (i+1)) (hl : ∀ i, L i ≠ L (i+1)) :
    Function.Injective P ∧ Function.Injective L := by
  have p2 (i : Fin 6) : P i ≠ P (i+2) := by
    intro he
    apply hl i
    apply two_line_unique (P i) (P (i+1)) (L i) (L (i+1))
      (inc i).1 (inc i).2
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide, ← he] using (inc (i+1)).2
    · exact (inc (i+1)).1
    · exact hp i
  have p3 (i : Fin 6) : P i ≠ P (i+3) := by
    intro he
    apply no_triangle (P i) (P (i+1)) (P (i+2)) (L i) (L (i+1)) (L (i+2))
      (inc i).1 (inc i).2 (inc (i+1)).1
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using (inc (i+1)).2
    · exact (inc (i+2)).1
    · simpa [add_assoc, show (2 : Fin 6)+1=3 by decide, ← he] using (inc (i+2)).2
    · exact hp i
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using hp (i+1)
    · exact hl i
  have pinj := injective_six P hp p2 p3
  refine ⟨pinj, injective_six L hl ?_ ?_⟩
  · intro i he
    apply hl i
    apply two_line_unique (P (i+1)) (P (i+2)) (L i) (L (i+1))
      (inc i).2
    · simpa [he] using (inc (i+2)).1
    · exact (inc (i+1)).1
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using (inc (i+1)).2
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using hp (i+1)
  · intro i he
    apply no_triangle (P (i+1)) (P (i+2)) (P (i+3))
      (L (i+1)) (L (i+2)) (L i) (inc (i+1)).1
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using (inc (i+1)).2
    · exact (inc (i+2)).1
    · simpa [add_assoc, show (2 : Fin 6)+1=3 by decide] using (inc (i+2)).2
    · simpa [he] using (inc (i+3)).1
    · exact (inc i).2
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using hp (i+1)
    · simpa [add_assoc, show (2 : Fin 6)+1=3 by decide] using hp (i+2)
    · simpa [add_assoc, show (1 : Fin 6)+1=2 by decide] using hl (i+1)
end Heptagon
