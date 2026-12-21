import Heptagon.Incidence
set_option autoImplicit false

/-!
Short incidence arrays are excluded by the first five line-coordinate
increments. For each abscissa, the polynomial vanishing at every other
indexed abscissa isolates its slope increment. Factoring gives a repeated
abscissa; cyclic adjacency excludes the odd cases. For four steps the
abscissae alternate, and the sixth line coordinate gives the nonzero
factor `2*b0*b1*(x1-x0)^3`.
-/
namespace Heptagon
variable {F : Type*} [Field F]
private lemma increments (p : TWPoint F) (l k : TWLine F)
    (hl : Incident p l) (hk : Incident p k) :
    k.l2-l.l2 = (k.m-l.m)*p.x ∧
    k.l3-l.l3 = (k.m-l.m)*p.x^2 ∧
    k.l4-l.l4 = (k.m-l.m)*p.x^3 ∧
    k.l5-l.l5 = (k.m-l.m)*p.x^4 ∧
    k.l6-l.l6 = (k.m-l.m)*(p.x^3*l.m-3*p.x^2*l.l2+3*p.x*l.l3-l.l4) := by
  rw [line_eq_atPoint p l hl, line_eq_atPoint p k hk]
  dsimp [lineAtPoint]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem no2 (P : Fin 2 → TWPoint F) (K : Fin 2 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) : False := by
  let x0 := (P 0).x
  let b0 := (K 1).m-(K 0).m
  have bn0 : b0 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2) (fun h => (by decide : (0 : Fin 2) ≠ 1) (hk h))).symm
  have xn0 : x0 ≠ (P 1).x := x_ne_of_distinct (P 0) (P 1) (K 1) (by simpa using (hi 0).2) (hi 1).1 (fun h => (by decide : (0 : Fin 2) ≠ 1) (hp h))
  obtain ⟨e01,e02,e03,e04,e06⟩ := increments (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2)
  change (K 1).l2-(K 0).l2 = b0*x0 at e01
  change (K 1).l3-(K 0).l3 = b0*x0^2 at e02
  change (K 1).l4-(K 0).l4 = b0*x0^3 at e03
  change (K 1).l5-(K 0).l5 = b0*x0^4 at e04
  let x1 := (P 1).x
  let b1 := (K 0).m-(K 1).m
  have bn1 : b1 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 1) (K 1) (K 0) (hi 1).1 (by simpa using (hi 1).2) (fun h => (by decide : (1 : Fin 2) ≠ 0) (hk h))).symm
  have xn1 : x1 ≠ (P 0).x := x_ne_of_distinct (P 1) (P 0) (K 0) (by simpa using (hi 1).2) (hi 0).1 (fun h => (by decide : (1 : Fin 2) ≠ 0) (hp h))
  obtain ⟨e11,e12,e13,e14,e16⟩ := increments (P 1) (K 1) (K 0) (hi 1).1 (by simpa using (hi 1).2)
  change (K 0).l2-(K 1).l2 = b1*x1 at e11
  change (K 0).l3-(K 1).l3 = b1*x1^2 at e12
  change (K 0).l4-(K 1).l4 = b1*x1^3 at e13
  change (K 0).l5-(K 1).l5 = b1*x1^4 at e14
  have m0 : b0+b1 = 0 := by
    dsimp [b0,b1]; ring
  have m1 : b0*x0^1+b1*x1^1 = 0 := by
    linear_combination -e01 + -e11
  have z0 : b0*(x0-x1) = 0 := by
    linear_combination -(x1)*m0 + (1)*m1
  have z1 : b1*(x1-x0) = 0 := by
    linear_combination -(x0)*m0 + (1)*m1
  simp only [mul_eq_zero, sub_eq_zero] at z0 z1
  grind

private theorem no3 (P : Fin 3 → TWPoint F) (K : Fin 3 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) : False := by
  let x0 := (P 0).x
  let b0 := (K 1).m-(K 0).m
  have bn0 : b0 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2) (fun h => (by decide : (0 : Fin 3) ≠ 1) (hk h))).symm
  have xn0 : x0 ≠ (P 1).x := x_ne_of_distinct (P 0) (P 1) (K 1) (by simpa using (hi 0).2) (hi 1).1 (fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h))
  obtain ⟨e01,e02,e03,e04,e06⟩ := increments (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2)
  change (K 1).l2-(K 0).l2 = b0*x0 at e01
  change (K 1).l3-(K 0).l3 = b0*x0^2 at e02
  change (K 1).l4-(K 0).l4 = b0*x0^3 at e03
  change (K 1).l5-(K 0).l5 = b0*x0^4 at e04
  let x1 := (P 1).x
  let b1 := (K 2).m-(K 1).m
  have bn1 : b1 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2) (fun h => (by decide : (1 : Fin 3) ≠ 2) (hk h))).symm
  have xn1 : x1 ≠ (P 2).x := x_ne_of_distinct (P 1) (P 2) (K 2) (by simpa using (hi 1).2) (hi 2).1 (fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h))
  obtain ⟨e11,e12,e13,e14,e16⟩ := increments (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2)
  change (K 2).l2-(K 1).l2 = b1*x1 at e11
  change (K 2).l3-(K 1).l3 = b1*x1^2 at e12
  change (K 2).l4-(K 1).l4 = b1*x1^3 at e13
  change (K 2).l5-(K 1).l5 = b1*x1^4 at e14
  let x2 := (P 2).x
  let b2 := (K 0).m-(K 2).m
  have bn2 : b2 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 2) (K 2) (K 0) (hi 2).1 (by simpa using (hi 2).2) (fun h => (by decide : (2 : Fin 3) ≠ 0) (hk h))).symm
  have xn2 : x2 ≠ (P 0).x := x_ne_of_distinct (P 2) (P 0) (K 0) (by simpa using (hi 2).2) (hi 0).1 (fun h => (by decide : (2 : Fin 3) ≠ 0) (hp h))
  obtain ⟨e21,e22,e23,e24,e26⟩ := increments (P 2) (K 2) (K 0) (hi 2).1 (by simpa using (hi 2).2)
  change (K 0).l2-(K 2).l2 = b2*x2 at e21
  change (K 0).l3-(K 2).l3 = b2*x2^2 at e22
  change (K 0).l4-(K 2).l4 = b2*x2^3 at e23
  change (K 0).l5-(K 2).l5 = b2*x2^4 at e24
  have m0 : b0+b1+b2 = 0 := by
    dsimp [b0,b1,b2]; ring
  have m1 : b0*x0^1+b1*x1^1+b2*x2^1 = 0 := by
    linear_combination -e01 + -e11 + -e21
  have m2 : b0*x0^2+b1*x1^2+b2*x2^2 = 0 := by
    linear_combination -e02 + -e12 + -e22
  have z0 : b0*(x0-x1)*(x0-x2) = 0 := by
    linear_combination (x1*x2)*m0 + -(x1 + x2)*m1 + (1)*m2
  have z1 : b1*(x1-x0)*(x1-x2) = 0 := by
    linear_combination (x0*x2)*m0 + -(x0 + x2)*m1 + (1)*m2
  have z2 : b2*(x2-x0)*(x2-x1) = 0 := by
    linear_combination (x0*x1)*m0 + -(x0 + x1)*m1 + (1)*m2
  simp only [mul_eq_zero, sub_eq_zero] at z0 z1 z2
  grind

private theorem no4 (P : Fin 4 → TWPoint F) (K : Fin 4 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) (hchar : (2 : F) ≠ 0) : False := by
  let x0 := (P 0).x
  let b0 := (K 1).m-(K 0).m
  have bn0 : b0 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2) (fun h => (by decide : (0 : Fin 4) ≠ 1) (hk h))).symm
  have xn0 : x0 ≠ (P 1).x := x_ne_of_distinct (P 0) (P 1) (K 1) (by simpa using (hi 0).2) (hi 1).1 (fun h => (by decide : (0 : Fin 4) ≠ 1) (hp h))
  obtain ⟨e01,e02,e03,e04,e06⟩ := increments (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2)
  change (K 1).l2-(K 0).l2 = b0*x0 at e01
  change (K 1).l3-(K 0).l3 = b0*x0^2 at e02
  change (K 1).l4-(K 0).l4 = b0*x0^3 at e03
  change (K 1).l5-(K 0).l5 = b0*x0^4 at e04
  let x1 := (P 1).x
  let b1 := (K 2).m-(K 1).m
  have bn1 : b1 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2) (fun h => (by decide : (1 : Fin 4) ≠ 2) (hk h))).symm
  have xn1 : x1 ≠ (P 2).x := x_ne_of_distinct (P 1) (P 2) (K 2) (by simpa using (hi 1).2) (hi 2).1 (fun h => (by decide : (1 : Fin 4) ≠ 2) (hp h))
  obtain ⟨e11,e12,e13,e14,e16⟩ := increments (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2)
  change (K 2).l2-(K 1).l2 = b1*x1 at e11
  change (K 2).l3-(K 1).l3 = b1*x1^2 at e12
  change (K 2).l4-(K 1).l4 = b1*x1^3 at e13
  change (K 2).l5-(K 1).l5 = b1*x1^4 at e14
  let x2 := (P 2).x
  let b2 := (K 3).m-(K 2).m
  have bn2 : b2 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 2) (K 2) (K 3) (hi 2).1 (by simpa using (hi 2).2) (fun h => (by decide : (2 : Fin 4) ≠ 3) (hk h))).symm
  have xn2 : x2 ≠ (P 3).x := x_ne_of_distinct (P 2) (P 3) (K 3) (by simpa using (hi 2).2) (hi 3).1 (fun h => (by decide : (2 : Fin 4) ≠ 3) (hp h))
  obtain ⟨e21,e22,e23,e24,e26⟩ := increments (P 2) (K 2) (K 3) (hi 2).1 (by simpa using (hi 2).2)
  change (K 3).l2-(K 2).l2 = b2*x2 at e21
  change (K 3).l3-(K 2).l3 = b2*x2^2 at e22
  change (K 3).l4-(K 2).l4 = b2*x2^3 at e23
  change (K 3).l5-(K 2).l5 = b2*x2^4 at e24
  let x3 := (P 3).x
  let b3 := (K 0).m-(K 3).m
  have bn3 : b3 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 3) (K 3) (K 0) (hi 3).1 (by simpa using (hi 3).2) (fun h => (by decide : (3 : Fin 4) ≠ 0) (hk h))).symm
  have xn3 : x3 ≠ (P 0).x := x_ne_of_distinct (P 3) (P 0) (K 0) (by simpa using (hi 3).2) (hi 0).1 (fun h => (by decide : (3 : Fin 4) ≠ 0) (hp h))
  obtain ⟨e31,e32,e33,e34,e36⟩ := increments (P 3) (K 3) (K 0) (hi 3).1 (by simpa using (hi 3).2)
  change (K 0).l2-(K 3).l2 = b3*x3 at e31
  change (K 0).l3-(K 3).l3 = b3*x3^2 at e32
  change (K 0).l4-(K 3).l4 = b3*x3^3 at e33
  change (K 0).l5-(K 3).l5 = b3*x3^4 at e34
  have m0 : b0+b1+b2+b3 = 0 := by
    dsimp [b0,b1,b2,b3]; ring
  have m1 : b0*x0^1+b1*x1^1+b2*x2^1+b3*x3^1 = 0 := by
    linear_combination -e01 + -e11 + -e21 + -e31
  have m2 : b0*x0^2+b1*x1^2+b2*x2^2+b3*x3^2 = 0 := by
    linear_combination -e02 + -e12 + -e22 + -e32
  have m3 : b0*x0^3+b1*x1^3+b2*x2^3+b3*x3^3 = 0 := by
    linear_combination -e03 + -e13 + -e23 + -e33
  have z0 : b0*(x0-x1)*(x0-x2)*(x0-x3) = 0 := by
    linear_combination -(x1*x2*x3)*m0 + (x1*x2 + x1*x3 + x2*x3)*m1 + -(x1 + x2 + x3)*m2 + (1)*m3
  have z1 : b1*(x1-x0)*(x1-x2)*(x1-x3) = 0 := by
    linear_combination -(x0*x2*x3)*m0 + (x0*x2 + x0*x3 + x2*x3)*m1 + -(x0 + x2 + x3)*m2 + (1)*m3
  have z2 : b2*(x2-x0)*(x2-x1)*(x2-x3) = 0 := by
    linear_combination -(x0*x1*x3)*m0 + (x0*x1 + x0*x3 + x1*x3)*m1 + -(x0 + x1 + x3)*m2 + (1)*m3
  have z3 : b3*(x3-x0)*(x3-x1)*(x3-x2) = 0 := by
    linear_combination -(x0*x1*x2)*m0 + (x0*x1 + x0*x2 + x1*x2)*m1 + -(x0 + x1 + x2)*m2 + (1)*m3
  simp only [mul_eq_zero, sub_eq_zero] at z0 z1 z2 z3
  have hx02 : x0 = x2 := by grind
  have hx13 : x1 = x3 := by grind
  have hb2 : b2 = -b0 := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr xn0))
    rw [← hx02, ← hx13] at m1
    linear_combination m1-x1*m0
  have hb3 : b3 = -b1 := by linear_combination m0-hb2
  simp only [← hx02, ← hx13, hb2, hb3] at e21 e22 e23 e24 e31 e32 e33 e34
  change (K 1).l6-(K 0).l6 = b0*(x0^3*(K 0).m-3*x0^2*(K 0).l2+3*x0*(K 0).l3-(K 0).l4) at e06
  change (K 2).l6-(K 1).l6 = b1*(x1^3*(K 1).m-3*x1^2*(K 1).l2+3*x1*(K 1).l3-(K 1).l4) at e16
  change (K 3).l6-(K 2).l6 = b2*(x2^3*(K 2).m-3*x2^2*(K 2).l2+3*x2*(K 2).l3-(K 2).l4) at e26
  change (K 0).l6-(K 3).l6 = b3*(x3^3*(K 3).m-3*x3^2*(K 3).l2+3*x3*(K 3).l3-(K 3).l4) at e36
  simp only [← hx02, ← hx13, hb2, hb3] at e26 e36
  have t10 : (K 1).m = (K 0).m+b0 := by
    dsimp [b0]; ring
  have t20 : (K 2).m = (K 0).m+b0+b1 := by
    dsimp [b0,b1]; ring
  have t30 : (K 3).m = (K 0).m+b1 := by
    dsimp [b0,b1,b2] at hb2 ⊢
    linear_combination hb2
  have t11 : (K 1).l2 = (K 0).l2+b0*x0^1 := by
    linear_combination e01
  have t21 : (K 2).l2 = (K 0).l2+b0*x0^1+b1*x1^1 := by
    linear_combination e01+e11
  have t31 : (K 3).l2 = (K 0).l2+b1*x1^1 := by
    linear_combination e01+e11+e21
  have t12 : (K 1).l3 = (K 0).l3+b0*x0^2 := by
    linear_combination e02
  have t22 : (K 2).l3 = (K 0).l3+b0*x0^2+b1*x1^2 := by
    linear_combination e02+e12
  have t32 : (K 3).l3 = (K 0).l3+b1*x1^2 := by
    linear_combination e02+e12+e22
  have t13 : (K 1).l4 = (K 0).l4+b0*x0^3 := by
    linear_combination e03
  have t23 : (K 2).l4 = (K 0).l4+b0*x0^3+b1*x1^3 := by
    linear_combination e03+e13
  have t33 : (K 3).l4 = (K 0).l4+b1*x1^3 := by
    linear_combination e03+e13+e23
  simp only [t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33] at e16 e26 e36
  have final : 2*b0*b1*(x1-x0)^3 = 0 := by
    linear_combination -e06-e16-e26-e36
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hchar bn0) bn1) (pow_ne_zero 3 (sub_ne_zero.mpr xn0.symm))) final

private theorem no5 (P : Fin 5 → TWPoint F) (K : Fin 5 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) : False := by
  let x0 := (P 0).x
  let b0 := (K 1).m-(K 0).m
  have bn0 : b0 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2) (fun h => (by decide : (0 : Fin 5) ≠ 1) (hk h))).symm
  have xn0 : x0 ≠ (P 1).x := x_ne_of_distinct (P 0) (P 1) (K 1) (by simpa using (hi 0).2) (hi 1).1 (fun h => (by decide : (0 : Fin 5) ≠ 1) (hp h))
  obtain ⟨e01,e02,e03,e04,e06⟩ := increments (P 0) (K 0) (K 1) (hi 0).1 (by simpa using (hi 0).2)
  change (K 1).l2-(K 0).l2 = b0*x0 at e01
  change (K 1).l3-(K 0).l3 = b0*x0^2 at e02
  change (K 1).l4-(K 0).l4 = b0*x0^3 at e03
  change (K 1).l5-(K 0).l5 = b0*x0^4 at e04
  let x1 := (P 1).x
  let b1 := (K 2).m-(K 1).m
  have bn1 : b1 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2) (fun h => (by decide : (1 : Fin 5) ≠ 2) (hk h))).symm
  have xn1 : x1 ≠ (P 2).x := x_ne_of_distinct (P 1) (P 2) (K 2) (by simpa using (hi 1).2) (hi 2).1 (fun h => (by decide : (1 : Fin 5) ≠ 2) (hp h))
  obtain ⟨e11,e12,e13,e14,e16⟩ := increments (P 1) (K 1) (K 2) (hi 1).1 (by simpa using (hi 1).2)
  change (K 2).l2-(K 1).l2 = b1*x1 at e11
  change (K 2).l3-(K 1).l3 = b1*x1^2 at e12
  change (K 2).l4-(K 1).l4 = b1*x1^3 at e13
  change (K 2).l5-(K 1).l5 = b1*x1^4 at e14
  let x2 := (P 2).x
  let b2 := (K 3).m-(K 2).m
  have bn2 : b2 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 2) (K 2) (K 3) (hi 2).1 (by simpa using (hi 2).2) (fun h => (by decide : (2 : Fin 5) ≠ 3) (hk h))).symm
  have xn2 : x2 ≠ (P 3).x := x_ne_of_distinct (P 2) (P 3) (K 3) (by simpa using (hi 2).2) (hi 3).1 (fun h => (by decide : (2 : Fin 5) ≠ 3) (hp h))
  obtain ⟨e21,e22,e23,e24,e26⟩ := increments (P 2) (K 2) (K 3) (hi 2).1 (by simpa using (hi 2).2)
  change (K 3).l2-(K 2).l2 = b2*x2 at e21
  change (K 3).l3-(K 2).l3 = b2*x2^2 at e22
  change (K 3).l4-(K 2).l4 = b2*x2^3 at e23
  change (K 3).l5-(K 2).l5 = b2*x2^4 at e24
  let x3 := (P 3).x
  let b3 := (K 4).m-(K 3).m
  have bn3 : b3 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 3) (K 3) (K 4) (hi 3).1 (by simpa using (hi 3).2) (fun h => (by decide : (3 : Fin 5) ≠ 4) (hk h))).symm
  have xn3 : x3 ≠ (P 4).x := x_ne_of_distinct (P 3) (P 4) (K 4) (by simpa using (hi 3).2) (hi 4).1 (fun h => (by decide : (3 : Fin 5) ≠ 4) (hp h))
  obtain ⟨e31,e32,e33,e34,e36⟩ := increments (P 3) (K 3) (K 4) (hi 3).1 (by simpa using (hi 3).2)
  change (K 4).l2-(K 3).l2 = b3*x3 at e31
  change (K 4).l3-(K 3).l3 = b3*x3^2 at e32
  change (K 4).l4-(K 3).l4 = b3*x3^3 at e33
  change (K 4).l5-(K 3).l5 = b3*x3^4 at e34
  let x4 := (P 4).x
  let b4 := (K 0).m-(K 4).m
  have bn4 : b4 ≠ 0 := sub_ne_zero.mpr (slope_ne_of_distinct (P 4) (K 4) (K 0) (hi 4).1 (by simpa using (hi 4).2) (fun h => (by decide : (4 : Fin 5) ≠ 0) (hk h))).symm
  have xn4 : x4 ≠ (P 0).x := x_ne_of_distinct (P 4) (P 0) (K 0) (by simpa using (hi 4).2) (hi 0).1 (fun h => (by decide : (4 : Fin 5) ≠ 0) (hp h))
  obtain ⟨e41,e42,e43,e44,e46⟩ := increments (P 4) (K 4) (K 0) (hi 4).1 (by simpa using (hi 4).2)
  change (K 0).l2-(K 4).l2 = b4*x4 at e41
  change (K 0).l3-(K 4).l3 = b4*x4^2 at e42
  change (K 0).l4-(K 4).l4 = b4*x4^3 at e43
  change (K 0).l5-(K 4).l5 = b4*x4^4 at e44
  have m0 : b0+b1+b2+b3+b4 = 0 := by
    dsimp [b0,b1,b2,b3,b4]; ring
  have m1 : b0*x0^1+b1*x1^1+b2*x2^1+b3*x3^1+b4*x4^1 = 0 := by
    linear_combination -e01 + -e11 + -e21 + -e31 + -e41
  have m2 : b0*x0^2+b1*x1^2+b2*x2^2+b3*x3^2+b4*x4^2 = 0 := by
    linear_combination -e02 + -e12 + -e22 + -e32 + -e42
  have m3 : b0*x0^3+b1*x1^3+b2*x2^3+b3*x3^3+b4*x4^3 = 0 := by
    linear_combination -e03 + -e13 + -e23 + -e33 + -e43
  have m4 : b0*x0^4+b1*x1^4+b2*x2^4+b3*x3^4+b4*x4^4 = 0 := by
    linear_combination -e04 + -e14 + -e24 + -e34 + -e44
  have z0 : b0*(x0-x1)*(x0-x2)*(x0-x3)*(x0-x4) = 0 := by
    linear_combination (x1*x2*x3*x4)*m0 + -(x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4)*m1 + (x1*x2 + x1*x3 + x1*x4 + x2*x3 + x2*x4 + x3*x4)*m2 + -(x1 + x2 + x3 + x4)*m3 + (1)*m4
  have z1 : b1*(x1-x0)*(x1-x2)*(x1-x3)*(x1-x4) = 0 := by
    linear_combination (x0*x2*x3*x4)*m0 + -(x0*x2*x3 + x0*x2*x4 + x0*x3*x4 + x2*x3*x4)*m1 + (x0*x2 + x0*x3 + x0*x4 + x2*x3 + x2*x4 + x3*x4)*m2 + -(x0 + x2 + x3 + x4)*m3 + (1)*m4
  have z2 : b2*(x2-x0)*(x2-x1)*(x2-x3)*(x2-x4) = 0 := by
    linear_combination (x0*x1*x3*x4)*m0 + -(x0*x1*x3 + x0*x1*x4 + x0*x3*x4 + x1*x3*x4)*m1 + (x0*x1 + x0*x3 + x0*x4 + x1*x3 + x1*x4 + x3*x4)*m2 + -(x0 + x1 + x3 + x4)*m3 + (1)*m4
  have z3 : b3*(x3-x0)*(x3-x1)*(x3-x2)*(x3-x4) = 0 := by
    linear_combination (x0*x1*x2*x4)*m0 + -(x0*x1*x2 + x0*x1*x4 + x0*x2*x4 + x1*x2*x4)*m1 + (x0*x1 + x0*x2 + x0*x4 + x1*x2 + x1*x4 + x2*x4)*m2 + -(x0 + x1 + x2 + x4)*m3 + (1)*m4
  have z4 : b4*(x4-x0)*(x4-x1)*(x4-x2)*(x4-x3) = 0 := by
    linear_combination (x0*x1*x2*x3)*m0 + -(x0*x1*x2 + x0*x1*x3 + x0*x2*x3 + x1*x2*x3)*m1 + (x0*x1 + x0*x2 + x0*x3 + x1*x2 + x1*x3 + x2*x3)*m2 + -(x0 + x1 + x2 + x3)*m3 + (1)*m4
  simp only [mul_eq_zero, sub_eq_zero] at z0 z1 z2 z3 z4
  grind

/-- Closed injective incidence arrays of two through five steps are impossible,
with the four-step exception in characteristic two excluded. -/
theorem no_short_array {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hupper : n ≤ 5)
    (hchar : n = 4 → (2 : F) ≠ 0)
    (P : Fin n → TWPoint F) (K : Fin n → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) : False := by
  interval_cases n
  · exact no2 P K hp hk hi
  · exact no3 P K hp hk hi
  · exact no4 P K hp hk hi (hchar rfl)
  · exact no5 P K hp hk hi
end Heptagon
