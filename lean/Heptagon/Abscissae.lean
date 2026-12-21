import Heptagon.Geometry

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

/-- The coefficient of the linear numerator with the first triangle normalized. -/
def scale (u z d v : F) : F := (1-u)*(1-z)*(1-d)*(1-v)

/-- The cleared numerator divided by the common factor T. -/
def quotient (u z d v r s t w T : F) : F :=
  (T-u)*(T-z)*(T-d)*(T-v) +
  (r-1)*(T-1)*(T-z)*(T-d)*(T-v) +
  (s-r)*T*(T-1)*(T-d)*(T-v) +
  (t-s)*T*(T-1)*(T-u)*(T-v) +
  (w-t)*T*(T-1)*(T-u)*(T-z) -
  w*(T-1)*(T-u)*(T-z)*(T-d)

set_option maxHeartbeats 1200000 in
theorem quotient_constant (u z d v r s t w T : F)
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w)) :
    quotient u z d v r s t w T = scale u z d v := by
  obtain ⟨ha,hb,hc,_⟩ := hm
  dsimp [cyclicSum, cross] at ha hb hc
  unfold quotient scale
  linear_combination
    (T^3-1-(T^2-1)*(1+u+z+d+v)+(T-1)*(u+z+d+v+u*z+u*d+u*v+z*d+z*v+d*v))*ha +
    (T^2-1-(T-1)*(1+u+z+d+v))*hb + (T-1)*hc

/-- Evaluation at the four remaining vertices and at the origin. -/
theorem quotient_at_vertices (u z d v r s t w : F)
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w)) :
    turn (0,1) (u,r) (z,s) * (u-1)*(u-d)*(u-v) = scale u z d v ∧
    turn (u,r) (z,s) (d,t) * z*(z-1)*(z-v) = scale u z d v ∧
    turn (z,s) (d,t) (v,w) * d*(d-1)*(d-u) = scale u z d v ∧
    turn (d,t) (v,w) (0,0) * (v-1)*(v-z)*(v-u) = scale u z d v ∧
    z*d*((u+r-1)*v-u*w) = scale u z d v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← quotient_constant u z d v r s t w u hm]
    dsimp [quotient, turn, cross]
    ring
  · rw [← quotient_constant u z d v r s t w z hm]
    dsimp [quotient, turn, cross]
    ring
  · rw [← quotient_constant u z d v r s t w d hm]
    dsimp [quotient, turn, cross]
    ring
  · rw [← quotient_constant u z d v r s t w v hm]
    dsimp [quotient, turn, cross]
    ring
  · rw [← quotient_constant u z d v r s t w 0 hm]
    unfold quotient
    ring

theorem nonzero_scale (u z d v r s t w : F)
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hn : scale u z d v ≠ 0) :
    (u ≠ 0 ∨ v ≠ 0) ∧ d*z*(u-d)*(u-v)*(z-v)*(u-1)*(v-1)*(z-1)*(d-1) ≠ 0 := by
  obtain ⟨hu,hz,hd,hv,ho⟩ := quotient_at_vertices u z d v r s t w hm
  have hU := ne_of_eq_of_ne hu hn
  have hZ := ne_of_eq_of_ne hz hn
  have hD := ne_of_eq_of_ne hd hn
  have hV := ne_of_eq_of_ne hv hn
  have hO := ne_of_eq_of_ne ho hn
  constructor
  · by_cases h : u = 0
    · right
      intro h'
      simp [h,h'] at hO
    · exact Or.inl h
  · simp only [ne_eq,mul_eq_zero,not_or] at hU hZ hD hV ⊢
    tauto

theorem zero_scale (u z d v r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (he : scale u z d v = 0) :
    (u = 1 ∨ z = 1 ∨ d = 1 ∨ v = 1) ∧
    (u = 1 ∨ u = d ∨ u = v) ∧ (z = 0 ∨ z = 1 ∨ z = v) ∧
    (d = 0 ∨ d = 1 ∨ d = u) ∧ (v = 1 ∨ v = z ∨ v = u) := by
  obtain ⟨hu,hz,hd,hv,_⟩ := quotient_at_vertices u z d v r s t w hm
  obtain ⟨_,_,_,pu,pz,pd,pv⟩ := hp
  rw [he] at hu hz hd hv
  simp only [scale, mul_eq_zero, sub_eq_zero, eq_comm (a := (1:F)), or_assoc] at he
  simp only [mul_eq_zero, sub_eq_zero, pu, pz, pd, pv, false_or, or_assoc] at hu hz hd hv
  exact ⟨he,hu,hz,hd,hv⟩

end Heptagon
