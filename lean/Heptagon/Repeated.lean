import Heptagon.Geometry

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

/-- The alternating repeated-abscissa pattern is incompatible with the moments. -/
theorem repeated0101202 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (_hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (x,s) (0,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (x,s) (0,t) (x,w)) : False := by
  have hr : r ≠ 0 := by
    have h := hp.2.2.1
    simpa [turn, cross] using h
  rcases hm with ⟨ha, _, _, he, hg, _⟩
  dsimp [cyclicSum, cross] at ha he hg
  have heq : 2*r*(x-1) = 0 := by
    linear_combination hg-2*x*he-(-r*x+2*r+s)*ha
  exact (mul_ne_zero (mul_ne_zero h2 hr) (sub_ne_zero.mpr hx1)) heq

/-- The repeated-abscissa pattern forces the first turn to vanish. -/
theorem repeated0101212 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (_hx : x ≠ 0) (_hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (x,s) (1,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (x,s) (1,t) (x,w)) : False := by
  have hw : w ≠ 0 := by
    intro hw
    apply hp.1
    dsimp [turn, cross]
    rw [hw]
    ring
  rcases hm with ⟨ha, _, _, he, hg, _⟩
  dsimp [cyclicSum, cross] at ha he hg
  have heq : 2*w = 0 := by
    linear_combination hg-2*(x+1)*he-(-r*x-w-2)*ha
  exact (mul_ne_zero h2 hw) heq

/-- The repeated-abscissa pattern forces the first turn to vanish. -/
theorem repeated0102021 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (_hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (0,s) (x,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (0,s) (x,t) (1,w)) : False := by
  have hw : w ≠ 0 := by
    intro hw
    apply hp.1
    dsimp [turn, cross]
    rw [hw]
    ring
  rcases hm with ⟨ha, _, _, he, hg, _⟩
  dsimp [cyclicSum, cross] at ha he hg
  have heq : 2*w*(x-1) = 0 := by
    linear_combination hg-2*x*he-(t-w*x+2*w-x+1)*ha
  exact (mul_ne_zero (mul_ne_zero h2 hw) (sub_ne_zero.mpr hx1)) heq

/-- The repeated-abscissa pattern forces the first turn to vanish. -/
theorem repeated0102121 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (hx : x ≠ 0) (_hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (1,w)) : False := by
  have hw : w ≠ 0 := by
    intro hw
    apply hp.1
    dsimp [turn, cross]
    rw [hw]
    ring
  rcases hm with ⟨ha, _, _, he, hg, _⟩
  dsimp [cyclicSum, cross] at ha he hg
  have heq : 2*w*x = 0 := by
    linear_combination hg-2*(x+1)*he-(-r-w*x-x-1)*ha
  exact (mul_ne_zero (mul_ne_zero h2 hw) hx) heq

/-- The remaining two patterns also use the sixth moment. -/
theorem repeated0102012 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (0,s) (1,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (0,s) (1,t) (x,w)) : False := by
  have hx01 : x-1 ≠ 0 := sub_ne_zero.mpr hx1
  rcases hm with ⟨ha, _, _, he, hg, hh⟩
  dsimp [cyclicSum, cross] at ha he hg hh
  have hk : (-2*(x-1))*(t*x-t-w) = 0 := by
    linear_combination hg-2*x*he-(-s*x+s-t*x+2*t+w-x+1)*ha
  have hk0 : t*x-t-w = 0 := (mul_eq_zero.mp hk).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr h2) hx01)
  have ew : w=t*(x-1) := by linear_combination -hk0
  have ht : t ≠ 0 := by
    intro ht0
    apply hp.2.2.2.2.2.2
    dsimp [turn, cross]
    rw [ew, ht0]
    ring
  rw [ew] at ha he hh
  have es : s=(t+x-1)/(x-1) := by
    apply (eq_div_iff hx01).mpr
    linear_combination ha
  rw [es] at he hh
  have he' : t*(r*x-t*x^2+t*x+x-1)=0 := by
    field_simp at he
    have he'' : (x-1)*(t*(r*x-t*x^2+t*x+x-1))=0 := by
      linear_combination he
    exact (mul_eq_zero.mp he'').resolve_left hx01
  have kr : r*x-t*x^2+t*x+x-1=0 := (mul_eq_zero.mp he').resolve_left ht
  have er : r=(t*x^2-t*x-x+1)/x := by
    apply (eq_div_iff hx).mpr
    linear_combination kr
  rw [er] at hh
  have hh' : t*(t*x+x-1)/x=0 := by
    convert hh using 1
    field_simp
    ring
  have hf : t*x+x-1=0 := by
    have hprod : t*(t*x+x-1)=0 := (div_eq_zero_iff).mp hh' |>.resolve_right hx
    exact (mul_eq_zero.mp hprod).resolve_left ht
  apply hp.2.2.1
  dsimp [turn, cross]
  rw [er]
  field_simp
  linear_combination -(x-1)*hf

/-- This pattern reduces the sixth moment to a nonzero first turn. -/
theorem repeated0102102 (x r s t w : F) (h2 : (2 : F) ≠ 0)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (1,s) (0,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (1,s) (0,t) (x,w)) : False := by
  have hx01 : x-1 ≠ 0 := sub_ne_zero.mpr hx1
  rcases hm with ⟨ha, _, _, he, hg, hh⟩
  dsimp [cyclicSum, cross] at ha he hg hh
  have hk : (2*(x-1))*(s-t*x+t) = 0 := by
    linear_combination hg-2*x*he-(r-s*x+2*s-t*x+t-x+1)*ha
  have hk0 : s-t*x+t=0 := (mul_eq_zero.mp hk).resolve_left (mul_ne_zero h2 hx01)
  have es : s=t*(x-1) := by linear_combination hk0
  have ht : t ≠ 0 := by
    intro ht0
    apply hp.2.2.2.2.2.2
    dsimp [turn, cross]
    rw [ht0]
    ring
  rw [es] at ha he hh
  have er : r=t*(x-1)^2-x+1 := by linear_combination -ha
  rw [er] at he hh
  have hk1 : t*((x-1)^2*(t*x-1)-w*x)=0 := by
    linear_combination he
  have hk2 : (x-1)^2*(t*x-1)-w*x=0 := (mul_eq_zero.mp hk1).resolve_left ht
  have ew : w=(x-1)^2*(t*x-1)/x := by
    apply (eq_div_iff hx).mpr
    linear_combination -hk2
  rw [ew] at hh
  have hh' : t*w=0 := by
    rw [ew]
    convert hh using 1
    field_simp
    ring
  have hw : w=0 := (mul_eq_zero.mp hh').resolve_left ht
  apply hp.1
  dsimp [turn, cross]
  rw [hw]
  ring

end Heptagon
