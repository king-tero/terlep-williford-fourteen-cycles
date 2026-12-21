import Heptagon.Geometry

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

theorem vertical0100101 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (0,r) (1,s) (0,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (0,r) (1,s) (0,t) (1,w)) : False := by
  have ha := hm.1
  dsimp [cyclicSum, cross] at ha
  have hdelta : r - 1 = 0 := by
    linear_combination -ha
  have heq : ((0,1) : F × F) = (0,r) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0100110 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (0,r) (1,s) (1,t) (0,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (0,r) (1,s) (1,t) (0,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hdelta : t - s = 0 := by
    linear_combination -ha + hb
  have heq : ((1,s) : F × F) = (1,t) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0100212 (x r s t w : F)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (0,r) (x,s) (1,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (0,r) (x,s) (1,t) (x,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hprod : x * (x - 1) * (r - 1) = 0 := by
    linear_combination (x - 1) * ((-x - 1) * ha + hb)
  have hfactor : x * (x - 1) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hdelta : r - 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hfactor
  have heq : ((0,1) : F × F) = (0,r) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0101001 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (0,s) (0,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (0,s) (0,t) (1,w)) : False := by
  have ha := hm.1
  dsimp [cyclicSum, cross] at ha
  have hdelta : t - s = 0 := by
    linear_combination -ha
  have heq : ((0,s) : F × F) = (0,t) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0101010 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (0,s) (1,t) (0,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (0,s) (1,t) (0,w)) : False := by
  have ha := hm.1
  dsimp [cyclicSum, cross] at ha
  have hdelta : -w = 0 := by
    linear_combination -ha
  have heq : ((0,w) : F × F) = (0,0) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.1
  rw [heq]
  simp [turn, cross]

theorem vertical0101011 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (0,s) (1,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (0,s) (1,t) (1,w)) : False := by
  have ha := hm.1
  dsimp [cyclicSum, cross] at ha
  have hdelta : w - t = 0 := by
    linear_combination ha
  have heq : ((1,t) : F × F) = (1,w) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.2.2
  rw [heq]
  simp [turn, cross]

theorem vertical0101101 (r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (1,r) (1,s) (0,t) (1,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (1,r) (1,s) (0,t) (1,w)) : False := by
  have ha := hm.1
  dsimp [cyclicSum, cross] at ha
  have hdelta : s - r = 0 := by
    linear_combination ha
  have heq : ((1,r) : F × F) = (1,s) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0102112 (x r s t w : F)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (1,s) (1,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (1,s) (1,t) (x,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hprod : x * (x - 1) * (t - s) = 0 := by
    linear_combination x * ((x + 1) * ha - hb)
  have hfactor : x * (x - 1) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hdelta : t - s = 0 := (mul_eq_zero.mp hprod).resolve_left hfactor
  have heq : ((1,s) : F × F) = (1,t) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.2.1
  rw [heq]
  simp [turn, cross]

theorem vertical0102120 (x r s t w : F)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (0,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (0,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hprod : x * (x - 1) * (-w) = 0 := by
    linear_combination (x - 1) * ((-x - 1) * ha + hb)
  have hfactor : x * (x - 1) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hdelta : -w = 0 := (mul_eq_zero.mp hprod).resolve_left hfactor
  have heq : ((0,w) : F × F) = (0,0) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.1
  rw [heq]
  simp [turn, cross]

theorem vertical0102122 (x r s t w : F)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (1,s) (x,t) (x,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hprod : x * (x - 1) * (w - t) = 0 := by
    linear_combination (-x - 1) * ha + hb
  have hfactor : x * (x - 1) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hdelta : w - t = 0 := (mul_eq_zero.mp hprod).resolve_left hfactor
  have heq : ((x,t) : F × F) = (x,w) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.2.2
  rw [heq]
  simp [turn, cross]

theorem vertical0102212 (x r s t w : F)
    (hx : x ≠ 0) (hx1 : x ≠ 1)
    (hp : Proper (0,0) (1,0) (0,1) (x,r) (x,s) (1,t) (x,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (x,r) (x,s) (1,t) (x,w)) : False := by
  have ha := hm.1
  have hb := hm.2.1
  dsimp [cyclicSum, cross] at ha hb
  have hprod : x * (x - 1) * (s - r) = 0 := by
    linear_combination (-x - 1) * ha + hb
  have hfactor : x * (x - 1) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hdelta : s - r = 0 := (mul_eq_zero.mp hprod).resolve_left hfactor
  have heq : ((x,r) : F × F) = (x,s) := by
    apply Prod.ext
    · rfl
    · dsimp
      linear_combination -hdelta
  apply hp.2.2.2.2.1
  rw [heq]
  simp [turn, cross]

end Heptagon
