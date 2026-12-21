import Heptagon.Geometry

/-! Affine and dihedral invariance of the six polygon moments. -/

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

def affinePoint (a b c d x y : F) (p : F × F) : F × F :=
  (a * p.1 + b * p.2 + x, c * p.1 + d * p.2 + y)

theorem turn_affine (a b c d x y : F) (p q r : F × F) :
    turn (affinePoint a b c d x y p) (affinePoint a b c d x y q)
      (affinePoint a b c d x y r) = (a*d-b*c) * turn p q r := by
  simp only [turn, cross, affinePoint, Prod.fst_sub, Prod.snd_sub]
  ring

theorem proper_affine (a b c d x y : F) (hdet : a*d-b*c ≠ 0)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) (hp : Proper p0 p1 p2 p3 p4 p5 p6) :
    Proper (affinePoint a b c d x y p0) (affinePoint a b c d x y p1)
      (affinePoint a b c d x y p2) (affinePoint a b c d x y p3)
      (affinePoint a b c d x y p4) (affinePoint a b c d x y p5)
      (affinePoint a b c d x y p6) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  unfold Proper
  simp only [turn_affine]
  exact ⟨mul_ne_zero hdet h0, mul_ne_zero hdet h1, mul_ne_zero hdet h2,
    mul_ne_zero hdet h3, mul_ne_zero hdet h4, mul_ne_zero hdet h5,
    mul_ne_zero hdet h6⟩

set_option maxHeartbeats 8000000 in
theorem sixMoments_affine (a b c d x y : F)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) :
    SixMoments (affinePoint a b c d x y p0) (affinePoint a b c d x y p1)
      (affinePoint a b c d x y p2) (affinePoint a b c d x y p3)
      (affinePoint a b c d x y p4) (affinePoint a b c d x y p5)
      (affinePoint a b c d x y p6) := by
  rcases hm with ⟨h0, hx, hxx, hy, hxy, hyy⟩
  unfold SixMoments
  dsimp only [cyclicSum, cross, affinePoint] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (a*d-b*c)*h0
  · linear_combination (a*d-b*c)*(a*hx+b*hy+3*x*h0)
  · linear_combination (a*d-b*c)*(a^2*hxx+a*b*hxy+b^2*hyy+
      4*x*(a*hx+b*hy)+6*x^2*h0)
  · linear_combination (a*d-b*c)*(c*hx+d*hy+3*y*h0)
  · linear_combination (a*d-b*c)*(2*a*c*hxx+(a*d+b*c)*hxy+2*b*d*hyy+
      4*y*(a*hx+b*hy)+4*x*(c*hx+d*hy)+12*x*y*h0)
  · linear_combination (a*d-b*c)*(c^2*hxx+c*d*hxy+d^2*hyy+
      4*y*(c*hx+d*hy)+6*y^2*h0)

theorem proper_rotate (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (hp : Proper p0 p1 p2 p3 p4 p5 p6) : Proper p1 p2 p3 p4 p5 p6 p0 := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h0⟩

theorem sixMoments_rotate (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) : SixMoments p1 p2 p3 p4 p5 p6 p0 := by
  rcases hm with ⟨h0, hx, hxx, hy, hxy, hyy⟩
  unfold SixMoments
  dsimp only [cyclicSum, cross] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination hx
  · linear_combination hxx
  · linear_combination hy
  · linear_combination hxy
  · linear_combination hyy

theorem turn_reverse (p q r : F × F) : turn r q p = -turn p q r := by
  simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
  ring

theorem proper_reverse (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (hp : Proper p0 p1 p2 p3 p4 p5 p6) : Proper p0 p6 p5 p4 p3 p2 p1 := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [turn_reverse p6 p0 p1]; exact neg_ne_zero.mpr h0
  · rw [turn_reverse p5 p6 p0]; exact neg_ne_zero.mpr h6
  · rw [turn_reverse p4 p5 p6]; exact neg_ne_zero.mpr h5
  · rw [turn_reverse p3 p4 p5]; exact neg_ne_zero.mpr h4
  · rw [turn_reverse p2 p3 p4]; exact neg_ne_zero.mpr h3
  · rw [turn_reverse p1 p2 p3]; exact neg_ne_zero.mpr h2
  · rw [turn_reverse p0 p1 p2]; exact neg_ne_zero.mpr h1

theorem sixMoments_reverse (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) : SixMoments p0 p6 p5 p4 p3 p2 p1 := by
  rcases hm with ⟨h0, hx, hxx, hy, hxy, hyy⟩
  unfold SixMoments
  dsimp only [cyclicSum, cross] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h0
  · linear_combination -hx
  · linear_combination -hxx
  · linear_combination -hy
  · linear_combination -hxy
  · linear_combination -hyy

def inverseAffinePoint (a b c d x y : F) : (F × F) → F × F :=
  affinePoint (d/(a*d-b*c)) (-b/(a*d-b*c)) (-c/(a*d-b*c)) (a/(a*d-b*c))
    ((b*y-d*x)/(a*d-b*c)) ((c*x-a*y)/(a*d-b*c))

theorem inverseAffinePoint_left (a b c d x y : F) (hdet : a*d-b*c ≠ 0)
    (p : F × F) :
    inverseAffinePoint a b c d x y (affinePoint a b c d x y p) = p := by
  have hi : (a*d-b*c)*(a*d-b*c)⁻¹ = 1 := mul_inv_cancel₀ hdet
  apply Prod.ext <;> dsimp [inverseAffinePoint, affinePoint]
  · linear_combination p.1 * hi
  · linear_combination p.2 * hi

theorem inverseAffinePoint_det (a b c d : F) :
    (d/(a*d-b*c))*(a/(a*d-b*c))-(-b/(a*d-b*c))*(-c/(a*d-b*c)) =
      1/(a*d-b*c) := by
  field_simp

theorem affinePoint_injective (a b c d x y : F) (hdet : a*d-b*c ≠ 0) :
    Function.Injective (affinePoint a b c d x y) := by
  intro p q hpq
  have he := congrArg (inverseAffinePoint a b c d x y) hpq
  simpa only [inverseAffinePoint_left a b c d x y hdet] using he

theorem sixMoments_inverse_affine (a b c d x y : F)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) :
    SixMoments (inverseAffinePoint a b c d x y p0)
      (inverseAffinePoint a b c d x y p1) (inverseAffinePoint a b c d x y p2)
      (inverseAffinePoint a b c d x y p3) (inverseAffinePoint a b c d x y p4)
      (inverseAffinePoint a b c d x y p5) (inverseAffinePoint a b c d x y p6) :=
  sixMoments_affine _ _ _ _ _ _ _ _ _ _ _ _ _ hm

theorem proper_inverse_affine (a b c d x y : F) (hdet : a*d-b*c ≠ 0)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) (hp : Proper p0 p1 p2 p3 p4 p5 p6) :
    Proper (inverseAffinePoint a b c d x y p0)
      (inverseAffinePoint a b c d x y p1) (inverseAffinePoint a b c d x y p2)
      (inverseAffinePoint a b c d x y p3) (inverseAffinePoint a b c d x y p4)
      (inverseAffinePoint a b c d x y p5) (inverseAffinePoint a b c d x y p6) := by
  apply proper_affine _ _ _ _ _ _ ?_ _ _ _ _ _ _ _ hp
  rw [inverseAffinePoint_det a b c d]
  exact one_div_ne_zero hdet

theorem sixMoments_affine_iff (a b c d x y : F) (hdet : a*d-b*c ≠ 0)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) :
    SixMoments (affinePoint a b c d x y p0) (affinePoint a b c d x y p1)
      (affinePoint a b c d x y p2) (affinePoint a b c d x y p3)
      (affinePoint a b c d x y p4) (affinePoint a b c d x y p5)
      (affinePoint a b c d x y p6) ↔ SixMoments p0 p1 p2 p3 p4 p5 p6 := by
  constructor
  · intro hm
    have hb := sixMoments_inverse_affine a b c d x y _ _ _ _ _ _ _ hm
    simpa only [inverseAffinePoint_left a b c d x y hdet] using hb
  · exact sixMoments_affine a b c d x y p0 p1 p2 p3 p4 p5 p6

theorem proper_affine_iff (a b c d x y : F) (hdet : a*d-b*c ≠ 0)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) :
    Proper (affinePoint a b c d x y p0) (affinePoint a b c d x y p1)
      (affinePoint a b c d x y p2) (affinePoint a b c d x y p3)
      (affinePoint a b c d x y p4) (affinePoint a b c d x y p5)
      (affinePoint a b c d x y p6) ↔ Proper p0 p1 p2 p3 p4 p5 p6 := by
  constructor
  · intro hp
    have hb := proper_inverse_affine a b c d x y hdet _ _ _ _ _ _ _ hp
    simpa only [inverseAffinePoint_left a b c d x y hdet] using hb
  · exact proper_affine a b c d x y hdet p0 p1 p2 p3 p4 p5 p6

/-- Every proper heptagon can be normalized at its first three vertices. -/
theorem exists_normalized_heptagon (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) (hp : Proper p0 p1 p2 p3 p4 p5 p6) :
    ∃ u z d v r s t w : F,
      SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w) ∧
      Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w) := by
  let a := p1.1-p0.1
  let b := p2.1-p0.1
  let c := p1.2-p0.2
  let d := p2.2-p0.2
  have hdet : a*d-b*c ≠ 0 := by
    simpa only [a, b, c, d, turn, cross, Prod.fst_sub, Prod.snd_sub] using hp.2.1
  let N := inverseAffinePoint a b c d p0.1 p0.2
  have e0 : affinePoint a b c d p0.1 p0.2 (0,0) = p0 := by
    ext <;> simp [affinePoint]
  have e1 : affinePoint a b c d p0.1 p0.2 (1,0) = p1 := by
    ext <;> simp [affinePoint, a, c]
  have e2 : affinePoint a b c d p0.1 p0.2 (0,1) = p2 := by
    ext <;> simp [affinePoint, b, d]
  have n0 : N p0 = (0,0) := by
    rw [← e0]
    exact inverseAffinePoint_left a b c d p0.1 p0.2 hdet (0,0)
  have n1 : N p1 = (1,0) := by
    rw [← e1]
    exact inverseAffinePoint_left a b c d p0.1 p0.2 hdet (1,0)
  have n2 : N p2 = (0,1) := by
    rw [← e2]
    exact inverseAffinePoint_left a b c d p0.1 p0.2 hdet (0,1)
  have hn := sixMoments_inverse_affine a b c d p0.1 p0.2 p0 p1 p2 p3 p4 p5 p6 hm
  have hpn := proper_inverse_affine a b c d p0.1 p0.2 hdet p0 p1 p2 p3 p4 p5 p6 hp
  change SixMoments (N p0) (N p1) (N p2) (N p3) (N p4) (N p5) (N p6) at hn
  change Proper (N p0) (N p1) (N p2) (N p3) (N p4) (N p5) (N p6) at hpn
  rw [n0, n1, n2] at hn hpn
  exact ⟨(N p3).1, (N p4).1, (N p5).1, (N p6).1,
    (N p3).2, (N p4).2, (N p5).2, (N p6).2, hn, hpn⟩

/-- A shear puts the last vertex on the horizontal axis when its abscissa is nonzero. -/
theorem shear_last_to_axis (u z d v r s t w : F) (hv : v ≠ 0)
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hp : Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w)) :
    ∃ h r' s' t' : F,
      SixMoments (0,0) (1,h) (0,1) (u,r') (z,s') (d,t') (v,0) ∧
      Proper (0,0) (1,h) (0,1) (u,r') (z,s') (d,t') (v,0) := by
  have hn := sixMoments_affine 1 0 (-w/v) 1 0 0 _ _ _ _ _ _ _ hm
  have hpn := proper_affine 1 0 (-w/v) 1 0 0 (by simp) _ _ _ _ _ _ _ hp
  refine ⟨-w/v, r+(-w/v)*u, s+(-w/v)*z, t+(-w/v)*d, ?_, ?_⟩
  · simpa [affinePoint, neg_div, neg_mul, hv, add_comm] using hn
  · simpa [affinePoint, neg_div, neg_mul, hv, add_comm] using hpn

end Heptagon
