import Heptagon.Affine
import Heptagon.Cases
import Heptagon.Incidence

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

theorem impossible_last_nonzero (u z d v r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (h2 : (2 : F) ≠ 0) (hs : scale u z d v ≠ 0) (hv : v ≠ 0) : False := by
  obtain ⟨_,hn⟩ := nonzero_scale u z d v r s t w hm hs
  obtain ⟨h,R,S,T,hm',hp'⟩ := shear_last_to_axis u z d v r s t w hv hm hp
  refine normalized_heptagon_impossible u z d v h R S T h2 ?_ ?_ ?_ hm'
  · convert mul_ne_zero hn hv using 1
    ring
  · intro he
    apply hp'.1
    dsimp [turn,cross]
    linear_combination -he
  · intro he
    apply hp'.2.2.1
    dsimp [turn,cross]
    linear_combination he

/-- Reversing about the second vertex exchanges u and v. -/
theorem impossible_of_nonzero_scale (u z d v r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (h2 : (2 : F) ≠ 0) (hs : scale u z d v ≠ 0) : False := by
  by_cases hv : v ≠ 0
  · exact impossible_last_nonzero u z d v r s t w hp hm h2 hs hv
  have hu := (nonzero_scale u z d v r s t w hm hs).1.resolve_right hv
  have hp' := proper_reverse _ _ _ _ _ _ _
    (proper_rotate _ _ _ _ _ _ _ (proper_rotate _ _ _ _ _ _ _ hp))
  have hm' := sixMoments_reverse _ _ _ _ _ _ _
    (sixMoments_rotate _ _ _ _ _ _ _ (sixMoments_rotate _ _ _ _ _ _ _ hm))
  have ha := proper_affine 1 0 (-1) (-1) 0 1 (by simp) _ _ _ _ _ _ _ hp'
  have hb := sixMoments_affine 1 0 (-1) (-1) 0 1 _ _ _ _ _ _ _ hm'
  simp [affinePoint] at ha hb
  have hs' : scale v d z u ≠ 0 := by
    convert hs using 1
    unfold scale
    ring
  exact impossible_last_nonzero v d z u _ _ _ _ ha hb h2 hs' hu

/-- The planar obstruction uses no division by three. -/
theorem no_planar_heptagon (p0 p1 p2 p3 p4 p5 p6 : F × F)
    (h2 : (2 : F) ≠ 0) (hp : Proper p0 p1 p2 p3 p4 p5 p6)
    (hm : SixMoments p0 p1 p2 p3 p4 p5 p6) : False := by
  obtain ⟨u,z,d,v,r,s,t,w,hm',hp'⟩ :=
    exists_normalized_heptagon p0 p1 p2 p3 p4 p5 p6 hm hp
  by_cases hs : scale u z d v = 0
  · exact impossible_of_zero_scale u z d v r s t w hp' hm' h2 hs
  · exact impossible_of_nonzero_scale u z d v r s t w hp' hm' h2 hs

/-- No cyclically nonbacktracking closed walk of length fourteen in the incidence graph. -/
theorem no_fourteen_walk (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (p0 p1 p2 p3 p4 p5 p6 : TWPoint F) (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6)
    (hp : p0 ≠ p1 ∧ p1 ≠ p2 ∧ p2 ≠ p3 ∧ p3 ≠ p4 ∧ p4 ≠ p5 ∧ p5 ≠ p6 ∧ p6 ≠ p0)
    (hl : l0 ≠ l1 ∧ l1 ≠ l2 ∧ l2 ≠ l3 ∧ l3 ≠ l4 ∧ l4 ≠ l5 ∧ l5 ≠ l6 ∧ l6 ≠ l0) :
    False := by
  obtain ⟨hm,hp'⟩ :=
    incidence_heptagon p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 h2 h3 hi hp hl
  exact no_planar_heptagon _ _ _ _ _ _ _ h2 hp' hm

end Heptagon
