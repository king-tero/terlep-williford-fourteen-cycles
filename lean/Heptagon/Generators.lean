import Heptagon.Voltage
set_option autoImplicit false
namespace Heptagon
private def fibreAxis {F : Type*} [Field F] (i : Fin 6) (a : F) : Fibre F := Pi.single i a

private theorem tail_pair_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (h2 : (2:F) ≠ 0) (x : F) : (![0,0,0,4*x,-4*x^2,0] : Fibre F) ∈ S := by
  by_cases hx : x = 0
  · subst x
    convert S.zero_mem using 1
    ext i
    fin_cases i <;> norm_num
  have hn : x ≠ -x := by
    intro hh
    have hz : (2:F)*x = 0 := by linear_combination hh
    exact hx ((mul_eq_zero.mp hz).resolve_left h2)
  have hh := S.add_mem (ht x (-x) 1 hx (neg_ne_zero.mpr hx) hn)
    (ht x (-x) (-1) hx (neg_ne_zero.mpr hx) hn)
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [triShift] <;> ring

private theorem axis_three_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (h2 : (2:F) ≠ 0) (a : F) : fibreAxis 3 a ∈ S := by
  have h8 : (8:F) ≠ 0 := by
    have he : (8:F) = 2^3 := by ring
    rw [he]
    exact pow_ne_zero _ h2
  have hh := S.sub_mem (tail_pair_mem S ht h2 (a/8)) (tail_pair_mem S ht h2 (-(a/8)))
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [fibreAxis,Pi.single_apply]
  field_simp
  ring

private theorem axis_four_square_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (h2 : (2:F) ≠ 0) (x : F) : fibreAxis 4 (-4*x^2) ∈ S := by
  have hh := S.sub_mem (tail_pair_mem S ht h2 x) (axis_three_mem S ht h2 (4*x))
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [fibreAxis,Pi.single_apply]

private theorem axis_four_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (h2 : (2:F) ≠ 0) (a : F) : fibreAxis 4 a ∈ S := by
  have h64 : (64:F) ≠ 0 := by
    have he : (64:F) = 2^6 := by ring
    rw [he]
    exact pow_ne_zero _ h2
  have hh := S.sub_mem (axis_four_square_mem S ht h2 ((a-4)/8))
    (axis_four_square_mem S ht h2 ((a+4)/8))
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [fibreAxis,Pi.single_apply]
  ring_nf
  field_simp [h64]
  norm_num
  field_simp [h64]

private theorem axis_five_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (h6 : (6:F) ≠ 0) (a : F) : fibreAxis 5 a ∈ S := by
  have h2 : (2:F) ≠ 0 := by
    intro hh
    apply h6
    linear_combination 3*hh
  have h36 : (36:F) ≠ 0 := by
    have he : (36:F) = 6^2 := by ring
    rw [he]
    exact pow_ne_zero _ h6
  by_cases ha : a = 0
  · subst a
    simp [fibreAxis]
  let x := a/36
  have hx : x ≠ 0 := div_ne_zero ha h36
  have hn : x ≠ -x := by
    intro hh
    have hz : (2:F)*x = 0 := by linear_combination hh
    exact hx ((mul_eq_zero.mp hz).resolve_left h2)
  have hh := S.sub_mem (S.sub_mem (ht x (-x) 2 hx (neg_ne_zero.mpr hx) hn)
    (S.nsmul_mem (ht x (-x) 1 hx (neg_ne_zero.mpr hx) hn) 3))
    (ht x (-x) (-1) hx (neg_ne_zero.mpr hx) hn)
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [fibreAxis,Pi.single_apply,triShift,x,nsmul_eq_mul] <;>
    field_simp <;> ring

theorem tail_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (a b c : F) (h2 : (2:F)=0 → a=0 ∧ b=0) (h6 : (6:F)=0 → c=0) :
    (![0,0,0,a,b,c] : Fibre F) ∈ S := by
  have ha : fibreAxis 3 a ∈ S := by
    by_cases hh : (2:F)=0
    · rw [(h2 hh).1]
      simp [fibreAxis]
    · exact axis_three_mem S ht hh a
  have hb : fibreAxis 4 b ∈ S := by
    by_cases hh : (2:F)=0
    · rw [(h2 hh).2]
      simp [fibreAxis]
    · exact axis_four_mem S ht hh b
  have hc : fibreAxis 5 c ∈ S := by
    by_cases hh : (6:F)=0
    · rw [h6 hh]
      simp [fibreAxis]
    · exact axis_five_mem S ht hh c
  convert S.add_mem (S.add_mem ha hb) hc using 1
  ext i
  fin_cases i <;> norm_num [fibreAxis,Pi.single_apply]

theorem strip_mem {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (ht : ∀ x u v : F, x ≠ 0 → u ≠ 0 → x ≠ u → triShift x u v ∈ S)
    (u a : F) (hu : u ≠ 0) (ho : u ≠ 1) :
    (![a,a*(1+u),a*(1+u+u^2),0,0,0] : Fibre F) ∈ S := by
  have hh := S.sub_mem (ht 1 u a one_ne_zero hu (Ne.symm ho))
    (tail_mem S ht (2*a^2) (2*a^2*(1+2*u)) (6*a^3)
      (by intro h; simp [h]) (by intro h; simp [h]))
  convert hh using 1
  ext i
  fin_cases i <;> norm_num [triShift]
end Heptagon
