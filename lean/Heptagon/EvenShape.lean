import Heptagon.CountDefs
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]
private def slopes (P : Fin 6 → F × F) (i : Fin 6) : F :=
  ((P (i+1)).2 - (P i).2) / ((P (i+1)).1 - (P i).1)
private def jumps (m : Fin 6 → F) (i : Fin 6) : F := m i - m (i-1)
private def moment (x m : Fin 6 → F) (j : ℕ) : F := ∑ i, jumps m i * x i ^ j
private lemma edges_slopes (P : Fin 6 → F × F)
    (hx : ∀ i, (P i).1 ≠ (P (i+1)).1) (i : Fin 6) :
    (P (i+1)).2 - (P i).2 = slopes P i * ((P (i+1)).1 - (P i).1) := by
  dsimp [slopes]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hx i).symm)]
private lemma turn_slope (P : Fin 6 → F × F) (m : Fin 6 → F)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1))
    (i : Fin 6) :
    turn (P (i-1)) (P i) (P (i+1)) =
      ((P i).1 - (P (i-1)).1) * ((P (i+1)).1 - (P i).1) * jumps m i := by
  have h0 := he (i-1)
  have h1 := he i
  simp only [sub_add_cancel] at h0
  dsimp [turn, cross, jumps, Prod.fst_sub, Prod.snd_sub]
  linear_combination ((P i).1 - (P (i-1)).1) * h1 -
    ((P (i+1)).1 - (P i).1) * h0
private lemma moment_zero (x m : Fin 6 → F) : moment x m 0 = 0 := by
  simp [moment, jumps, Fin.sum_univ_six]
  rw [show (-1 : Fin 6) = 5 by decide]
  ring
private lemma moment_one (P : Fin 6 → F × F) (m : Fin 6 → F)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    moment (fun i => (P i).1) m 1 = 0 := by
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  have h3 := he 3; have h4 := he 4; have h5 := he 5
  norm_num at h0 h1 h2 h3 h4 h5
  dsimp [moment, jumps]
  simp only [Fin.sum_univ_six]
  norm_num
  rw [show (-1 : Fin 6) = 5 by decide]
  linear_combination h0+h1+h2+h3+h4+h5
private lemma moment_2 (P : Fin 6 → F × F) (m : Fin 6 → F)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    moment (fun i => (P i).1) m 2 = -hexA (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) := by
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  have h3 := he 3; have h4 := he 4; have h5 := he 5
  norm_num at h0 h1 h2 h3 h4 h5
  dsimp [moment, jumps, hexA, hexSum, cross]
  simp only [Fin.sum_univ_six]
  norm_num
  rw [show (-1 : Fin 6) = 5 by decide]
  linear_combination ((P 0).1^0*(P 1).1^1+(P 0).1^1*(P 1).1^0)*h0 + ((P 1).1^0*(P 2).1^1+(P 1).1^1*(P 2).1^0)*h1 + ((P 2).1^0*(P 3).1^1+(P 2).1^1*(P 3).1^0)*h2 + ((P 3).1^0*(P 4).1^1+(P 3).1^1*(P 4).1^0)*h3 + ((P 4).1^0*(P 5).1^1+(P 4).1^1*(P 5).1^0)*h4 + ((P 5).1^0*(P 0).1^1+(P 5).1^1*(P 0).1^0)*h5
private lemma moment_3 (P : Fin 6 → F × F) (m : Fin 6 → F)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    moment (fun i => (P i).1) m 3 = -hexB (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) := by
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  have h3 := he 3; have h4 := he 4; have h5 := he 5
  norm_num at h0 h1 h2 h3 h4 h5
  dsimp [moment, jumps, hexB, hexSum, cross]
  simp only [Fin.sum_univ_six]
  norm_num
  rw [show (-1 : Fin 6) = 5 by decide]
  linear_combination ((P 0).1^0*(P 1).1^2+(P 0).1^1*(P 1).1^1+(P 0).1^2*(P 1).1^0)*h0 + ((P 1).1^0*(P 2).1^2+(P 1).1^1*(P 2).1^1+(P 1).1^2*(P 2).1^0)*h1 + ((P 2).1^0*(P 3).1^2+(P 2).1^1*(P 3).1^1+(P 2).1^2*(P 3).1^0)*h2 + ((P 3).1^0*(P 4).1^2+(P 3).1^1*(P 4).1^1+(P 3).1^2*(P 4).1^0)*h3 + ((P 4).1^0*(P 5).1^2+(P 4).1^1*(P 5).1^1+(P 4).1^2*(P 5).1^0)*h4 + ((P 5).1^0*(P 0).1^2+(P 5).1^1*(P 0).1^1+(P 5).1^2*(P 0).1^0)*h5
private lemma moment_4 (P : Fin 6 → F × F) (m : Fin 6 → F)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    moment (fun i => (P i).1) m 4 = -hexC (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) := by
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  have h3 := he 3; have h4 := he 4; have h5 := he 5
  norm_num at h0 h1 h2 h3 h4 h5
  dsimp [moment, jumps, hexC, hexSum, cross]
  simp only [Fin.sum_univ_six]
  norm_num
  rw [show (-1 : Fin 6) = 5 by decide]
  linear_combination ((P 0).1^0*(P 1).1^3+(P 0).1^1*(P 1).1^2+(P 0).1^2*(P 1).1^1+(P 0).1^3*(P 1).1^0)*h0 + ((P 1).1^0*(P 2).1^3+(P 1).1^1*(P 2).1^2+(P 1).1^2*(P 2).1^1+(P 1).1^3*(P 2).1^0)*h1 + ((P 2).1^0*(P 3).1^3+(P 2).1^1*(P 3).1^2+(P 2).1^2*(P 3).1^1+(P 2).1^3*(P 3).1^0)*h2 + ((P 3).1^0*(P 4).1^3+(P 3).1^1*(P 4).1^2+(P 3).1^2*(P 4).1^1+(P 3).1^3*(P 4).1^0)*h3 + ((P 4).1^0*(P 5).1^3+(P 4).1^1*(P 5).1^2+(P 4).1^2*(P 5).1^1+(P 4).1^3*(P 5).1^0)*h4 + ((P 5).1^0*(P 0).1^3+(P 5).1^1*(P 0).1^2+(P 5).1^2*(P 0).1^1+(P 5).1^3*(P 0).1^0)*h5
private lemma proper_iff (P : Fin 6 → F × F) (m : Fin 6 → F)
    (hx : ∀ i, (P i).1 ≠ (P (i+1)).1)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    HexProper (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) ↔ ∀ i, jumps m i ≠ 0 := by
  have ht (i : Fin 6) : turn (P (i-1)) (P i) (P (i+1)) ≠ 0 ↔ jumps m i ≠ 0 := by
    rw [turn_slope P m he i, mul_ne_zero_iff, mul_ne_zero_iff]
    have h0 := hx (i-1)
    simp only [sub_add_cancel] at h0
    simp [sub_ne_zero.mpr h0.symm, sub_ne_zero.mpr (hx i).symm]
  have hall : (∀ i, turn (P (i-1)) (P i) (P (i+1)) ≠ 0) ↔ ∀ i, jumps m i ≠ 0 :=
    forall_congr' ht
  rw [← hall]
  simp only [Fin.forall_fin_succ]
  norm_num [HexProper]
  rw [show (-1 : Fin 6) = 5 by decide]
  simp

private def toSlope (P : RootHex F) : SlopeData F := by
  refine ⟨(fun i => (P.val i).1, jumps (slopes P.val)), ?_⟩
  rcases P.property with ⟨hp0,hp1,hx,hpr,hA,hB,hC,_⟩
  refine ⟨congrArg Prod.fst hp0,hx,(proper_iff P.val _ hx (edges_slopes P.val hx)).mp hpr,?_⟩
  intro j hj
  change moment (fun i => (P.val i).1) (slopes P.val) j = 0
  interval_cases j
  · exact moment_zero _ _
  · exact moment_one _ _ (edges_slopes P.val hx)
  · rw [moment_2 _ _ (edges_slopes P.val hx), hA, neg_zero]
  · rw [moment_3 _ _ (edges_slopes P.val hx), hB, neg_zero]
  · rw [moment_4 _ _ (edges_slopes P.val hx), hC, neg_zero]

private def integrateM (b : Fin 6 → F) : Fin 6 → F :=
  ![0, b 1, b 1+b 2, b 1+b 2+b 3, b 1+b 2+b 3+b 4, b 1+b 2+b 3+b 4+b 5]
private def integrateP (x b : Fin 6 → F) : Fin 6 → F × F := fun i =>
  (x i, (![0, 0, integrateM b 1*(x 2-x 1),
    integrateM b 1*(x 2-x 1)+integrateM b 2*(x 3-x 2),
    integrateM b 1*(x 2-x 1)+integrateM b 2*(x 3-x 2)+integrateM b 3*(x 4-x 3),
    integrateM b 1*(x 2-x 1)+integrateM b 2*(x 3-x 2)+integrateM b 3*(x 4-x 3)+
      integrateM b 4*(x 5-x 4)] : Fin 6 → F) i)
private lemma jumps_integrate (b : Fin 6 → F) (hb : ∑ i, b i = 0) :
    jumps (integrateM b) = b := by
  funext i
  simp only [Fin.sum_univ_six] at hb
  fin_cases i <;> norm_num [jumps, integrateM]
  linear_combination -hb
private lemma integrate_edges (x b : Fin 6 → F)
    (hx : x 0 = 0) (_hb : ∑ i, b i = 0) (hm : ∑ i, b i * x i = 0) :
    ∀ i, (integrateP x b (i+1)).2 - (integrateP x b i).2 =
      integrateM b i * ((integrateP x b (i+1)).1 - (integrateP x b i).1) := by
  simp only [Fin.sum_univ_six] at hm
  rw [hx] at hm
  intro i
  fin_cases i <;> norm_num [integrateP, integrateM, hx]
  linear_combination hm
private def fromSlope (h2 : (2:F)=0) (z : SlopeData F) : RootHex F := by
  refine ⟨integrateP z.val.1 z.val.2, ?_⟩
  rcases z with ⟨⟨x,b⟩,hx,hside,hb,hm⟩
  change x 0 = 0 at hx
  have hb0 : ∑ i, b i = 0 := by simpa using hm 0 (by omega)
  have hb1 : ∑ i, b i*x i = 0 := by simpa using hm 1 (by omega)
  have hj := jumps_integrate b hb0
  have he := integrate_edges x b hx hb0 hb1
  have hs : ∀ i, (integrateP x b i).1 ≠ (integrateP x b (i+1)).1 := hside
  refine ⟨?_, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [integrateP,hx]
  · rfl
  · apply (proper_iff _ _ hs he).mpr
    simpa only [hj] using hb
  · have hh := moment_2 _ _ he
    have hz : moment x (integrateM b) 2 = 0 := by simpa [moment, hj] using hm 2 (by omega)
    exact neg_eq_zero.mp (hh.symm.trans hz)
  · have hh := moment_3 _ _ he
    have hz : moment x (integrateM b) 3 = 0 := by simpa [moment, hj] using hm 3 (by omega)
    exact neg_eq_zero.mp (hh.symm.trans hz)
  · have hh := moment_4 _ _ he
    have hz : moment x (integrateM b) 4 = 0 := by simpa [moment, hj] using hm 4 (by omega)
    exact neg_eq_zero.mp (hh.symm.trans hz)
  · rw [h2,zero_mul]
  · rw [h2,zero_mul]
  · have h6 : (6:F)=0 := by linear_combination 3*h2
    rw [h6,zero_mul]
private lemma slopes_eq (P : Fin 6 → F × F) (m : Fin 6 → F)
    (hx : ∀ i, (P i).1 ≠ (P (i+1)).1)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    slopes P = m := by
  funext i
  exact (div_eq_iff (sub_ne_zero.mpr (hx i).symm)).mpr (he i)
private lemma to_from (h2 : (2:F)=0) (z : SlopeData F) :
    toSlope (fromSlope h2 z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change jumps (slopes (integrateP z.val.1 z.val.2)) = z.val.2
    have hb0 : ∑ i, z.val.2 i = 0 := by simpa using z.property.2.2.2 0 (by omega)
    have hb1 : ∑ i, z.val.2 i*z.val.1 i = 0 := by
      simpa using z.property.2.2.2 1 (by omega)
    rw [slopes_eq _ (integrateM z.val.2) z.property.2.1
      (integrate_edges _ _ z.property.1 hb0 hb1)]
    exact jumps_integrate _ hb0
private lemma integrate_jumps (m : Fin 6 → F) (hm : m 0 = 0) :
    integrateM (jumps m) = m := by
  funext i
  fin_cases i <;> norm_num [integrateM,jumps,hm]
private lemma recoverP (P : Fin 6 → F × F) (m : Fin 6 → F)
    (hp0 : P 0 = (0,0)) (hp1 : (P 1).2 = 0) (hm : m 0 = 0)
    (he : ∀ i, (P (i+1)).2 - (P i).2 = m i * ((P (i+1)).1 - (P i).1)) :
    integrateP (fun i => (P i).1) (jumps m) = P := by
  have h1 := he 1; have h2 := he 2; have h3 := he 3; have h4 := he 4
  norm_num at h1 h2 h3 h4
  rw [hp1] at h1
  funext i
  apply Prod.ext
  · rfl
  · simp only [integrateP, integrate_jumps m hm]
    fin_cases i <;> norm_num [hp0,hp1]
    · linear_combination -h1
    · linear_combination -h1-h2
    · linear_combination -h1-h2-h3
    · linear_combination -h1-h2-h3-h4
private lemma from_to (h2 : (2:F)=0) (P : RootHex F) :
    fromSlope h2 (toSlope P) = P := by
  apply Subtype.ext
  change integrateP (fun i => (P.val i).1) (jumps (slopes P.val)) = P.val
  have hm : slopes P.val 0 = 0 := by
    simp [slopes,P.property.1,P.property.2.1]
  exact recoverP _ _ P.property.1 P.property.2.1 hm (edges_slopes _ P.property.2.2.1)

theorem even_hex_equiv (F : Type*) [Field F] (h2 : (2:F)=0) :
    Nonempty (RootHex F ≃ SlopeData F) :=
  ⟨⟨toSlope,fromSlope h2,from_to h2,to_from h2⟩⟩
end Heptagon
