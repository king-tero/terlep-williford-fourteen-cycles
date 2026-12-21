import Heptagon.Voltage

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Heptagon

private def headGen {F : Type*} [Field F] (u a : F) : Fibre F :=
  ![a,a*(1+u),a*(1+u+u^2),0,0,0]

private lemma three_head {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (u v w A B C : F) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : ∀ a, headGen u a ∈ S) (hv : ∀ a, headGen v a ∈ S)
    (hw : ∀ a, headGen w a ∈ S) : ![A,B,C,0,0,0] ∈ S := by
  let a := ((C-B)-(v+w)*(B-A)+v*w*A)/((u-v)*(u-w))
  let b := ((C-B)-(u+w)*(B-A)+u*w*A)/((v-u)*(v-w))
  let c := ((C-B)-(u+v)*(B-A)+u*v*A)/((w-u)*(w-v))
  have he : headGen u a + headGen v b + headGen w c = ![A,B,C,0,0,0] := by
    funext i
    fin_cases i <;> dsimp [headGen,a,b,c]
    all_goals field_simp [sub_ne_zero.mpr huv,sub_ne_zero.mpr huw,sub_ne_zero.mpr hvw,
      sub_ne_zero.mpr huv.symm,sub_ne_zero.mpr huw.symm,sub_ne_zero.mpr hvw.symm]
    all_goals ring
  rw [← he]
  exact S.add_mem (S.add_mem (hu a) (hv b)) (hw c)

private lemma two_head {F : Type*} [Field F] (S : AddSubgroup (Fibre F))
    (u v A B : F) (huv : u≠v) (hpu : 1+u+u^2=0) (hpv : 1+v+v^2=0)
    (hu : ∀ a, headGen u a ∈ S) (hv : ∀ a, headGen v a ∈ S) :
    ![A,B,0,0,0,0] ∈ S := by
  let a := (B-(1+v)*A)/(u-v)
  let b := ((1+u)*A-B)/(u-v)
  have he : headGen u a + headGen v b = ![A,B,0,0,0,0] := by
    funext i
    fin_cases i <;> dsimp [headGen]
    all_goals try simp only [hpu,hpv,mul_zero,add_zero]
    all_goals dsimp [a,b]
    all_goals field_simp [sub_ne_zero.mpr huv]
    all_goals ring
  rw [← he]
  exact S.add_mem (hu a) (hv b)

private lemma parameter_card {F : Type*} [Field F] [Fintype F] :
    Fintype.card {u : F // u≠0 ∧ u≠1}+2=Fintype.card F := by
  have he : (Finset.univ.filter fun u : F => ¬(u≠0 ∧ u≠1))={0,1} := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun u => u≠0 ∧ u≠1)
  rw [he] at hh
  simpa [Fintype.card_subtype] using hh

private lemma cubic_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F=4) (u : F) (h0 : u≠0) (h1 : u≠1) : 1+u+u^2=0 := by
  have hp := FiniteField.pow_card_sub_one_eq_one u h0
  rw [hq] at hp
  norm_num at hp
  have he : (u-1)*(1+u+u^2)=0 := by linear_combination hp
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h1)

theorem head_mem {F : Type*} [Field F] [Fintype F] (S : AddSubgroup (Fibre F))
    (h : ∀ u a : F, u ≠ 0 → u ≠ 1 → ![a,a*(1+u),a*(1+u+u^2),0,0,0] ∈ S)
    (z : Fibre F) (hz : Movable z) : ![z 0,z 1,z 2,0,0,0] ∈ S := by
  have hc := parameter_card (F:=F)
  by_cases hbig : 5 ≤ Fintype.card F
  · have ht : 2 < Fintype.card {u : F // u≠0 ∧ u≠1} := by omega
    obtain ⟨u,v,w,huv,huw,hvw⟩ := Fintype.two_lt_card_iff.mp ht
    exact three_head S u v w (z 0) (z 1) (z 2)
      (fun he => huv (Subtype.ext he)) (fun he => huw (Subtype.ext he))
      (fun he => hvw (Subtype.ext he))
      (fun a => h u a u.property.1 u.property.2)
      (fun a => h v a v.property.1 v.property.2)
      (fun a => h w a w.property.1 w.property.2)
  have hqmin : 1 < Fintype.card F := Fintype.one_lt_card
  by_cases hq4 : Fintype.card F=4
  · have ht : 1 < Fintype.card {u : F // u≠0 ∧ u≠1} := by omega
    obtain ⟨u,v,huv⟩ := Fintype.one_lt_card_iff.mp ht
    have hz2 : z 2=0 := by simpa [hq4] using hz.2.2.1 (by omega)
    rw [hz2]
    exact two_head S u v (z 0) (z 1) (fun he => huv (Subtype.ext he))
      (cubic_four hq4 u u.property.1 u.property.2)
      (cubic_four hq4 v v.property.1 v.property.2)
      (fun a => h u a u.property.1 u.property.2)
      (fun a => h v a v.property.1 v.property.2)
  by_cases hq3 : Fintype.card F=3
  · have ht : 0 < Fintype.card {u : F // u≠0 ∧ u≠1} := by omega
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp ht
    have hp := FiniteField.pow_card_sub_one_eq_one (u:F) u.property.1
    rw [hq3] at hp
    norm_num at hp
    have hu : (u:F) = -1 := hp.resolve_left u.property.2
    have hz1 : z 1=0 := hz.2.1 (by omega)
    have hz2 : z 2=z 0 := by simpa [hq3] using hz.2.2.1 (by omega)
    have hm := h u (z 0) u.property.1 u.property.2
    have hh : headGen (u:F) (z 0) = ![z 0,z 1,z 2,0,0,0] := by
      funext i
      fin_cases i <;> simp [headGen,hu,hz1,hz2]
    rw [← hh]
    exact hm
  have hq2 : Fintype.card F=2 := by omega
  have hz0 : z 0=0 := hz.1 hq2
  have hz1 : z 1=0 := hz.2.1 (by omega)
  have hz2 : z 2=0 := by simpa [hq2] using hz.2.2.1 (by omega)
  have he : (![z 0,z 1,z 2,0,0,0] : Fibre F)=0 := by
    funext i
    fin_cases i <;> simp [hz0,hz1,hz2]
  rw [he]
  exact S.zero_mem

end Heptagon
