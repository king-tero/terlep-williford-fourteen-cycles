import Heptagon.CountDefs

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Heptagon
open Finset

variable {F : Type*} [Field F]

private def sideValues (h : F) : Finset F := by
  classical
  exact {0,1,h+1,2*h,2*h-1,h-1}

private lemma sideOK_iff (u v h : F) :
    SideOK u v h ↔ ∀ s ∈ sideValues h, u ≠ s*v := by
  classical
  simp [SideOK, sideValues]

private lemma bad_side_card [Fintype F] (u h : F) (hu : u ≠ 0) :
    (Finset.univ.filter fun v => ¬ SideOK u v h).card + 1 = (sideValues h).card := by
  classical
  have hmem : (0:F) ∈ sideValues h := by simp [sideValues]
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  apply Finset.card_bij (fun v _ => u/v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [sideOK_iff] at hv
    push Not at hv
    obtain ⟨s,hs,he⟩ := hv
    have hv0 : v ≠ 0 := by intro hz; simp [hz] at he; exact hu he
    have hs0 : s ≠ 0 := by intro hz; simp [hz] at he; exact hu he
    have heq : u/v=s := (div_eq_iff hv0).mpr he
    simp [Finset.mem_erase, heq, hs0, hs]
  · intro v hv w hw he
    have hv0 : v ≠ 0 := by
      intro hz
      subst v
      have hn : SideOK u 0 h := by simp [SideOK, hu]
      exact (Finset.mem_filter.mp hv).2 hn
    have hw0 : w ≠ 0 := by
      intro hz
      subst w
      have hn : SideOK u 0 h := by simp [SideOK, hu]
      exact (Finset.mem_filter.mp hw).2 hn
    field_simp at he
    exact he.symm
  · intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hsin : s ∈ sideValues h := (Finset.mem_erase.mp hs).2
    refine ⟨u/s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sideOK_iff]
      push Not
      exact ⟨s,hsin,by field_simp⟩
    · field_simp

private lemma good_side_card [Fintype F] (u h : F) (hu : u ≠ 0) :
    (Finset.univ.filter fun v => SideOK u v h).card + (sideValues h).card =
      Fintype.card F + 1 := by
  classical
  have hb := bad_side_card u h hu
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun v => SideOK u v h)
  simp only [Finset.card_univ] at hp
  omega


private lemma sideValues_normal (h : F) (h2 : (2:F) ≠ 0)
    (h0 : h ≠ 0) (h1 : h ≠ 1) (hm : h ≠ -1) (ht : h ≠ 2) (hh : 2*h ≠ 1) :
    (sideValues h).card = 6 := by
  have ne10 : (1:F) ≠ (0) := by
    intro he
    have hz : (1:F)=0 := by linear_combination 1*he
    exact one_ne_zero hz
  have ne20 : (h+1:F) ≠ (0) := by
    intro he
    apply hm
    linear_combination (1)*he
  have ne21 : (h+1:F) ≠ (1) := by
    intro he
    apply h0
    linear_combination (1)*he
  have ne30 : (2*h:F) ≠ (0) := by
    intro he
    apply h0
    exact (mul_eq_zero.mp he).resolve_left h2
  have ne31 : (2*h:F) ≠ (1) := by
    intro he
    apply hh
    linear_combination (1)*he
  have ne32 : (2*h:F) ≠ (h+1) := by
    intro he
    apply h1
    linear_combination (1)*he
  have ne40 : (2*h-1:F) ≠ (0) := by
    intro he
    apply hh
    linear_combination (1)*he
  have ne41 : (2*h-1:F) ≠ (1) := by
    intro he
    apply h1
    have hz : 2*(h-1)=0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2)
  have ne42 : (2*h-1:F) ≠ (h+1) := by
    intro he
    apply ht
    linear_combination (1)*he
  have ne43 : (2*h-1:F) ≠ (2*h) := by
    intro he
    have hz : (1:F)=0 := by linear_combination -1*he
    exact one_ne_zero hz
  have ne50 : (h-1:F) ≠ (0) := by
    intro he
    apply h1
    linear_combination (1)*he
  have ne51 : (h-1:F) ≠ (1) := by
    intro he
    apply ht
    linear_combination (1)*he
  have ne52 : (h-1:F) ≠ (h+1) := by
    intro he
    apply h2
    linear_combination -1*he
  have ne53 : (h-1:F) ≠ (2*h) := by
    intro he
    apply hm
    linear_combination (-1)*he
  have ne54 : (h-1:F) ≠ (2*h-1) := by
    intro he
    apply h0
    linear_combination (-1)*he
  simp_all [sideValues, eq_comm]

omit [Field F] in
private lemma card_four (a b c d : F)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    ({a,b,c,d} : Finset F).card=4 := by
  simp_all

private lemma sideValues_minus_one (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    (sideValues (-1:F)).card=4 := by
  have hs : sideValues (-1:F) = {0,1,-2,-3} := by
    ext x
    norm_num [sideValues]
    aesop
  rw [hs]
  apply card_four
  · exact zero_ne_one
  · intro he; apply h2; linear_combination he
  · intro he; apply h3; linear_combination he
  · intro he; apply h3; linear_combination he
  · intro he
    have hz : (2:F)*2=0 := by linear_combination he
    exact (mul_ne_zero h2 h2) hz
  · intro he
    have hz : (1:F)=0 := by linear_combination he
    exact one_ne_zero hz

private lemma sideValues_two (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    (sideValues (2:F)).card=4 := by
  have hs : sideValues (2:F) = {0,1,3,4} := by
    ext x
    norm_num [sideValues]
    aesop
  rw [hs]
  apply card_four
  · exact zero_ne_one
  · intro he; apply h3; linear_combination -he
  · intro he
    have hz : (2:F)*2=0 := by linear_combination -he
    exact (mul_ne_zero h2 h2) hz
  · intro he; apply h2; linear_combination -he
  · intro he; apply h3; linear_combination -he
  · intro he
    have hz : (1:F)=0 := by linear_combination -he
    exact one_ne_zero hz

private lemma sideValues_half (h : F) (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0)
    (hh : 2*h=1) : (sideValues h).card=4 := by
  have hs : sideValues h = {0,1,h+1,h-1} := by
    ext x
    simp [sideValues,hh]
    aesop
  rw [hs]
  apply card_four
  · exact zero_ne_one
  · intro he; apply h3; linear_combination -hh-2*he
  · intro he
    have hz : (1:F)=0 := by linear_combination hh+2*he
    exact one_ne_zero hz
  · intro he
    have hz : (1:F)=0 := by linear_combination -hh-2*he
    exact one_ne_zero hz
  · intro he; apply h3; linear_combination hh+2*he
  · intro he; apply h2; linear_combination he

private lemma sideValues_minus_one_three (h3 : (3:F)=0) :
    (sideValues (-1:F)).card=2 := by
  have hneg2 : (-2:F)=1 := by linear_combination -h3
  have hneg3 : (-3:F)=0 := by linear_combination -h3
  have hs : sideValues (-1:F) = {0,1} := by
    ext x
    norm_num [sideValues]
    rw [hneg2,hneg3]
    aesop
  rw [hs]
  simp

private lemma sideValues_card (h : F) (h2 : (2:F) ≠ 0)
    (h0 : h ≠ 0) (h1 : h ≠ 1) :
    (sideValues h).card =
      if h = -1 ∨ h = 2 ∨ 2*h=1 then (if (3:F)=0 then 2 else 4) else 6 := by
  by_cases hex : h = -1 ∨ h = 2 ∨ 2*h=1
  · rw [ite_eq_left hex]
    by_cases h3 : (3:F)=0
    · rw [ite_eq_left h3]
      have heq : h = -1 := by
        rcases hex with he | he | he
        · exact he
        · linear_combination he+h3
        · have hz : 2*(h+1)=0 := by linear_combination he+h3
          have hh := (mul_eq_zero.mp hz).resolve_left h2
          linear_combination hh
      rw [heq]
      exact sideValues_minus_one_three h3
    · rw [ite_eq_right h3]
      rcases hex with he | he | he
      · rw [he]; exact sideValues_minus_one h2 h3
      · rw [he]; exact sideValues_two h2 h3
      · exact sideValues_half h h2 h3 he
  · rw [ite_eq_right hex]
    push Not at hex
    exact sideValues_normal h h2 h0 h1 hex.1 hex.2.1 hex.2.2

private def hValues [Fintype F] : Finset F :=
  Finset.univ.filter fun h => h≠0 ∧ h≠1

private lemma hValues_card [Fintype F] :
    (hValues (F:=F)).card + 2 = Fintype.card F := by
  have he : (Finset.univ.filter fun h : F => ¬(h≠0 ∧ h≠1)) = {0,1} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun h => h≠0 ∧ h≠1)
  rw [he] at hh
  simpa [hValues] using hh

private def specialValues : Finset F := {-1,2,1/2}

private lemma mem_specialValues (h : F) (h2 : (2:F)≠0) :
    h ∈ specialValues ↔ h = -1 ∨ h=2 ∨ 2*h=1 := by
  simp only [specialValues,Finset.mem_insert,Finset.mem_singleton]
  apply or_congr_right
  apply or_congr_right
  constructor
  · intro he
    rw [he]
    field_simp
  · intro he
    apply (eq_div_iff h2).mpr
    linear_combination he

private lemma special_subset [Fintype F] (h2 : (2:F)≠0) :
    specialValues ⊆ hValues (F:=F) := by
  intro h hh
  rw [mem_specialValues h h2] at hh
  simp only [hValues,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases hh with he | he | he
  · rw [he]
    constructor
    · exact neg_ne_zero.mpr one_ne_zero
    · intro hh; apply h2; linear_combination -hh
  · rw [he]
    constructor
    · exact h2
    · intro hh
      have hz : (1:F)=0 := by linear_combination hh
      exact one_ne_zero hz
  · constructor
    · intro hh
      have hz : (1:F)=0 := by linear_combination -he+2*hh
      exact one_ne_zero hz
    · intro hh
      have hz : (1:F)=0 := by linear_combination he-2*hh
      exact one_ne_zero hz

private lemma special_card (h2 : (2:F)≠0) :
    (specialValues (F:=F)).card = if (3:F)=0 then 1 else 3 := by
  by_cases h3 : (3:F)=0
  · have he2 : (2:F) = -1 := by linear_combination h3
    simp [specialValues,h3,he2]
  · have hn : (-1:F) ≠ 2 := by intro he; apply h3; linear_combination -he
    have hhalf : 2*(1/2:F)=1 := by field_simp
    have hm : (-1:F) ≠ 1/2 := by
      intro he
      apply h3
      linear_combination -hhalf-2*he
    have ht : (2:F) ≠ 1/2 := by
      intro he
      apply h3
      linear_combination hhalf+2*he
    simp_all [specialValues]

private def goodCount [Fintype F] (u h : F) : ℕ :=
    (Finset.univ.filter fun v => SideOK u v h).card

private lemma goodCount_total [Fintype F] (u : F) (hu : u≠0) (h2 : (2:F)≠0) :
    (∑ h ∈ hValues (F:=F), goodCount u h) +
      7*Fintype.card F =
      (Fintype.card F)^2 + (if (3:F)=0 then 14 else 16) := by
  have hadd : (∑ h ∈ hValues (F:=F), goodCount u h) +
      (∑ h ∈ hValues (F:=F), (sideValues h).card) =
      (hValues (F:=F)).card * (Fintype.card F+1) := by
    rw [← Finset.sum_add_distrib]
    simp only [goodCount]
    simp_rw [good_side_card u _ hu]
    simp [Nat.mul_comm]
  have hclass : ∀ h ∈ hValues (F:=F), (sideValues h).card =
      if h ∈ specialValues (F:=F) then (if (3:F)=0 then 2 else 4) else 6 := by
    intro h hh
    have hm := (Finset.mem_filter.mp hh).2
    rw [sideValues_card h h2 hm.1 hm.2]
    simp only [mem_specialValues h h2]
  have hsum : (∑ h ∈ hValues (F:=F), (sideValues h).card) =
      (specialValues (F:=F)).card * (if (3:F)=0 then 2 else 4) +
      ((hValues (F:=F)) \ specialValues (F:=F)).card * 6 := by
    calc
      _ = ∑ h ∈ hValues (F:=F), if h ∈ specialValues (F:=F) then
          (if (3:F)=0 then 2 else 4) else 6 := Finset.sum_congr rfl hclass
      _ = _ := by
        rw [Finset.sum_ite]
        simp [Finset.filter_mem_eq_inter,Finset.filter_notMem_eq_sdiff,
          Finset.inter_eq_right.mpr (special_subset h2),Nat.mul_comm]
  have hcard := hValues_card (F:=F)
  have hsplit := Finset.card_sdiff_add_card_eq_card (special_subset h2)
  have hexc := special_card h2
  by_cases h3 : (3:F)=0
  · simp only [h3, ↓reduceIte] at hexc hsum ⊢
    nlinarith
  · simp only [h3, ↓reduceIte] at hexc hsum ⊢
    nlinarith

private lemma rValues_card [Fintype F] (h : F) (h0 : h≠0) :
    (Finset.univ.filter fun r : F => r≠0 ∧ r≠-h).card = Fintype.card F - 2 := by
  have he : (Finset.univ.filter fun r : F => ¬(r≠0 ∧ r≠-h)) = {0,-h} := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun r => r≠0 ∧ r≠-h)
  rw [he] at hh
  have hc : ({0,-h} : Finset F).card=2 := by simp [h0]
  rw [hc,Finset.card_univ] at hh
  omega

private lemma odd_fiber [Fintype F] (u w h : F)
    (hu : u≠0) (hw : w≠0) (h0 : h≠0) (h1 : h≠1) :
    (∑ v : F, ∑ r : F, if OddOK u w h v r then 1 else 0) =
      goodCount u h + if (3:F)=0 then Fintype.card F-2 else 0 := by
  have hind (v r : F) : (if OddOK u w h v r then 1 else 0 : ℕ) =
      (if r=-h ∧ SideOK u v h then 1 else 0) +
      (if (3:F)=0 ∧ v=0 ∧ r≠0 ∧ r≠-h then 1 else 0) := by
    by_cases hr : r=-h
    · by_cases hv : v=0 <;>
        simp_all [OddOK,SideOK]
    · by_cases h3 : (3:F)=0 <;> by_cases hv : v=0 <;> by_cases hz : r=0 <;>
        simp [OddOK,hu,hw,h0,h1,hr,h3,hv,hz]
  simp_rw [hind,Finset.sum_add_distrib]
  have hfirst : (∑ v : F, ∑ r : F, if r=-h ∧ SideOK u v h then 1 else 0 : ℕ) =
      goodCount u h := by
    simp [ite_and,goodCount]
  rw [hfirst]
  congr 1
  by_cases h3 : (3:F)=0
  · simp only [h3, ↓reduceIte,true_and]
    simp only [ite_and]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
    simpa only [← ite_and,← Finset.card_filter] using rValues_card h h0
  · simp [h3]

private lemma odd_card_sum (F : Type*) [Field F] [Fintype F] :
    Nat.card (OddData F) = ∑ u : F, ∑ w : F, ∑ h : F, ∑ v : F, ∑ r : F,
      if OddOK u w h v r then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp only [Fintype.sum_prod_type]

private def oddPolynomial (F : Type*) [Field F] [Fintype F] : ℕ :=
  let q := Fintype.card F
  if (3:F)=0 then 2*q^2+18-11*q else q^2+16-7*q

private lemma odd_h_sum [Fintype F] (u w : F) (hu : u≠0) (hw : w≠0)
    (h2 : (2:F)≠0) :
    (∑ h : F, ∑ v : F, ∑ r : F, if OddOK u w h v r then 1 else 0) =
      oddPolynomial F := by
  have hall (h : F) : (∑ v : F, ∑ r : F, if OddOK u w h v r then 1 else 0 : ℕ) =
      if h≠0 ∧ h≠1 then goodCount u h +
        (if (3:F)=0 then Fintype.card F-2 else 0) else 0 := by
    by_cases hh : h≠0 ∧ h≠1
    · rw [ite_eq_left hh]
      exact odd_fiber u w h hu hw hh.1 hh.2
    · have hempty (v r : F) : ¬OddOK u w h v r := by
        intro hz
        exact hh ⟨hz.2.2.1,hz.2.2.2.1⟩
      simp [hh,hempty]
  simp_rw [hall]
  rw [← Finset.sum_filter]
  have hc := hValues_card (F:=F)
  have hp := goodCount_total u hu h2
  have hq : Fintype.card F-2+2=Fintype.card F := by omega
  have hh : (hValues (F:=F)).card=Fintype.card F-2 := by omega
  simp only [hValues] at hc hp hh
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [hh]
  unfold oddPolynomial
  by_cases h3 : (3:F)=0
  · simp only [h3, ↓reduceIte] at hp ⊢
    have hadd : (∑ h ∈ Finset.univ.filter (fun h : F => h≠0 ∧ h≠1), goodCount u h) +
        (Fintype.card F-2)*(Fintype.card F-2) + 11*Fintype.card F =
        2*(Fintype.card F)^2+18 := by nlinarith
    omega
  · simp only [h3, ↓reduceIte,Nat.mul_zero,Nat.add_zero] at hp ⊢
    omega

private lemma odd_uw_sum [Fintype F] (u w : F) (h2 : (2:F)≠0) :
    (∑ h : F, ∑ v : F, ∑ r : F, if OddOK u w h v r then 1 else 0) =
      if u≠0 ∧ w≠0 then oddPolynomial F else 0 := by
  by_cases hu : u≠0
  · by_cases hw : w≠0
    · rw [ite_eq_left ⟨hu,hw⟩]
      exact odd_h_sum u w hu hw h2
    · have hz : w=0 := by simpa using hw
      simp [hz,OddOK]
  · have hz : u=0 := by simpa using hu
    simp [hz,OddOK]

theorem odd_data_card (F : Type*) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) :
    let q := Fintype.card F
    Nat.card (OddData F) = (q-1)^2 *
      (if ringChar F = 3 then 2*q^2 + 18 - 11*q else q^2 + 16 - 7*q) := by
  have hn : (Finset.univ.filter fun u : F => u≠0).card = Fintype.card F-1 := by
    rw [Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  rw [odd_card_sum]
  simp_rw [odd_uw_sum _ _ h2]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [hn]
  have hchar : (ringChar F=3) ↔ (3:F)=0 :=
    (prime_cast_zero_iff_char (F:=F) 3 Nat.prime_three).symm
  simp only [oddPolynomial,hchar,Nat.cast_id]
  ring

end Heptagon
