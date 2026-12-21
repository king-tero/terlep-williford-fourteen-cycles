import Heptagon.CountDefs

set_option autoImplicit false

/-!
The five power sums determine the total slope change at each of at most
five abscissae. At six distinct abscissae they determine all changes once
one change is prescribed.
-/

namespace Heptagon
open Finset

variable {F : Type*} [Field F]

private lemma annihilate (x b : Fin 6 → F)
    (hm : ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0)
    (s : Finset F) (j : ℕ) (hj : s.card + j ≤ 4) :
    ∑ i, b i * x i ^ j * ∏ t ∈ s, (x i - t) = 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using hm j (by simpa using hj)
  | @insert t s ht ih =>
    rw [card_insert_of_notMem ht] at hj
    have h := ih (j+1) (by omega)
    have h' := ih j (by omega)
    calc
      _ = (∑ i, b i * x i ^ (j+1) * ∏ u ∈ s, (x i-u)) -
            t * (∑ i, b i * x i ^ j * ∏ u ∈ s, (x i-u)) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_insert ht, pow_succ]
        ring
      _ = 0 := by rw [h, h', mul_zero, sub_zero]

private lemma isolate [DecidableEq F] (x b : Fin 6 → F)
    (hm : ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0)
    (s : Finset F) (hs : s.card ≤ 5) (hsupp : ∀ i, b i ≠ 0 → x i ∈ s) (t : F) :
    ∑ i ∈ univ.filter (fun i => x i = t), b i = 0 := by
  by_cases ht : t ∈ s
  · have hprod : ∏ u ∈ s.erase t, (t-u) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr ?_
      exact (mem_erase.mp hu).1.symm
    apply (mul_eq_zero.mp (show (∑ i ∈ univ.filter (fun i => x i = t), b i) *
        (∏ u ∈ s.erase t, (t-u)) = 0 from ?_)).resolve_right hprod
    have h := annihilate x b hm (s.erase t) 0 (by rw [card_erase_of_mem ht]; omega)
    rw [sum_filter, sum_mul]
    refine Eq.trans ?_ h
    refine sum_congr rfl fun i _ => ?_
    by_cases he : x i = t
    · simp [he]
    by_cases hb : b i = 0
    · simp [hb]
    have hz : ∏ u ∈ s.erase t, (x i-u) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨he,hsupp i hb⟩) (sub_self _)
    simp [he,hz]
  · refine sum_eq_zero fun i hi => ?_
    by_contra h
    exact ht ((mem_filter.mp hi).2 ▸ hsupp i h)

theorem slope_group_zero (x b : Fin 6 → F) (hx : ¬Function.Injective x)
    (hm : ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0) (t : F) [DecidableEq F] :
    ∑ i ∈ univ.filter (fun i => x i = t), b i = 0 := by
  refine isolate x b hm (univ.image x) ?_ (fun i _ => mem_image_of_mem x (mem_univ i)) t
  have hle : (univ.image x).card ≤ (univ : Finset (Fin 6)).card := card_image_le
  have hne : (univ.image x).card ≠ (univ : Finset (Fin 6)).card := by
    intro h
    exact hx fun i j he => card_image_iff.mp h (mem_univ i) (mem_univ j) he
  simp only [card_univ, Fintype.card_fin] at hle hne
  omega

theorem slope_group_converse [DecidableEq F] (x b : Fin 6 → F)
    (h : ∀ t : F, ∑ i ∈ univ.filter (fun i => x i = t), b i = 0) (j : ℕ) :
    ∑ i, b i * x i ^ j = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image x) (g := x)
    (fun i hi => mem_image_of_mem x hi)]
  refine sum_eq_zero fun t _ => ?_
  have hz := congrArg (fun a => a * t^j) (h t)
  simp only [sum_mul, zero_mul] at hz
  refine Eq.trans ?_ hz
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private lemma moments_unique (x b : Fin 6 → F) (hx : Function.Injective x)
    (hm : ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0) (k : Fin 6) (hk : b k = 0) :
    ∀ i, b i = 0 := by
  classical
  let s := (univ.erase k).image x
  have hs : s.card ≤ 5 := card_image_le.trans (by simp)
  have hsup : ∀ i, b i ≠ 0 → x i ∈ s := by
    intro i hi
    exact mem_image_of_mem x (mem_erase.mpr ⟨fun he => hi (he.symm ▸ hk),mem_univ i⟩)
  intro i
  simpa [sum_filter,hx.eq_iff] using isolate x b hm s hs hsup (x i)

theorem slope_inj_card [Fintype F] (x : Fin 6 → F) (hx : Function.Injective x) :
    Nat.card {b : Fin 6 → F // (∀ i, b i ≠ 0) ∧ ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0} =
      Fintype.card F - 1 := by
  classical
  let L : (Fin 6 → F) → (Fin 6 → F) := fun b =>
    Fin.cons (α := fun _ => F) (b 0) (fun j : Fin 5 => ∑ i, b i * x i ^ j.val)
  have hL : Function.Injective L := by
    intro b c he
    have h0 : b 0 = c 0 := congrFun he 0
    have hm (j : ℕ) (hj : j ≤ 4) : ∑ i, (b i-c i) * x i ^ j = 0 := by
      simp_rw [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun he (Fin.succ (⟨j,by omega⟩ : Fin 5)))
    funext i
    exact sub_eq_zero.mp (moments_unique x (fun k => b k - c k) hx hm 0
      (sub_eq_zero.mpr h0) i)
  let B := {b : Fin 6 → F // (∀ i, b i ≠ 0) ∧ ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0}
  let f : B → {a : F // a ≠ 0} := fun b => ⟨b.val 0, b.property.1 0⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro b c he
      apply Subtype.ext
      apply hL
      funext i
      cases i using Fin.cases with
      | zero => exact congrArg Subtype.val he
      | succ j =>
        simp only [L,Fin.cons_succ,b.property.2 j.val (by omega),c.property.2 j.val (by omega)]
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective hL
        (Fin.cons (α := fun _ => F) a (fun _ : Fin 5 => 0))
      have hb0 : b 0 = a := congrFun hb 0
      have hm (j : ℕ) (hj : j ≤ 4) : ∑ i, b i * x i ^ j = 0 :=
        congrFun hb (Fin.succ (⟨j,by omega⟩ : Fin 5))
      have hn (i : Fin 6) (hi : b i = 0) : False :=
        ha (hb0.symm.trans (moments_unique x b hx hm i hi 0))
      exact ⟨⟨b,hn,hm⟩,Subtype.ext hb0⟩
  refine (Nat.card_congr (Equiv.ofBijective f hbij)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun a : F => a = 0)]
  simp


theorem inj_x_card (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card {x : Fin 6 → F // x 0 = 0 ∧ Function.Injective x} =
      (q-1)*(q-2)*(q-3)*(q-4)*(q-5) := by
  classical
  let E := Fin 5 ↪ {a : F // a ≠ 0}
  let A := {x : Fin 6 → F // x 0 = 0 ∧ Function.Injective x}
  let f : E → A := fun g => ⟨Fin.cons (α := fun _ => F) 0 (fun i => (g i).val), rfl, by
    refine Fin.cons_injective_of_injective ?_ ?_
    · rintro ⟨i,hi⟩
      exact (g i).property hi
    · exact fun i j h => g.injective (Subtype.ext h)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h e
      exact Function.Embedding.ext fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i.succ)
    · rintro ⟨x,hx,hi⟩
      let g : E := ⟨fun i => ⟨x i.succ,fun he => i.succ_ne_zero
        (hi (he.trans hx.symm))⟩, fun i j he =>
          Fin.succ_injective 5 (hi (congrArg Subtype.val he))⟩
      refine ⟨g,Subtype.ext ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact hx.symm
      | succ j => rfl
  refine (Nat.card_congr (Equiv.ofBijective f hf).symm).trans ?_
  change Nat.card (Fin 5 ↪ {a : F // a ≠ 0}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_subtype_compl (fun a : F => a = 0)]
  norm_num [Nat.descFactorial_succ,Nat.sub_sub]
  ring

end Heptagon
