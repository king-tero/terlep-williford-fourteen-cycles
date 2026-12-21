import Heptagon.SlopeKernel

set_option autoImplicit false
namespace Heptagon

theorem repeats_of_group_zero {F : Type*} [Field F] [DecidableEq F] (x b : Fin 6 → F)
    (hb : ∀ i, b i ≠ 0)
    (hz : ∀ t, ∑ i ∈ Finset.univ.filter (fun i => x i = t), b i = 0) :
    ∀ i, ∃ j, j ≠ i ∧ x j = x i := by
  classical
  intro i
  by_contra h
  push Not at h
  have he : ∀ j, x j = x i ↔ j = i := by
    intro j
    constructor
    · intro hj
      by_contra hn
      exact h j hn hj
    · rintro rfl
      rfl
  have hh := hz (x i)
  simp only [he] at hh
  simp only [Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  exact hb i hh

theorem card_nonzero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
  classical
  simp [Fintype.card_subtype_compl]

theorem card_avoid_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) (ha : a ≠ 0) :
    Fintype.card {b : F // b ≠ 0 ∧ b ≠ a} = Fintype.card F - 2 := by
  classical
  have he : {b : F // b ≠ 0 ∧ b ≠ a} ≃ {b : F // ¬ (b=0 ∨ b=a)} :=
    Equiv.subtypeEquivRight (by intro b; tauto)
  rw [Fintype.card_congr he, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne (Ne.symm ha)]

def NonzeroTriple (F : Type*) [Field F] :=
  {v : F × F × F // v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0 ∧ v.1 + v.2.1 + v.2.2 = 0}

noncomputable def tripleEquiv {F : Type*} [Field F] : NonzeroTriple F ≃
    ((a : {a : F // a ≠ 0}) × {b : F // b ≠ 0 ∧ b ≠ -a.val}) where
  toFun v := ⟨⟨v.val.1, v.property.1⟩, ⟨v.val.2.1, v.property.2.1, by
    intro h
    have hz : v.val.2.2 = 0 := by linear_combination v.property.2.2.2 - h
    exact v.property.2.2.1 hz⟩⟩
  invFun v := ⟨(v.1.val, v.2.val, -(v.1.val + v.2.val)),
    v.1.property, v.2.property.1, by
      intro h
      have ht : v.2.val = -v.1.val := by linear_combination -h
      exact v.2.property.2 ht,
    by ring⟩
  left_inv v := by
    apply Subtype.ext
    rcases v with ⟨⟨a,b,c⟩, ha,hb,hc,hs⟩
    dsimp
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    dsimp at hs ⊢
    linear_combination -hs
  right_inv v := by rfl

theorem card_nonzeroTriple {F : Type*} [Field F] [Fintype F] :
    Nat.card (NonzeroTriple F) = (Fintype.card F-1)*(Fintype.card F-2) := by
  classical
  rw [Nat.card_congr tripleEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hh : ∀ a : {a : F // a ≠ 0}, Fintype.card {b : F // b ≠ 0 ∧ b ≠ -a.val} = Fintype.card F - 2 :=
    fun a => card_avoid_two (-a.val) (neg_ne_zero.mpr a.property)
  simp only [hh, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_nonzero]

end Heptagon

set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Heptagon

theorem six_word_shapes {α : Type*} (x : Fin 6 → α)
    (hc : ∀ i, x i ≠ x (i+1))
    (hr : ∀ i, ∃ j, j ≠ i ∧ x j = x i) :
    x = ![x 0, x 1, x 0, x 1, x 0, x 1] ∨
    x = ![x 0, x 1, x 0, x 3, x 1, x 3] ∨
    x = ![x 0, x 1, x 2, x 0, x 1, x 2] ∨
    x = ![x 0, x 1, x 2, x 0, x 2, x 1] ∨
    x = ![x 0, x 1, x 2, x 1, x 0, x 2] := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4 h5
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ] at hr
  by_cases h02 : x 0 = x 2 <;>
    by_cases h03 : x 0 = x 3 <;>
    by_cases h04 : x 0 = x 4 <;>
    by_cases h13 : x 1 = x 3 <;>
    by_cases h14 : x 1 = x 4 <;>
    by_cases h15 : x 1 = x 5 <;>
    by_cases h24 : x 2 = x 4 <;>
    by_cases h25 : x 2 = x 5 <;>
    by_cases h35 : x 3 = x 5 <;>
    simp_all [funext_iff, Fin.forall_fin_succ]; aesop

end Heptagon

set_option autoImplicit false
namespace Heptagon

theorem alt_moments_iff {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (b : Fin 6 → F) :
    (∀ j : ℕ, j ≤ 4 → ∑ i, b i * (![0,a,0,a,0,a] : Fin 6 → F) i ^ j = 0) ↔
    (b 0 + b 2 + b 4 = 0 ∧ b 1 + b 3 + b 5 = 0) := by
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pow_zero, pow_one, mul_one, mul_zero, zero_add,
      add_zero] at h0 h1
    have hs : b 1 + b 3 + b 5 = 0 := by
      have hm : a * (b 1 + b 3 + b 5) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hm).resolve_left ha
    exact ⟨by linear_combination h0 - hs, hs⟩
  · rintro ⟨h0,h1⟩ j _
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination h0 * (0:F)^j + h1 * a^j

def AltCoefficients (F : Type*) [Field F] :=
  {b : Fin 6 → F // (∀ i, b i ≠ 0) ∧ b 0+b 2+b 4=0 ∧ b 1+b 3+b 5=0}

noncomputable def altCoefficientEquiv {F : Type*} [Field F] :
    AltCoefficients F ≃ NonzeroTriple F × NonzeroTriple F where
  toFun b := (⟨(b.val 0,b.val 2,b.val 4), b.property.1 0,b.property.1 2,b.property.1 4,
      b.property.2.1⟩,
    ⟨(b.val 1,b.val 3,b.val 5), b.property.1 1,b.property.1 3,b.property.1 5,
      b.property.2.2⟩)
  invFun t := ⟨![t.1.val.1,t.2.val.1,t.1.val.2.1,t.2.val.2.1,t.1.val.2.2,t.2.val.2.2],
    by
      constructor
      · intro i; fin_cases i <;>
          first | exact t.1.property.1 | exact t.2.property.1 |
            exact t.1.property.2.1 | exact t.2.property.2.1 |
            exact t.1.property.2.2.1 | exact t.2.property.2.2.1
      · exact ⟨t.1.property.2.2.2,t.2.property.2.2.2⟩⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem card_altCoefficients {F : Type*} [Field F] [Fintype F] :
    Nat.card (AltCoefficients F) = ((Fintype.card F-1)*(Fintype.card F-2))^2 := by
  rw [Nat.card_congr altCoefficientEquiv, Nat.card_prod, card_nonzeroTriple]
  ring

end Heptagon

set_option autoImplicit false
namespace Heptagon

def PairCoefficients (F : Type*) [Field F] :=
  {b : Fin 6 → F // (∀ i, b i ≠ 0) ∧ b 0+b 3=0 ∧ b 1+b 4=0 ∧ b 2+b 5=0}

noncomputable def pairCoefficientEquiv {F : Type*} [Field F] :
    PairCoefficients F ≃ (Fin 3 → {a : F // a ≠ 0}) where
  toFun b i := ⟨b.val (i.castAdd 3), b.property.1 (i.castAdd 3)⟩
  invFun t := ⟨![ (t 0).val,(t 1).val,(t 2).val,-(t 0).val,-(t 1).val,-(t 2).val], by
    constructor
    · intro i
      fin_cases i <;>
        first | exact (t 0).property | exact (t 1).property | exact (t 2).property |
          exact neg_ne_zero.mpr (t 0).property | exact neg_ne_zero.mpr (t 1).property |
          exact neg_ne_zero.mpr (t 2).property
    · simp⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change -b.val 0 = b.val 3
      linear_combination -b.property.2.1
    · change -b.val 1 = b.val 4
      linear_combination -b.property.2.2.1
    · change -b.val 2 = b.val 5
      linear_combination -b.property.2.2.2
  right_inv t := by
    funext i
    apply Subtype.ext
    fin_cases i <;> rfl

theorem card_pairCoefficients {F : Type*} [Field F] [Fintype F] :
    Nat.card (PairCoefficients F) = (Fintype.card F-1)^3 := by
  classical
  rw [Nat.card_congr pairCoefficientEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp [Fintype.card_subtype_compl]

end Heptagon

set_option autoImplicit false
namespace Heptagon

def ColourPair (F : Type*) [Field F] :=
  {p : F × F // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}

def pairWord {F : Type*} [Field F] (k : Fin 4) (a c : F) : Fin 6 → F :=
  ![ ![0,a,0,c,a,c], ![0,a,c,0,a,c], ![0,a,c,0,c,a], ![0,a,c,a,0,c] ] k

def RepeatParams (F : Type*) [Field F] :=
  {a : F // a ≠ 0} ⊕ (Fin 4 × ColourPair F)

def repeatWord {F : Type*} [Field F] : RepeatParams F → (Fin 6 → F)
  | Sum.inl a => ![0,a.val,0,a.val,0,a.val]
  | Sum.inr (k,p) => pairWord k p.val.1 p.val.2

theorem repeatWord_injective {F : Type*} [Field F] :
    Function.Injective (repeatWord (F := F)) := by
  intro p r h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  rcases p with a | ⟨k,⟨⟨a,c⟩,ha,hc,hac⟩⟩ <;>
    rcases r with b | ⟨l,⟨⟨b,d⟩,hb,hd,hbd⟩⟩
  · congr 1
    exact Subtype.ext h1
  · fin_cases l <;> simp_all [repeatWord, pairWord]
  · fin_cases k <;> simp_all [repeatWord, pairWord]
  · dsimp at ha hc hac hb hd hbd
    clear h
    fin_cases k <;> fin_cases l <;>
      simp only [repeatWord, pairWord] at h1 h2 h3 h4 h5
    all_goals subst_vars
    all_goals first | rfl | contradiction

theorem repeatWord_surjective {F : Type*} [Field F] (x : Fin 6 → F)
    (h0 : x 0 = 0) (hc : ∀ i, x i ≠ x (i+1))
    (hr : ∀ i, ∃ j, j ≠ i ∧ x j = x i) :
    ∃ p : RepeatParams F, repeatWord p = x := by
  have hh := six_word_shapes x hc hr
  rcases hh with h | h | h | h | h
  · have ha : x 1 ≠ 0 := by simpa [h0, ne_comm] using hc 0
    refine ⟨Sum.inl ⟨x 1,ha⟩, ?_⟩
    simpa [repeatWord, h0] using h.symm
  all_goals
    have hn := hc
    rw [h] at hn
    simp [Fin.forall_fin_succ, h0] at hn
  · refine ⟨Sum.inr (0, ⟨(x 1,x 3), ?_⟩), ?_⟩
    · dsimp
      clear h hr hc
      aesop
    · simpa [repeatWord,pairWord,h0] using h.symm
  · refine ⟨Sum.inr (1, ⟨(x 1,x 2), ?_⟩), ?_⟩
    · dsimp
      clear h hr hc
      aesop
    · simpa [repeatWord,pairWord,h0] using h.symm
  · refine ⟨Sum.inr (2, ⟨(x 1,x 2), ?_⟩), ?_⟩
    · dsimp
      clear h hr hc
      aesop
    · simpa [repeatWord,pairWord,h0] using h.symm
  · refine ⟨Sum.inr (3, ⟨(x 1,x 2), ?_⟩), ?_⟩
    · dsimp
      clear h hr hc
      aesop
    · simpa [repeatWord,pairWord,h0] using h.symm

theorem repeatWord_zero {F : Type*} [Field F] (p : RepeatParams F) :
    repeatWord p 0 = 0 := by
  rcases p with a | ⟨k,p⟩
  · rfl
  · fin_cases k <;> rfl

theorem repeatWord_proper {F : Type*} [Field F] (p : RepeatParams F) :
    ∀ i, repeatWord p i ≠ repeatWord p (i+1) := by
  rcases p with a | ⟨k,⟨⟨a,c⟩,ha,hc,hac⟩⟩
  · intro i
    fin_cases i <;> simpa [repeatWord, ne_comm] using a.property
  · dsimp at ha hc hac
    fin_cases k <;> intro i <;> fin_cases i <;>
      simp_all [repeatWord,pairWord,ne_comm]

theorem repeatWord_noninj {F : Type*} [Field F] (p : RepeatParams F) :
    ¬ Function.Injective (repeatWord p) := by
  rcases p with a | ⟨k,p⟩
  · intro h
    have hh := h (show repeatWord (Sum.inl a) 0 = repeatWord (Sum.inl a) 2 by rfl)
    norm_num at hh
  · fin_cases k <;> intro h
    · have hh := h (show repeatWord (Sum.inr (0,p)) 0 = repeatWord (Sum.inr (0,p)) 2 by rfl)
      norm_num at hh
    · have hh := h (show repeatWord (Sum.inr (1,p)) 0 = repeatWord (Sum.inr (1,p)) 3 by rfl)
      norm_num at hh
    · have hh := h (show repeatWord (Sum.inr (2,p)) 0 = repeatWord (Sum.inr (2,p)) 3 by rfl)
      norm_num at hh
    · have hh := h (show repeatWord (Sum.inr (3,p)) 0 = repeatWord (Sum.inr (3,p)) 4 by rfl)
      norm_num at hh

noncomputable def colourPairEquiv {F : Type*} [Field F] :
    ColourPair F ≃ ((a : {a : F // a ≠ 0}) × {c : F // c ≠ 0 ∧ c ≠ a.val}) where
  toFun p := ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2.1,Ne.symm p.property.2.2⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property.1,Ne.symm p.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_colourPair {F : Type*} [Field F] [Fintype F] :
    Nat.card (ColourPair F) = (Fintype.card F-1)*(Fintype.card F-2) := by
  classical
  rw [Nat.card_congr colourPairEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hh : ∀ a : {a : F // a ≠ 0}, Fintype.card {c : F // c ≠ 0 ∧ c ≠ a.val} = Fintype.card F-2 :=
    fun a => card_avoid_two a.val a.property
  simp only [hh,Finset.sum_const,Finset.card_univ,smul_eq_mul,card_nonzero]

end Heptagon

set_option autoImplicit false
namespace Heptagon

def SlopeFiber {F : Type*} [Field F] (x : Fin 6 → F) :=
  {b : Fin 6 → F // (∀ i, b i ≠ 0) ∧ ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0}

def wordPerm (k : Fin 4) : Equiv.Perm (Fin 6) :=
  ![Equiv.swap 2 3, Equiv.refl _, Equiv.swap 4 5, Equiv.swap 3 4] k

theorem pairWord_perm {F : Type*} [Field F] (k : Fin 4) (a c : F) :
    (pairWord k a c) ∘ wordPerm k = ![0,a,c,0,a,c] := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [pairWord,wordPerm,Equiv.swap_apply_def]

noncomputable def slopeFiberPerm {F : Type*} [Field F] (x : Fin 6 → F)
    (p : Equiv.Perm (Fin 6)) : SlopeFiber x ≃ SlopeFiber (x ∘ p) where
  toFun b := ⟨b.val ∘ p, (fun i => b.property.1 (p i)), by
    intro j hj
    have hh := b.property.2 j hj
    change (∑ i, b.val (p i) * x (p i)^j) = 0
    exact (Equiv.sum_comp p (fun i => b.val i * x i^j)).trans hh⟩
  invFun b := ⟨b.val ∘ p.symm, (fun i => b.property.1 (p.symm i)), by
    intro j hj
    have hh := b.property.2 j hj
    have hs := Equiv.sum_comp p.symm (fun i => b.val i * x (p i)^j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs.trans hh⟩
  left_inv b := by apply Subtype.ext; funext i; simp
  right_inv b := by apply Subtype.ext; funext i; simp

theorem canonical_pair_moments {F : Type*} [Field F] [DecidableEq F]
    (a c : F) (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) (b : Fin 6 → F) :
    (∀ j : ℕ, j ≤ 4 → ∑ i, b i * (![0,a,c,0,a,c] : Fin 6 → F) i ^ j = 0) ↔
    (b 0+b 3=0 ∧ b 1+b 4=0 ∧ b 2+b 5=0) := by
  constructor
  · intro hm
    have hn : ¬ Function.Injective (![0,a,c,0,a,c] : Fin 6 → F) := by
      intro h
      have hh := h (show (![0,a,c,0,a,c] : Fin 6 → F) 0 = (![0,a,c,0,a,c] : Fin 6 → F) 3 by rfl)
      norm_num at hh
    have h0 := slope_group_zero _ b hn hm 0
    have h1 := slope_group_zero _ b hn hm a
    have h2 := slope_group_zero _ b hn hm c
    simp only [Finset.sum_filter, Fin.sum_univ_six] at h0 h1 h2
    simpa [ha,hc,hac,Ne.symm ha,Ne.symm hc,Ne.symm hac] using And.intro h0 (And.intro h1 h2)
  · rintro ⟨h0,h1,h2⟩ j _
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination h0*(0:F)^j + h1*a^j + h2*c^j

noncomputable def canonicalPairFiberEquiv {F : Type*} [Field F] [DecidableEq F]
    (a c : F) (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) :
    SlopeFiber (![0,a,c,0,a,c] : Fin 6 → F) ≃ PairCoefficients F :=
  Equiv.subtypeEquivRight (by intro b; exact and_congr_right (fun _ => canonical_pair_moments a c ha hc hac b))

theorem card_pairWordFiber {F : Type*} [Field F] [Fintype F] (k : Fin 4)
    (a c : F) (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) :
    Nat.card (SlopeFiber (pairWord k a c)) = (Fintype.card F-1)^3 := by
  classical
  rw [Nat.card_congr (slopeFiberPerm _ (wordPerm k)), pairWord_perm,
    Nat.card_congr (canonicalPairFiberEquiv a c ha hc hac), card_pairCoefficients]

theorem card_altWordFiber {F : Type*} [Field F] [Fintype F] (a : F) (ha : a ≠ 0) :
    Nat.card (SlopeFiber (![0,a,0,a,0,a] : Fin 6 → F)) =
      ((Fintype.card F-1)*(Fintype.card F-2))^2 := by
  have he : SlopeFiber (![0,a,0,a,0,a] : Fin 6 → F) ≃ AltCoefficients F :=
    Equiv.subtypeEquivRight (by intro b; exact and_congr_right (fun _ => alt_moments_iff a ha b))
  rw [Nat.card_congr he,card_altCoefficients]

end Heptagon

set_option autoImplicit false
namespace Heptagon

abbrev InjectiveX (F : Type*) [Field F] :=
  {x : Fin 6 → F // x 0 = 0 ∧ Function.Injective x}

def SlopeParameters (F : Type*) [Field F] :=
  ((x : InjectiveX F) × SlopeFiber x.val) ⊕
  ((p : RepeatParams F) × SlopeFiber (repeatWord p))

noncomputable def assembleSlope {F : Type*} [Field F] : SlopeParameters F → SlopeData F
  | Sum.inl ⟨x,b⟩ => ⟨(x.val,b.val),x.property.1,by
      intro i h
      have hh := x.property.2 h
      have hv := congrArg Fin.val hh
      fin_cases i <;> norm_num at hv,
      b.property.1,b.property.2⟩
  | Sum.inr ⟨p,b⟩ => ⟨(repeatWord p,b.val),repeatWord_zero p,
      repeatWord_proper p,b.property.1,b.property.2⟩

theorem assembleSlope_injective {F : Type*} [Field F] :
    Function.Injective (assembleSlope (F := F)) := by
  intro v w h
  have hx := congrArg (fun z : SlopeData F => z.val.1) h
  have hb := congrArg (fun z : SlopeData F => z.val.2) h
  rcases v with ⟨x,b⟩ | ⟨p,b⟩ <;> rcases w with ⟨y,c⟩ | ⟨r,c⟩
  · change x.val = y.val at hx
    have hxy : x=y := Subtype.ext hx
    subst y
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hb))
  · change x.val = repeatWord r at hx
    exact (repeatWord_noninj r (hx ▸ x.property.2)).elim
  · change repeatWord p = y.val at hx
    exact (repeatWord_noninj p (hx.symm ▸ y.property.2)).elim
  · change repeatWord p = repeatWord r at hx
    have hpr := repeatWord_injective hx
    subst r
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hb))

theorem assembleSlope_surjective {F : Type*} [Field F] :
    Function.Surjective (assembleSlope (F := F)) := by
  classical
  rintro ⟨⟨x,b⟩,h0,hc,hb,hm⟩
  by_cases hi : Function.Injective x
  · exact ⟨Sum.inl ⟨⟨x,h0,hi⟩,⟨b,hb,hm⟩⟩,rfl⟩
  · have hr := repeats_of_group_zero x b hb (fun t => slope_group_zero x b hi hm t)
    obtain ⟨p,hp⟩ := repeatWord_surjective x h0 hc hr
    refine ⟨Sum.inr ⟨p,⟨b,hb,?_⟩⟩, ?_⟩
    · simpa only [hp] using hm
    · apply Subtype.ext
      exact Prod.ext hp rfl

noncomputable def slopeParametersEquiv {F : Type*} [Field F] :
    SlopeParameters F ≃ SlopeData F :=
  Equiv.ofBijective assembleSlope ⟨assembleSlope_injective,assembleSlope_surjective⟩

end Heptagon

set_option autoImplicit false
namespace Heptagon
 theorem slope_count_polynomial (q : ℕ) (hq : 2 ≤ q) :
    (q-1)^3*(q-2)^2 + 4*(q-1)^4*(q-2) +
      (q-1)^2*(q-2)*(q-3)*(q-4)*(q-5) =
    (q-1)^2*(q-2)*(q^3+36*q-(7*q^2+54)) := by
  by_cases h : q < 6
  · interval_cases q <;> norm_num at *
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 6 := ⟨q-6, by omega⟩
    have ht : (n+6)^3 + 36*(n+6) - (7*(n+6)^2+54) =
        n^3 + 11*n^2 + 60*n + 126 := by
      have he : (n+6)^3 + 36*(n+6) =
          (7*(n+6)^2+54) + (n^3 + 11*n^2 + 60*n + 126) := by ring
      omega
    rw [ht]
    simp only [show n + 6 - 1 = n+5 by omega,
      show n + 6 - 2 = n+4 by omega, show n + 6 - 3 = n+3 by omega,
      show n + 6 - 4 = n+2 by omega, show n + 6 - 5 = n+1 by omega]
    ring
end Heptagon

set_option autoImplicit false
namespace Heptagon

instance {F : Type*} [Field F] [Finite F] (x : Fin 6 → F) : Finite (SlopeFiber x) := by
  unfold SlopeFiber
  infer_instance

noncomputable instance {F : Type*} [Field F] [Fintype F] : Fintype (ColourPair F) := by
  classical
  unfold ColourPair
  infer_instance

noncomputable instance {F : Type*} [Field F] [Fintype F] : Fintype (RepeatParams F) := by
  classical
  unfold RepeatParams
  infer_instance


theorem card_injective_parameters (F : Type*) [Field F] [Fintype F] :
    Nat.card ((x : InjectiveX F) × SlopeFiber x.val) =
      (Fintype.card F-1)^2*(Fintype.card F-2)*(Fintype.card F-3)*
      (Fintype.card F-4)*(Fintype.card F-5) := by
  classical
  let : Fintype (InjectiveX F) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  simp_rw [show ∀ x : InjectiveX F, Nat.card (SlopeFiber x.val) = Fintype.card F-1 from
    fun x => slope_inj_card x.val x.property.2]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    inj_x_card]
  ring

theorem card_repeated_parameters (F : Type*) [Field F] [Fintype F] :
    Nat.card ((p : RepeatParams F) × SlopeFiber (repeatWord p)) =
      (Fintype.card F-1)^3*(Fintype.card F-2)^2 +
      4*(Fintype.card F-1)^4*(Fintype.card F-2) := by
  classical
  rw [Nat.card_sigma]
  change (∑ p : {a : F // a ≠ 0} ⊕ (Fin 4 × ColourPair F),
    Nat.card (SlopeFiber (repeatWord p))) = _
  rw [Fintype.sum_sum_type]
  have ha (a : {a : F // a ≠ 0}) : Nat.card (SlopeFiber (repeatWord (Sum.inl a))) =
      ((Fintype.card F-1)*(Fintype.card F-2))^2 := card_altWordFiber a.val a.property
  have hp (p : Fin 4 × ColourPair F) : Nat.card (SlopeFiber (repeatWord (Sum.inr p))) =
      (Fintype.card F-1)^3 :=
    card_pairWordFiber p.1 p.2.val.1 p.2.val.2 p.2.property.1 p.2.property.2.1 p.2.property.2.2
  simp_rw [ha,hp]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,card_nonzero]
  rw [← Nat.card_eq_fintype_card (α := ColourPair F),card_colourPair]
  ring

theorem slope_data_card (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card (SlopeData F) = (q-1)^2 * (q-2) * (q^3 + 36*q - (7*q^2 + 54)) := by
  dsimp
  rw [← Nat.card_congr (slopeParametersEquiv (F := F))]
  change Nat.card (((x : InjectiveX F) × SlopeFiber x.val) ⊕
    ((p : RepeatParams F) × SlopeFiber (repeatWord p))) = _
  rw [Nat.card_sum,card_injective_parameters,card_repeated_parameters]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h := slope_count_polynomial (Fintype.card F) hq
  linear_combination h

end Heptagon
