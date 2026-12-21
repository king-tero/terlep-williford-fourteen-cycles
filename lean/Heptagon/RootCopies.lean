import Heptagon.Flags
set_option autoImplicit false
namespace Heptagon
open SimpleGraph
abbrev RootCopies {F : Type*} [Field F] (p : TWPoint F) (l : TWLine F) :=
  {f : Fin 12 → TWPoint F ⊕ TWLine F // f 0 = .inl p ∧ f 1 = .inr l ∧
    Function.Injective f ∧ ∀ i j, (cycleGraph 12).Adj i j → (twGraph F).Adj (f i) (f j)}
private def interleave {A B : Type*} (P : Fin 6 → A) (K : Fin 6 → B) :
    Fin 12 → A ⊕ B := ![.inl (P 0),.inr (K 0),.inl (P 1),.inr (K 1),
      .inl (P 2),.inr (K 2),.inl (P 3),.inr (K 3),.inl (P 4),.inr (K 4),
      .inl (P 5),.inr (K 5)]
private def ei (i : Fin 6) : Fin 12 := ⟨2*i.val,by omega⟩
private lemma interleave_even {A B : Type*} (P : Fin 6 → A) (K : Fin 6 → B) (i : Fin 6) :
    interleave P K (ei i) = .inl (P i) := by fin_cases i <;> rfl
private lemma interleave_odd {A B : Type*} (P : Fin 6 → A) (K : Fin 6 → B) (i : Fin 6) :
    interleave P K (ei i+1) = .inr (K i) := by fin_cases i <;> rfl
private lemma interleave_inj {A B : Type*} (P : Fin 6 → A) (K : Fin 6 → B)
    (hp : Function.Injective P) (hk : Function.Injective K) : Function.Injective (interleave P K) := by
  intro a b h
  have rep (a : Fin 12) : ∃ i : Fin 6, a = ei i ∨ a = ei i+1 := by
    fin_cases a <;> decide
  obtain ⟨i,hi|hi⟩ := rep a <;> obtain ⟨j,hj|hj⟩ := rep b
  · rw [hi,hj,interleave_even,interleave_even] at h
    rw [hi,hj,hp (Sum.inl.inj h)]
  · rw [hi,hj,interleave_even,interleave_odd] at h
    cases h
  · rw [hi,hj,interleave_odd,interleave_even] at h
    cases h
  · rw [hi,hj,interleave_odd,interleave_odd] at h
    rw [hi,hj,hk (Sum.inr.inj h)]
private def toCopy {F : Type*} [Field F] {p : TWPoint F} {l : TWLine F}
    (z : RootTwelve p l) : RootCopies p l := by
  refine ⟨interleave z.val.1 z.val.2, ?_, ?_, interleave_inj _ _ z.property.2.2.1 z.property.2.2.2.1, ?_⟩
  · simpa only [interleave, Matrix.cons_val_zero] using congrArg Sum.inl z.property.1
  · change Sum.inr (z.val.2 0) = _
    exact congrArg Sum.inr z.property.2.1
  · intro i j h
    have h0 := z.property.2.2.2.2 0; have h1 := z.property.2.2.2.2 1
    have h2 := z.property.2.2.2.2 2; have h3 := z.property.2.2.2.2 3
    have h4 := z.property.2.2.2.2 4; have h5 := z.property.2.2.2.2 5
    norm_num at h0 h1 h2 h3 h4 h5
    have hed (k : Fin 12) : (twGraph F).Adj
        (interleave z.val.1 z.val.2 k) (interleave z.val.1 z.val.2 (k+1)) := by
      fin_cases k
      · simpa [interleave,twGraph] using h0.1
      · simpa [interleave,twGraph] using h0.2
      · simpa [interleave,twGraph] using h1.1
      · simpa [interleave,twGraph] using h1.2
      · simpa [interleave,twGraph] using h2.1
      · simpa [interleave,twGraph] using h2.2
      · simpa [interleave,twGraph] using h3.1
      · simpa [interleave,twGraph] using h3.2
      · simpa [interleave,twGraph] using h4.1
      · simpa [interleave,twGraph] using h4.2
      · simpa [interleave,twGraph] using h5.1
      · simpa [interleave,twGraph] using h5.2
    rcases cycleGraph_adj.mp h with h|h
    · have hij : i = j+1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      rw [hij]
      exact (hed j).symm
    · have hij : j = i+1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      rw [hij]
      exact hed i
private lemma toCopy_injective {F : Type*} [Field F] {p : TWPoint F} {l : TWLine F} :
    Function.Injective (@toCopy F _ p l) := by
  intro a b h
  have hh := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact Sum.inl.inj ((interleave_even _ _ i).symm.trans
      ((congrFun hh (ei i)).trans (interleave_even _ _ i)))
  · funext i
    exact Sum.inr.inj ((interleave_odd _ _ i).symm.trans
      ((congrFun hh (ei i+1)).trans (interleave_odd _ _ i)))
private lemma step12 {F : Type*} [Field F] (f : Fin 12 → TWPoint F ⊕ TWLine F)
    (he : ∀ i, (twGraph F).Adj (f i) (f (i+1)))
    (i : Fin 12) (p : TWPoint F) (hp : f i = .inl p) :
    ∃ (l : TWLine F) (q : TWPoint F), f (i+1) = .inr l ∧ f (i+2) = .inl q := by
  have h := he i
  rw [hp] at h
  cases hl : f (i+1) with
  | inl p' => rw [hl] at h; exact False.elim h
  | inr l =>
    have h' := he (i+1)
    rw [hl,add_assoc,show (1:Fin 12)+1=2 by decide] at h'
    cases hq : f (i+2) with
    | inl q => exact ⟨l,q,rfl,rfl⟩
    | inr l' => rw [hq] at h'; exact False.elim h'
private lemma ei_injective : Function.Injective ei := by
  intro i j h
  have := congrArg Fin.val h
  apply Fin.ext
  dsimp [ei] at this
  omega
private lemma toCopy_surjective {F : Type*} [Field F] {p : TWPoint F} {l : TWLine F} :
    Function.Surjective (@toCopy F _ p l) := by
  intro f
  have he (i : Fin 12) : (twGraph F).Adj (f.val i) (f.val (i+1)) :=
    f.property.2.2.2 i (i+1) (by rw [cycleGraph_adj]; right; abel)
  obtain ⟨l0,p1,e1,e2⟩ := step12 f.val he 0 p f.property.1
  obtain ⟨l1,p2,e3,e4⟩ := step12 f.val he 2 p1 e2
  obtain ⟨l2,p3,e5,e6⟩ := step12 f.val he 4 p2 e4
  obtain ⟨l3,p4,e7,e8⟩ := step12 f.val he 6 p3 e6
  obtain ⟨l4,p5,e9,e10⟩ := step12 f.val he 8 p4 e8
  obtain ⟨l5,p6,e11,_⟩ := step12 f.val he 10 p5 e10
  have el : l0 = l := Sum.inr.inj (e1.symm.trans f.property.2.1)
  subst l0
  let P : Fin 6 → TWPoint F := ![p,p1,p2,p3,p4,p5]
  let K : Fin 6 → TWLine F := ![l,l1,l2,l3,l4,l5]
  have hf : interleave P K = f.val := by
    funext j
    fin_cases j <;>
      first | exact f.property.1.symm | exact e1.symm | exact e2.symm | exact e3.symm |
        exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm | exact e8.symm |
        exact e9.symm | exact e10.symm | exact e11.symm
  have hP : Function.Injective P := by
    intro i j h
    apply ei_injective
    apply f.property.2.2.1
    rw [← hf,interleave_even,interleave_even,h]
  have hK : Function.Injective K := by
    intro i j h
    apply ei_injective
    apply add_right_cancel (b := (1:Fin 12))
    apply f.property.2.2.1
    rw [← hf,interleave_odd,interleave_odd,h]
  have hI (i : Fin 6) : Incident (P i) (K i) ∧ Incident (P (i+1)) (K i) := by
    constructor
    · have h := he (ei i)
      rw [← hf,interleave_even,interleave_odd] at h
      exact h
    · have h := he (ei i+1)
      have hie : ei i+1+1 = ei (i+1) := by fin_cases i <;> decide
      rw [hie,← hf,interleave_odd,interleave_even] at h
      exact h
  refine ⟨⟨(P,K),rfl,rfl,hP,hK,hI⟩,?_⟩
  exact Subtype.ext hf

theorem root_copy_equiv {F : Type*} [Field F] (p : TWPoint F) (l : TWLine F) :
    Nonempty (RootTwelve p l ≃ RootCopies p l) := by
  classical
  exact ⟨Equiv.ofBijective toCopy ⟨toCopy_injective,toCopy_surjective⟩⟩

private def moveCopies {F : Type*} [Field F] {p q : TWPoint F} {l m : TWLine F}
    (g : twGraph F ≃g twGraph F) (hp : g (.inl p) = .inl q) (hl : g (.inr l) = .inr m) :
    RootCopies p l ≃ RootCopies q m where
  toFun f := ⟨fun i => g (f.val i), by change g (f.val 0) = _; rw [f.property.1,hp], by change g (f.val 1) = _; rw [f.property.2.1,hl],
    g.injective.comp f.property.2.2.1, fun i j h => g.map_rel_iff.mpr (f.property.2.2.2 i j h)⟩
  invFun f := ⟨fun i => g.symm (f.val i), by change g.symm (f.val 0) = _; rw [f.property.1,← hp]; simp,
    by change g.symm (f.val 1) = _; rw [f.property.2.1,← hl]; simp,
    g.symm.injective.comp f.property.2.2.1, fun i j h => g.symm.map_rel_iff.mpr (f.property.2.2.2 i j h)⟩
  left_inv f := by apply Subtype.ext; funext i; exact g.symm_apply_apply _
  right_inv f := by apply Subtype.ext; funext i; exact g.apply_symm_apply _

theorem root_twelve_equiv {F : Type*} [Field F] (p q : TWPoint F) (l m : TWLine F)
    (hp : Incident p l) (hq : Incident q m) :
    Nonempty (RootTwelve p l ≃ RootTwelve q m) := by
  obtain ⟨a⟩ := root_copy_equiv p l
  obtain ⟨b⟩ := root_copy_equiv q m
  obtain ⟨g,hgp,hgl⟩ := tw_edge_transitive p q l m hp hq
  exact ⟨a.trans ((moveCopies g hgp hgl).trans b.symm)⟩
end Heptagon
