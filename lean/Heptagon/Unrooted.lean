import Heptagon.Flags
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]
def arraySupport (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F) :
    Set (TWPoint F × TWLine F) :=
  {e | ∃ i, e = (P i, L i) ∨ e = (P (i+1), L i)}
def twelveSupport (p : TWPoint F) (l : TWLine F) (z : RootTwelve p l) :
    Set (TWPoint F × TWLine F) := arraySupport z.val.1 z.val.2
def TwelveSupports (F : Type*) [Field F] :=
  {S : Set (TWPoint F × TWLine F) // ∃ (p : TWPoint F) (l : TWLine F)
    (z : RootTwelve p l), S = twelveSupport p l z}
private lemma next_ne (i : Fin 6) : i ≠ i+1 := by fin_cases i <;> decide
omit [Field F] in
private lemma on_line (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (hl : Function.Injective L) (p : TWPoint F) (i : Fin 6) :
    (p,L i) ∈ arraySupport P L ↔ p = P i ∨ p = P (i+1) := by
  constructor
  · rintro ⟨j,h|h⟩
    · have hj : i = j := hl (congrArg Prod.snd h)
      subst j
      exact Or.inl (congrArg Prod.fst h)
    · have hj : i = j := hl (congrArg Prod.snd h)
      subst j
      exact Or.inr (congrArg Prod.fst h)
  · rintro (h|h)
    · exact ⟨i, Or.inl (by rw [h])⟩
    · exact ⟨i, Or.inr (by rw [h])⟩
omit [Field F] in
private lemma on_point (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (hp : Function.Injective P) (l : TWLine F) (i : Fin 6) :
    (P i,l) ∈ arraySupport P L ↔ l = L i ∨ l = L (i-1) := by
  constructor
  · rintro ⟨j,h|h⟩
    · have hj : i = j := hp (congrArg Prod.fst h)
      subst j
      exact Or.inl (congrArg Prod.snd h)
    · have hj : i = j+1 := hp (congrArg Prod.fst h)
      have hj' : j = i-1 := by rw [hj]; abel
      exact Or.inr ((congrArg Prod.snd h).trans (congrArg L hj'))
  · rintro (h|h)
    · exact ⟨i, Or.inl (by rw [h])⟩
    · refine ⟨i-1, Or.inr ?_⟩
      simp [h]
private lemma support_unique (p : TWPoint F) (l : TWLine F)
    (z w : RootTwelve p l) (hs : twelveSupport p l z = twelveSupport p l w) : z = w := by
  rcases z with ⟨⟨P,L⟩,hp0,hl0,hp,hl,hi⟩
  rcases w with ⟨⟨Q,M⟩,hq0,hm0,hq,hm,hj⟩
  change arraySupport P L = arraySupport Q M at hs
  have step (i : Fin 6) (ep : P i = Q i) (el : L i = M i) :
      P (i+1) = Q (i+1) ∧ L (i+1) = M (i+1) := by
    have hpnext : P (i+1) = Q (i+1) := by
      have hmem : (P (i+1),M i) ∈ arraySupport Q M := by
        rw [← hs, ← el]
        exact ⟨i, Or.inr rfl⟩
      rcases (on_line Q M hm _ i).mp hmem with he|he
      · exact False.elim ((next_ne i) (hp (ep.trans he.symm)))
      · exact he
    refine ⟨hpnext, ?_⟩
    have hmem : (Q (i+1), L (i+1)) ∈ arraySupport Q M := by
      rw [← hs, ← hpnext]
      exact ⟨i+1, Or.inl rfl⟩
    rcases (on_point Q M hq _ (i+1)).mp hmem with he|he
    · exact he
    · have he' : L (i+1) = L i := by simpa [← el] using he
      exact False.elim ((next_ne i) (hl he').symm)
  have h0 : P 0 = Q 0 ∧ L 0 = M 0 := ⟨hp0.trans hq0.symm,hl0.trans hm0.symm⟩
  have h1 := step 0 h0.1 h0.2
  have h2 := step 1 h1.1 h1.2
  have h3 := step 2 h2.1 h2.2
  have h4 := step 3 h3.1 h3.2
  have h5 := step 4 h4.1 h4.2
  apply Subtype.ext
  apply Prod.ext
  · funext i; fin_cases i <;> simp_all
  · funext i; fin_cases i <;> simp_all

omit [Field F] in
private lemma support_rotate (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (i : Fin 6) : arraySupport (fun j => P (i+j)) (fun j => L (i+j)) = arraySupport P L := by
  ext e
  constructor
  · rintro ⟨j,h|h⟩
    · exact ⟨i+j, Or.inl h⟩
    · exact ⟨i+j, Or.inr (by simpa [add_assoc] using h)⟩
  · rintro ⟨j,h|h⟩
    · exact ⟨j-i, Or.inl (by simpa using h)⟩
    · exact ⟨j-i, Or.inr (by simpa [← add_assoc] using h)⟩

omit [Field F] in
private lemma support_reverse (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (i : Fin 6) : arraySupport (fun j => P (i+1-j)) (fun j => L (i-j)) = arraySupport P L := by
  ext e
  constructor
  · rintro ⟨j,h|h⟩
    · refine ⟨i-j, Or.inr ?_⟩
      convert h using 1; congr 2; abel
    · refine ⟨i-j, Or.inl ?_⟩
      convert h using 1; congr 2; abel
  · rintro ⟨j,h|h⟩
    · refine ⟨i-j, Or.inr ?_⟩
      convert h using 1; congr 2 <;> abel_nf
    · refine ⟨i-j, Or.inl ?_⟩
      convert h using 1; congr 2 <;> abel_nf

private lemma root_at (p : TWPoint F) (l : TWLine F) (z : RootTwelve p l)
    (e : TWPoint F × TWLine F) (he : e ∈ twelveSupport p l z) :
    ∃ w : RootTwelve e.1 e.2, twelveSupport e.1 e.2 w = twelveSupport p l z := by
  rcases z with ⟨⟨P,L⟩,hp0,hl0,hp,hl,hi⟩
  rcases he with ⟨i,he|he⟩
  · subst e
    let w : RootTwelve (P i) (L i) :=
      ⟨(fun j => P (i+j), fun j => L (i+j)), by
        refine ⟨by simp,by simp,?_,?_,?_⟩
        · exact hp.comp (add_right_injective i)
        · exact hl.comp (add_right_injective i)
        · intro j; simpa [add_assoc] using hi (i+j)⟩
    exact ⟨w, support_rotate P L i⟩
  · subst e
    let w : RootTwelve (P (i+1)) (L i) :=
      ⟨(fun j => P (i+1-j), fun j => L (i-j)), by
        refine ⟨by simp,by simp,?_,?_,?_⟩
        · exact hp.comp (fun _ _ h => sub_right_injective h)
        · exact hl.comp (fun _ _ h => sub_right_injective h)
        · intro j
          constructor
          · convert (hi (i-j)).2 using 1; abel_nf
          · convert (hi (i-j)).1 using 1; abel_nf⟩
    exact ⟨w, support_reverse P L i⟩

private lemma support_card (p : TWPoint F) (l : TWLine F) (z : RootTwelve p l) :
    Nat.card {e // e ∈ twelveSupport p l z} = 12 := by
  rcases z with ⟨⟨P,L⟩,hp0,hl0,hp,hl,hi⟩
  let f : Fin 6 × Bool → {e // e ∈ arraySupport P L} := fun a =>
    ⟨(if a.2 then P (a.1+1) else P a.1, L a.1), by
      cases a.2
      · exact ⟨a.1, Or.inl rfl⟩
      · exact ⟨a.1, Or.inr rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have hij : i = j := hl (congrArg (fun e => e.val.2) h)
    subst j
    have he := congrArg (fun e => e.val.1) h
    cases b <;> cases c
    · rfl
    · exact False.elim ((next_ne i) (hp he))
    · exact False.elim ((next_ne i) (hp he).symm)
    · rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨e,i,h|h⟩
    · exact ⟨(i,false),Subtype.ext h.symm⟩
    · exact ⟨(i,true),Subtype.ext h.symm⟩
  change Nat.card {e // e ∈ arraySupport P L} = 12
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)]
  simp [Nat.card_eq_fintype_card]

private abbrev RootFlags (F : Type*) [Field F] :=
  Σ e : {e : TWPoint F × TWLine F // Incident e.1 e.2}, RootTwelve e.val.1 e.val.2
private abbrev SupportFlags (F : Type*) [Field F] :=
  Σ S : TwelveSupports F, {e // e ∈ S.val}
private def rootToSupport : RootFlags F → SupportFlags F := fun ⟨e,z⟩ =>
  ⟨⟨twelveSupport e.val.1 e.val.2 z, ⟨e.val.1,e.val.2,z,rfl⟩⟩,
    ⟨e.val, ⟨0,Or.inl (Prod.ext z.prop.1.symm z.prop.2.1.symm)⟩⟩⟩
private lemma rootToSupport_bijective : Function.Bijective (rootToSupport (F := F)) := by
  constructor
  · rintro ⟨e,z⟩ ⟨e',w⟩ h
    have he : e = e' := Subtype.ext (congrArg (fun x : SupportFlags F => x.2.val) h)
    subst e'
    have hs : twelveSupport e.val.1 e.val.2 z = twelveSupport e.val.1 e.val.2 w :=
      congrArg (fun x : SupportFlags F => x.1.val) h
    have hz := support_unique _ _ z w hs
    subst w
    rfl
  · rintro ⟨⟨S,p,l,z,hs⟩,e,he⟩
    obtain ⟨w,hw⟩ := root_at p l z e (by simpa [hs] using he)
    have hi : Incident e.1 e.2 := by
      have h := (w.prop.2.2.2.2 0).1
      simpa only [w.prop.1,w.prop.2.1] using h
    refine ⟨⟨⟨e,hi⟩,w⟩, ?_⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact hw.trans hs.symm
    · apply (Subtype.heq_iff_coe_eq ?_).mpr
      · rfl
      · intro x
        change x ∈ twelveSupport e.1 e.2 w ↔ x ∈ S
        rw [hw,← hs]

/-- Count each unoriented twelve-cycle once for each of its twelve edges. -/
theorem twelve_double_count [Fintype F] (N : ℕ)
    (h : ∀ (p : TWPoint F) (l : TWLine F), Incident p l → Nat.card (RootTwelve p l) = N) :
    12 * Nat.card (TwelveSupports F) = (Fintype.card F)^9 * N := by
  classical
  have : Finite (TwelveSupports F) := by unfold TwelveSupports; infer_instance
  let : Fintype (TwelveSupports F) := Fintype.ofFinite _
  let : Fintype {e : TWPoint F × TWLine F // Incident e.1 e.2} := Fintype.ofFinite _
  have hc (S : TwelveSupports F) : Nat.card {e // e ∈ S.val} = 12 := by
    obtain ⟨p,l,z,hs⟩ := S.prop
    rw [hs]
    exact support_card p l z
  calc
    12 * Nat.card (TwelveSupports F) = Nat.card (SupportFlags F) := by
      rw [Nat.card_sigma]
      simp [hc,Nat.card_eq_fintype_card,Nat.mul_comm]
    _ = Nat.card (RootFlags F) :=
      (Nat.card_congr (Equiv.ofBijective rootToSupport rootToSupport_bijective)).symm
    _ = (Fintype.card F)^9 * N := by
      rw [Nat.card_sigma]
      calc
        _ = ∑ _e : {e : TWPoint F × TWLine F // Incident e.1 e.2}, N := by
          apply Finset.sum_congr rfl
          intro e _
          exact h e.val.1 e.val.2 e.property
        _ = _ := by simp [← Nat.card_eq_fintype_card, incident_card]
end Heptagon
