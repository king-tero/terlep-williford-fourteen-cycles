import Heptagon.Exclusion

set_option autoImplicit false

namespace Heptagon
open SimpleGraph

def twGraph (F : Type*) [Field F] : SimpleGraph (TWPoint F ⊕ TWLine F) where
  Adj
    | .inl p, .inr l => Incident p l
    | .inr l, .inl p => Incident p l
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

variable {F : Type*} [Field F]

private theorem step (g : Fin 14 → TWPoint F ⊕ TWLine F)
    (hadj : ∀ i, (twGraph F).Adj (g i) (g (i+1)))
    (i : Fin 14) (p : TWPoint F) (hp : g i = .inl p) :
    ∃ (l : TWLine F) (q : TWPoint F), g (i+1) = .inr l ∧ g (i+2) = .inl q ∧
      (Incident p l ∧ Incident q l) := by
  have h := hadj i
  have h' := hadj (i+1)
  rw [hp] at h
  rw [add_assoc, show (1:Fin 14)+1 = 2 by decide] at h'
  cases hl : g (i+1) with
  | inl p' => rw [hl] at h; exact False.elim h
  | inr l =>
    rw [hl] at h h'
    cases hq : g (i+2) with
    | inl q => rw [hq] at h'; exact ⟨l,q,rfl,rfl,h,h'⟩
    | inr l' => rw [hq] at h'; exact False.elim h'

private theorem distinct {α β : Type*} {tag : α → β} {a b : α}
    {g : Fin 14 → β} {j k : Fin 14} (hg : Function.Injective g)
    (hj : g j = tag a) (hk : g k = tag b) (hjk : j ≠ k) : a ≠ b := by
  intro he
  apply hjk
  apply hg
  rw [hj,hk,he]

/-- The graph of the seven original equations contains no copy of C₁₄. -/
theorem cycle14_free (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (cycleGraph 14).Free (twGraph F) := by
  rintro ⟨f⟩
  have hed (i : Fin 14) : (twGraph F).Adj (f i) (f (i+1)) :=
    f.toHom.map_adj (by rw [cycleGraph_adj]; right; abel)
  obtain ⟨i,p0,hp⟩ : ∃ (i : Fin 14) (p : TWPoint F), f i = .inl p := by
    have h := hed 0
    rw [zero_add] at h
    cases h0 : f 0 with
    | inl p => exact ⟨0,p,h0⟩
    | inr l =>
      cases h1 : f 1 with
      | inl q => exact ⟨1,q,h1⟩
      | inr l' => rw [h0,h1] at h; exact False.elim h
  let g (j : Fin 14) := f (i+j)
  have inj : Function.Injective g := fun _ _ h => add_left_cancel (f.injective h)
  have hg (j : Fin 14) : (twGraph F).Adj (g j) (g (j+1)) := by
    simpa [g,add_assoc] using hed (i+j)
  have e0 : g 0 = .inl p0 := by simpa [g] using hp
  obtain ⟨l0,p1,e1,e2,I0⟩ := step g hg 0 p0 e0
  obtain ⟨l1,p2,e3,e4,I1⟩ := step g hg 2 p1 e2
  obtain ⟨l2,p3,e5,e6,I2⟩ := step g hg 4 p2 e4
  obtain ⟨l3,p4,e7,e8,I3⟩ := step g hg 6 p3 e6
  obtain ⟨l4,p5,e9,e10,I4⟩ := step g hg 8 p4 e8
  obtain ⟨l5,p6,e11,e12,I5⟩ := step g hg 10 p5 e10
  obtain ⟨l6,p7,e13,e14,I6⟩ := step g hg 12 p6 e12
  have ep : p7 = p0 := Sum.inl.inj (e14.symm.trans e0)
  subst p7
  apply no_fourteen_walk h2 h3 p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6
    ⟨I0,I1,I2,I3,I4,I5,I6⟩
  · exact ⟨distinct inj e0 e2 (by decide),
      distinct inj e2 e4 (by decide),
      distinct inj e4 e6 (by decide),
      distinct inj e6 e8 (by decide),
      distinct inj e8 e10 (by decide),
      distinct inj e10 e12 (by decide),
      distinct inj e12 e0 (by decide)⟩
  · exact ⟨distinct inj e1 e3 (by decide),
      distinct inj e3 e5 (by decide),
      distinct inj e5 e7 (by decide),
      distinct inj e7 e9 (by decide),
      distinct inj e9 e11 (by decide),
      distinct inj e11 e13 (by decide),
      distinct inj e13 e1 (by decide)⟩

end Heptagon
