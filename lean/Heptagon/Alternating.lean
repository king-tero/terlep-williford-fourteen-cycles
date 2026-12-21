import Heptagon.Cycle
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

set_option autoImplicit false

namespace Heptagon
open SimpleGraph
open Fin.NatCast

theorem even_of_tw_cycle {F : Type*} [Field F] {n : ℕ} (hn : 2 < n)
    (hc : (cycleGraph n).IsContained (twGraph F)) : Even n := by
  let c : (twGraph F).Coloring Bool := Coloring.mk
    (fun v => Sum.elim (fun _ => false) (fun _ => true) v) (by
      intro a b h
      cases a <;> cases b <;> simp_all [twGraph])
  obtain ⟨v, p, _, hp⟩ := (cycleGraph_isContained_iff hn).mp hc
  rw [← hp]
  exact (c.even_length_iff_congr p).mpr Iff.rfl

private def evenIndex {n : ℕ} (i : Fin n) : Fin (n*2) :=
  ⟨2*i.val, by omega⟩

private lemma evenIndex_injective {n : ℕ} : Function.Injective (@evenIndex n) := by
  intro i j h
  have := congrArg Fin.val h
  apply Fin.ext
  dsimp [evenIndex] at this
  omega

private lemma evenIndex_succ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    evenIndex (i+1) = evenIndex i + 2 := by
  apply Fin.ext
  simp only [evenIndex, Fin.val_add, Fin.coe_ofNat_eq_mod]
  have hi := i.isLt
  have hpos : 0 < n := NeZero.pos n
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % (n*2) = 2 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 2*i.val+2 < n*2 by omega)]
    omega
  · have he : i.val + 1 = n := by omega
    have he' : 2*i.val+2 = n*2 := by omega
    rw [he, Nat.mod_self, he', Nat.mod_self]

lemma array_of_cycle {F : Type*} [Field F] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hc : (cycleGraph (n*2)).IsContained (twGraph F)) :
    ∃ (P : Fin n → TWPoint F) (K : Fin n → TWLine F),
      Function.Injective P ∧ Function.Injective K ∧
      ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1)) := by
  classical
  obtain ⟨f⟩ := hc
  have hed (i : Fin (n*2)) : (twGraph F).Adj (f i) (f (i+1)) :=
    f.toHom.map_adj (by
      rw [cycleGraph_adj'];
      right
      rw [add_sub_cancel_left, Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega))
  obtain ⟨i,l0,hl⟩ : ∃ (i : Fin (n*2)) (l : TWLine F), f i = .inr l := by
    have h := hed 0
    rw [zero_add] at h
    cases h0 : f 0 with
    | inr l => exact ⟨0,l,h0⟩
    | inl p =>
      cases h1 : f 1 with
      | inr l => exact ⟨1,l,h1⟩
      | inl q => rw [h0,h1] at h; exact False.elim h
  let g (j : Fin (n*2)) := f (i+j)
  have inj : Function.Injective g := fun _ _ h => add_left_cancel (f.injective h)
  have hg (j : Fin (n*2)) : (twGraph F).Adj (g j) (g (j+1)) := by
    simpa [g,add_assoc] using hed (i+j)
  have alt (k : ℕ) : ∃ l : TWLine F, g ((↑(2*k) : Fin (n*2))) = .inr l := by
    induction k with
    | zero => exact ⟨l0, by simpa [g] using hl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      have h := hg ((↑(2*k) : Fin (n*2)))
      rw [hl] at h
      cases hp : g ((↑(2*k) : Fin (n*2))+1) with
      | inr l' => rw [hp] at h; exact False.elim h
      | inl p =>
        have h' := hg ((↑(2*k) : Fin (n*2))+1)
        rw [hp] at h'
        have eq : (↑(2*(k+1)) : Fin (n*2)) = (↑(2*k) : Fin (n*2))+1+1 := by
          rw [show 2*(k+1) = 2*k+1+1 by omega]
          push_cast
          rfl
        rw [eq]
        cases hq : g ((↑(2*k) : Fin (n*2))+1+1) with
        | inl q => rw [hq] at h'; exact False.elim h'
        | inr l' => exact ⟨l',rfl⟩
  have lines (j : Fin n) : ∃ l : TWLine F, g (evenIndex j) = .inr l := by
    have he : (↑(2*j.val) : Fin (n*2)) = evenIndex j :=
      Fin.natCast_eq_mk (by omega)
    simpa only [he] using alt j.val
  choose K hK using lines
  have points (j : Fin n) : ∃ p : TWPoint F, g (evenIndex j+1) = .inl p := by
    have h := hg (evenIndex j)
    rw [hK] at h
    cases hp : g (evenIndex j+1) with
    | inl p => exact ⟨p,rfl⟩
    | inr l => rw [hp] at h; exact False.elim h
  choose P hP using points
  refine ⟨P,K,?_,?_,?_⟩
  · intro a b h
    apply evenIndex_injective
    apply add_right_cancel (b := (1 : Fin (n*2)))
    apply inj
    rw [hP,hP,h]
  · intro a b h
    apply evenIndex_injective
    apply inj
    rw [hK,hK,h]
  · intro j
    constructor
    · have h := hg (evenIndex j)
      rw [hK,hP] at h
      exact h
    · have h := hg (evenIndex j+1)
      rw [hP] at h
      rw [add_assoc, show (1 : Fin (n*2))+1 = 2 by norm_num,
        ← evenIndex_succ hn, hK] at h
      exact h
end Heptagon
