import Heptagon.RootLift
import Heptagon.RootCopies
import Heptagon.OddShape
import Heptagon.EvenShape
import Heptagon.OddCount
import Heptagon.EvenCount
import Heptagon.Unrooted

set_option autoImplicit false

namespace Heptagon

/-- The polynomial giving the number of unoriented twelve-cycles through an edge. -/
def twelveNumber (p : ℕ) (q : ℤ) : ℤ :=
  (q - 1)^2 * (if p = 2 then (q - 2) * (q^3 - 7*q^2 + 36*q - 54)
    else if p = 3 then 2*q^2 - 11*q + 18 else q^2 - 7*q + 16)

private def twelveNat (p q : ℕ) : ℕ :=
  if p = 2 then (q-1)^2 * (q-2) * (q^3 + 36*q - (7*q^2 + 54))
  else (q-1)^2 * (if p = 3 then 2*q^2 + 18 - 11*q else q^2 + 16 - 7*q)

private lemma cast_twelveNat (p q : ℕ) (hq : 2 ≤ q) :
    (twelveNat p q : ℤ) = twelveNumber p q := by
  rcases hq.eq_or_lt with h | h
  · subst q
    unfold twelveNat twelveNumber
    split_ifs <;> norm_num
  have a : 7*q ≤ q^2 + 16 := by nlinarith [sq_nonneg ((2:ℤ)*q-7)]
  have b : 11*q ≤ 2*q^2 + 18 := by nlinarith [sq_nonneg ((4:ℤ)*q-11)]
  have c : 7*q^2 + 54 ≤ q^3 + 36*q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q by omega)
    ring_nf
    omega
  have h1 : 1 ≤ q := by omega
  unfold twelveNat twelveNumber
  split_ifs <;> push_cast [Nat.cast_sub h1, Nat.cast_sub hq, Nat.cast_sub a,
    Nat.cast_sub b, Nat.cast_sub c] <;> ring

variable {F : Type*} [Field F] [Fintype F]

private theorem twelve_at (p : TWPoint F) (l : TWLine F) (hp : Incident p l) :
    Nat.card (RootTwelve p l) = twelveNat (ringChar F) (Fintype.card F) := by
  have hz : Incident (zeroPoint F) (zeroLine F) := by
    constructor <;> simp [zeroPoint, zeroLine]
  obtain ⟨e⟩ := root_twelve_equiv p (zeroPoint F) l (zeroLine F) hp hz
  obtain ⟨r⟩ := root_hex_equiv F
  rw [Nat.card_congr e, Nat.card_congr r]
  have hc : (2 : F) = 0 ↔ ringChar F = 2 := by
    simpa using prime_cast_zero_iff_char (F := F) 2 Nat.prime_two
  unfold twelveNat
  split
  · next h =>
      obtain ⟨s⟩ := even_hex_equiv F (hc.mpr h)
      rw [Nat.card_congr s]
      exact slope_data_card F
  · next h =>
      have h2 := mt hc.mp h
      obtain ⟨s⟩ := odd_hex_equiv F h2
      rw [Nat.card_congr s]
      exact odd_data_card F h2

/-- A prescribed traversal of the first edge fixes both base point and orientation. -/
theorem twelve_per_edge (p : TWPoint F) (l : TWLine F) (hp : Incident p l) :
    (Nat.card (RootCopies p l) : ℤ) = twelveNumber (ringChar F) (Fintype.card F) := by
  obtain ⟨e⟩ := root_copy_equiv p l
  rw [← Nat.card_congr e, twelve_at p l hp, cast_twelveNat _ _ Fintype.one_lt_card]

/-- Unrooted cycles are distinct edge sets. Each is counted once at each of its twelve edges. -/
theorem twelve_total (F : Type*) [Field F] [Fintype F] :
    12 * (Nat.card (TwelveSupports F) : ℤ) =
      (Fintype.card F : ℤ)^9 * twelveNumber (ringChar F) (Fintype.card F) := by
  rw [← cast_twelveNat _ _ Fintype.one_lt_card]
  exact_mod_cast twelve_double_count (F := F) _ (twelve_at (F := F))

end Heptagon
