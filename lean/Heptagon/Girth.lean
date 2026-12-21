import Heptagon.Alternating
import Heptagon.Short
import Heptagon.ShortWitness

set_option autoImplicit false

namespace Heptagon
open SimpleGraph

/-- The girth of the graph defined by the seven incidence equations, over any field. -/
theorem tw_girth (F : Type*) [Field F] :
    (twGraph F).girth = if ringChar F = 2 then 8 else 12 := by
  have hc : (2 : F) = 0 ↔ ringChar F = 2 := by
    simpa using prime_cast_zero_iff_char (F := F) 2 Nat.prime_two
  let k : ℕ := if ringChar F = 2 then 8 else 12
  have hk : 2 < k := by unfold k; split <;> decide
  have hw : (cycleGraph k).IsContained (twGraph F) := by
    by_cases h : ringChar F = 2
    · have hk8 : k = 8 := by simp [k, h]
      exact hk8.symm ▸ cycle8_of_two (hc.mpr h)
    · have hk12 : k = 12 := by simp [k, h]
      exact hk12.symm ▸ cycle12_of_odd (hc.not.mpr h)
  obtain ⟨v, w, hwc, hwk⟩ := (cycleGraph_isContained_iff hk).mp hw
  refine le_antisymm (hwk ▸ hwc.girth_le_length : (twGraph F).girth ≤ k) ?_
  have hcy : ¬ (twGraph F).IsAcyclic := fun h => h w hwc
  obtain ⟨a, p, hp, hg⟩ := exists_girth_eq_length.mpr hcy
  rw [hg]
  change k ≤ p.length
  have h3 : 2 < p.length := hp.three_le_length
  have hcopy := (cycleGraph_isContained_iff (G := twGraph F) h3).mpr ⟨a, p, hp, rfl⟩
  obtain ⟨n, hn⟩ := even_of_tw_cycle h3 hcopy
  by_contra hlt
  have hsmall : 2 ≤ n := by omega
  have hbound : n ≤ 5 := by unfold k at hlt; split at hlt <;> omega
  have hchar : n = 4 → (2 : F) ≠ 0 := by
    intro hn4 hzero
    have hk8 : k = 8 := by simp [k, hc.mp hzero]
    omega
  let : NeZero n := ⟨by omega⟩
  rw [show p.length = n * 2 by omega] at hcopy
  obtain ⟨P,K,hP,hK,hi⟩ := array_of_cycle hsmall hcopy
  exact no_short_array hsmall hbound hchar P K hP hK hi

end Heptagon
