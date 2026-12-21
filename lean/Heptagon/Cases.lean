import Heptagon.Abscissae
import Heptagon.Vertical
import Heptagon.Repeated

set_option autoImplicit false

namespace Heptagon

variable {F : Type*} [Field F]

/-- Every possible equality at a repeated abscissa with the first triangle fixed. -/
theorem impossible_of_zero_scale (u z d v r s t w : F)
    (hp : Proper (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (hm : SixMoments (0,0) (1,0) (0,1) (u,r) (z,s) (d,t) (v,w))
    (h2 : (2 : F) ≠ 0) (he : scale u z d v = 0) : False := by
  obtain ⟨h,hu,hz,hd,hv⟩ := zero_scale u z d v r s t w hp hm he
  by_cases hu1 : u = 1
  · subst u
    have hd' : d = 0 ∨ d = 1 := by simpa using hd
    by_cases hv1 : v = 1
    · subst v
      have hz' : z = 0 ∨ z = 1 := by simpa using hz
      rcases hz' with rfl|rfl <;> rcases hd' with rfl|rfl
      · exact vertical0101001 r s t w hp hm
      · exact vertical0101011 r s t w hp hm
      · exact vertical0101101 r s t w hp hm
      · exact hp.2.2.2.2.1 (by simp [turn,cross])
    have hvz := (hv.resolve_left hv1).resolve_right hv1
    subst v
    by_cases hz0 : z = 0
    · subst z
      rcases hd' with rfl|rfl
      · exact hp.2.2.2.2.2.1 (by simp [turn,cross])
      · exact vertical0101010 r s t w hp hm
    rcases hd' with rfl|rfl
    · exact repeated0101202 z r s t w h2 hz0 hv1 hp hm
    · exact repeated0101212 z r s t w h2 hz0 hv1 hp hm
  by_cases hv1 : v = 1
  · subst v
    have hud := (hu.resolve_left hu1).resolve_right hu1
    subst d
    have hz' : z = 0 ∨ z = 1 := by simpa using hz
    by_cases hu0 : u = 0
    · subst u
      rcases hz' with rfl|rfl
      · exact hp.2.2.2.1 (by simp [turn,cross])
      · exact vertical0100101 r s t w hp hm
    rcases hz' with rfl|rfl
    · exact repeated0102021 u r s t w h2 hu0 hu1 hp hm
    · exact repeated0102121 u r s t w h2 hu0 hu1 hp hm
  by_cases hz1 : z = 1
  · subst z
    have hvu := (hv.resolve_left hv1).resolve_left hv1
    subst v
    by_cases hu0 : u = 0
    · subst u
      rcases hd with rfl|rfl|rfl
      · exact hp.2.2.2.2.2.2 (by simp [turn,cross])
      · exact vertical0100110 r s t w hp hm
      · exact hp.2.2.2.2.2.2 (by simp [turn,cross])
    rcases hd with rfl|rfl|rfl
    · exact repeated0102102 _ r s t w h2 hu0 hu1 hp hm
    · exact vertical0102112 _ r s t w hu0 hu1 hp hm
    · exact vertical0102122 _ r s t w hu0 hu1 hp hm
  have hd1 := ((h.resolve_left hu1).resolve_left hz1).resolve_right hv1
  subst d
  have huv := (hu.resolve_left hu1).resolve_left hu1
  subst v
  by_cases hu0 : u = 0
  · subst u
    rcases hz with rfl|rfl|rfl
    · exact hp.2.2.2.1 (by simp [turn,cross])
    · exact (hz1 rfl).elim
    · exact hp.2.2.2.1 (by simp [turn,cross])
  rcases hz with rfl|rfl|rfl
  · exact repeated0102012 _ r s t w h2 hu0 hu1 hp hm
  · exact (hz1 rfl).elim
  · exact vertical0102212 _ r s t w hu0 hu1 hp hm

end Heptagon
