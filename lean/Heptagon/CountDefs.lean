import Heptagon.Girth
import Heptagon.Edge
import Heptagon.Hexagon

set_option autoImplicit false

/-!
An unoriented cycle through an edge has a unique traversal starting
along that edge from point to line. We count these traversals. The
auxiliary parameter spaces describe the plane hexagons at the zero edge.
-/

namespace Heptagon

variable {F : Type*} [Field F]

def zeroPoint (F : Type*) [Field F] : TWPoint F := ⟨0,0,0,0,0,0,0,0⟩
def zeroLine (F : Type*) [Field F] : TWLine F := ⟨0,0,0,0,0,0,0,0⟩

/-- Points and outgoing lines of an edge-rooted simple twelve-cycle. -/
def RootTwelve (p : TWPoint F) (l : TWLine F) :=
  {z : (Fin 6 → TWPoint F) × (Fin 6 → TWLine F) //
   z.1 0 = p ∧ z.2 0 = l ∧ Function.Injective z.1 ∧ Function.Injective z.2 ∧
   ∀ i, Incident (z.1 i) (z.2 i) ∧ Incident (z.1 (i+1)) (z.2 i)}

def HexTest (P : Fin 6 → F × F) : Prop :=
  P 0 = (0,0) ∧ (P 1).2 = 0 ∧ (∀ i, (P i).1 ≠ (P (i+1)).1) ∧
  HexProper (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) ∧
  hexA (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0 ∧
  hexB (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0 ∧
  hexC (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0 ∧
  2 * hexE (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0 ∧
  2 * hexG (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0 ∧
  6 * hexH (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) = 0

abbrev RootHex (F : Type*) [Field F] := {P : Fin 6 → F × F // HexTest P}

/-- The six possible obstructions to a nonvertical side in the rank-zero case. -/
def SideOK (u v h : F) : Prop :=
  u ≠ 0 ∧ u ≠ v ∧ u ≠ (h+1)*v ∧ u ≠ (2*h)*v ∧
  u ≠ (2*h-1)*v ∧ u ≠ (h-1)*v

def OddOK (u w h v r : F) : Prop :=
  u ≠ 0 ∧ w ≠ 0 ∧ h ≠ 0 ∧ h ≠ 1 ∧ r ≠ 0 ∧
  ((r = -h ∧ SideOK u v h) ∨ ((3:F) = 0 ∧ v = 0))

abbrev OddData (F : Type*) [Field F] :=
  {z : F × F × F × F × F // OddOK z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2}

def SlopeOK (x b : Fin 6 → F) : Prop :=
  x 0 = 0 ∧ (∀ i, x i ≠ x (i+1)) ∧ (∀ i, b i ≠ 0) ∧
  ∀ j : ℕ, j ≤ 4 → ∑ i, b i * x i ^ j = 0

abbrev SlopeData (F : Type*) [Field F] :=
  {z : (Fin 6 → F) × (Fin 6 → F) // SlopeOK z.1 z.2}

end Heptagon
