import Heptagon.SimpleTwelve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Heptagon
open Fin.NatCast
variable {F : Type*} [Field F]

lemma hex_cycle_potential (kernel : (F × F) → (F × F) → F)
    (potential : TWPoint F → F) (scale : F)
    (hedge : ∀ (p q : TWPoint F) (l : TWLine F), Incident p l → Incident q l →
      scale*kernel (plane p) (plane q)=potential q-potential p)
    (P : Fin 6 → TWPoint F) (L : Fin 6 → TWLine F)
    (inc : ∀ i, Incident (P i) (L i) ∧ Incident (P (i+1)) (L i)) :
    scale*hexSum kernel (plane (P 0)) (plane (P 1)) (plane (P 2))
      (plane (P 3)) (plane (P 4)) (plane (P 5))=0 := by
  have e0 := hedge _ _ _ (inc 0).1 (inc 0).2
  have e1 := hedge _ _ _ (inc 1).1 (inc 1).2
  have e2 := hedge _ _ _ (inc 2).1 (inc 2).2
  have e3 := hedge _ _ _ (inc 3).1 (inc 3).2
  have e4 := hedge _ _ _ (inc 4).1 (inc 4).2
  have e5 := hedge _ _ _ (inc 5).1 (inc 5).2
  norm_num at e0 e1 e2 e3 e4 e5
  change scale*kernel (plane (P 5)) (plane (P 0))=potential (P 0)-potential (P 5) at e5
  dsimp [hexSum]
  linear_combination e0+e1+e2+e3+e4+e5

lemma fin6_next_ne (i : Fin 6) : i ≠ i+1 := by fin_cases i <;> decide

lemma root_project_test (z : RootTwelve (zeroPoint F) (zeroLine F)) :
    HexTest (fun i => plane (z.val.1 i)) := by
  rcases z.property with ⟨h0,hL,hP,hI,inc⟩
  have hp (i : Fin 6) : z.val.1 i ≠ z.val.1 (i+1) :=
    fun h => fin6_next_ne i (hP h)
  have hl (i : Fin 6) : z.val.2 i ≠ z.val.2 (i+1) :=
    fun h => fin6_next_ne i (hI h)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change plane (z.val.1 0)=(0,0)
    rw [h0]; rfl
  · have h := (inc 0).2.y
    rw [hL] at h
    simpa [zeroLine,plane] using h
  · intro i
    exact x_ne_of_distinct _ _ _ (inc i).1 (inc i).2 (hp i)
  · unfold HexProper
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 5).1 (inc 5).2 (inc 0).1 (inc 0).2 (hp 5) (hp 0) (hl 5)
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 0).1 (inc 0).2 (inc 1).1 (inc 1).2 (hp 0) (hp 1) (hl 0)
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 1).1 (inc 1).2 (inc 2).1 (inc 2).2 (hp 1) (hp 2) (hl 1)
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 2).1 (inc 2).2 (inc 3).1 (inc 3).2 (hp 2) (hp 3) (hl 2)
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 3).1 (inc 3).2 (inc 4).1 (inc 4).2 (hp 3) (hp 4) (hl 3)
      | exact turn_ne_of_distinct _ _ _ _ _ (inc 4).1 (inc 4).2 (inc 5).1 (inc 5).2 (hp 4) (hp 5) (hl 4)
  · simpa only [one_mul,hexA] using hex_cycle_potential cross potentialA 1 (by simpa using edge_A (F:=F)) _ _ inc
  · simpa only [one_mul,hexB] using hex_cycle_potential (fun p q => cross p q*(p.1+q.1)) potentialB 1 (by simpa [plane] using edge_B (F:=F)) _ _ inc
  · simpa only [one_mul,hexC] using hex_cycle_potential (fun p q => cross p q*(p.1^2+p.1*q.1+q.1^2)) potentialC 1 (by simpa [plane] using edge_C (F:=F)) _ _ inc
  · exact hex_cycle_potential _ potentialE 2 edge_E _ _ inc
  · exact hex_cycle_potential _ potentialG 2 edge_G _ _ inc
  · exact hex_cycle_potential _ potentialH 6 edge_H _ _ inc

def rootProject (z : RootTwelve (zeroPoint F) (zeroLine F)) : RootHex F :=
  ⟨fun i => plane (z.val.1 i),root_project_test z⟩

def planeSlope (p q : F × F) : F := (q.2-p.2)/(q.1-p.1)
def liftNext (p : TWPoint F) (q : F × F) : TWPoint F :=
  pointOnLine (lineAtPoint p (planeSlope (plane p) q)) q.1

lemma liftNext_inc (p : TWPoint F) (q : F × F) :
    Incident p (lineAtPoint p (planeSlope (plane p) q)) ∧
    Incident (liftNext p q) (lineAtPoint p (planeSlope (plane p) q)) :=
  ⟨edge_atPoint_incident _ _,pointOnLine_incident _ _⟩

lemma liftNext_plane (p : TWPoint F) (q : F × F) (h : p.x ≠ q.1) :
    plane (liftNext p q)=q := by
  apply Prod.ext
  · rfl
  · dsimp [plane,liftNext,pointOnLine,lineAtPoint,planeSlope]
    have hn : q.1-p.x ≠ 0 := sub_ne_zero.mpr h.symm
    field_simp
    ring

def rootLiftPath (Q : Fin 6 → F × F) : ℕ → TWPoint F
  | 0 => zeroPoint F
  | n+1 => liftNext (rootLiftPath Q n) (Q (n+1))

def rootLiftLine (Q : Fin 6 → F × F) (n : ℕ) : TWLine F :=
  lineAtPoint (rootLiftPath Q n) (planeSlope (plane (rootLiftPath Q n)) (Q (n+1)))

lemma rootLiftPath_plane (Q : RootHex F) (n : ℕ) :
    plane (rootLiftPath Q.val n)=Q.val n := by
  induction n with
  | zero => exact Q.property.1.symm
  | succ n ih =>
    simp only [rootLiftPath,Nat.cast_add,Nat.cast_one]
    apply liftNext_plane
    have hx := Q.property.2.2.1 (n : Fin 6)
    have hx' := congrArg Prod.fst ih
    change (rootLiftPath Q.val n).x=(Q.val (n : Fin 6)).1 at hx'
    rw [hx']
    exact hx

lemma rootLift_inc (Q : Fin 6 → F × F) (n : ℕ) :
    Incident (rootLiftPath Q n) (rootLiftLine Q n) ∧
    Incident (rootLiftPath Q (n+1)) (rootLiftLine Q n) := liftNext_inc _ _


lemma rootLift_moment (kernel : (F × F) → (F × F) → F)
    (potential : TWPoint F → F) (scale : F)
    (hedge : ∀ (p q : TWPoint F) (l : TWLine F), Incident p l → Incident q l →
      scale*kernel (plane p) (plane q)=potential q-potential p)
    (Q : RootHex F) :
    potential (rootLiftPath Q.val 6)-potential (rootLiftPath Q.val 0)=
    scale*hexSum kernel (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) := by
  have e0 := hedge _ _ _ (rootLift_inc Q.val 0).1 (rootLift_inc Q.val 0).2
  have e1 := hedge _ _ _ (rootLift_inc Q.val 1).1 (rootLift_inc Q.val 1).2
  have e2 := hedge _ _ _ (rootLift_inc Q.val 2).1 (rootLift_inc Q.val 2).2
  have e3 := hedge _ _ _ (rootLift_inc Q.val 3).1 (rootLift_inc Q.val 3).2
  have e4 := hedge _ _ _ (rootLift_inc Q.val 4).1 (rootLift_inc Q.val 4).2
  have e5 := hedge _ _ _ (rootLift_inc Q.val 5).1 (rootLift_inc Q.val 5).2
  simp only [rootLiftPath_plane] at e0 e1 e2 e3 e4 e5
  change scale*kernel (Q.val 5) (Q.val 0)=potential (rootLiftPath Q.val 6)-potential (rootLiftPath Q.val 5) at e5
  dsimp [hexSum]
  linear_combination -(e0+e1+e2+e3+e4+e5)

lemma rootLift_closed (Q : RootHex F) : rootLiftPath Q.val 6=zeroPoint F := by
  rcases Q.property with ⟨h0,_,_,_,hA,hB,hC,hE,hG,hH⟩
  have eA := rootLift_moment cross potentialA 1 (by simpa [plane] using edge_A (F:=F)) Q
  have hzA : potentialA (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialA]
  rw [hzA] at eA
  change potentialA (rootLiftPath Q.val 6)-0=1*hexA (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eA
  simp only [sub_zero,one_mul,hA] at eA
  have eB := rootLift_moment (fun p q => cross p q*(p.1+q.1)) potentialB 1 (by simpa [plane] using edge_B (F:=F)) Q
  have hzB : potentialB (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialB]
  rw [hzB] at eB
  change potentialB (rootLiftPath Q.val 6)-0=1*hexB (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eB
  simp only [sub_zero,one_mul,hB] at eB
  have eC := rootLift_moment (fun p q => cross p q*(p.1^2+p.1*q.1+q.1^2)) potentialC 1 (by simpa [plane] using edge_C (F:=F)) Q
  have hzC : potentialC (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialC]
  rw [hzC] at eC
  change potentialC (rootLiftPath Q.val 6)-0=1*hexC (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eC
  simp only [sub_zero,one_mul,hC] at eC
  have eE := rootLift_moment (fun p q => cross p q*(p.2+q.2)) potentialE 2 edge_E Q
  have hzE : potentialE (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialE]
  rw [hzE] at eE
  change potentialE (rootLiftPath Q.val 6)-0=2*hexE (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eE
  simp only [sub_zero,hE] at eE
  have eG := rootLift_moment (fun p q => cross p q*(2*p.1*p.2+p.1*q.2+q.1*p.2+2*q.1*q.2)) potentialG 2 edge_G Q
  have hzG : potentialG (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialG]
  rw [hzG] at eG
  change potentialG (rootLiftPath Q.val 6)-0=2*hexG (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eG
  simp only [sub_zero,hG] at eG
  have eH := rootLift_moment (fun p q => cross p q*(p.2^2+p.2*q.2+q.2^2)) potentialH 6 edge_H Q
  have hzH : potentialH (rootLiftPath Q.val 0)=0 := by simp [rootLiftPath,zeroPoint,potentialH]
  rw [hzH] at eH
  change potentialH (rootLiftPath Q.val 6)-0=6*hexH (Q.val 0) (Q.val 1) (Q.val 2) (Q.val 3) (Q.val 4) (Q.val 5) at eH
  simp only [sub_zero,hH] at eH
  have hplane : plane (rootLiftPath Q.val 6)=(0,0) := by
    have h := rootLiftPath_plane Q 6
    exact h.trans h0
  apply edgeCoords.injective
  change toEdgeCoord (rootLiftPath Q.val 6)=toEdgeCoord (zeroPoint F)
  dsimp [toEdgeCoord,zeroPoint,potentialA,potentialB,potentialC,potentialE,potentialG,potentialH] at *
  congr 1 <;> simp_all [plane]

def rootLiftPoints (Q : RootHex F) (i : Fin 6) : TWPoint F := rootLiftPath Q.val i.val
def rootLiftLines (Q : RootHex F) (i : Fin 6) : TWLine F := rootLiftLine Q.val i.val

lemma rootLiftPoints_plane (Q : RootHex F) (i : Fin 6) : plane (rootLiftPoints Q i)=Q.val i := by
  simpa only [rootLiftPoints,Fin.cast_val_eq_self] using rootLiftPath_plane Q i.val

lemma rootLift_inc_cycle (Q : RootHex F) (i : Fin 6) :
    Incident (rootLiftPoints Q i) (rootLiftLines Q i) ∧
    Incident (rootLiftPoints Q (i+1)) (rootLiftLines Q i) := by
  fin_cases i
  · exact rootLift_inc Q.val 0
  · exact rootLift_inc Q.val 1
  · exact rootLift_inc Q.val 2
  · exact rootLift_inc Q.val 3
  · exact rootLift_inc Q.val 4
  · change Incident (rootLiftPath Q.val 5) (rootLiftLine Q.val 5) ∧
      Incident (zeroPoint F) (rootLiftLine Q.val 5)
    rw [← rootLift_closed Q]
    exact rootLift_inc Q.val 5

lemma hexTest_turn (Q : RootHex F) (i : Fin 6) :
    turn (Q.val i) (Q.val (i+1)) (Q.val (i+2)) ≠ 0 := by
  have h := Q.property.2.2.2.1
  rcases h with ⟨h5,h0,h1,h2,h3,h4⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma rootLift_points_ne (Q : RootHex F) (i : Fin 6) :
    rootLiftPoints Q i ≠ rootLiftPoints Q (i+1) := by
  intro he
  have h := congrArg (fun p => (plane p).1) he
  rw [rootLiftPoints_plane,rootLiftPoints_plane] at h
  exact Q.property.2.2.1 i h

lemma rootLift_lines_ne (Q : RootHex F) (i : Fin 6) :
    rootLiftLines Q i ≠ rootLiftLines Q (i+1) := by
  intro he
  have h := turn_factor _ _ _ _ _ (rootLift_inc_cycle Q i).1 (rootLift_inc_cycle Q i).2
    (rootLift_inc_cycle Q (i+1)).1 (rootLift_inc_cycle Q (i+1)).2
  rw [he,sub_self,mul_zero,rootLiftPoints_plane,rootLiftPoints_plane,rootLiftPoints_plane] at h
  apply hexTest_turn Q i
  simpa only [add_assoc,show (1:Fin 6)+1=2 from rfl] using h

lemma rootLift_line_zero (Q : RootHex F) : rootLiftLines Q 0=zeroLine F := by
  have h := Q.property.2.1
  apply TWLine.ext <;>
    simp [rootLiftLines,rootLiftLine,rootLiftPath,lineAtPoint,planeSlope,plane,zeroPoint,zeroLine,h]

noncomputable def rootLift (Q : RootHex F) : RootTwelve (zeroPoint F) (zeroLine F) :=
  ⟨(rootLiftPoints Q,rootLiftLines Q),rfl,rootLift_line_zero Q,
    (simple_twelve _ _ (rootLift_inc_cycle Q) (rootLift_points_ne Q) (rootLift_lines_ne Q)).1,
    (simple_twelve _ _ (rootLift_inc_cycle Q) (rootLift_points_ne Q) (rootLift_lines_ne Q)).2,
    rootLift_inc_cycle Q⟩

lemma incident_slope_eq (p q : TWPoint F) (l : TWLine F)
    (hp : Incident p l) (hq : Incident q l) (hx : p.x ≠ q.x) :
    l.m=planeSlope (plane p) (plane q) := by
  dsimp [planeSlope,plane]
  apply (eq_div_iff (sub_ne_zero.mpr hx.symm)).mpr
  linear_combination hp.y-hq.y

lemma liftNext_unique (p q : TWPoint F) (l : TWLine F)
    (hp : Incident p l) (hq : Incident q l) (hx : p.x ≠ q.x) :
    liftNext p (plane q)=q := by
  have hl := line_eq_atPoint p l hp
  rw [incident_slope_eq p q l hp hq hx] at hl
  dsimp [liftNext]
  rw [← hl]
  exact (point_eq_onLine q l hq).symm

lemma root_cycle_path (z : RootTwelve (zeroPoint F) (zeroLine F)) (n : ℕ) :
    rootLiftPath (fun i => plane (z.val.1 i)) n=z.val.1 n := by
  induction n with
  | zero => exact z.property.1.symm
  | succ n ih =>
    simp only [rootLiftPath,Nat.cast_add,Nat.cast_one,ih]
    have inc := z.property.2.2.2.2
    have hn : z.val.1 (n:Fin 6) ≠ z.val.1 ((n:Fin 6)+1) :=
      fun h => fin6_next_ne _ (z.property.2.2.1 h)
    exact liftNext_unique _ _ _ (inc (n:Fin 6)).1 (inc (n:Fin 6)).2
      (x_ne_of_distinct _ _ _ (inc (n:Fin 6)).1 (inc (n:Fin 6)).2 hn)

lemma root_lift_project (z : RootTwelve (zeroPoint F) (zeroLine F)) :
    rootLift (rootProject z)=z := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact (root_cycle_path z i.val).trans (by rw [Fin.cast_val_eq_self])
  · funext i
    change rootLiftLine (fun i => plane (z.val.1 i)) i.val=z.val.2 i
    dsimp [rootLiftLine]
    rw [root_cycle_path,Fin.cast_val_eq_self]
    have inc := z.property.2.2.2.2
    have hn : z.val.1 i ≠ z.val.1 (i+1) :=
      fun h => fin6_next_ne _ (z.property.2.2.1 h)
    have hs := incident_slope_eq _ _ _ (inc i).1 (inc i).2
      (x_ne_of_distinct _ _ _ (inc i).1 (inc i).2 hn)
    rw [← hs]
    exact (line_eq_atPoint _ _ (inc i).1).symm

lemma root_project_lift (Q : RootHex F) : rootProject (rootLift Q)=Q := by
  apply Subtype.ext
  funext i
  exact rootLiftPoints_plane Q i

/-- Plane projection is a bijection between zero-edge twelve-cycles and rooted plane hexagons. -/
theorem root_hex_equiv (F : Type*) [Field F] :
    Nonempty (RootTwelve (zeroPoint F) (zeroLine F) ≃ RootHex F) :=
  ⟨{toFun := rootProject, invFun := rootLift,
    left_inv := root_lift_project, right_inv := root_project_lift}⟩
end Heptagon
