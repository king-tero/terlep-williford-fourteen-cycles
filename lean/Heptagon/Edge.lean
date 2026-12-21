import Heptagon.Exceptional
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace Heptagon
variable {F : Type*} [Field F]
structure EdgeCoord (F : Type*) where
  x : F
  y : F
  A : F
  B : F
  E : F
  C : F
  G : F
  H : F

def toEdgeCoord (p : TWPoint F) : EdgeCoord F :=
  ⟨p.x,p.y,potentialA p,potentialB p,potentialE p,potentialC p,potentialG p,potentialH p⟩
def fromEdgeCoord (z : EdgeCoord F) : TWPoint F :=
  let a := z.A
  let b := z.B-z.x*a
  let c := z.C-z.x^2*a-z.x*b
  let d := z.E-2*a*z.y
  let e := z.G-4*a*z.x*z.y-2*b*z.y-d*z.x
  let f := z.H-6*a*z.y^2-3*d*z.y
  ⟨z.x,z.y,a,b,c,d,e,f⟩
lemma from_to_edge (p : TWPoint F) : fromEdgeCoord (toEdgeCoord p)=p := by
  apply TWPoint.ext <;> dsimp [fromEdgeCoord,toEdgeCoord,potentialA,potentialB,potentialC,potentialE,potentialG,potentialH] <;> ring
lemma to_from_edge (z : EdgeCoord F) : toEdgeCoord (fromEdgeCoord z)=z := by
  cases z
  dsimp [fromEdgeCoord,toEdgeCoord,potentialA,potentialB,potentialC,potentialE,potentialG,potentialH]
  congr 1 <;> ring

def edgeCoords : TWPoint F ≃ EdgeCoord F where
  toFun := toEdgeCoord
  invFun := fromEdgeCoord
  left_inv := from_to_edge
  right_inv := to_from_edge

def edgeBetaA (a b mu : F) (z : EdgeCoord F) : F := a*z.y-b*z.x+a*mu*z.x

def edgeBetaB (a b mu : F) (z : EdgeCoord F) : F := (a*z.y-b*z.x+a*mu*z.x)*(z.x+2*a)

def edgeBetaE (a b mu : F) (z : EdgeCoord F) : F := 2*(a*z.y-b*z.x+a*mu*z.x)*(z.y+2*b+mu*z.x)

def edgeBetaC (a b mu : F) (z : EdgeCoord F) : F := (a*z.y-b*z.x+a*mu*z.x)*(z.x^2+3*a*z.x+3*a^2)

def edgeBetaG (a b mu : F) (z : EdgeCoord F) : F := 2*(a*z.y-b*z.x+a*mu*z.x)*(2*a*b+a*(z.y+b+mu*z.x)+(z.x+a)*b+2*(z.x+a)*(z.y+b+mu*z.x))

def edgeBetaH (a b mu : F) (z : EdgeCoord F) : F := 6*(a*z.y-b*z.x+a*mu*z.x)*(b^2+b*(z.y+b+mu*z.x)+(z.y+b+mu*z.x)^2)

def edgeMove (a b mu : F) (w : EdgeCoord F) (z : EdgeCoord F) : EdgeCoord F :=
  ⟨z.x+a,z.y+b+mu*z.x,
   z.A+edgeBetaA a b mu z+w.A,
   3*a*z.A+z.B+edgeBetaB a b mu z+w.B,
   6*b*z.A+2*mu*z.B+z.E+edgeBetaE a b mu z+w.E,
   6*a^2*z.A+4*a*z.B+z.C+edgeBetaC a b mu z+w.C,
   24*a*b*z.A+8*(b+a*mu)*z.B+4*a*z.E+4*mu*z.C+z.G+edgeBetaG a b mu z+w.G,
   36*b^2*z.A+24*b*mu*z.B+12*b*z.E+6*mu^2*z.C+3*mu*z.G+z.H+edgeBetaH a b mu z+w.H⟩

def edgeUnmove (a b mu : F) (w z : EdgeCoord F) : EdgeCoord F :=
  let x := z.x-a
  let y := z.y-b-mu*x
  let t : EdgeCoord F := ⟨x,y,0,0,0,0,0,0⟩
  let A := z.A-(0)-edgeBetaA a b mu t-w.A
  let B := z.B-(3*a*A)-edgeBetaB a b mu t-w.B
  let E := z.E-(6*b*A+2*mu*B)-edgeBetaE a b mu t-w.E
  let C := z.C-(6*a^2*A+4*a*B)-edgeBetaC a b mu t-w.C
  let G := z.G-(24*a*b*A+8*(b+a*mu)*B+4*a*E+4*mu*C)-edgeBetaG a b mu t-w.G
  let H := z.H-(36*b^2*A+24*b*mu*B+12*b*E+6*mu^2*C+3*mu*G)-edgeBetaH a b mu t-w.H
  ⟨x,y,A,B,E,C,G,H⟩

lemma edgeMove_left (a b mu : F) (w z : EdgeCoord F) : edgeUnmove a b mu w (edgeMove a b mu w z)=z := by
  cases z
  dsimp [edgeMove,edgeUnmove,edgeBetaA,edgeBetaB,edgeBetaE,edgeBetaC,edgeBetaG,edgeBetaH]
  congr 1 <;> ring

lemma edgeMove_right (a b mu : F) (w z : EdgeCoord F) : edgeMove a b mu w (edgeUnmove a b mu w z)=z := by
  cases z
  dsimp [edgeMove,edgeUnmove,edgeBetaA,edgeBetaB,edgeBetaE,edgeBetaC,edgeBetaG,edgeBetaH]
  congr 1 <;> ring

def edgeCoordMove (a b mu : F) (w : EdgeCoord F) : EdgeCoord F ≃ EdgeCoord F where
  toFun := edgeMove a b mu w
  invFun := edgeUnmove a b mu w
  left_inv := edgeMove_left a b mu w
  right_inv := edgeMove_right a b mu w

def edgePointMove (a b mu : F) (w : EdgeCoord F) : TWPoint F ≃ TWPoint F :=
  edgeCoords.trans ((edgeCoordMove a b mu w).trans edgeCoords.symm)

def edgeLineMove (a b mu : F) (w : EdgeCoord F) (l : TWLine F) : TWLine F :=
  lineAtPoint (edgePointMove a b mu w (pointOnLine l 0)) (l.m+mu)

lemma edge_move_onLine (a b mu : F) (w : EdgeCoord F) (l : TWLine F) (x : F) :
    edgePointMove a b mu w (pointOnLine l x)=pointOnLine (edgeLineMove a b mu w l) (x+a) := by
  apply TWPoint.ext <;>
    dsimp [edgePointMove,edgeCoords,edgeCoordMove,edgeLineMove,edgeMove,
      toEdgeCoord,fromEdgeCoord,pointOnLine,lineAtPoint,
      potentialA,potentialB,potentialC,potentialE,potentialG,potentialH,
edgeBetaA,edgeBetaB,edgeBetaE,edgeBetaC,edgeBetaG,edgeBetaH]
  all_goals ring

lemma edge_atPoint_incident (p : TWPoint F) (m : F) : Incident p (lineAtPoint p m) := by
  constructor <;> dsimp [lineAtPoint] <;> ring

lemma edge_point_x (a b mu : F) (w : EdgeCoord F) (p : TWPoint F) :
    (edgePointMove a b mu w p).x=p.x+a := rfl

lemma edge_move_incident (a b mu : F) (w : EdgeCoord F) (p : TWPoint F) (l : TWLine F)
    (h : Incident p l) : Incident (edgePointMove a b mu w p) (edgeLineMove a b mu w l) := by
  rw [point_eq_onLine p l h, edge_move_onLine]
  exact pointOnLine_incident _ _

lemma edge_move_incident_iff (a b mu : F) (w : EdgeCoord F) (p : TWPoint F) (l : TWLine F) :
    Incident (edgePointMove a b mu w p) (edgeLineMove a b mu w l) ↔ Incident p l := by
  refine ⟨fun h => ?_, edge_move_incident a b mu w p l⟩
  have he := point_eq_onLine _ _ h
  rw [edge_point_x, ← edge_move_onLine] at he
  have hp := (edgePointMove a b mu w).injective he
  rw [hp]
  exact pointOnLine_incident _ _

lemma edge_line_injective (a b mu : F) (w : EdgeCoord F) :
    Function.Injective (edgeLineMove a b mu w) := by
  intro l k he
  have hs : l.m=k.m := by
    have h := congrArg TWLine.m he
    dsimp [edgeLineMove,lineAtPoint] at h
    exact add_right_cancel h
  have hl := edge_move_incident a b mu w (pointOnLine l 0) l (pointOnLine_incident _ _)
  have hk := edge_move_incident a b mu w (pointOnLine k 0) k (pointOnLine_incident _ _)
  rw [he] at hl
  have hp : edgePointMove a b mu w (pointOnLine l 0)=
      edgePointMove a b mu w (pointOnLine k 0) := by
    rw [point_eq_onLine _ _ hl, point_eq_onLine _ _ hk]
    rfl
  have hp' := (edgePointMove a b mu w).injective hp
  rw [line_eq_atPoint (pointOnLine l 0) l (pointOnLine_incident _ _),
    line_eq_atPoint (pointOnLine k 0) k (pointOnLine_incident _ _),hp',hs]

lemma edge_line_surjective (a b mu : F) (w : EdgeCoord F) :
    Function.Surjective (edgeLineMove a b mu w) := by
  intro k
  obtain ⟨p,hp⟩ := (edgePointMove a b mu w).surjective (pointOnLine k a)
  let l := lineAtPoint p (k.m-mu)
  refine ⟨l,?_⟩
  have hl := edge_move_incident a b mu w p l (edge_atPoint_incident _ _)
  rw [hp] at hl
  have hs : (edgeLineMove a b mu w l).m=k.m := by
    dsimp [edgeLineMove,l,lineAtPoint]
    ring
  calc
    edgeLineMove a b mu w l = lineAtPoint (pointOnLine k a) (edgeLineMove a b mu w l).m :=
      line_eq_atPoint _ _ hl
    _ = lineAtPoint (pointOnLine k a) k.m := congrArg (lineAtPoint (pointOnLine k a)) hs
    _ = k := (line_eq_atPoint _ _ (pointOnLine_incident k a)).symm

noncomputable def edgeGraphMove (a b mu : F) (w : EdgeCoord F) : (twGraph F) ≃g (twGraph F) where
  toEquiv := Equiv.sumCongr (edgePointMove a b mu w)
    (Equiv.ofBijective (edgeLineMove a b mu w)
      ⟨edge_line_injective a b mu w,edge_line_surjective a b mu w⟩)
  map_rel_iff' := by
    intro v v'
    cases v <;> cases v' <;>
      simp only [Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
    · rfl
    · exact edge_move_incident_iff a b mu w _ _
    · exact edge_move_incident_iff a b mu w _ _
    · rfl


def edgeShiftFor (a b mu : F) (p q : TWPoint F) : EdgeCoord F :=
  let z := toEdgeCoord q
  let t := edgeMove a b mu ⟨0,0,0,0,0,0,0,0⟩ (toEdgeCoord p)
  ⟨0,0,z.A-t.A,z.B-t.B,z.E-t.E,z.C-t.C,z.G-t.G,z.H-t.H⟩

lemma edge_move_hits (p q : TWPoint F) (mu : F) :
    edgePointMove (q.x-p.x) (q.y-p.y-mu*p.x) mu
      (edgeShiftFor (q.x-p.x) (q.y-p.y-mu*p.x) mu p q) p=q := by
  apply edgeCoords.injective
  change toEdgeCoord (fromEdgeCoord _) = toEdgeCoord q
  rw [to_from_edge]
  dsimp [edgeCoordMove,edgeCoords,edgeMove,edgeShiftFor,toEdgeCoord]
  congr 1 <;> ring

/-- The Terlep–Williford incidence graph is edge transitive over every field. -/
theorem tw_edge_transitive (p q : TWPoint F) (l m : TWLine F)
    (hp : Incident p l) (hq : Incident q m) :
    ∃ f : (twGraph F) ≃g (twGraph F), f (.inl p)=.inl q ∧ f (.inr l)=.inr m := by
  let mu := m.m-l.m
  let a := q.x-p.x
  let b := q.y-p.y-mu*p.x
  let w := edgeShiftFor a b mu p q
  have hpoint : edgePointMove a b mu w p=q := edge_move_hits p q mu
  have hi := edge_move_incident a b mu w p l hp
  rw [hpoint] at hi
  have hs : (edgeLineMove a b mu w l).m=m.m := by
    dsimp [edgeLineMove,lineAtPoint,mu]
    ring
  have hline : edgeLineMove a b mu w l=m := by
    calc
      edgeLineMove a b mu w l = lineAtPoint q (edgeLineMove a b mu w l).m :=
        line_eq_atPoint _ _ hi
      _ = lineAtPoint q m.m := congrArg (lineAtPoint q) hs
      _ = m := (line_eq_atPoint _ _ hq).symm
  refine ⟨edgeGraphMove a b mu w,?_,?_⟩
  · change Sum.inl (edgePointMove a b mu w p)=Sum.inl q
    exact congrArg Sum.inl hpoint
  · change Sum.inr (edgeLineMove a b mu w l)=Sum.inr m
    exact congrArg Sum.inr hline
end Heptagon
