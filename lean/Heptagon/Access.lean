import Heptagon.Voltage
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]

def liftPoint (P : F × F) (z : Fibre F) : TWPoint F :=
  fromEdgeCoord ⟨P.1,P.2,z 0,z 1,z 3,z 2,z 4,z 5⟩
def overOrigin {F : Type*} [Field F] (z : Fibre F) : TWPoint F :=
  fromEdgeCoord ⟨0,0,z 0,z 1,z 3,z 2,z 4,z 5⟩
def pVolt (p : TWPoint F) : Fibre F :=
  ![potentialA p,potentialB p,potentialC p,potentialE p,potentialG p,potentialH p]

lemma plane_overOrigin (z : Fibre F) : plane (overOrigin z)=(0,0) := rfl
lemma pVolt_overOrigin (z : Fibre F) : pVolt (overOrigin z)=z := by
  funext i
  fin_cases i <;> dsimp [pVolt,overOrigin,fromEdgeCoord,potentialA,potentialB,
    potentialC,potentialE,potentialG,potentialH] <;> ring

lemma voltage_diff (p r : TWPoint F) (l : TWLine F) (hp : Incident p l) (hr : Incident r l) :
    pVolt r-pVolt p=voltage (plane p) (plane r) := by
  funext i
  fin_cases i
  · exact (edge_A p r l hp hr).symm
  · exact (edge_B p r l hp hr).symm
  · exact (edge_C p r l hp hr).symm
  · exact (edge_E p r l hp hr).symm
  · exact (edge_G p r l hp hr).symm
  · exact (edge_H p r l hp hr).symm

private lemma point_eq_origin (p : TWPoint F) (z : Fibre F)
    (hP : plane p=(0,0)) (hz : pVolt p=z) : p=overOrigin z := by
  apply edgeCoords.injective
  change toEdgeCoord p=toEdgeCoord (overOrigin z)
  unfold overOrigin
  rw [to_from_edge]
  have hx := congrArg Prod.fst hP
  have hy := congrArg Prod.snd hP
  dsimp [toEdgeCoord]
  congr 1
  · exact congrFun hz 0
  · exact congrFun hz 1
  · exact congrFun hz 3
  · exact congrFun hz 2
  · exact congrFun hz 4
  · exact congrFun hz 5

private lemma step_reach (p : TWPoint F) (Q : F × F) :
    (twGraph F).Reachable (.inl p) (.inl (liftNext p Q)) := by
  have h := liftNext_inc p Q
  exact (show (twGraph F).Adj (.inl p) (.inr _) from h.1).reachable.trans
    (show (twGraph F).Adj (.inr _) (.inl (liftNext p Q)) from h.2).reachable

private lemma step_volt (p : TWPoint F) (Q : F × F) (hx : p.x ≠ Q.1) :
    pVolt (liftNext p Q)=pVolt p+voltage (plane p) Q := by
  have h := voltage_diff _ _ _ (liftNext_inc p Q).1 (liftNext_inc p Q).2
  rw [liftNext_plane p Q hx] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

theorem reach_origin (p : TWPoint F) :
    (twGraph F).Reachable (.inl p) (.inl (overOrigin (pVolt p-approach (plane p)))) := by
  classical
  by_cases hx : p.x=0
  · let r := liftNext p (1,0)
    let s := liftNext r (0,0)
    have hr : plane r=(1,0) := liftNext_plane p (1,0) (by simp [hx])
    have hs : plane s=(0,0) := liftNext_plane r (0,0) (by rw [show r.x=1 from congrArg Prod.fst hr]; exact one_ne_zero)
    have hv := step_volt p (1,0) (by simp [hx])
    have hw := step_volt r (0,0) (by rw [show r.x=1 from congrArg Prod.fst hr]; exact one_ne_zero)
    have he : s=overOrigin (pVolt p-approach (plane p)) := by
      apply point_eq_origin s _ hs
      rw [hw,hv,hr]
      funext i
      fin_cases i <;> simp [voltage,approach,plane,hx,cross,pVolt] <;> ring
    rw [← he]
    exact (step_reach p (1,0)).trans (step_reach r (0,0))
  · let s := liftNext p (0,0)
    have hs := liftNext_plane p (0,0) hx
    have he : s=overOrigin (pVolt p-approach (plane p)) := by
      apply point_eq_origin s _ hs
      rw [step_volt p (0,0) hx]
      funext i
      fin_cases i <;> simp [voltage,approach,plane,hx,cross,pVolt]
    rw [← he]
    exact step_reach p (0,0)

theorem reach_triangle (z : Fibre F) (x u v : F) (hx : x ≠ 0) (hu : u ≠ 0) (h : x ≠ u) :
    (twGraph F).Reachable (.inl (overOrigin z)) (.inl (overOrigin (z+triShift x u v))) := by
  let p := overOrigin z
  let r := liftNext p (x,0)
  let s := liftNext r (u,v)
  let t := liftNext s (0,0)
  have hp : plane p=(0,0) := rfl
  have hr : plane r=(x,0) := liftNext_plane p (x,0) hx.symm
  have hs : plane s=(u,v) := liftNext_plane r (u,v) (by change r.x ≠ u; rw [show r.x=x from congrArg Prod.fst hr]; exact h)
  have ht : plane t=(0,0) := liftNext_plane s (0,0) (by change s.x ≠ 0; rw [show s.x=u from congrArg Prod.fst hs]; exact hu)
  have hv := step_volt p (x,0) hx.symm
  have hw := step_volt r (u,v) (by change r.x ≠ u; rw [show r.x=x from congrArg Prod.fst hr]; exact h)
  have hj := step_volt s (0,0) (by change s.x ≠ 0; rw [show s.x=u from congrArg Prod.fst hs]; exact hu)
  have he : t=overOrigin (z+triShift x u v) := by
    apply point_eq_origin t _ ht
    rw [hj,hw,hv,hp,hr,hs,pVolt_overOrigin]
    funext i
    fin_cases i <;> dsimp [voltage,triShift,cross] <;> ring
  rw [← he]
  exact ((step_reach p (x,0)).trans (step_reach r (u,v))).trans (step_reach s (0,0))
end Heptagon
