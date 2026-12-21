import Heptagon.Elimination
import Heptagon.Geometry

set_option autoImplicit false

/-!
The original Terlep-Williford incidence equations imply six planar moment
identities by polynomial endpoint potentials. Local nonbacktracking also
implies the cyclic noncollinearity predicate from Geometry.
-/

namespace Heptagon

structure TWPoint (F : Type*) where
  x : F
  y : F
  a : F
  b : F
  c : F
  d : F
  e : F
  f : F

structure TWLine (F : Type*) where
  m : F
  l2 : F
  l3 : F
  l4 : F
  l5 : F
  l6 : F
  l7 : F
  l8 : F

variable {F : Type*}

lemma TWPoint.ext {p q : TWPoint F}
    (hx : p.x=q.x) (hy : p.y=q.y) (ha : p.a=q.a) (hb : p.b=q.b)
    (hc : p.c=q.c) (hd : p.d=q.d) (he : p.e=q.e) (hf : p.f=q.f) : p=q := by
  cases p
  cases q
  simp_all

lemma TWLine.ext {l k : TWLine F}
    (hm : l.m=k.m) (h2 : l.l2=k.l2) (h3 : l.l3=k.l3) (h4 : l.l4=k.l4)
    (h5 : l.l5=k.l5) (h6 : l.l6=k.l6) (h7 : l.l7=k.l7) (h8 : l.l8=k.l8) : l=k := by
  cases l
  cases k
  simp_all

variable [Field F]

structure Incident (p : TWPoint F) (l : TWLine F) : Prop where
  y : p.y+l.l2=p.x*l.m
  a : p.a+l.l3=p.x*l.l2
  b : p.b+l.l4=p.x*l.l3
  c : p.c+l.l5=p.x*l.l4
  d : p.d+l.l6=p.y*l.l3-2*p.a*l.l2+p.b*l.m
  e : p.e+l.l7=p.x*l.l6+p.y*l.l4-3*p.b*l.l2+2*p.c*l.m
  f : p.f+l.l8=2*p.y*l.l6-3*p.d*l.l2+p.e*l.m

def plane (p : TWPoint F) : F × F := (p.x,p.y)

def pointOnLine (l : TWLine F) (x : F) : TWPoint F :=
  let y := x*l.m-l.l2
  let a := x*l.l2-l.l3
  let b := x*l.l3-l.l4
  let c := x*l.l4-l.l5
  let d := y*l.l3-2*a*l.l2+b*l.m-l.l6
  let e := x*l.l6+y*l.l4-3*b*l.l2+2*c*l.m-l.l7
  let f := 2*y*l.l6-3*d*l.l2+e*l.m-l.l8
  ⟨x,y,a,b,c,d,e,f⟩

lemma point_eq_onLine (p : TWPoint F) (l : TWLine F) (hp : Incident p l) :
    p=pointOnLine l p.x := by
  have hy : p.y=p.x*l.m-l.l2 := by linear_combination hp.y
  have ha : p.a=p.x*l.l2-l.l3 := by linear_combination hp.a
  have hb : p.b=p.x*l.l3-l.l4 := by linear_combination hp.b
  have hc : p.c=p.x*l.l4-l.l5 := by linear_combination hp.c
  have hd : p.d=p.y*l.l3-2*p.a*l.l2+p.b*l.m-l.l6 := by linear_combination hp.d
  have he : p.e=p.x*l.l6+p.y*l.l4-3*p.b*l.l2+2*p.c*l.m-l.l7 := by
    linear_combination hp.e
  have hf : p.f=2*p.y*l.l6-3*p.d*l.l2+p.e*l.m-l.l8 := by linear_combination hp.f
  apply TWPoint.ext
  · rfl
  · exact hy
  · exact ha
  · exact hb
  · exact hc
  · dsimp [pointOnLine]
    simpa only [hy,ha,hb] using hd
  · dsimp [pointOnLine]
    simpa only [hy,hb,hc] using he
  · dsimp [pointOnLine]
    simpa only [hd,he,hy,ha,hb,hc] using hf

def potentialA (p : TWPoint F) : F := p.a

def potentialB (p : TWPoint F) : F := p.x*p.a+p.b

def potentialC (p : TWPoint F) : F := p.x^2*p.a+p.x*p.b+p.c

def potentialE (p : TWPoint F) : F := 2*p.a*p.y+p.d

def potentialG (p : TWPoint F) : F := 4*p.a*p.x*p.y+2*p.b*p.y+p.d*p.x+p.e

def potentialH (p : TWPoint F) : F := 6*p.a*p.y^2+3*p.d*p.y+p.f

lemma edge_A (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    cross (plane p) (plane q)=potentialA q-potentialA p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialA]
  ring

lemma edge_B (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    cross (plane p) (plane q)*(p.x+q.x)=potentialB q-potentialB p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialB]
  ring

lemma edge_C (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    cross (plane p) (plane q)*(p.x^2+p.x*q.x+q.x^2)=potentialC q-potentialC p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialC]
  ring

lemma edge_E (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    2*(cross (plane p) (plane q)*(p.y+q.y))=potentialE q-potentialE p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialE]
  ring

lemma edge_G (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    2*(cross (plane p) (plane q)*(2*p.x*p.y+p.x*q.y+q.x*p.y+2*q.x*q.y))=potentialG q-potentialG p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialG]
  ring

lemma edge_H (p q : TWPoint F) (l : TWLine F) (hp : Incident p l) (hq : Incident q l) :
    6*(cross (plane p) (plane q)*(p.y^2+p.y*q.y+q.y^2))=potentialH q-potentialH p := by
  rw [point_eq_onLine p l hp, point_eq_onLine q l hq]
  dsimp [pointOnLine, plane, cross, potentialH]
  ring

def lineAtPoint (p : TWPoint F) (m : F) : TWLine F :=
  let l2 := p.x*m-p.y
  let l3 := p.x*l2-p.a
  let l4 := p.x*l3-p.b
  let l5 := p.x*l4-p.c
  let l6 := p.y*l3-2*p.a*l2+p.b*m-p.d
  let l7 := p.x*l6+p.y*l4-3*p.b*l2+2*p.c*m-p.e
  let l8 := 2*p.y*l6-3*p.d*l2+p.e*m-p.f
  ⟨m,l2,l3,l4,l5,l6,l7,l8⟩

lemma line_eq_atPoint (p : TWPoint F) (l : TWLine F) (hp : Incident p l) :
    l=lineAtPoint p l.m := by
  have h2 : l.l2=p.x*l.m-p.y := by linear_combination hp.y
  have h3 : l.l3=p.x*l.l2-p.a := by linear_combination hp.a
  have h4 : l.l4=p.x*l.l3-p.b := by linear_combination hp.b
  have h5 : l.l5=p.x*l.l4-p.c := by linear_combination hp.c
  have h6 : l.l6=p.y*l.l3-2*p.a*l.l2+p.b*l.m-p.d := by linear_combination hp.d
  have h7 : l.l7=p.x*l.l6+p.y*l.l4-3*p.b*l.l2+2*p.c*l.m-p.e := by
    linear_combination hp.e
  have h8 : l.l8=2*p.y*l.l6-3*p.d*l.l2+p.e*l.m-p.f := by linear_combination hp.f
  apply TWLine.ext
  · rfl
  · exact h2
  · dsimp [lineAtPoint]
    simpa only [h2] using h3
  · dsimp [lineAtPoint]
    simpa only [h3,h2] using h4
  · dsimp [lineAtPoint]
    simpa only [h4,h3,h2] using h5
  · dsimp [lineAtPoint]
    simpa only [h3,h2] using h6
  · dsimp [lineAtPoint]
    simpa only [h6,h4,h3,h2] using h7
  · dsimp [lineAtPoint]
    simpa only [h7,h6,h4,h3,h2] using h8

lemma x_ne_of_distinct (p q : TWPoint F) (l : TWLine F)
    (hp : Incident p l) (hq : Incident q l) (hne : p ≠ q) : p.x ≠ q.x := by
  intro hx
  apply hne
  calc
    p=pointOnLine l p.x := point_eq_onLine p l hp
    _=pointOnLine l q.x := congrArg (pointOnLine l) hx
    _=q := (point_eq_onLine q l hq).symm

lemma slope_ne_of_distinct (p : TWPoint F) (l k : TWLine F)
    (hl : Incident p l) (hk : Incident p k) (hne : l ≠ k) : l.m ≠ k.m := by
  intro hm
  apply hne
  calc
    l=lineAtPoint p l.m := line_eq_atPoint p l hl
    _=lineAtPoint p k.m := congrArg (lineAtPoint p) hm
    _=k := (line_eq_atPoint p k hk).symm

lemma turn_factor (p q r : TWPoint F) (l k : TWLine F)
    (hp : Incident p l) (hq : Incident q l)
    (hqk : Incident q k) (hr : Incident r k) :
    turn (plane p) (plane q) (plane r)=(q.x-p.x)*(r.x-q.x)*(k.m-l.m) := by
  have hpq : q.y-p.y=l.m*(q.x-p.x) := by linear_combination hq.y-hp.y
  have hqr : r.y-q.y=k.m*(r.x-q.x) := by linear_combination hr.y-hqk.y
  dsimp [turn, cross, plane]
  linear_combination (q.x-p.x)*hqr-(r.x-q.x)*hpq

lemma turn_ne_of_distinct (p q r : TWPoint F) (l k : TWLine F)
    (hp : Incident p l) (hq : Incident q l)
    (hqk : Incident q k) (hr : Incident r k)
    (hpq : p ≠ q) (hqr : q ≠ r) (hlk : l ≠ k) :
    turn (plane p) (plane q) (plane r) ≠ 0 := by
  rw [turn_factor p q r l k hp hq hqk hr]
  exact mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (x_ne_of_distinct p q l hp hq hpq).symm)
      (sub_ne_zero.mpr (x_ne_of_distinct q r k hqk hr hqr).symm))
    (sub_ne_zero.mpr (slope_ne_of_distinct q l k hq hqk hlk).symm)

structure SevenIncidences (p0 p1 p2 p3 p4 p5 p6 : TWPoint F)
    (l0 l1 l2 l3 l4 l5 l6 : TWLine F) : Prop where
  i0 : Incident p0 l0 ∧ Incident p1 l0
  i1 : Incident p1 l1 ∧ Incident p2 l1
  i2 : Incident p2 l2 ∧ Incident p3 l2
  i3 : Incident p3 l3 ∧ Incident p4 l3
  i4 : Incident p4 l4 ∧ Incident p5 l4
  i5 : Incident p5 l5 ∧ Incident p6 l5
  i6 : Incident p6 l6 ∧ Incident p0 l6

lemma proper_of_incidence_cycle (p0 p1 p2 p3 p4 p5 p6 : TWPoint F)
    (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6)
    (hp : p0 ≠ p1 ∧ p1 ≠ p2 ∧ p2 ≠ p3 ∧ p3 ≠ p4 ∧ p4 ≠ p5 ∧ p5 ≠ p6 ∧ p6 ≠ p0)
    (hl : l0 ≠ l1 ∧ l1 ≠ l2 ∧ l2 ≠ l3 ∧ l3 ≠ l4 ∧ l4 ≠ l5 ∧ l5 ≠ l6 ∧ l6 ≠ l0) :
    Proper (plane p0) (plane p1) (plane p2) (plane p3) (plane p4) (plane p5) (plane p6) := by
  rcases hp with ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6⟩
  rcases hl with ⟨hl0,hl1,hl2,hl3,hl4,hl5,hl6⟩
  exact ⟨turn_ne_of_distinct p6 p0 p1 l6 l0 hi.i6.1 hi.i6.2 hi.i0.1 hi.i0.2 hp6 hp0 hl6,
    turn_ne_of_distinct p0 p1 p2 l0 l1 hi.i0.1 hi.i0.2 hi.i1.1 hi.i1.2 hp0 hp1 hl0,
    turn_ne_of_distinct p1 p2 p3 l1 l2 hi.i1.1 hi.i1.2 hi.i2.1 hi.i2.2 hp1 hp2 hl1,
    turn_ne_of_distinct p2 p3 p4 l2 l3 hi.i2.1 hi.i2.2 hi.i3.1 hi.i3.2 hp2 hp3 hl2,
    turn_ne_of_distinct p3 p4 p5 l3 l4 hi.i3.1 hi.i3.2 hi.i4.1 hi.i4.2 hp3 hp4 hl3,
    turn_ne_of_distinct p4 p5 p6 l4 l5 hi.i4.1 hi.i4.2 hi.i5.1 hi.i5.2 hp4 hp5 hl4,
    turn_ne_of_distinct p5 p6 p0 l5 l6 hi.i5.1 hi.i5.2 hi.i6.1 hi.i6.2 hp5 hp6 hl5⟩

lemma cycle_potential_sum (kernel : (F × F) → (F × F) → F)
    (potential : TWPoint F → F) (scale : F)
    (hedge : ∀ (p q : TWPoint F) (l : TWLine F), Incident p l → Incident q l →
      scale*kernel (plane p) (plane q)=potential q-potential p)
    (p0 p1 p2 p3 p4 p5 p6 : TWPoint F) (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6) :
    scale*cyclicSum kernel (plane p0) (plane p1) (plane p2) (plane p3)
      (plane p4) (plane p5) (plane p6)=0 := by
  unfold cyclicSum
  linear_combination
    hedge p0 p1 l0 hi.i0.1 hi.i0.2+hedge p1 p2 l1 hi.i1.1 hi.i1.2+
    hedge p2 p3 l2 hi.i2.1 hi.i2.2+hedge p3 p4 l3 hi.i3.1 hi.i3.2+
    hedge p4 p5 l4 hi.i4.1 hi.i4.2+hedge p5 p6 l5 hi.i5.1 hi.i5.2+
    hedge p6 p0 l6 hi.i6.1 hi.i6.2

lemma cycle_moment (kernel : (F × F) → (F × F) → F)
    (potential : TWPoint F → F) (scale : F) (hscale : scale ≠ 0)
    (hedge : ∀ (p q : TWPoint F) (l : TWLine F), Incident p l → Incident q l →
      scale*kernel (plane p) (plane q)=potential q-potential p)
    (p0 p1 p2 p3 p4 p5 p6 : TWPoint F) (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6) :
    cyclicSum kernel (plane p0) (plane p1) (plane p2) (plane p3)
      (plane p4) (plane p5) (plane p6)=0 := by
  exact (mul_eq_zero.mp (cycle_potential_sum kernel potential scale hedge
    p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi)).resolve_left hscale

/-- Seven closed incidence steps force all six planar moment equations. -/
theorem six_moments_of_incidence (p0 p1 p2 p3 p4 p5 p6 : TWPoint F)
    (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6) :
    SixMoments (plane p0) (plane p1) (plane p2) (plane p3) (plane p4) (plane p5) (plane p6) := by
  have h6 : (6 : F) ≠ 0 := by
    have heq : (6 : F)=(2 : F)*3 := by ring
    rw [heq]
    exact mul_ne_zero h2 h3
  unfold SixMoments
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply cycle_moment cross potentialA 1 one_ne_zero
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_A p q l hp hq
  · apply cycle_moment (fun p q => cross p q*(p.1+q.1)) potentialB 1 one_ne_zero
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_B p q l hp hq
  · apply cycle_moment (fun p q => cross p q*(p.1^2+p.1*q.1+q.1^2)) potentialC 1 one_ne_zero
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_C p q l hp hq
  · apply cycle_moment (fun p q => cross p q*(p.2+q.2)) potentialE 2 h2
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_E p q l hp hq
  · apply cycle_moment (fun p q => cross p q*(2*p.1*p.2+p.1*q.2+q.1*p.2+2*q.1*q.2)) potentialG 2 h2
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_G p q l hp hq
  · apply cycle_moment (fun p q => cross p q*(p.2^2+p.2*q.2+q.2^2)) potentialH 6 h6
      (fun p q l hp hq => ?_) p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi
    simpa only [one_mul, plane] using edge_H p q l hp hq

/-- A locally nonbacktracking seven-step incidence cycle projects to a proper zero-moment heptagon. -/
theorem incidence_heptagon (p0 p1 p2 p3 p4 p5 p6 : TWPoint F)
    (l0 l1 l2 l3 l4 l5 l6 : TWLine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hi : SevenIncidences p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6)
    (hp : p0 ≠ p1 ∧ p1 ≠ p2 ∧ p2 ≠ p3 ∧ p3 ≠ p4 ∧ p4 ≠ p5 ∧ p5 ≠ p6 ∧ p6 ≠ p0)
    (hl : l0 ≠ l1 ∧ l1 ≠ l2 ∧ l2 ≠ l3 ∧ l3 ≠ l4 ∧ l4 ≠ l5 ∧ l5 ≠ l6 ∧ l6 ≠ l0) :
    SixMoments (plane p0) (plane p1) (plane p2) (plane p3) (plane p4) (plane p5) (plane p6) ∧
    Proper (plane p0) (plane p1) (plane p2) (plane p3) (plane p4) (plane p5) (plane p6) :=
  ⟨six_moments_of_incidence p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 h2 h3 hi,
   proper_of_incidence_cycle p0 p1 p2 p3 p4 p5 p6 l0 l1 l2 l3 l4 l5 l6 hi hp hl⟩

end Heptagon
