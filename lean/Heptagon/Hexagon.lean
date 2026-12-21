import Heptagon.Geometry
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]
def hexSum (k : (F × F) → (F × F) → F)
    (p0 p1 p2 p3 p4 p5 : F × F) : F :=
  k p0 p1 + k p1 p2 + k p2 p3 + k p3 p4 + k p4 p5 + k p5 p0
def hexA := @hexSum F _ cross
def hexB := @hexSum F _ (fun p q => cross p q * (p.1 + q.1))
def hexE := @hexSum F _ (fun p q => cross p q * (p.2 + q.2))
def hexC := @hexSum F _ (fun p q => cross p q * (p.1^2 + p.1*q.1 + q.1^2))
def hexG := @hexSum F _ (fun p q => cross p q *
  (2*p.1*p.2+p.1*q.2+q.1*p.2+2*q.1*q.2))
def hexH := @hexSum F _ (fun p q => cross p q * (p.2^2 + p.2*q.2 + q.2^2))
def HexProper (p0 p1 p2 p3 p4 p5 : F × F) : Prop :=
  turn p5 p0 p1 ≠ 0 ∧ turn p0 p1 p2 ≠ 0 ∧ turn p1 p2 p3 ≠ 0 ∧
  turn p2 p3 p4 ≠ 0 ∧ turn p3 p4 p5 ≠ 0 ∧ turn p4 p5 p0 ≠ 0
lemma hex_param_second (b e r : F) (hb : b ≠ 0) (he : e ≠ 0) :
    let p0 : F × F := (0,0)
    let p1 : F × F := (e+r*(b+e-1)/b,b)
    let p2 : F × F := (1,0)
    let p3 : F × F := (e+r,b-r)
    let p4 : F × F := (0,1)
    let p5 : F × F := (e,b-r*(b+e-1)/e)
    b * hexC p0 p1 p2 p3 p4 p5 = -r^2*(b+e-1)*(e-1) ∧
    hexG p0 p1 p2 p3 p4 p5 = -2*r^2*(b+e-1) ∧
    e * hexH p0 p1 p2 p3 p4 p5 = -r^2*(b+e-1)*(b-1) := by
  dsimp [hexC, hexG, hexH, hexSum, cross]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring


lemma hex_triangle_impossible (a b c d e f : F) (h2 : (2:F) ≠ 0)
    (ha : hexA (0,0) (a,b) (1,0) (c,d) (0,1) (e,f) = 0)
    (hx : hexB (0,0) (a,b) (1,0) (c,d) (0,1) (e,f) = 0)
    (hy : hexE (0,0) (a,b) (1,0) (c,d) (0,1) (e,f) = 0)
    (hp : HexProper (0,0) (a,b) (1,0) (c,d) (0,1) (e,f)) :
    4 * hexC (0,0) (a,b) (1,0) (c,d) (0,1) (e,f) *
      hexH (0,0) (a,b) (1,0) (c,d) (0,1) (e,f) -
      hexG (0,0) (a,b) (1,0) (c,d) (0,1) (e,f)^2 ≠ 0 := by
  have hA : c+d-b-e=0 := by
    dsimp [hexA,hexSum,cross] at ha
    linear_combination ha
  have hB : -b*(a+1)+d*(1+c)+c^2-e^2=0 := by
    dsimp [hexB,hexSum,cross] at hx
    linear_combination hx
  have hE : -b^2+d^2+c*(d+1)-e*(1+f)=0 := by
    dsimp [hexE,hexSum,cross] at hy
    linear_combination hy
  have hb : b ≠ 0 := by
    intro h
    have hh := hp.2.1
    apply hh
    simp [turn,cross,h]
  have he : e ≠ 0 := by
    intro h
    have hh := hp.2.2.2.2.2
    apply hh
    simp [turn,cross,h]
  have hs : b+e-1 ≠ 0 := by
    intro h
    have hh := hp.2.2.2.1
    apply hh
    dsimp [turn,cross]
    linear_combination hA+h
  have hd : d=b-(c-e) := by linear_combination hA
  have hab : a*b=e*b+(c-e)*(b+e-1) := by
    linear_combination -hB+(c+1)*hA
  have hef : e*f=e*b-(c-e)*(b+e-1) := by
    linear_combination -hE+(d+b+e)*hA
  have haa : a=e+(c-e)*(b+e-1)/b := by
    field_simp
    linear_combination hab
  have hff : f=b-(c-e)*(b+e-1)/e := by
    field_simp
    linear_combination hef
  have hr : c-e ≠ 0 := by
    intro h
    have hh := hp.2.2.1
    apply hh
    have hc : c=e := sub_eq_zero.mp h
    simp [haa,hd,hc,turn,cross]
  have hm := hex_param_second b e (c-e) hb he
  dsimp only at hm
  have hc : c = e+(c-e) := by ring
  rw [← haa,← hff,← hd,← hc] at hm
  rcases hm with ⟨hC,hG,hH⟩
  intro hz
  have hz' : (4:F)*(c-e)^4*(b+e-1)^3=0 := by
    linear_combination -b*e*hz + 4*e*
      hexH (0,0) (a,b) (1,0) (c,d) (0,1) (e,f)*hC -
      4*(c-e)^2*(b+e-1)*(e-1)*hH -
      b*e*(hexG (0,0) (a,b) (1,0) (c,d) (0,1) (e,f)-
        2*(c-e)^2*(b+e-1))*hG
  exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast pow_ne_zero 2 h2)
    (pow_ne_zero 4 hr)) (pow_ne_zero 3 hs)) hz'


lemma three_weighted_heights (u v w x y z : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=0) (h1 : u*x+v*y+w*z=0)
    (h2 : u*x^2+v*y^2+w*z^2=0) : x=y ∧ x=z := by
  have hh : u*(x-y)*(x-z)=0 := by
    linear_combination h2-(y+z)*h1+y*z*hs
  have hh' : (x-y)*(x-z)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hu
    linear_combination hh
  rcases mul_eq_zero.mp hh' with hxy | hxz
  · have hxy' : x=y := sub_eq_zero.mp hxy
    have hzz : w*(x-z)=0 := by linear_combination x*hs-h1-v*hxy
    exact ⟨hxy', sub_eq_zero.mp ((mul_eq_zero.mp hzz).resolve_left hw)⟩
  · have hxz' : x=z := sub_eq_zero.mp hxz
    have hyy : v*(x-y)=0 := by linear_combination x*hs-h1-w*hxz
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hyy).resolve_left hv), hxz'⟩

lemma hex_axis_parallel (r s t a b c d e f : F)
    (ha : hexA (r,0) (a,b) (s,0) (c,d) (t,0) (e,f)=0)
    (he : hexE (r,0) (a,b) (s,0) (c,d) (t,0) (e,f)=0)
    (hp : HexProper (r,0) (a,b) (s,0) (c,d) (t,0) (e,f)) :
    b=d ∧ b=f ∧ b≠0 := by
  have ht0 : b*(r-s) ≠ 0 := by
    convert hp.2.1 using 1
    dsimp [turn,cross]
    ring
  have ht1 : d*(s-t) ≠ 0 := by
    convert hp.2.2.2.1 using 1
    dsimp [turn,cross]
    ring
  have ht2 : f*(t-r) ≠ 0 := by
    convert hp.2.2.2.2.2 using 1
    dsimp [turn,cross]
    ring
  have hm1 : (r-s)*b+(s-t)*d+(t-r)*f=0 := by
    dsimp [hexA,hexSum,cross] at ha
    linear_combination ha
  have hm2 : (r-s)*b^2+(s-t)*d^2+(t-r)*f^2=0 := by
    dsimp [hexE,hexSum,cross] at he
    linear_combination he
  have hh := three_weighted_heights (r-s) (s-t) (t-r) b d f
    (mul_ne_zero_iff.mp ht0).2 (mul_ne_zero_iff.mp ht1).2
    (mul_ne_zero_iff.mp ht2).2 (by ring) hm1 hm2
  exact ⟨hh.1,hh.2,(mul_ne_zero_iff.mp ht0).1⟩


def hexAffine (a b c d x y : F) (p : F × F) : F × F :=
  (a*p.1+b*p.2+x,c*p.1+d*p.2+y)
lemma hex_turn_affine (a b c d x y : F) (p q r : F × F) :
    turn (hexAffine a b c d x y p) (hexAffine a b c d x y q)
      (hexAffine a b c d x y r) = (a*d-b*c)*turn p q r := by
  dsimp [turn,cross,hexAffine]
  ring
lemma hex_proper_affine (a b c d x y : F) (hd : a*d-b*c ≠ 0)
    (p0 p1 p2 p3 p4 p5 : F × F) (hp : HexProper p0 p1 p2 p3 p4 p5) :
    HexProper (hexAffine a b c d x y p0) (hexAffine a b c d x y p1)
      (hexAffine a b c d x y p2) (hexAffine a b c d x y p3)
      (hexAffine a b c d x y p4) (hexAffine a b c d x y p5) := by
  rcases hp with ⟨h0,h1,h2,h3,h4,h5⟩
  simp only [HexProper,hex_turn_affine]
  exact ⟨mul_ne_zero hd h0,mul_ne_zero hd h1,mul_ne_zero hd h2,
    mul_ne_zero hd h3,mul_ne_zero hd h4,mul_ne_zero hd h5⟩
set_option maxHeartbeats 8000000 in
lemma hex_moments_affine (a b c d x y : F)
    (p0 p1 p2 p3 p4 p5 : F × F)
    (hA : hexA p0 p1 p2 p3 p4 p5=0)
    (hB : hexB p0 p1 p2 p3 p4 p5=0)
    (hE : hexE p0 p1 p2 p3 p4 p5=0)
    : hexA (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=0 ∧
    hexB (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=0 ∧
    hexE (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=0 ∧
    (4*hexC (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)*hexH (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5) - (hexG (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5))^2) =
      (a*d-b*c)^4*(4*hexC p0 p1 p2 p3 p4 p5*hexH p0 p1 p2 p3 p4 p5-(hexG p0 p1 p2 p3 p4 p5)^2) := by
  have hC : hexC (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=(a*d-b*c)*(a^2*hexC p0 p1 p2 p3 p4 p5+a*b*hexG p0 p1 p2 p3 p4 p5+b^2*hexH p0 p1 p2 p3 p4 p5) := by
    dsimp [hexA,hexB,hexE,hexC,hexG,hexH,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*(4*x*(a*hB+b*hE)+6*x^2*hA)
  have hG : hexG (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=(a*d-b*c)*(2*a*c*hexC p0 p1 p2 p3 p4 p5+(a*d+b*c)*hexG p0 p1 p2 p3 p4 p5+2*b*d*hexH p0 p1 p2 p3 p4 p5) := by
    dsimp [hexA,hexB,hexE,hexC,hexG,hexH,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*(4*y*(a*hB+b*hE)+4*x*(c*hB+d*hE)+12*x*y*hA)
  have hH : hexH (hexAffine a b c d x y p0) (hexAffine a b c d x y p1) (hexAffine a b c d x y p2) (hexAffine a b c d x y p3) (hexAffine a b c d x y p4) (hexAffine a b c d x y p5)=(a*d-b*c)*(c^2*hexC p0 p1 p2 p3 p4 p5+c*d*hexG p0 p1 p2 p3 p4 p5+d^2*hexH p0 p1 p2 p3 p4 p5) := by
    dsimp [hexA,hexB,hexE,hexC,hexG,hexH,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*(4*y*(c*hB+d*hE)+6*y^2*hA)
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [hexA,hexB,hexE,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*hA
  · dsimp [hexA,hexB,hexE,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*(a*hB+b*hE+3*x*hA)
  · dsimp [hexA,hexB,hexE,hexSum,cross,hexAffine] at *
    linear_combination (a*d-b*c)*(c*hB+d*hE+3*y*hA)
  · rw [hC,hG,hH]
    ring


lemma hex_normalize (p q r : F × F) (ht : turn p q r ≠ 0) :
    ∃ a b c d x y : F, a*d-b*c ≠ 0 ∧
      hexAffine a b c d x y p=(0,0) ∧
      hexAffine a b c d x y q=(1,0) ∧
      hexAffine a b c d x y r=(0,1) := by
  let D := turn p q r
  have hD : D ≠ 0 := ht
  refine ⟨(r.2-p.2)/D, -(r.1-p.1)/D,
    -(q.2-p.2)/D, (q.1-p.1)/D,
    ((r.1-p.1)*p.2-(r.2-p.2)*p.1)/D,
    ((q.2-p.2)*p.1-(q.1-p.1)*p.2)/D, ?_, ?_, ?_, ?_⟩
  · have hh : (r.2-p.2)/D*((q.1-p.1)/D)-
        (-(r.1-p.1)/D)*(-(q.2-p.2)/D)=1/D := by
      dsimp [D,turn,cross] at *
      field_simp
    rw [hh]
    exact one_div_ne_zero hD
  · ext <;> dsimp [hexAffine] <;> field_simp <;> ring
  · ext <;> dsimp [hexAffine] <;> field_simp [hD] <;> dsimp [D,turn,cross] <;> ring
  · ext <;> dsimp [hexAffine] <;> field_simp [hD] <;> dsimp [D,turn,cross] <;> ring

lemma hex_even_collinear (p0 p1 p2 p3 p4 p5 : F × F) (h2 : (2:F) ≠ 0)
    (hA : hexA p0 p1 p2 p3 p4 p5=0)
    (hB : hexB p0 p1 p2 p3 p4 p5=0)
    (hE : hexE p0 p1 p2 p3 p4 p5=0)
    (hz : 4*hexC p0 p1 p2 p3 p4 p5*hexH p0 p1 p2 p3 p4 p5-
      (hexG p0 p1 p2 p3 p4 p5)^2=0)
    (hp : HexProper p0 p1 p2 p3 p4 p5) : turn p0 p2 p4=0 := by
  by_contra hn
  rcases hex_normalize p0 p2 p4 hn with ⟨a,b,c,d,x,y,hd,n0,n2,n4⟩
  have hm := hex_moments_affine a b c d x y p0 p1 p2 p3 p4 p5 hA hB hE
  have ht := hex_proper_affine a b c d x y hd p0 p1 p2 p3 p4 p5 hp
  rw [n0,n2,n4] at hm ht
  have hc := hex_triangle_impossible
    (hexAffine a b c d x y p1).1 (hexAffine a b c d x y p1).2
    (hexAffine a b c d x y p3).1 (hexAffine a b c d x y p3).2
    (hexAffine a b c d x y p5).1 (hexAffine a b c d x y p5).2
    h2 hm.1 hm.2.1 hm.2.2.1 ht
  apply hc
  rw [hm.2.2.2,hz,mul_zero]


theorem hex_parallel_lines (p0 p1 p2 p3 p4 p5 : F × F) (h2 : (2:F) ≠ 0)
    (hA : hexA p0 p1 p2 p3 p4 p5=0)
    (hB : hexB p0 p1 p2 p3 p4 p5=0)
    (hE : hexE p0 p1 p2 p3 p4 p5=0)
    (hz : 4*hexC p0 p1 p2 p3 p4 p5*hexH p0 p1 p2 p3 p4 p5-
      (hexG p0 p1 p2 p3 p4 p5)^2=0)
    (hp : HexProper p0 p1 p2 p3 p4 p5) :
    ∃ a b c d : F, (a≠0 ∨ b≠0) ∧ c≠d ∧
      a*p0.1+b*p0.2=c ∧ a*p2.1+b*p2.2=c ∧ a*p4.1+b*p4.2=c ∧
      a*p1.1+b*p1.2=d ∧ a*p3.1+b*p3.2=d ∧ a*p5.1+b*p5.2=d := by
  have hcol := hex_even_collinear p0 p1 p2 p3 p4 p5 h2 hA hB hE hz hp
  have hturn : turn p0 p2 p1 ≠ 0 := by
    intro hh
    apply hp.2.1
    dsimp [turn,cross] at *
    linear_combination -hh
  rcases hex_normalize p0 p2 p1 hturn with ⟨a,b,c,d,x,y,hd,n0,n2,n1⟩
  have hm := hex_moments_affine a b c d x y p0 p1 p2 p3 p4 p5 hA hB hE
  have ht := hex_proper_affine a b c d x y hd p0 p1 p2 p3 p4 p5 hp
  have hy4 : (hexAffine a b c d x y p4).2=0 := by
    have hh := hex_turn_affine a b c d x y p0 p2 p4
    rw [n0,n2,hcol,mul_zero] at hh
    simpa [turn,cross] using hh
  have n4 : hexAffine a b c d x y p4=((hexAffine a b c d x y p4).1,0) :=
    Prod.ext rfl hy4
  have hmA := hm.1
  have hmE := hm.2.2.1
  rw [n0,n1,n2,n4] at hmA hmE ht
  have hh := hex_axis_parallel 0 1 (hexAffine a b c d x y p4).1
    0 1 (hexAffine a b c d x y p3).1 (hexAffine a b c d x y p3).2
    (hexAffine a b c d x y p5).1 (hexAffine a b c d x y p5).2 hmA hmE ht
  have hnon : c≠0 ∨ d≠0 := by
    by_cases hc : c=0
    · right
      intro hdd
      apply hd
      simp [hc,hdd]
    · exact Or.inl hc
  have hdist : -y ≠ 1-y := by
    intro hh
    have hbad : (1:F)=0 := by linear_combination -hh
    exact one_ne_zero hbad
  refine ⟨c,d,-y,1-y,hnon,hdist,?_,?_,?_,?_,?_,?_⟩
  · have hn := congrArg Prod.snd n0
    dsimp [hexAffine] at hn
    linear_combination hn
  · have hn := congrArg Prod.snd n2
    dsimp [hexAffine] at hn
    linear_combination hn
  · dsimp [hexAffine] at hy4
    linear_combination hy4
  · have hn := congrArg Prod.snd n1
    dsimp [hexAffine] at hn
    linear_combination hn
  · have hn := hh.1
    dsimp [hexAffine] at hn
    linear_combination -hn
  · have hn := hh.2.1
    dsimp [hexAffine] at hn
    linear_combination -hn
end Heptagon
