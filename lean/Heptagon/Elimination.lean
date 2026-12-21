import Mathlib

set_option autoImplicit false

/-!
Kernel-checked algebraic eliminations for the normalized heptagon moment equations.
The nonzero-numerator case is in Section 5. The last two theorems handle the
zero-numerator normal forms of Section 4. Normalization and pole classification
are outside this file.
-/

namespace Heptagon

variable {F : Type*} [Field F]

def cross (p q : F × F) : F := p.1*q.2-q.1*p.2

def cyclicSum (f : (F × F) → (F × F) → F)
    (p0 p1 p2 p3 p4 p5 p6 : F × F) : F :=
  f p0 p1+f p1 p2+f p2 p3+f p3 p4+f p4 p5+f p5 p6+f p6 p0

def SixMoments (p0 p1 p2 p3 p4 p5 p6 : F × F) : Prop :=
  cyclicSum cross p0 p1 p2 p3 p4 p5 p6 = 0 ∧
  cyclicSum (fun p q => cross p q*(p.1+q.1)) p0 p1 p2 p3 p4 p5 p6 = 0 ∧
  cyclicSum (fun p q => cross p q*(p.1^2+p.1*q.1+q.1^2)) p0 p1 p2 p3 p4 p5 p6 = 0 ∧
  cyclicSum (fun p q => cross p q*(p.2+q.2)) p0 p1 p2 p3 p4 p5 p6 = 0 ∧
  cyclicSum (fun p q => cross p q*(2*p.1*p.2+p.1*q.2+q.1*p.2+2*q.1*q.2))
    p0 p1 p2 p3 p4 p5 p6 = 0 ∧
  cyclicSum (fun p q => cross p q*(p.2^2+p.2*q.2+q.2^2)) p0 p1 p2 p3 p4 p5 p6 = 0

def momentA (u z d v r s t : F) : F :=
  1-u-z*r+(u-d)*s+(z-v)*t

def momentB (u z d v r s t : F) : F :=
  1-u^2+(u*s-z*r)*(u+z)+(z*t-d*s)*(z+d)-v*t*(d+v)

def momentC (u z d v r s t : F) : F :=
  1-u^3+(u*s-z*r)*(u^2+u*z+z^2)+(z*t-d*s)*(z^2+z*d+d^2)-v*t*(d^2+d*v+v^2)

def momentE (u z d v h r s t : F) : F :=
  h+1-u*(1+r)+(u*s-z*r)*(r+s)+(z*t-d*s)*(s+t)-v*t^2

def momentG (u z d v h r s t : F) : F :=
  2*h+1-u^2*(1+2*r)+(u*s-z*r)*(2*u*r+u*s+z*r+2*z*s)
    +(z*t-d*s)*(2*z*s+z*t+d*s+2*d*t)-v*(2*d+v)*t^2

def momentH (u z d v h r s t : F) : F :=
  h^2+h+1-u*(1+r+r^2)+(u*s-z*r)*(r^2+r*s+s^2)
    +(z*t-d*s)*(s^2+s*t+t^2)-v*t^3

lemma linear_r (u z d v r s t : F)
    (ha : momentA u z d v r s t = 0)
    (hb : momentB u z d v r s t = 0)
    (hc : momentC u z d v r s t = 0) :
    v*d*z*r+(u-1)*((d-1)*(z-1)+v*(d+z-1)) = 0 := by
  unfold momentA at ha
  unfold momentB at hb
  unfold momentC at hc
  linear_combination (-d*u-d*v-d*z-u*v-u*z-v*z)*ha+(d+u+v+z)*hb-hc

lemma linear_t (u z d v r s t : F)
    (ha : momentA u z d v r s t = 0)
    (hb : momentB u z d v r s t = 0)
    (hc : momentC u z d v r s t = 0) :
    v*(u-v)*(z-v)*t+(u-1)*(d-1)*(z-1) = 0 := by
  unfold momentA at ha
  unfold momentB at hb
  unfold momentC at hc
  linear_combination (-d*u-d*z-u*z)*ha+(d+u+z)*hb-hc

set_option maxHeartbeats 4000000 in
lemma first_identity (u z d v h : F)
    (hd : d ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (hD : u-d ≠ 0) (hL : u-v ≠ 0) (hP : z-v ≠ 0) :
    let r := -(u-1)*((d-1)*(z-1)+v*(d+z-1))/(v*d*z)
    let t := -(u-1)*(d-1)*(z-1)/(v*(u-v)*(z-v))
    let s := ((u-1)+z*r-(z-v)*t)/(u-d)
    (u-d)*(u-v)*d*z*(z-v)*
      (momentG u z d v h r s t-2*momentE u z d v h r s t) =
      2*(u-1)^2*(d-1)*(z-1)*(v-1)^2*(d+z-1) := by
  dsimp
  unfold momentG momentE
  field_simp
  ring

lemma first_elimination (u z d v h r s t : F)
    (h2 : (2 : F) ≠ 0)
    (hd : d ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (hD : u-d ≠ 0) (hL : u-v ≠ 0) (hP : z-v ≠ 0)
    (hu : u-1 ≠ 0) (hd1 : d-1 ≠ 0) (hz1 : z-1 ≠ 0) (hv1 : v-1 ≠ 0)
    (ha : momentA u z d v r s t = 0)
    (hb : momentB u z d v r s t = 0)
    (hc : momentC u z d v r s t = 0)
    (he : momentE u z d v h r s t = 0)
    (hg : momentG u z d v h r s t = 0) : d+z=1 := by
  have hr := linear_r u z d v r s t ha hb hc
  have ht := linear_t u z d v r s t ha hb hc
  have er : r = -(u-1)*((d-1)*(z-1)+v*(d+z-1))/(v*d*z) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hv hd) hz)).2
    linear_combination hr
  have et : t = -(u-1)*(d-1)*(z-1)/(v*(u-v)*(z-v)) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hv hL) hP)).2
    linear_combination ht
  have es : s = ((u-1)+z*r-(z-v)*t)/(u-d) := by
    apply (eq_div_iff hD).2
    unfold momentA at ha
    linear_combination ha
  have hid := first_identity u z d v h hd hz hv hD hL hP
  dsimp at hid
  rw [← er, ← et, ← es] at hid
  rw [hg, he] at hid
  have hp : 2*(u-1)^2*(d-1)*(z-1)*(v-1)^2*(d+z-1)=0 := by
    linear_combination -hid
  have hn : 2*(u-1)^2*(d-1)*(z-1)*(v-1)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hu)) hd1) hz1)
      (pow_ne_zero 2 hv1)
  have hk : d+z-1=0 := (mul_eq_zero.mp hp).resolve_left hn
  exact sub_eq_zero.mp hk

set_option maxHeartbeats 6000000 in
lemma second_E_identity (u z v : F)
    (hv : v ≠ 0) (hL : u-v ≠ 0) (hP : z-v ≠ 0) (hD : u+z-1 ≠ 0) :
    let r := (1-u)/v
    let t := (1-u)*(1-z)*z/(v*(u-v)*(z-v))
    let s := -(u-1)*(-u*v+u*z+v^2-v*z+z^2-z)/(v*(u-v)*(u+z-1))
    let h := -z*(u-1)*(v-1)^2*(u-v+z-1)/(v*(u-v)*(z-v)*(u+z-1))
    momentE u z (1-z) v h r s t = 0 := by
  dsimp
  unfold momentE
  field_simp
  ring

set_option maxHeartbeats 10000000 in
lemma second_H_identity (u z v : F)
    (hv : v ≠ 0) (hL : u-v ≠ 0) (hP : z-v ≠ 0) (hD : u+z-1 ≠ 0) :
    let r := (1-u)/v
    let t := (1-u)*(1-z)*z/(v*(u-v)*(z-v))
    let s := -(u-1)*(-u*v+u*z+v^2-v*z+z^2-z)/(v*(u-v)*(u+z-1))
    let h := -z*(u-1)*(v-1)^2*(u-v+z-1)/(v*(u-v)*(z-v)*(u+z-1))
    (u-1)*(v-1)*momentH u z (1-z) v h r s t = v*h*(1-u-r+u*h) := by
  dsimp
  unfold momentH
  field_simp
  ring

lemma second_elimination (u z d v h r s t : F)
    (hd : d ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (hD : u-d ≠ 0) (hL : u-v ≠ 0) (hP : z-v ≠ 0)
    (hk : d+z=1)
    (ha : momentA u z d v r s t = 0)
    (hb : momentB u z d v r s t = 0)
    (hc : momentC u z d v r s t = 0)
    (he : momentE u z d v h r s t = 0) :
    (u-1)*(v-1)*momentH u z d v h r s t = v*h*(1-u-r+u*h) := by
  have ed : d=1-z := by linear_combination hk
  subst d
  have hDz : u+z-1 ≠ 0 := by
    convert hD using 1
    ring
  have hr := linear_r u z (1-z) v r s t ha hb hc
  have ht := linear_t u z (1-z) v r s t ha hb hc
  have hp : (1-z)*z*(v*r-(1-u))=0 := by linear_combination hr
  have hvr : v*r=1-u := sub_eq_zero.mp
    ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero hd hz))
  have er : r=(1-u)/v := by
    apply (eq_div_iff hv).2
    linear_combination hvr
  have et : t=(1-u)*(1-z)*z/(v*(u-v)*(z-v)) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hv hL) hP)).2
    linear_combination ht
  have es0 : s=((u-1)+z*r-(z-v)*t)/(u+z-1) := by
    apply (eq_div_iff hDz).2
    unfold momentA at ha
    linear_combination ha
  have es : s=-(u-1)*(-u*v+u*z+v^2-v*z+z^2-z)/(v*(u-v)*(u+z-1)) := by
    rw [es0, er, et]
    field_simp
    ring
  let h0 := -z*(u-1)*(v-1)^2*(u-v+z-1)/(v*(u-v)*(z-v)*(u+z-1))
  have he0 : momentE u z (1-z) v h0 r s t=0 := by
    rw [er, es, et]
    exact second_E_identity u z v hv hL hP hDz
  have eh : h=h0 := by
    unfold momentE at he he0
    linear_combination he-he0
  rw [er, es, et, eh]
  exact second_H_identity u z v hv hL hP hDz

theorem normalized_moment_contradiction (u z d v h r s t : F)
    (h2 : (2 : F) ≠ 0)
    (hn : d*v*z*(u-d)*(u-v)*(z-v)*(u-1)*(v-1)*(z-1)*(d-1) ≠ 0)
    (hvh : v*h ≠ 0) (hnc : 1-u-r+u*h ≠ 0)
    (ha : momentA u z d v r s t = 0)
    (hb : momentB u z d v r s t = 0)
    (hc : momentC u z d v r s t = 0)
    (he : momentE u z d v h r s t = 0)
    (hg : momentG u z d v h r s t = 0)
    (hh : momentH u z d v h r s t = 0) : False := by
  simp only [mul_ne_zero_iff] at hn
  rcases hn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,hv⟩,hz⟩,hD⟩,hL⟩,hP⟩,hu⟩,hv1⟩,hz1⟩,hd1⟩
  have hk := first_elimination u z d v h r s t h2 hd hz hv hD hL hP hu hd1 hz1 hv1
    ha hb hc he hg
  have hid := second_elimination u z d v h r s t hd hz hv hD hL hP hk ha hb hc he
  rw [hh, mul_zero] at hid
  exact (mul_ne_zero hvh hnc) hid.symm

theorem normalized_heptagon_impossible (u z d v h r s t : F)
    (h2 : (2 : F) ≠ 0)
    (hn : d*v*z*(u-d)*(u-v)*(z-v)*(u-1)*(v-1)*(z-1)*(d-1) ≠ 0)
    (hvh : v*h ≠ 0) (hnc : 1-u-r+u*h ≠ 0)
    (hm : SixMoments (0,0) (1,h) (0,1) (u,r) (z,s) (d,t) (v,0)) : False := by
  rcases hm with ⟨ha,hb,hc,he,hg,hh⟩
  dsimp [cyclicSum, cross] at ha hb hc he hg hh
  apply normalized_moment_contradiction u z d v h r s t h2 hn hvh hnc
  · unfold momentA
    linear_combination ha
  · unfold momentB
    linear_combination hb
  · unfold momentC
    linear_combination hc
  · unfold momentE
    linear_combination he
  · unfold momentG
    linear_combination hg
  · unfold momentH
    linear_combination hh

/-- The normalized elimination in Section 5. The name is retained for compatibility with the first release. -/
theorem section_four (u z d v h r s t : F)
    (hchar : ringChar F ≠ 2)
    (hn : d*v*z*(u-d)*(u-v)*(z-v)*(u-1)*(v-1)*(z-1)*(d-1) ≠ 0)
    (hvh : v*h ≠ 0) (hnc : 1-u-r+u*h ≠ 0)
    (hm : SixMoments (0,0) (1,h) (0,1) (u,r) (z,s) (d,t) (v,0)) : False := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    exact hchar (CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
  exact normalized_heptagon_impossible u z d v h r s t h2 hn hvh hnc hm

theorem lambda_zero_first_impossible (a b c f z : F)
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hz1 : z-1 ≠ 0)
    (hm : SixMoments (0,0) (1,a) (0,-c) (1,a+b)
      (z,(a+b)*z) (0,-f*z) (z,0)) : False := by
  rcases hm with ⟨_,_,_,he,hg,_⟩
  dsimp [cyclicSum, cross] at he hg
  have hp : -2*b*c*(z-1)=0 := by
    linear_combination hg-2*z*he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hb) hc) hz1) hp

theorem lambda_zero_second_impossible (a b c f z : F)
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hf : f ≠ 0) (hz : z ≠ 0) (hz1 : z-1 ≠ 0)
    (hm : SixMoments (0,0) (1,a) (0,-c)
      (z,(a+b)*z+c*(z-1)) (0,-c-f*z) (1,f*(1-z)) (z,0)) : False := by
  rcases hm with ⟨_,_,_,he,hg,hh⟩
  dsimp [cyclicSum, cross] at he hg hh
  have hp : (2*c*(z-1))*(a-f*(z-1)^2)=0 := by
    linear_combination hg-2*z*he
  have hpre : 2*c*(z-1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc) hz1
  have ea : a=f*(z-1)^2 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hpre)
  rw [ea] at he hh
  have hprod : b*c*f*z^2=0 := by
    linear_combination hh-(b*z+c*z-2*c+f*z^3-2*f*z^2)*he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hf) (pow_ne_zero 2 hz)) hprod

end Heptagon
