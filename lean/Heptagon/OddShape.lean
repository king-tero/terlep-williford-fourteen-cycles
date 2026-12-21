import Heptagon.CountDefs
set_option autoImplicit false
namespace Heptagon
variable {F : Type*} [Field F]

def oddShape (u w h v r : F) : Fin 6 → F × F :=
  ![(0,0),(u,0),(v,w),(u+r*v,r*w),(h*v,h*w),
    (u+((h-1)*r/h)*v,((h-1)*r/h)*w)]

lemma oddShape_moments (u w h v r : F) (hh : h≠0) :
    let P := oddShape u w h v r
    hexA (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=0 ∧
    hexB (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=0 ∧
    hexE (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=0 ∧
    h*hexC (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=r*u*v^2*w*(h-1)*(h+r) ∧
    h*hexG (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=2*r*u*v*w^2*(h-1)*(h+r) ∧
    h*hexH (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)=r*u*w^3*(h-1)*(h+r) := by
  dsimp [oddShape,hexA,hexB,hexC,hexE,hexG,hexH,hexSum,cross]
  repeat' constructor
  all_goals field_simp
  all_goals ring

lemma oddShape_turns (u w h v r : F) (hh : h≠0) :
    let P := oddShape u w h v r
    turn (P 5) (P 0) (P 1) = r*u*w*(h-1)/h ∧
    turn (P 0) (P 1) (P 2) = u*w ∧
    turn (P 1) (P 2) (P 3) = -r*u*w ∧
    turn (P 2) (P 3) (P 4) = u*w*(h-1) ∧
    turn (P 3) (P 4) (P 5) = r*u*w/h ∧
    turn (P 4) (P 5) (P 0) = -h*u*w := by
  dsimp [oddShape,turn,cross]
  repeat' constructor
  all_goals field_simp
  all_goals ring



lemma oddShape_side_standard (u w h v : F) (hh : h≠0) :
    (∀ i, (oddShape u w h v (-h) i).1 ≠
      (oddShape u w h v (-h) (i+1)).1) ↔ SideOK u v h := by
  have ht : (h-1)*(-h)/h=1-h := by field_simp; ring
  constructor
  · intro hs
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro he
      apply hs 0
      dsimp [oddShape]
      linear_combination -he
    · intro he
      apply hs 1
      dsimp [oddShape]
      linear_combination he
    · intro he
      apply hs 2
      dsimp [oddShape]
      linear_combination -he
    · intro he
      apply hs 3
      dsimp [oddShape]
      linear_combination he
    · intro he
      apply hs 4
      dsimp [oddShape]
      rw [ht]
      linear_combination -he
    · intro he
      apply hs 5
      dsimp [oddShape]
      rw [ht]
      linear_combination he
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i
    · intro he
      dsimp [oddShape] at he
      apply h0
      linear_combination -he
    · intro he
      dsimp [oddShape] at he
      apply h1
      linear_combination he
    · intro he
      dsimp [oddShape] at he
      apply h2
      linear_combination -he
    · intro he
      dsimp [oddShape] at he
      apply h3
      linear_combination he
    · intro he
      dsimp [oddShape] at he
      rw [ht] at he
      apply h4
      linear_combination -he
    · intro he
      dsimp [oddShape] at he
      rw [ht] at he
      apply h5
      linear_combination he

lemma oddShape_test_of_ok (u w h v r : F) (ho : OddOK u w h v r) :
    HexTest (oddShape u w h v r) := by
  rcases ho with ⟨hu,hw,hh,hh1,hr,hcase⟩
  have hs : ∀ i, (oddShape u w h v r i).1 ≠
      (oddShape u w h v r (i+1)).1 := by
    rcases hcase with ⟨rfl,hs⟩ | ⟨_,rfl⟩
    · exact (oddShape_side_standard u w h v hh).2 hs
    · intro i
      fin_cases i <;> simp [oddShape,hu,Ne.symm hu]
  have ht := oddShape_turns u w h v r hh
  have hm := oddShape_moments u w h v r hh
  dsimp only at ht hm
  have hp : HexProper (oddShape u w h v r 0) (oddShape u w h v r 1)
      (oddShape u w h v r 2) (oddShape u w h v r 3)
      (oddShape u w h v r 4) (oddShape u w h v r 5) := by
    unfold HexProper
    rw [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2]
    have hm1 : h-1≠0 := sub_ne_zero.mpr hh1
    simp only [ne_eq,mul_eq_zero,div_eq_zero_iff,neg_eq_zero]
    tauto
  refine ⟨rfl,rfl,hs,hp,hm.1,hm.2.1,?_,?_,?_,?_⟩
  · apply (mul_eq_zero.mp ?_).resolve_left hh
    rcases hcase with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · simpa using hm.2.2.2.1
    · simpa using hm.2.2.2.1
  · rw [hm.2.2.1,mul_zero]
  · have hg := hm.2.2.2.2.1
    have hg0 : h*hexG (oddShape u w h v r 0) (oddShape u w h v r 1)
        (oddShape u w h v r 2) (oddShape u w h v r 3)
        (oddShape u w h v r 4) (oddShape u w h v r 5)=0 := by
      rcases hcase with ⟨rfl,_⟩ | ⟨_,rfl⟩ <;> simpa using hg
    rw [(mul_eq_zero.mp hg0).resolve_left hh,mul_zero]
  · have hH := hm.2.2.2.2.2
    rcases hcase with ⟨rfl,_⟩ | ⟨h3,_⟩
    · have hH0 : h*hexH (oddShape u w h v (-h) 0) (oddShape u w h v (-h) 1)
          (oddShape u w h v (-h) 2) (oddShape u w h v (-h) 3)
          (oddShape u w h v (-h) 4) (oddShape u w h v (-h) 5)=0 := by
        simpa using hH
      rw [(mul_eq_zero.mp hH0).resolve_left hh,mul_zero]
    · have h6 : (6:F)=0 := by linear_combination 2*h3
      rw [h6,zero_mul]


lemma oddShape_ok_of_test (u w h v r : F) (h2 : (2:F)≠0)
    (ho : HexTest (oddShape u w h v r)) : OddOK u w h v r := by
  rcases ho with ⟨_,_,hs,hp,_,_,hC,_,_,hH⟩
  have hh : h≠0 := by
    intro he
    have ht := hp.2.2.2.2.2
    apply ht
    simp [oddShape,turn,cross,he]
  have ht := oddShape_turns u w h v r hh
  dsimp only at ht
  have hu : u≠0 := by
    have h := hp.2.1
    rw [ht.2.1] at h
    exact (mul_ne_zero_iff.mp h).1
  have hw : w≠0 := by
    have h := hp.2.1
    rw [ht.2.1] at h
    exact (mul_ne_zero_iff.mp h).2
  have hr : r≠0 := by
    intro he
    have h := hp.2.2.1
    rw [ht.2.2.1,he] at h
    simp at h
  have hh1 : h≠1 := by
    intro he
    have h := hp.2.2.2.1
    rw [ht.2.2.2.1,he] at h
    simp at h
  have hm1 : h-1≠0 := sub_ne_zero.mpr hh1
  have hm := oddShape_moments u w h v r hh
  dsimp only at hm
  have hprod : v=0 ∨ h+r=0 := by
    have hc := hm.2.2.2.1
    rw [hC,mul_zero] at hc
    have hc' : r*u*v^2*w*(h-1)*(h+r)=0 := hc.symm
    simpa [mul_eq_zero,hu,hw,hr,hm1,pow_eq_zero_iff] using hc'
  refine ⟨hu,hw,hh,hh1,hr,?_⟩
  by_cases hrh : r=-h
  · left
    refine ⟨hrh,?_⟩
    subst r
    exact (oddShape_side_standard u w h v hh).1 hs
  · have hsum : h+r≠0 := by
      intro he
      apply hrh
      linear_combination he
    have hv : v=0 := hprod.resolve_right hsum
    right
    refine ⟨?_,hv⟩
    have h6 : (6:F)=0 := by
      have hH' := hm.2.2.2.2.2
      have hmul : (6:F)*(r*u*w^3*(h-1)*(h+r))=0 := by
        linear_combination -6*hH' + h*hH
      simpa [mul_eq_zero,hu,hw,hr,hm1,hsum,pow_eq_zero_iff] using hmul
    have hmul : (2:F)*3=0 := by linear_combination h6
    exact (mul_eq_zero.mp hmul).resolve_left h2

lemma rootHex_shape (z : RootHex F) (h2 : (2:F)≠0) :
    ∃ u w h v r : F, z.val=oddShape u w h v r := by
  let P := z.val
  have htest : HexTest P := z.property
  rcases htest with ⟨h0,h1,hs,hp,hA,hB,hC,hE,hG,hH⟩
  change P 0=(0,0) at h0
  let u := (P 1).1
  let w := (P 2).2
  let v := (P 2).1
  have hp1 : P 1=(u,0) := Prod.ext rfl h1
  have hp2 : P 2=(v,w) := rfl
  have huw : u*w≠0 := by
    convert hp.2.1 using 1
    rw [h0,hp1,hp2]
    dsimp [turn,cross]
    ring
  have hu := (mul_ne_zero_iff.mp huw).1
  have hw := (mul_ne_zero_iff.mp huw).2
  have hE0 := (mul_eq_zero.mp hE).resolve_left h2
  have hG0 := (mul_eq_zero.mp hG).resolve_left h2
  have hz : 4*hexC (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)*
      hexH (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)-
      (hexG (P 0) (P 1) (P 2) (P 3) (P 4) (P 5))^2=0 := by
    rw [hC,hG0]
    ring
  rcases hex_parallel_lines (P 0) (P 1) (P 2) (P 3) (P 4) (P 5)
    h2 hA hB hE0 hz hp with ⟨a,b,c,d,hn,_,l0,l2,l4,l1,l3,l5⟩
  rw [h0] at l0
  have hc : c=0 := by simpa using l0.symm
  rw [hp2,hc] at l2
  rw [hp1] at l1
  dsimp only [Prod.fst,Prod.snd] at l2 l1
  have ha : a≠0 := by
    intro he
    have hb : b=0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hw
      linear_combination l2-v*he
    rcases hn with hn | hn
    · exact hn he
    · exact hn hb
  have n4 : w*(P 4).1-v*(P 4).2=0 := by
    apply (mul_eq_zero.mp (show a*(w*(P 4).1-v*(P 4).2)=0 by
      linear_combination w*l4-(P 4).2*l2+w*hc)).resolve_left ha
  have n3 : w*((P 3).1-u)-v*(P 3).2=0 := by
    apply (mul_eq_zero.mp (show a*(w*((P 3).1-u)-v*(P 3).2)=0 by
      linear_combination w*l3-w*l1-(P 3).2*l2)).resolve_left ha
  have n5 : w*((P 5).1-u)-v*(P 5).2=0 := by
    apply (mul_eq_zero.mp (show a*(w*((P 5).1-u)-v*(P 5).2)=0 by
      linear_combination w*l5-w*l1-(P 5).2*l2)).resolve_left ha
  let h := (P 4).2/w
  let r := (P 3).2/w
  let t := (P 5).2/w
  have hp3 : P 3=(u+r*v,r*w) := by
    ext
    · dsimp [r]
      field_simp
      linear_combination n3
    · dsimp [r]
      field_simp
  have hp4 : P 4=(h*v,h*w) := by
    ext
    · dsimp [h]
      field_simp
      linear_combination n4
    · dsimp [h]
      field_simp
  have hp5 : P 5=(u+t*v,t*w) := by
    ext
    · dsimp [t]
      field_simp
      linear_combination n5
    · dsimp [t]
      field_simp
  have hh : h≠0 := by
    intro he
    have ht := hp.2.2.2.2.2
    apply ht
    rw [hp4,hp5,h0,he]
    dsimp [turn,cross]
    ring
  have hrel : h*r-h*t-r=0 := by
    have heq : u*w^2*(h*r-h*t-r)=0 := by
      rw [h0,hp1,hp2,hp3,hp4,hp5] at hE0
      dsimp [hexE,hexSum,cross] at hE0
      linear_combination hE0
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hu (pow_ne_zero 2 hw))
  have ht : t=(h-1)*r/h := by
    apply (eq_div_iff hh).2
    linear_combination -hrel
  refine ⟨u,w,h,v,r,?_⟩
  change P=oddShape u w h v r
  funext i
  fin_cases i
  · exact h0
  · exact hp1
  · exact hp2
  · exact hp3
  · exact hp4
  · simpa [oddShape,ht] using hp5


def oddToRoot (z : OddData F) : RootHex F :=
  ⟨oddShape z.val.1 z.val.2.1 z.val.2.2.1 z.val.2.2.2.1 z.val.2.2.2.2,
    oddShape_test_of_ok _ _ _ _ _ z.property⟩

lemma oddToRoot_injective : Function.Injective (@oddToRoot F _) := by
  intro z z' he
  rcases z with ⟨⟨u,w,h,v,r⟩,ho⟩
  rcases z' with ⟨⟨u',w',h',v',r'⟩,ho'⟩
  have hf := congrArg Subtype.val he
  have heu := congrArg (fun P => (P 1).1) hf
  have hew := congrArg (fun P => (P 2).2) hf
  have hev := congrArg (fun P => (P 2).1) hf
  change u=u' at heu
  change w=w' at hew
  change v=v' at hev
  subst u'
  subst w'
  subst v'
  have heh := congrArg (fun P => (P 4).2) hf
  have her := congrArg (fun P => (P 3).2) hf
  change h*w=h'*w at heh
  change r*w=r'*w at her
  have hw : w≠0 := ho.2.1
  have heh' : h=h' := mul_right_cancel₀ hw heh
  have her' : r=r' := mul_right_cancel₀ hw her
  subst h'
  subst r'
  rfl

theorem odd_hex_equiv (F : Type*) [Field F] (h2 : (2:F)≠0) :
    Nonempty (RootHex F ≃ OddData F) := by
  have hsurj : Function.Surjective (@oddToRoot F _) := by
    intro z
    rcases rootHex_shape z h2 with ⟨u,w,h,v,r,he⟩
    have ho : OddOK u w h v r := by
      apply oddShape_ok_of_test u w h v r h2
      rw [←he]
      exact z.property
    refine ⟨⟨(u,w,h,v,r),ho⟩,?_⟩
    apply Subtype.ext
    exact he.symm
  exact ⟨(Equiv.ofBijective (@oddToRoot F _) ⟨oddToRoot_injective,hsurj⟩).symm⟩
end Heptagon
