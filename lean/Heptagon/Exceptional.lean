import Heptagon.Cycle

set_option autoImplicit false

namespace Heptagon
open SimpleGraph

variable {F : Type*} [Field F]

def exceptionX (θ : F) : Fin 7 → F := ![0,1,0,θ,0,1,θ]

def exceptionB (θ : F) : Fin 7 → F :=
  ![(θ-1)^2, θ^2*(θ-1), -θ*(θ-1)^2, 1, (θ-1)^3, -θ^2*(θ-1), -1]

/-- The seven lines before the corresponding steps of the exceptional witness. -/
def exceptionLine (θ : F) : Fin 7 → TWLine F :=
  let a := (θ-1)^2
  let c := θ^2*(θ-1)
  let D := θ^2*(θ-1)^3
  ![⟨0,0,0,0,0,0,0,0⟩,
    ⟨a,0,0,0,0,0,0,0⟩,
    ⟨a+c,c,c,c,c,D,2*D,2*D*(θ-1)^2⟩,
    ⟨a+c-θ*a,c,c,c,c,(θ+1)*D,2*(θ+1)*D,
      -2*D*(θ-1)*(θ^3-2*θ^2+θ+1)⟩,
    ⟨a+c-θ*a+1,c+θ,c+θ^2,c+θ^3,c+θ^4,θ*D,2*θ*D,
      -2*D*(θ^4-5*θ^3+5*θ^2-4*θ+1)⟩,
    ⟨a+c-θ*a+1+(θ-1)^3,c+θ,c+θ^2,c+θ^3,c+θ^4,
      -(θ-1)*D,-2*(θ-1)*(θ+1)*D,2*D*(3*θ^3+θ^2-2*θ+1)⟩,
    ⟨1,θ,θ^2,θ^3,θ^4,0,0,6*θ^5*(θ-1)^3⟩]

def exceptionPoint (θ : F) (i : Fin 7) : TWPoint F :=
  pointOnLine (exceptionLine θ i) (exceptionX θ i)

lemma pointOnLine_incident (l : TWLine F) (x : F) : Incident (pointOnLine l x) l := by
  constructor <;> dsimp [pointOnLine] <;> ring

lemma exception_incidence (θ : F) (h6 : (6 : F)=0) (i : Fin 7) :
    Incident (exceptionPoint θ i) (exceptionLine θ i) ∧
    Incident (exceptionPoint θ i) (exceptionLine θ (i+1)) := by
  refine ⟨pointOnLine_incident _ _, ?_⟩
  fin_cases i <;> constructor <;>
    simp [exceptionPoint, exceptionLine, exceptionX, pointOnLine, h6]
  all_goals first | (solve | ring) | linear_combination (-θ^5*(θ-1)^3)*h6

lemma exception_line_steps (θ : F) (i : Fin 7) :
    (exceptionLine θ (i+1)).m-(exceptionLine θ i).m=exceptionB θ i ∧
    (exceptionLine θ (i+1)).l2-(exceptionLine θ i).l2=exceptionB θ i*exceptionX θ i ∧
    (exceptionLine θ (i+1)).l3-(exceptionLine θ i).l3=exceptionB θ i*(exceptionX θ i)^2 := by
  refine ⟨?_,?_,?_⟩ <;> fin_cases i
  all_goals dsimp [exceptionLine, exceptionX, exceptionB]
  all_goals ring

lemma exception_b_ne (θ : F) (h0 : θ ≠ 0) (h1 : θ ≠ 1) (i : Fin 7) :
    exceptionB θ i ≠ 0 := by
  fin_cases i <;> simp [exceptionB, h0, h1, sub_eq_zero]

lemma exception_x_adjacent (θ : F) (h0 : θ ≠ 0) (h1 : θ ≠ 1) (i : Fin 7) :
    exceptionX θ i ≠ exceptionX θ (i+1) := by
  fin_cases i <;> simp [exceptionX, h0, Ne.symm h0, Ne.symm h1]

lemma line_steps_injective (K : Fin 7 → TWLine F) (X B : Fin 7 → F)
    (hs : ∀ i, (K (i+1)).m-(K i).m=B i ∧
      (K (i+1)).l2-(K i).l2=B i*X i ∧
      (K (i+1)).l3-(K i).l3=B i*(X i)^2)
    (hb : ∀ i, B i ≠ 0) (hx : ∀ i, X i ≠ X (i+1)) : Function.Injective K := by
  have h1 (i : Fin 7) : K i ≠ K (i+1) := by
    intro he
    have hm := congrArg TWLine.m he
    apply hb i
    linear_combination -(hs i).1-hm
  have h2 (i : Fin 7) : K i ≠ K (i+2) := by
    intro he
    have hm := congrArg TWLine.m he
    have hl := congrArg TWLine.l2 he
    have s1 := hs (i+1)
    simp only [add_assoc, show (1 : Fin 7)+1=2 by decide] at s1
    have e0 : B i+B (i+1)=0 := by linear_combination -(hs i).1-s1.1-hm
    have e1 : B i*X i+B (i+1)*X (i+1)=0 := by
      linear_combination -(hs i).2.1-s1.2.1-hl
    have ep : B (i+1)*(X (i+1)-X i)=0 := by linear_combination e1-X i*e0
    exact (mul_ne_zero (hb (i+1)) (sub_ne_zero.mpr (hx i).symm)) ep
  have h3 (i : Fin 7) : K i ≠ K (i+3) := by
    intro he
    have hm := congrArg TWLine.m he
    have hl := congrArg TWLine.l2 he
    have hn := congrArg TWLine.l3 he
    have s1 := hs (i+1)
    have s2 := hs (i+2)
    simp only [add_assoc, show (1 : Fin 7)+1=2 by decide] at s1
    simp only [add_assoc, show (2 : Fin 7)+1=3 by decide] at s2
    have e0 : B i+B (i+1)+B (i+2)=0 := by
      linear_combination -(hs i).1-s1.1-s2.1-hm
    have e1 : B i*X i+B (i+1)*X (i+1)+B (i+2)*X (i+2)=0 := by
      linear_combination -(hs i).2.1-s1.2.1-s2.2.1-hl
    have e2 : B i*(X i)^2+B (i+1)*(X (i+1))^2+B (i+2)*(X (i+2))^2=0 := by
      linear_combination -(hs i).2.2-s1.2.2-s2.2.2-hn
    have ep : B (i+1)*(X (i+1)-X i)*(X (i+1)-X (i+2))=0 := by
      linear_combination e2-(X i+X (i+2))*e1+X i*X (i+2)*e0
    have hnext : X (i+1) ≠ X (i+2) := by
      simpa only [add_assoc, show (1 : Fin 7)+1=2 by decide] using hx (i+1)
    exact (mul_ne_zero (mul_ne_zero (hb (i+1)) (sub_ne_zero.mpr (hx i).symm))
      (sub_ne_zero.mpr hnext)) ep
  intro i j he
  obtain ⟨k,rfl⟩ : ∃ k : Fin 7, j=i+k := ⟨j-i, by abel⟩
  fin_cases k
  · simp
  · exact False.elim (h1 i he)
  · exact False.elim (h2 i he)
  · exact False.elim (h3 i he)
  · have hn := h3 (i+4)
    have ee : (i+4 : Fin 7)+3=i := by
      rw [add_assoc, show (4 : Fin 7)+3=0 by decide, add_zero]
    exact False.elim (hn (he.symm.trans (congrArg K ee.symm)))
  · have hn := h2 (i+5)
    have ee : (i+5 : Fin 7)+2=i := by
      rw [add_assoc, show (5 : Fin 7)+2=0 by decide, add_zero]
    exact False.elim (hn (he.symm.trans (congrArg K ee.symm)))
  · have hn := h1 (i+6)
    have ee : (i+6 : Fin 7)+1=i := by
      rw [add_assoc, show (6 : Fin 7)+1=0 by decide, add_zero]
    exact False.elim (hn (he.symm.trans (congrArg K ee.symm)))

lemma exception_line_injective (θ : F) (h0 : θ ≠ 0) (h1 : θ ≠ 1) :
    Function.Injective (exceptionLine θ) :=
  line_steps_injective (exceptionLine θ) (exceptionX θ) (exceptionB θ)
    (exception_line_steps θ) (exception_b_ne θ h0 h1) (exception_x_adjacent θ h0 h1)

def exceptionY (θ : F) : Fin 7 → F :=
  ![0,(θ-1)^2,-θ^2*(θ-1),θ*(θ-1)^2,-θ^2*(θ-1)-θ,1-θ,0]

def exceptionA (θ : F) : Fin 7 → F :=
  ![0,0,-θ^2*(θ-1),θ^2*(θ-1)^2,-θ^3,-θ*(θ-1),0]

lemma exception_point_coordinates (θ : F) (i : Fin 7) :
    (exceptionPoint θ i).x=exceptionX θ i ∧
    (exceptionPoint θ i).y=exceptionY θ i ∧
    (exceptionPoint θ i).a=exceptionA θ i := by
  refine ⟨rfl,?_,?_⟩ <;> fin_cases i
  all_goals dsimp [exceptionPoint, pointOnLine, exceptionLine, exceptionX, exceptionY, exceptionA]
  all_goals ring

lemma exception_point_injective (θ : F) (h0 : θ ≠ 0) (h1 : θ ≠ 1) :
    Function.Injective (exceptionPoint θ) := by
  have hz : θ-1 ≠ 0 := sub_ne_zero.mpr h1
  intro i j he
  have hx := congrArg TWPoint.x he
  have hy := congrArg TWPoint.y he
  have ha := congrArg TWPoint.a he
  have ex (k : Fin 7) := (exception_point_coordinates θ k).1
  have ey (k : Fin 7) := (exception_point_coordinates θ k).2.1
  have ea (k : Fin 7) := (exception_point_coordinates θ k).2.2
  simp only [ex,ey,ea] at hx hy ha
  fin_cases i <;> fin_cases j
  all_goals norm_num [exceptionX,exceptionY,exceptionA] at hx
  all_goals norm_num [exceptionX,exceptionY,exceptionA] at hy
  all_goals norm_num [exceptionX,exceptionY,exceptionA] at ha
  all_goals norm_num
  all_goals try simp only [h0,hz,or_false] at hy
  all_goals try simp only [h0,hz,or_false] at ha
  all_goals first
    | exact False.elim (h0 hx)
    | exact False.elim (h1 hx)
    | exact False.elim (h0 hx.symm)
    | exact False.elim (h1 hx.symm)
    | exact False.elim (h0 (by linear_combination hy))

def alternatingMap (P : Fin 7 → TWPoint F) (K : Fin 7 → TWLine F)
    (i : Fin 14) : TWPoint F ⊕ TWLine F :=
  let ib : Fin 7 × Fin 2 := finProdFinEquiv.symm i
  if ib.2=0 then .inr (K ib.1) else .inl (P ib.1)

omit [Field F] in
lemma alternatingMap_injective (P : Fin 7 → TWPoint F) (K : Fin 7 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K) :
    Function.Injective (alternatingMap P K) := by
  intro a b he
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin 7 × Fin 2 ≃ Fin 14).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv : Fin 7 × Fin 2 ≃ Fin 14).surjective b
  simp only [alternatingMap, Equiv.symm_apply_apply] at he
  fin_cases u <;> fin_cases v
  all_goals norm_num at he
  all_goals first
    | have h := hk he; subst j; rfl
    | have h := hp he; subst j; rfl

lemma alternatingMap_next (P : Fin 7 → TWPoint F) (K : Fin 7 → TWLine F)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) (j : Fin 14) :
    (twGraph F).Adj (alternatingMap P K j) (alternatingMap P K (j+1)) := by
  fin_cases j
  · exact (hi 0).1
  · exact (hi 0).2
  · exact (hi 1).1
  · exact (hi 1).2
  · exact (hi 2).1
  · exact (hi 2).2
  · exact (hi 3).1
  · exact (hi 3).2
  · exact (hi 4).1
  · exact (hi 4).2
  · exact (hi 5).1
  · exact (hi 5).2
  · exact (hi 6).1
  · exact (hi 6).2

lemma cycle14_of_incident_arrays (P : Fin 7 → TWPoint F) (K : Fin 7 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ i, Incident (P i) (K i) ∧ Incident (P i) (K (i+1))) :
    (cycleGraph 14).IsContained (twGraph F) := by
  let f : cycleGraph 14 →g twGraph F :=
    { toFun := alternatingMap P K
      map_rel' := by
        intro a b hab
        rw [cycleGraph_adj] at hab
        rcases hab with hab | hab
        · have ha : a=b+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst a
          rw [SimpleGraph.adj_comm]
          exact alternatingMap_next P K hi b
        · have hb : b=a+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst b
          exact alternatingMap_next P K hi a }
  exact ⟨f.toCopy (alternatingMap_injective P K hp hk)⟩

/-- The explicit seven-step witness is a simple fourteen-cycle in both exceptional characteristics. -/
theorem cycle14_exceptional (θ : F) (h0 : θ ≠ 0) (h1 : θ ≠ 1)
    (hc : (2 : F)=0 ∨ (3 : F)=0) : (cycleGraph 14).IsContained (twGraph F) := by
  have h6 : (6 : F)=0 := by
    rcases hc with h2 | h3
    · linear_combination 3*h2
    · linear_combination 2*h3
  exact cycle14_of_incident_arrays (exceptionPoint θ) (exceptionLine θ)
    (exception_point_injective θ h0 h1) (exception_line_injective θ h0 h1)
    (exception_incidence θ h6)

private theorem extract_step (g : Fin 14 → TWPoint F ⊕ TWLine F)
    (hadj : ∀ i, (twGraph F).Adj (g i) (g (i+1)))
    (i : Fin 14) (p : TWPoint F) (hp : g i = .inl p) :
    ∃ (l : TWLine F) (q : TWPoint F), g (i+1) = .inr l ∧ g (i+2) = .inl q ∧
      (Incident p l ∧ Incident q l) := by
  have h := hadj i
  have h' := hadj (i+1)
  rw [hp] at h
  rw [add_assoc, show (1:Fin 14)+1 = 2 by decide] at h'
  cases hl : g (i+1) with
  | inl p' => rw [hl] at h; exact False.elim h
  | inr l =>
    rw [hl] at h h'
    cases hq : g (i+2) with
    | inl q => rw [hq] at h'; exact ⟨l,q,rfl,rfl,h,h'⟩
    | inr l' => rw [hq] at h'; exact False.elim h'

private theorem extract_distinct {α β : Type*} {tag : α → β} {a b : α}
    {g : Fin 14 → β} {j k : Fin 14} (hg : Function.Injective g)
    (hj : g j = tag a) (hk : g k = tag b) (hjk : j ≠ k) : a ≠ b := by
  intro he
  apply hjk
  apply hg
  rw [hj,hk,he]

lemma binary_three (binary : ∀ x : F, x=0 ∨ x=1) (x y z : F)
    (hxy : x ≠ y) (hyz : y ≠ z) : x=z := by
  rcases binary x with hx | hx <;> rcases binary y with hy | hy <;>
    rcases binary z with hz | hz <;> simp_all

lemma binary_heptagon_impossible (binary : ∀ x : F, x=0 ∨ x=1)
    (x0 x1 x2 x3 x4 x5 x6 : F)
    (hx : x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4 ∧ x4 ≠ x5 ∧ x5 ≠ x6 ∧ x6 ≠ x0) : False := by
  rcases hx with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have e02 := binary_three binary x0 x1 x2 h0 h1
  have e24 := binary_three binary x2 x3 x4 h2 h3
  have e46 := binary_three binary x4 x5 x6 h4 h5
  exact h6 (e46.symm.trans (e24.symm.trans e02.symm))

lemma binary_of_card_le_two [Fintype F] (hc : Fintype.card F ≤ 2) :
    ∀ x : F, x=0 ∨ x=1 := by
  intro x
  by_cases h0 : x=0
  · exact Or.inl h0
  by_cases h1 : x=1
  · exact Or.inr h1
  have hgt : 2<Fintype.card F := Fintype.two_lt_card_iff.mpr
    ⟨0,1,x,zero_ne_one,Ne.symm h0,Ne.symm h1⟩
  omega

/-- Over the two-element field, seven successive distinct abscissae cannot close. -/
theorem cycle14_free_of_small_card [Fintype F] (hc : Fintype.card F ≤ 2) :
    (cycleGraph 14).Free (twGraph F) := by
  have binary := binary_of_card_le_two hc
  rintro ⟨f⟩
  have hed (i : Fin 14) : (twGraph F).Adj (f i) (f (i+1)) :=
    f.toHom.map_adj (by rw [cycleGraph_adj]; right; abel)
  obtain ⟨i,p0,hp⟩ : ∃ (i : Fin 14) (p : TWPoint F), f i = .inl p := by
    have h := hed 0
    rw [zero_add] at h
    cases h0 : f 0 with
    | inl p => exact ⟨0,p,h0⟩
    | inr l =>
      cases h1 : f 1 with
      | inl q => exact ⟨1,q,h1⟩
      | inr l' => rw [h0,h1] at h; exact False.elim h
  let g (j : Fin 14) := f (i+j)
  have inj : Function.Injective g := fun _ _ h => add_left_cancel (f.injective h)
  have hg (j : Fin 14) : (twGraph F).Adj (g j) (g (j+1)) := by
    simpa [g,add_assoc] using hed (i+j)
  have e0 : g 0 = .inl p0 := by simpa [g] using hp
  obtain ⟨l0,p1,e1,e2,I0⟩ := extract_step g hg 0 p0 e0
  obtain ⟨l1,p2,e3,e4,I1⟩ := extract_step g hg 2 p1 e2
  obtain ⟨l2,p3,e5,e6,I2⟩ := extract_step g hg 4 p2 e4
  obtain ⟨l3,p4,e7,e8,I3⟩ := extract_step g hg 6 p3 e6
  obtain ⟨l4,p5,e9,e10,I4⟩ := extract_step g hg 8 p4 e8
  obtain ⟨l5,p6,e11,e12,I5⟩ := extract_step g hg 10 p5 e10
  obtain ⟨l6,p7,e13,e14,I6⟩ := extract_step g hg 12 p6 e12
  have ep : p7 = p0 := Sum.inl.inj (e14.symm.trans e0)
  subst p7
  apply binary_heptagon_impossible binary p0.x p1.x p2.x p3.x p4.x p5.x p6.x
  exact ⟨x_ne_of_distinct p0 p1 l0 I0.1 I0.2 (extract_distinct inj e0 e2 (by decide)),
    x_ne_of_distinct p1 p2 l1 I1.1 I1.2 (extract_distinct inj e2 e4 (by decide)),
    x_ne_of_distinct p2 p3 l2 I2.1 I2.2 (extract_distinct inj e4 e6 (by decide)),
    x_ne_of_distinct p3 p4 l3 I3.1 I3.2 (extract_distinct inj e6 e8 (by decide)),
    x_ne_of_distinct p4 p5 l4 I4.1 I4.2 (extract_distinct inj e8 e10 (by decide)),
    x_ne_of_distinct p5 p6 l5 I5.1 I5.2 (extract_distinct inj e10 e12 (by decide)),
    x_ne_of_distinct p6 p0 l6 I6.1 I6.2 (extract_distinct inj e12 e0 (by decide))⟩

lemma exists_exception_parameter [Fintype F] (hc : 2<Fintype.card F) :
    ∃ θ : F, θ ≠ 0 ∧ θ ≠ 1 := by
  by_contra hn
  have binary : ∀ x : F, x=0 ∨ x=1 := by
    intro x
    by_cases h0 : x=0
    · exact Or.inl h0
    · right
      by_contra h1
      exact hn ⟨x,h0,h1⟩
  obtain ⟨a,b,c,hab,hac,hbc⟩ := Fintype.two_lt_card_iff.mp hc
  exact hac (binary_three binary a b c hab hbc)

/-- Exact finite-field characterization of fourteen-cycles in the original TW graph. -/
theorem cycle14_iff [Fintype F] :
    (cycleGraph 14).IsContained (twGraph F) ↔
      ((2 : F)=0 ∨ (3 : F)=0) ∧ 2<Fintype.card F := by
  constructor
  · intro hcopy
    have hexc : (2 : F)=0 ∨ (3 : F)=0 := by
      by_contra hn
      have h2 : (2 : F) ≠ 0 := fun h => hn (Or.inl h)
      have h3 : (3 : F) ≠ 0 := fun h => hn (Or.inr h)
      exact cycle14_free F h2 h3 hcopy
    refine ⟨hexc,?_⟩
    by_contra hsmall
    exact cycle14_free_of_small_card (Nat.le_of_not_gt hsmall) hcopy
  · rintro ⟨hexc,hcard⟩
    obtain ⟨θ,h0,h1⟩ := exists_exception_parameter hcard
    exact cycle14_exceptional θ h0 h1 hexc

theorem cycle14_free_of_card_two [Fintype F] (hc : Fintype.card F=2) :
    (cycleGraph 14).Free (twGraph F) :=
  cycle14_free_of_small_card (Nat.le_of_eq hc)

lemma prime_cast_zero_iff_char (p : ℕ) (hp : p.Prime) :
    (p : F)=0 ↔ ringChar F=p := by
  constructor
  · exact CharP.ringChar_of_prime_eq_zero hp
  · intro h
    have hz : (ringChar F : F)=0 := CharP.cast_eq_zero F (ringChar F)
    simpa only [h] using hz

/-- The same classification expressed using the characteristic and field order. -/
theorem cycle14_iff_char [Fintype F] :
    (cycleGraph 14).IsContained (twGraph F) ↔
      (ringChar F=2 ∨ ringChar F=3) ∧ 2<Fintype.card F := by
  have h2 : (2 : F)=0 ↔ ringChar F=2 := by
    simpa using prime_cast_zero_iff_char (F := F) 2 Nat.prime_two
  have h3 : (3 : F)=0 ↔ ringChar F=3 := by
    simpa using prime_cast_zero_iff_char (F := F) 3 Nat.prime_three
  rw [cycle14_iff,h2,h3]

end Heptagon
