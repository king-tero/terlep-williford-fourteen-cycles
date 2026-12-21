import Heptagon.Exceptional

set_option autoImplicit false
namespace Heptagon
open SimpleGraph

private def shortMap {F : Type*} {n : ℕ}
    (P : Fin n → TWPoint F) (K : Fin n → TWLine F)
    (i : Fin (n*2)) : TWPoint F ⊕ TWLine F :=
  let ib : Fin n × Fin 2 := finProdFinEquiv.symm i
  if ib.2=0 then .inr (K ib.1) else .inl (P ib.1)

private lemma shortMap_injective {F : Type*} {n : ℕ}
    (P : Fin n → TWPoint F) (K : Fin n → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K) :
    Function.Injective (shortMap P K) := by
  intro a b he
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).surjective b
  simp only [shortMap, Equiv.symm_apply_apply] at he
  fin_cases u <;> fin_cases v
  all_goals norm_num at he
  all_goals first
    | have h := hk he; subst j; rfl
    | have h := hp he; subst j; rfl

private lemma short_cycle4 {F : Type*} [Field F]
    (P : Fin 4 → TWPoint F) (K : Fin 4 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ j, (twGraph F).Adj (shortMap P K j) (shortMap P K (j+1))) :
    (cycleGraph 8).IsContained (twGraph F) := by
  let f : cycleGraph 8 →g twGraph F :=
    { toFun := shortMap P K
      map_rel' := by
        intro a b hab
        rw [cycleGraph_adj] at hab
        rcases hab with hab | hab
        · have ha : a=b+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst a
          rw [SimpleGraph.adj_comm]
          exact hi b
        · have hb : b=a+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst b
          exact hi a }
  exact ⟨f.toCopy (shortMap_injective P K hp hk)⟩

private lemma short_cycle6 {F : Type*} [Field F]
    (P : Fin 6 → TWPoint F) (K : Fin 6 → TWLine F)
    (hp : Function.Injective P) (hk : Function.Injective K)
    (hi : ∀ j, (twGraph F).Adj (shortMap P K j) (shortMap P K (j+1))) :
    (cycleGraph 12).IsContained (twGraph F) := by
  let f : cycleGraph 12 →g twGraph F :=
    { toFun := shortMap P K
      map_rel' := by
        intro a b hab
        rw [cycleGraph_adj] at hab
        rcases hab with hab | hab
        · have ha : a=b+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst a
          rw [SimpleGraph.adj_comm]
          exact hi b
        · have hb : b=a+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hab)
          subst b
          exact hi a }
  exact ⟨f.toCopy (shortMap_injective P K hp hk)⟩

private def twoPoint (F : Type*) [Field F] : Fin 4 → TWPoint F :=
  ![⟨0,0,0,0,0,0,0,0⟩,
    ⟨1,0,0,0,0,0,0,0⟩,
    ⟨0,1,1,1,1,0,0,0⟩,
    ⟨1,1,0,0,0,0,0,0⟩]

private def twoLine (F : Type*) [Field F] : Fin 4 → TWLine F :=
  ![⟨1,0,0,0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨1,1,1,1,1,0,0,0⟩,
    ⟨0,1,1,1,1,1,0,0⟩]

private def oddPoint (F : Type*) [Field F] : Fin 6 → TWPoint F :=
  ![⟨0,0,0,0,0,0,0,0⟩,
    ⟨1,0,0,0,0,0,0,0⟩,
    ⟨0,1,1,1,1,0,0,0⟩,
    ⟨1,1,0,0,0,-2,-2,-6⟩,
    ⟨0,-1,-1,-1,-1,-4,-8,-24⟩,
    ⟨1,2,0,0,0,0,0,0⟩]

private def oddLine (F : Type*) [Field F] : Fin 6 → TWLine F :=
  ![⟨2,0,0,0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨-1,-1,-1,-1,-1,0,0,0⟩,
    ⟨0,-1,-1,-1,-1,1,2,2⟩,
    ⟨2,1,1,1,1,3,6,14⟩,
    ⟨3,1,1,1,1,2,4,8⟩]

theorem cycle8_of_two {F : Type*} [Field F]
    (h2 : (2 : F) = 0) : (cycleGraph 8).IsContained (twGraph F) := by
  apply short_cycle4 (twoPoint F) (twoLine F)
  · intro i j he
    have hx := congrArg TWPoint.x he
    have hy := congrArg TWPoint.y he
    fin_cases i <;> fin_cases j
    all_goals norm_num [twoPoint] at hx
    all_goals norm_num [twoPoint] at hy
    all_goals norm_num
  · intro i j he
    have hm := congrArg TWLine.m he
    have hl := congrArg TWLine.l2 he
    fin_cases i <;> fin_cases j
    all_goals norm_num [twoLine] at hm
    all_goals norm_num [twoLine] at hl
    all_goals norm_num
  · intro j
    fin_cases j
    · change Incident (twoPoint F 0) (twoLine F 0)
      constructor <;> norm_num [twoPoint, twoLine]
    · change Incident (twoPoint F 0) (twoLine F 1)
      constructor <;> norm_num [twoPoint, twoLine]
    · change Incident (twoPoint F 1) (twoLine F 1)
      constructor <;> norm_num [twoPoint, twoLine]
    · change Incident (twoPoint F 1) (twoLine F 2)
      constructor <;> norm_num [twoPoint, twoLine]
    · change Incident (twoPoint F 2) (twoLine F 2)
      constructor <;> norm_num [twoPoint, twoLine]
      all_goals exact h2
    · change Incident (twoPoint F 2) (twoLine F 3)
      constructor <;> norm_num [twoPoint, twoLine]
      all_goals first | exact h2 | exact h2.symm | linear_combination h2
    · change Incident (twoPoint F 3) (twoLine F 3)
      constructor <;> norm_num [twoPoint, twoLine]
      all_goals first | exact h2 | exact h2.symm
    · change Incident (twoPoint F 3) (twoLine F 0)
      constructor <;> norm_num [twoPoint, twoLine]
theorem cycle12_of_odd {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) : (cycleGraph 12).IsContained (twGraph F) := by
  apply short_cycle6 (oddPoint F) (oddLine F)
  · intro i j he
    have hx := congrArg TWPoint.x he
    have hy := congrArg TWPoint.y he
    fin_cases i <;> fin_cases j
    all_goals norm_num [oddPoint] at hx
    all_goals norm_num [oddPoint] at hy
    all_goals norm_num
    all_goals exfalso; apply h2
    all_goals first | linear_combination hy | linear_combination -hy | linear_combination 2*hy | linear_combination -2*hy
  · intro i j he
    have hm := congrArg TWLine.m he
    have hl := congrArg TWLine.l2 he
    fin_cases i <;> fin_cases j
    all_goals norm_num [oddLine] at hm
    all_goals norm_num [oddLine] at hl
    all_goals norm_num
    all_goals exfalso; apply h2
    all_goals first | linear_combination hm | linear_combination -hm | linear_combination hl | linear_combination -hl | linear_combination 2*hm | linear_combination -2*hm
  · intro j
    fin_cases j
    · change Incident (oddPoint F 0) (oddLine F 0)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 0) (oddLine F 1)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 1) (oddLine F 1)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 1) (oddLine F 2)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 2) (oddLine F 2)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 2) (oddLine F 3)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 3) (oddLine F 3)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 3) (oddLine F 4)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 4) (oddLine F 4)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 4) (oddLine F 5)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 5) (oddLine F 5)
      constructor <;> norm_num [oddPoint, oddLine]
    · change Incident (oddPoint F 5) (oddLine F 0)
      constructor <;> norm_num [oddPoint, oddLine]

end Heptagon
