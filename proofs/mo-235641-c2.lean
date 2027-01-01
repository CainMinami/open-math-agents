import OMAStatements.S_mo_235641_c2

open OMA.S_mo_235641_c2

theorem OMA.solution : type_of% @OMA.S_mo_235641_c2.main := by
  classical
  intro I B R D _ _ _ _ _ _ _ _ E rank _ cut p q hp _ fixed d
  have reduce (t : Table I B R D)
      (ht : ∀ r, p (.inr (.inr r)) = t (.inr (.inr r))) (f : (R → D) → ℝ) :
      measureValue t f =
        ∑ y : R → D, (∑ b : B → D, message t b y * observed p d b y) * f y := by
    unfold measureValue
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold message
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : observed t i b y = observed p d b y := by
      unfold observed
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← ht r]
      apply congrFun
      apply hp.2.2
      intro u hu
      cases u with
      | inl a => exact (cut a r hu).elim
      | inr a => rfl
    rw [h]
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro h y
    have e := h (fun z => if z = y then 1 else 0)
    rw [reduce p (fun _ => rfl), reduce q fixed] at e
    simpa using e.symm
  · intro h f
    rw [reduce p (fun _ => rfl), reduce q fixed]
    exact Finset.sum_congr rfl fun y _ => congrArg (· * f y) (h y).symm
