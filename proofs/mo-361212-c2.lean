import OMAStatements.S_mo_361212_c2

open OMA.S_mo_361212_c2 Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212_c2.main) := by
  intro h
  let f : ℝ → ℝ := fun t => 1 + t^2 / 2
  have hf : ContDiff ℝ ⊤ f := by unfold f; fun_prop
  have hp : ∀ t, 0 < f t := by intro t; unfold f; positivity
  have df : deriv f = id := by
    funext t
    have ht := (((hasDerivAt_id' t).pow 2).div_const 2).const_add (1 : ℝ)
    exact ht.deriv.trans (by simp)
  have ddf : ∀ t, deriv (deriv f) t = 1 := by simp [df]
  have hk : NonpositiveSpacelike f := by
    intro t
    constructor
    · refine ⟨(0, 1, 0), (0, 0, 1), ?_⟩
      have ht := hp t
      simp [SpacelikeFrame, gramDet, metric] <;> positivity
    · intro u v huv
      unfold sectional
      rw [ddf]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (hp t).le zero_le_one) (sq_nonneg _)))
        huv.2.le
  have hg : SpacelikeGeodesic f (fun _ => 0) id (fun _ => 0) := by
    refine ⟨contDiff_const, contDiff_id, contDiff_const, fun s => ?_⟩
    simp [metric, df, show f 0 = 1 by simp [f]]
  apply h f hf hp (by infer_instance) hk _ _ _ hg 0 π pi_pos
  refine ⟨sin, (fun _ => 0), (fun _ => 0), ?_, ?_, ?_, π / 2, ?_, ?_⟩
  · refine ⟨contDiff_sin, contDiff_const, contDiff_const, fun s => ?_⟩
    simp [df, Real.deriv_sin, Real.deriv_cos, show f 0 = 1 by simp [f]]
  · simp
  · simp
  · constructor <;> linarith [pi_pos]
  · simp [sin_pi_div_two]
