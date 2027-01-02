import OMAStatements.S_mo_496331_c2
open OMA.S_mo_496331_c2

private lemma symB (x y : V) : B x y = B y x := by unfold B; ring

private lemma dropP (x y z : V) (h : B z x = 0) : B (P x y) z = B y z := by
  rw [symB] at h
  simp [P, B] at *
  linear_combination (y.1.1*x.1.1 + y.1.2*x.1.2 - y.2*x.2) * h

private lemma diffP (x a : V) (b : Mat) (h : skew b) :
    P x (a + b x) - b x = P x a := by
  have hz : B (b x) x = 0 := by linarith [h x x, symB x (b x)]
  have he : B (a + b x) x = B a x := by
    simp [B] at *
    linear_combination hz
  unfold P
  rw [he]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_496331_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G _ _ _ _ A φ Γ x v ha hp
    unfold cov
    rw [(ha.hasFDerivAt.clm_apply hp.hasFDerivAt).fderiv,
      (ha.hasFDerivAt.clm_apply (hasFDerivAt_const (φ x) x)).fderiv]
    simp
    <;> abel
  · intro E _ _ u F x _ hu hf hs v w hv hw Y R sv sw
    have eq (t : E) (ht : skew (fderiv ℝ F x t)) :
        R t = P (u x) (F x (fderiv ℝ u x t)) := by
      unfold R D Y
      rw [(hf.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      exact diffP _ _ _ ht
    refine ⟨eq v sv, ?_⟩
    rw [eq v sv, eq w sw, dropP _ _ _ hw, dropP _ _ _ hv, symB (F x (fderiv ℝ u x w))]
    exact hs _ _
  · dsimp only
    refine ⟨by norm_num [H,B], by norm_num [B], ?_, contDiff_const, ?_⟩
    · intro v w
      simp [rot, B]
      <;> ring
    · change P _ (fderiv ℝ (⇑rot) _ _) ≠ _
      rw [rot.hasFDerivAt.fderiv]
      norm_num [P, B, rot]
