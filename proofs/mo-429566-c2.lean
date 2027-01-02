import OMAStatements.S_mo_429566_c2

open OMA.S_mo_429566_c2 Matrix

private lemma clip_le {m : ℕ} (u : Fin m → Bool) (a b : E m) :
    dist (clip u a) (clip u b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, clip]
  split
  · cases le_total 0 (a i) with
    | inl ha =>
      rw [abs_of_nonneg ha]
      cases le_total 0 (b i) with
      | inl hb => rw [abs_of_nonneg hb]; exact le_of_eq (by ring)
      | inr hb => rw [abs_of_nonpos hb]; nlinarith
    | inr ha =>
      rw [abs_of_nonpos ha]
      cases le_total 0 (b i) with
      | inl hb => rw [abs_of_nonneg hb]; nlinarith
      | inr hb => rw [abs_of_nonpos hb]; nlinarith [sq_nonneg (a i - b i)]
  · exact le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_429566_c2.main := by
  intro N m M J B p b u ρ c _hM hB hr hc h
  have con : ContractingWith c (sweep u J B p b ρ) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    unfold sweep
    refine (clip_le u _ _).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine le_trans (le_of_eq (congrArg norm ?_)) (h (x - y))
    ext i
    simp [constraintResidual, velocity, Matrix.mulVec_add, Matrix.mulVec_sub, WithLp.ofLp_sub]
    <;> ring
  let x := ContractingWith.fixedPoint _ con
  refine ⟨x, con.tendsto_iterate_fixedPoint, ?_⟩
  let v := velocity B p x
  have mom : M *ᵥ (v - p) = Jᵀ *ᵥ x.ofLp := by
    simp only [v, velocity, add_sub_cancel_left, mulVec_mulVec, hB]
  have kkt : ∀ i, if u i then 0 ≤ x i ∧ 0 ≤ constraintResidual J b v i ∧
      x i * constraintResidual J b v i = 0 else constraintResidual J b v i = 0 := by
    intro i
    have eq := congrArg (fun a : E m => a i)
      (show sweep u J B p b ρ x = x from con.fixedPoint_isFixedPt)
    let r := constraintResidual J b v i
    change (if u i then (x i - ρ*r + |x i - ρ*r|)/2 else x i - ρ*r) = x i at eq
    change if u i then 0 ≤ x i ∧ 0 ≤ r ∧ x i * r = 0 else r = 0
    split at eq <;> rename_i hu <;> simp [hu]
    · rcases le_total 0 (x i - ρ*r) with hpos | hneg
      · rw [abs_of_nonneg hpos] at eq
        have hz : r = 0 := (mul_eq_zero.mp (show ρ*r = 0 by linarith)).resolve_left hr.ne'
        exact ⟨by linarith, hz.ge, Or.inr hz⟩
      · rw [abs_of_nonpos hneg] at eq
        have hz : x i = 0 := by linarith
        exact ⟨hz.ge, nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ρ*r) hr,
          Or.inl hz⟩
    · exact (mul_eq_zero.mp (show ρ*r = 0 by linarith)).resolve_left hr.ne'
  refine ⟨mom, kkt, ?_⟩
  intro w hw
  change 0 ≤ (M *ᵥ (v - p)) ⬝ᵥ (w - v)
  rw [mom, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub]
  have he : J *ᵥ w - J *ᵥ v = constraintResidual J b w - constraintResidual J b v := by
    unfold constraintResidual
    abel
  rw [he]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ x i * (constraintResidual J b w i - constraintResidual J b v i)
  specialize hw i
  specialize kkt i
  split at kkt <;> rename_i hu <;> simp [hu] at hw
  · rw [mul_sub, kkt.2.2, sub_zero]
    exact mul_nonneg kkt.1 hw
  · simp [hw, kkt]
