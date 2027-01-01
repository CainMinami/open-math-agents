import OMAStatements.S_mo_272981_c2

private theorem correction {R : Type} [Ring R] (D A : R) (m : ℕ) :
    (∑ k ∈ Finset.range m, (D * A) ^ k * (D - 1) * A ^ (m - k)) =
      (D * A) ^ m - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero]
    simp_rw [pow_succ' (D * A), mul_assoc (D * A)]
    rw [← Finset.mul_sum]
    rw [ih, pow_succ' A]
    noncomm_ring

open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_272981_c2.main := by
  intro 𝕂 _ n A r
  dsimp only
  simp_rw [correction, smul_sub]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) (Matrix.diagonal r * A)).sub
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) A)
