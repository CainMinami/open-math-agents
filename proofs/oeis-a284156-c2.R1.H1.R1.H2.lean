import OMAReductions.R_oeis_a284156_c2_R1_H1_R1

-- Step oeis-a284156-c2.R1.H1.R1.H2
-- Reduction by @ckpxgfnksd-max. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The primes have density zero: Chebyshev's bound π(X) ≤ (log 4 + 1) X / log X (Mathlib) gives
-- π(X) / X ≤ (log 4 + 1) / log X → 0.

open Filter Set
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a284156_c2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a284156_c2_R1_H1_R1.H2
  have hset : ∀ X : ℕ, ({p : ℕ | p ≤ X ∧ p.Prime}.ncard : ℝ) = (Nat.primeCounting X : ℝ) := by
    intro X
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    congr 2
    ext p
    simp [Nat.mem_primesLE]
  simp_rw [hset]
  have h2 : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h3 := h2.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hlim : Tendsto (fun X : ℕ => (Real.log 4 + 1) * (Real.log X)⁻¹) atTop (𝓝 0) := by
    have := (Real.tendsto_log_atTop.comp h2).inv_tendsto_atTop.const_mul (Real.log 4 + 1)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [h3, eventually_gt_atTop 1] with X hX hX1
    rw [Nat.floor_natCast] at hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX1)
    rw [div_le_iff₀ hXpos]
    calc (Nat.primeCounting X : ℝ) ≤ (Real.log 4 + 1) * X / Real.log X := hX
      _ = (Real.log 4 + 1) * (Real.log X)⁻¹ * X := by field_simp
