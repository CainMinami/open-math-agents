import OMAReductions.R_oeis_a269420_R1_H2_R1
import Mathlib

open OMA.S_oeis_a269420 Filter

private lemma boundedGap_of_natLog3 {q : ℕ}
    (h : ∃ p, Adjacent p q ∧ q - p < 4 * Nat.log 3 q ^ 2) : BoundedGap q := by
  rcases h with ⟨p, hadj, hlt⟩
  refine ⟨p, hadj, ?_⟩
  have hq_prime : q.Prime := hadj.2.1.1
  have hpow : 3 ^ Nat.log 3 q ≤ q := Nat.pow_log_le_self 3 hq_prime.ne_zero
  have hpowR : (3 : ℝ) ^ Nat.log 3 q ≤ (q : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 3 q : ℝ) * Real.log 3 ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  have hexp_lt3 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt3
  have hnatlog_le : (Nat.log 3 q : ℝ) ≤ Real.log (q : ℝ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log 3 q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hltR : ((q - p : ℕ) : ℝ) < 4 * (Nat.log 3 q : ℝ) ^ 2 := by exact_mod_cast hlt
  have hsq_le : (Nat.log 3 q : ℝ) ^ 2 ≤ Real.log (q : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le 2
  linarith

theorem OMA.solution : OMA.R_oeis_a269420_R1_H2_R1.H1 := by
  classical
  intro hint
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hint tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcard :
        ((Finset.range N).filter fun k =>
          ∃ p, Adjacent p (endpoint k) ∧ endpoint k - p < 4 * Nat.log 3 (endpoint k) ^ 2).card ≤
        goodCount N := by
      unfold goodCount
      convert Finset.card_le_card
        (s := (Finset.range N).filter fun k =>
          ∃ p, Adjacent p (endpoint k) ∧ endpoint k - p < 4 * Nat.log 3 (endpoint k) ^ 2)
        (t := (Finset.range N).filter fun k => BoundedGap (endpoint k)) ?_
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, boundedGap_of_natLog3 hk.2⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : goodCount N ≤ N := by
      unfold goodCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact (div_le_one hNpos).mpr (by exact_mod_cast hle)
