import OMAReductions.R_oeis_a244272_R1_H2_R1
import Mathlib

open OMA.S_oeis_a244272 Asymptotics Filter

private lemma M_mono : Monotone M := by
  intro a b hab
  unfold M
  refine Set.ncard_le_ncard (fun p hp => ⟨hp.1.trans hab, hp.2⟩) ?_
  exact (Set.finite_Iic b).subset fun p hp => hp.1

private lemma tendsto_log2_atTop : Tendsto (Nat.log 2) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ b, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by decide) hn

theorem OMA.solution : OMA.R_oeis_a244272_R1_H2_R1.H1 := by
  intro hdyad
  apply Asymptotics.isEquivalent_of_tendsto_one
  set c : ℝ := Real.exp Real.eulerMascheroniConstant
  have hc : 0 < c := Real.exp_pos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_lo : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun k : ℕ => 1 - (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hratio_hi : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (k : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  let loSeq : ℕ → ℝ := fun k => (M (2 ^ k) : ℝ) / (c * (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1))
  let hiSeq : ℕ → ℝ := fun k =>
    (M (2 ^ (k + 1)) : ℝ) / (c * ((k + 1 : ℕ) : ℝ)) * (((k : ℝ) + 1) / (k : ℝ))
  have hlo_lim : Tendsto (loSeq ∘ Nat.log 2) atTop (nhds 1) := by
    have h1 : Tendsto loSeq atTop (nhds 1) := by
      simpa [loSeq] using hdyad.mul hratio_lo
    exact h1.comp tendsto_log2_atTop
  have hhi_lim : Tendsto (hiSeq ∘ Nat.log 2) atTop (nhds 1) := by
    have h1 : Tendsto hiSeq atTop (nhds 1) := by
      simpa [hiSeq] using (hdyad.comp (tendsto_add_atTop_nat 1)).mul hratio_hi
    exact h1.comp tendsto_log2_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set k := Nat.log 2 n
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (show 2 ^ 1 ≤ n by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hlt_hi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_le : Real.log (n : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have hcast : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt_hi.le
      have h := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hM_le : (M (2 ^ k) : ℝ) ≤ (M n : ℝ) := by
      exact_mod_cast M_mono (Nat.pow_log_le_self 2 (by omega))
    dsimp [Function.comp_apply, loSeq]
    have heq : (M (2 ^ k) : ℝ) / (c * (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1)) =
        (M (2 ^ k) : ℝ) / (c / Real.log 2 * (((k : ℝ) + 1) * Real.log 2)) := by
      field_simp [ne_of_gt hc, ne_of_gt hk_pos, ne_of_gt hlog2]
    rw [heq]
    have hden_pos : 0 < c / Real.log 2 * Real.log (n : ℝ) := by positivity
    have hden_le : c / Real.log 2 * Real.log (n : ℝ) ≤
        c / Real.log 2 * (((k : ℝ) + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le).trans
      (div_le_div_of_nonneg_right hM_le hden_pos.le)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set k := Nat.log 2 n
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (show 2 ^ 1 ≤ n by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hle_lo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hcast : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hle_lo
      have h := Real.log_le_log (by positivity) hcast
      rwa [Real.log_pow] at h
    have hM_le : (M n : ℝ) ≤ (M (2 ^ (k + 1)) : ℝ) := by
      exact_mod_cast M_mono (Nat.lt_pow_succ_log_self (by decide) n).le
    dsimp [Function.comp_apply, hiSeq]
    have heq : (M (2 ^ (k + 1)) : ℝ) / (c * ((k + 1 : ℕ) : ℝ)) * (((k : ℝ) + 1) / (k : ℝ)) =
        (M (2 ^ (k + 1)) : ℝ) / (c / Real.log 2 * ((k : ℝ) * Real.log 2)) := by
      push_cast
      field_simp [ne_of_gt hc, ne_of_gt hk_pos, ne_of_gt hlog2]
    rw [heq]
    have hden_pos : 0 < c / Real.log 2 * ((k : ℝ) * Real.log 2) := by positivity
    have hden_le : c / Real.log 2 * ((k : ℝ) * Real.log 2) ≤
        c / Real.log 2 * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    exact (div_le_div_of_nonneg_right hM_le (by positivity)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le)
