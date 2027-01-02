import OMAReductions.R_oeis_a269234_R1_H2_R1
import Mathlib

open OMA.S_oeis_a269234 Filter

private lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn => ?_⟩
  exact Nat.le_sqrt.mpr hn

theorem OMA.solution : OMA.R_oeis_a269234_R1_H2_R1.H1 := by
  intro hsq
  let C : ℕ → ℕ := fun N => Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2}
  have hC_mono : Monotone C := by
    intro u v huv
    refine Set.ncard_le_ncard (fun n hn => ⟨hn.1, hn.2.1.trans huv, hn.2.2⟩) ?_
    exact (Set.finite_Iic v).subset fun n hn => hn.2.1
  have hC_le : ∀ N : ℕ, C N ≤ N := by
    intro N
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} ⊆ Set.Icc 1 N :=
      fun n hn => ⟨hn.1, hn.2.1⟩
    calc
      C N ≤ (Set.Icc 1 N).ncard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 N)
      _ = N := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]; omega
  have hratio : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) ^ 2) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun m : ℕ => 1 - (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hbase : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m _
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    simpa using hbase.pow 2
  let lo : ℕ → ℝ := fun m => (C (m ^ 2) : ℝ) / ((m ^ 2 : ℕ) : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2
  have hlo : Tendsto (lo ∘ Nat.sqrt) atTop (nhds 1) := by
    have h1 : Tendsto lo atTop (nhds 1) := by simpa [lo, C] using hsq.mul hratio
    exact h1.comp tendsto_nat_sqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    set m := Nat.sqrt N
    have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle1 : m ^ 2 ≤ N := by simpa [pow_two] using Nat.sqrt_le N
    have hlt2 : N < (m + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt N
    have hN_le : (N : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hlt2.le
    have hCm : (C (m ^ 2) : ℝ) ≤ (C N : ℝ) := by exact_mod_cast hC_mono hle1
    dsimp [Function.comp_apply, lo]
    have heq : (C (m ^ 2) : ℝ) / ((m ^ 2 : ℕ) : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 =
        (C (m ^ 2) : ℝ) / (((m : ℝ) + 1) ^ 2) := by
      push_cast
      field_simp [ne_of_gt hm_pos]
    rw [heq]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNpos hN_le).trans
      (div_le_div_of_nonneg_right hCm hNpos.le)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : (C N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hC_le N
    exact (div_le_one hNpos).mpr hle
