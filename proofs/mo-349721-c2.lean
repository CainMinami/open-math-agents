/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
import OMAStatements.S_mo_349721_c2
open Function Filter Finset Topology MeasureTheory

/- 迭代部分改编自 Mathlib.Analysis.Normed.Operator.Banach 的
ContinuousLinearMap.exists_preimage_norm_le。 -/
private theorem liftApprox {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (C : ℝ) (C0 : 0 ≤ C)
    (hC : ∀ y, ∃ x, dist (f x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Surjective f := by
  intro y
  choose g hg using hC
  let h y := y - f (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u n := g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  let x := tsum u
  have fsumeq : ∀ n : ℕ, f (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [f.map_zero]
    | succ n IH => rw [sum_range_succ, f.map_add, IH, iterate_succ_apply', sub_add]
  have : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) := su.hasSum.tendsto_sum_nat
  have L₁ : Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (f x)) :=
    (f.continuous.tendsto _).comp this
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : f x = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨x, feq⟩

theorem OMA.solution : type_of% @OMA.S_mo_349721_c2.main := by
  intro a b c d _ _ p q α _ _ T hT
  constructor
  · intro hs
    obtain ⟨C, hC, h⟩ := T.exists_approx_preimage_norm_le hs
    refine ⟨C, hC, fun g => ?_⟩
    obtain ⟨u, hu⟩ := h g
    refine ⟨u, Lp.memLp u, T u, ?_, hu.1, ?_⟩
    · have he := hT u (Lp.memLp u)
      rw [Lp.toLp_coeFn] at he
      exact he.mono fun _ hx => hx.2
    · rw [Lp.toLp_coeFn]
      exact hu.2
  · rintro ⟨C, hC, h⟩
    apply liftApprox T C hC
    intro g
    obtain ⟨f, hf, z, hz, hd, hn⟩ := h g
    have he : T (hf.toLp f) = z := by
      apply Lp.ext
      filter_upwards [hT f hf, hz] with x hx hx'
      exact hx.2.trans hx'.symm
    exact ⟨hf.toLp f, he.symm ▸ hd, hn⟩
