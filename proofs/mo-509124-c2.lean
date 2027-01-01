import OMAStatements.S_mo_509124_c2
open Real Filter Topology MeasureTheory intervalIntegral
open OMA.S_mo_509124_c2
noncomputable section

private lemma ki {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable kernel volume a b := by
  have hp : ∀ x ∈ Set.uIcc a b, 0 < x :=
    fun _ hx => (lt_min ha hb).trans_le hx.1
  apply ContinuousOn.intervalIntegrable
  exact ((continuous_sin.abs.continuousOn.rpow continuousOn_id
    (fun x hx => Or.inr (hp x hx))).div continuousOn_id (fun x hx => (hp x hx).ne'))

private def F (x : ℝ) := ∫ t in (1 : ℝ)..x, kernel t
private lemma inc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : F a ≤ F b := by
  unfold F
  rw [← integral_add_adjacent_intervals (ki one_pos ha) (ki ha (ha.trans_le hab))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun t ht =>
    div_nonneg (rpow_nonneg (abs_nonneg _) _) (ha.le.trans ht.1))

private def A (k : ℕ) := ∫ t in (0 : ℝ)..π, sin t ^ (2*k)
private def B (k : ℕ) := point k * π

private lemma bp (k : ℕ) : 2 * point k ≤ B k := by
  unfold B
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) (by unfold point; positivity)

private lemma pp (k : ℕ) : 0 < point k := by unfold point; positivity
private lemma bpos (k : ℕ) : 0 < B k := mul_pos (pp k) pi_pos

/- 在第 k+1 个半周期上以偶次幂控制尖峰，Wallis 递推使上界望远镜相消。 -/
private lemma block (k : ℕ) : F (B (k+1)) ≤ F (B k) + 2 * (A k - A (k+1)) := by
  have e : B (k+1) = π + B k := by unfold B point; push_cast; ring
  have h : B k ≤ B (k+1) := by rw [e]; linarith [pi_pos]
  let m := 2*(k+1)
  have eq : (∫ t in B k..B (k+1), |sin t| ^ m) = A (k+1) := by
    rw [e]
    have tr := integral_comp_add_right (a := 0) (b := π)
      (fun t : ℝ => |sin t| ^ m) (B k)
    rw [zero_add] at tr
    rw [← tr]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le pi_pos.le] at hx
    have eb : B k = ((k+1 : ℕ) : ℝ) * π := by simp [B, point]
    change |sin (x + B k)| ^ m = sin x ^ m
    rw [eb, sin_add_nat_mul_pi, abs_mul, abs_pow]
    simp [abs_of_nonneg (sin_nonneg_of_mem_Icc hx)]
  have bound : (∫ t in B k..B (k+1), kernel t) ≤
      ∫ t in B k..B (k+1), |sin t| ^ m / point k := by
    apply integral_mono_on h (ki (bpos k) (bpos _)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    have tm : (m : ℝ) ≤ t := by
      apply le_trans _ ((bp k).trans ht.1)
      simp [m, point]
    apply div_le_div₀ (by positivity) _ (pp k) (by linarith [bp k, ht.1, pp k])
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (abs_sin_le_one _) (by positivity) tm
  rw [intervalIntegral.integral_div, eq] at bound
  have recA : A (k+1) = ((2*(k:ℝ)+1)/(2*k+2)) * A k := by
    unfold A
    rw [Nat.mul_add, Nat.mul_one, integral_sin_pow]
    simp
  have ar : A (k+1) / point k ≤ 2 * (A k - A (k+1)) := by
    rw [recA]
    unfold point
    have pos : 0 < A k := integral_sin_pow_pos _
    field_simp
    nlinarith
  unfold F
  rw [← integral_add_adjacent_intervals (ki one_pos (bpos k)) (ki (bpos k) (bpos _))]
  exact add_le_add_right (bound.trans ar) _

private def cell (k : ℕ) := ∫ t in point k..point (k+1), kernel t
private lemma cells (N : ℕ) : ∑ k ∈ Finset.range N, cell k = F (point N) := by
  unfold cell
  rw [sum_integral_adjacent_intervals (a := point) (fun k _ => ki (pp k) (pp _))]
  simp [point, F]

private lemma cs : Summable cell := by
  apply summable_of_sum_range_le (c := F (B 0) + 2 * A 0)
  · intro k
    apply intervalIntegral.integral_nonneg (by simp [point])
    exact fun x hx => div_nonneg (rpow_nonneg (abs_nonneg _) _) ((pp k).le.trans hx.1)
  intro n
  rw [cells]
  have hb : F (B n) + 2 * A n ≤ F (B 0) + 2 * A 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [block n]
  have pos : 0 < A n := integral_sin_pow_pos _
  exact (inc (pp n) (show point n ≤ B n by linarith [bp n, pp n])).trans (by linarith)

private lemma diff (n : ℕ) :
    gammaTerm n = eulerMascheroniSeq (n+1) - eulerMascheroniSeq n := by
  simp only [gammaTerm, point, logStep, eulerMascheroniSeq, harmonic_succ,
    Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one, Nat.cast_add, Nat.cast_one]
  ring

private lemma gp (n : ℕ) : 0 < gammaTerm n := by
  rw [diff]
  exact sub_pos.mpr (strictMono_eulerMascheroniSeq (Nat.lt_succ_self _))

private lemma gs : HasSum gammaTerm eulerMascheroniConstant := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (gp n).le)]
  simp_rw [diff, Finset.sum_range_sub, eulerMascheroniSeq_zero, sub_zero]
  exact tendsto_eulerMascheroniSeq

private lemma wn (n : ℕ) : 0 ≤ weighted n :=
  mul_nonneg (rpow_nonneg (abs_nonneg _) _) (gp n).le

private lemma wl : weighted ≤ gammaTerm := by
  intro n
  exact mul_le_of_le_one_left (gp n).le
    (Real.rpow_le_one (abs_nonneg _) (abs_sin_le_one _) (pp n).le)

private lemma splitTerm (n : ℕ) :
    weighted n + localCorrection n = kernel (point n) - cell n := by
  have ci : IntervalIntegrable (fun x => weight (point n) * (1 / x)) volume
      (point n) (point (n+1)) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx =>
      ((lt_min (pp n) (pp (n+1))).trans_le hx.1).ne')
  have eq : localCorrection n = weight (point n) * logStep n - cell n := by
    unfold localCorrection cell logStep
    rw [← Real.log_div (pp _).ne' (pp _).ne', ← integral_one_div_of_pos (pp _) (pp _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ci (ki (pp _) (pp _))]
    apply intervalIntegral.integral_congr
    intro x _
    simp [kernel, sub_mul, div_eq_mul_inv]
  rw [eq]
  unfold weighted gammaTerm kernel
  ring

theorem OMA.solution : type_of% @OMA.S_mo_509124_c2.main := by
  intro tao
  have hs : Summable (fun n => kernel (point n)) := by
    apply tao.congr
    intro n
    unfold kernel weight
    have e : point n = ((n+1 : ℕ) : ℝ) := by simp [point]
    rw [e, Real.rpow_natCast]
  have hw : Summable weighted := Summable.of_nonneg_of_le wn wl gs.summable
  have ho : Summable localCorrection := by
    apply ((hs.sub cs).sub hw).congr
    intro n
    change kernel (point n) - cell n - weighted n = localCorrection n
    rw [← splitTerm]
    ring
  have hsin : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
  have w0 : weight (point 0) = sin 1 := by simp [point, weight, abs_of_pos hsin]
  refine ⟨gs, hw, ho, hw.tsum_pos wn 0 ?_, ?_, ?_⟩
  · unfold weighted
    rw [w0]
    exact mul_pos hsin (gp _)
  · rw [← gs.tsum_eq]
    apply hw.tsum_lt_tsum wl (i := 0) _ gs.summable
    unfold weighted
    rw [w0]
    exact mul_lt_of_lt_one_left (gp _) (Real.sin_lt one_pos)
  · have hi : Tendsto (fun n : ℕ => F n) atTop (𝓝 (∑' n, cell n)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa only [cells, Nat.cast_add, Nat.cast_one, point] using cs.hasSum.tendsto_sum_nat
    have he : (∑' n, weighted n) + (∑' n, localCorrection n) =
        (∑' n, kernel (point n)) - ∑' n, cell n := by
      rw [← hw.tsum_add ho, ← hs.tsum_sub cs]
      exact tsum_congr splitTerm
    rw [he]
    exact hs.hasSum.tendsto_sum_nat.sub hi
