import OMAStatements.S_mo_437377_c2

open Complex Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_437377_c2

private lemma lower (k i : ℕ) : 2 * i + 1 ≤ stage k i := by
  induction k generalizing i with
  | zero => simp [stage]
  | succ k ih =>
    rw [stage]
    apply le_trans _ (ih _)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_add_right i _)) le_rfl

private lemma ordered (k : ℕ) : StrictMono (stage k) := by
  induction k with
  | zero => intro i j hij; simp only [stage]; omega
  | succ k ih =>
    intro i j hij
    simp only [stage]
    exact ih (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))

private lemma nested {k l : ℕ} (h : k ≤ l) (i : ℕ) : ∃ j, stage k j = stage l i := by
  induction h generalizing i with
  | refl => exact ⟨i, rfl⟩
  | @step l _ ih =>
    rw [stage]
    exact ih _

private lemma stable {i k l : ℕ} (hi : i ≤ k) (h : k ≤ l) :
    stage l i = stage k i := by
  induction h with
  | refl => rfl
  | @step l h ih =>
    have hl := lower l (l + 1)
    have hil : i ≤ l := hi.trans h
    rw [stage, Nat.div_eq_of_lt (show i < stage l (l + 1) - 1 by omega), Nat.add_zero]
    exact ih

private lemma survives {k i : ℕ} (hi : i ≤ k) : Lucky (stage k i) := by
  intro l
  rcases le_total l k with h | h
  · exact nested h i
  · exact ⟨i, stable hi h⟩

private lemma infinitely_many : Set.Infinite {m : ℕ | Lucky m} := by
  have h : StrictMono (fun i => stage i i) := by
    intro i j hij
    change stage i i < stage j j
    rw [← stable le_rfl hij.le]
    exact ordered j hij
  apply (Set.infinite_range_of_injective h.injective).mono
  rintro _ ⟨i, rfl⟩
  exact survives le_rfl

/- 在长为 r 的前缀中每 b+1 项删去一项。
   商 q 同时控制新前缀长度以及新旧下标之差。 -/
private lemma skip_lt (i r b : ℕ) (hb : 0 < b) :
    i + i / b < r ↔ i < r - r / (b + 1) := by
  let q := r / (b + 1)
  have h₁ : q * b + q ≤ r := by
    simpa only [Nat.mul_add, Nat.mul_one] using (Nat.div_mul_le_self r (b + 1))
  have h₂ : r < q * b + q + (b + 1) := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      (Nat.lt_div_mul_add (a := r) (show 0 < b + 1 by omega))
  change i + i / b < r ↔ i < r - q
  constructor
  · intro h
    by_contra! h'
    have : q ≤ i / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    omega
  · intro h
    have : i / b < q + 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.add_mul, one_mul]; omega)
    omega

private lemma prefix_iff (N k i : ℕ) : stage k i < N ↔ i < remaining N k := by
  induction k generalizing i with
  | zero => simp only [stage, remaining]; omega
  | succ k ih =>
    rw [stage, remaining, ih]
    have := lower k (k + 1)
    have h := skip_lt i (remaining N k) (stage k (k + 1) - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ stage k (k + 1))] at h

private lemma count_eq (N : ℕ) : count N = remaining N N := by
  classical
  unfold count
  symm
  conv => lhs; rw [← Finset.card_range (remaining N N)]
  refine Finset.card_bij (fun i _ => stage N i) ?_ ?_ ?_
  · intro i hi
    have h := (prefix_iff N N i).mpr (Finset.mem_range.mp hi)
    have := lower N i
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h⟩, survives (by omega)⟩
  · exact fun _ _ _ _ h => (ordered N).injective h
  · intro m hm
    obtain ⟨h, hl⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, rfl⟩ := hl N
    exact ⟨i, Finset.mem_range.mpr ((prefix_iff N N i).mp (Finset.mem_Ico.mp h).2), rfl⟩


private lemma converges {s : ℂ} (hs : 1 < s.re) : LSeriesSummable weight s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs
  intro n _
  unfold weight
  split <;> simp

private lemma analytic : AnalyticOnNhd ℂ (LSeries weight) {s | 1 < s.re} := by
  have h : LSeries.abscissaOfAbsConv weight ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => converges (by simpa using hy))
  intro s hs
  exact LSeries_analyticOnNhd weight s (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

noncomputable section

private def wave (x T t : ℝ) : ℂ := exp (x * I * T * t)

private lemma wave_norm (x T t : ℝ) : ‖wave x T t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private lemma wave_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..1, wave x T t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T : ℝ => 2 / (‖x‖ * T)) ?_
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (norm_pos_iff.mpr hx)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hc : (x : ℂ) * I * T ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hx) I_ne_zero) (ofReal_ne_zero.mpr hT.ne')
  unfold wave
  rw [integral_exp_mul_complex hc, norm_div]
  have hb := norm_sub_le (wave x T 1) (wave x T 0)
  rw [wave_norm, wave_norm] at hb
  rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hT.le]
  exact div_le_div_of_nonneg_right (by simpa only [wave, one_add_one_eq_two] using hb) (by positivity)

private def line (T t : ℝ) : ℂ := 2 + T * (t : ℂ) * I

private def coeff (m n : ℕ) : ℂ := LSeries.term weight 2 n * (m : ℂ) ^ (2 : ℂ)

private def summand (m n : ℕ) (T t : ℝ) : ℂ :=
  coeff m n * wave (Real.log m - Real.log n) T t

private lemma split_term {m : ℕ} (hm : m ≠ 0) (n : ℕ) (T t : ℝ) :
    LSeries.term weight (line T t) n * (m : ℂ) ^ (line T t) = summand m n T t := by
  by_cases hn : n = 0
  · simp [hn, summand, coeff]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [summand, coeff, wave, line, LSeries.term_of_ne_zero hn,
    cpow_def_of_ne_zero hm', cpow_def_of_ne_zero hn', div_eq_mul_inv, ← Complex.exp_neg,
    mul_assoc, ← Complex.exp_add, ofReal_sub, Complex.natCast_log]
  congr 2
  ring

private lemma coeff_sum (m : ℕ) : Summable (fun n => ‖coeff m n‖) := by
  have h : Summable (LSeries.term weight 2) := converges (by norm_num)
  exact (h.mul_right ((m : ℂ) ^ (2 : ℂ))).norm

private lemma summand_norm (m n : ℕ) (T t : ℝ) : ‖summand m n T t‖ = ‖coeff m n‖ := by
  rw [summand, norm_mul, wave_norm, mul_one]

private def avg (m n : ℕ) (T : ℝ) := ∫ t in (0 : ℝ)..1, summand m n T t

/- 系数的绝对值可求和，且对整条竖线给出一致控制。 -/
private lemma integrate_series {m : ℕ} (hm : m ≠ 0) (T : ℝ) :
    (∑' n, avg m n T) =
      ∫ t in (0 : ℝ)..1, LSeries weight (line T t) * (m : ℂ) ^ (line T t) := by
  apply HasSum.tsum_eq
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n => summand m n T) (fun n _ => ‖coeff m n‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    have hc : Continuous (summand m n T) := by
      unfold summand wave
      fun_prop
    exact hc.aestronglyMeasurable
  · exact fun n => Eventually.of_forall fun t _ => (summand_norm m n T t).le
  · exact Eventually.of_forall fun _ _ => coeff_sum m
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    have h : LSeriesSummable weight (line T t) :=
      converges (by norm_num [line, Complex.mul_re, Complex.mul_im])
    have hs := h.LSeriesHasSum.mul_right ((m : ℂ) ^ (line T t))
    simp only [split_term hm] at hs
    exact hs

private lemma avg_le (m n : ℕ) (T : ℝ) : ‖avg m n T‖ ≤ ‖coeff m n‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := summand m n T) (C := ‖coeff m n‖)
    (fun t _ => (summand_norm m n T t).le)
  simpa [avg] using h

private lemma avg_limit {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    Tendsto (avg m n) atTop (𝓝 (if n = m then weight m else 0)) := by
  unfold avg
  by_cases heq : n = m
  · subst n
    have hpow : (m : ℂ) ^ (2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hm))
    have hd : coeff m m = weight m := by
      rw [coeff, LSeries.term_of_ne_zero hm, div_mul_cancel₀ _ hpow]
    simp [summand, hd, wave, intervalIntegral.integral_const]
  rw [if_neg heq]
  by_cases hn : n = 0
  · simp [summand, coeff, hn]
  have hx : Real.log m - Real.log n ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' : (m : ℝ) = n := Real.log_injOn_pos
      (show 0 < (m : ℝ) by positivity) (show 0 < (n : ℝ) by positivity) h
    exact heq (by exact_mod_cast h'.symm)
  simpa only [summand, intervalIntegral.integral_const_mul, mul_zero] using
    (wave_limit hx).const_mul (coeff m n)

private lemma recover {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..1,
      LSeries weight (line T t) * (m : ℂ) ^ (line T t)) atTop (𝓝 (weight m)) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun T n => avg m n T) (g := fun n => if n = m then weight m else 0)
    (coeff_sum m) (avg_limit hm) (Eventually.of_forall fun T n => avg_le m n T)
  have hs : (∑' n : ℕ, if n = m then weight m else 0) = weight m := by
    rw [tsum_eq_single m]
    · simp
    · intro n hn
      exact if_neg hn
  simpa only [integrate_series hm, hs] using h

end
end OMA.S_mo_437377_c2

open OMA.S_mo_437377_c2

theorem OMA.solution : type_of% @OMA.S_mo_437377_c2.main := by
  refine ⟨infinitely_many, count_eq, LSeries weight,
    fun _ hs => (converges hs).LSeriesHasSum, analytic, ?_⟩
  intro N
  classical
  have h : (count N : ℂ) = ∑ m ∈ Finset.Ico 1 N, weight m := by
    unfold count weight
    rw [Finset.sum_boole]
  rw [h]
  exact tendsto_finsetSum _ fun m hm => recover (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
