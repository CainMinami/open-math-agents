import OMAStatements.S_mo_135671_c2

open Filter Topology Finset
open OMA.S_mo_135671_c2

namespace QSeries

variable {q : ℝ} {z : ℂ}

private lemma shifted_norm (hq : ‖(q : ℂ)‖ < 1) (z : ℂ) (n : ℕ) :
    ‖z * (q : ℂ) ^ n‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)

private lemma factor_ne (hq : ‖(q : ℂ)‖ < 1) (hz : ‖z‖ < 1) (n : ℕ) :
    1 - z * (q : ℂ) ^ n ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hlt := (shifted_norm hq z n).trans_lt hz
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

/- 无穷乘积非零，故原级数在单位圆上也不可能收敛。 -/
private lemma poch_limit (hq : ‖(q : ℂ)‖ < 1) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (poch q q) atTop (𝓝 L) := by
  let f := fun j : ℕ => -((q : ℂ) * (q : ℂ) ^ j)
  have hs : Summable (fun j => ‖f j‖) := by
    simpa only [f, norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖(q : ℂ)‖
  have hn (j : ℕ) : 1 + f j ≠ 0 := by
    exact factor_ne hq hq j
  refine ⟨_, tprod_one_add_ne_zero_of_summable hn hs, ?_⟩
  unfold poch
  simpa only [f, sub_eq_add_neg] using
    (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat

private noncomputable def F (q : ℝ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k * poch q q k

/- 把第 k+1 项拆为两个第 k 项，得到 (1-w)F(w) = 1 - wq F(wq)。 -/
private lemma shift_eq (w : ℂ)
    (hw : HasSum (fun k : ℕ => w ^ k * poch q q k) (F q w))
    (hwq : HasSum (fun k : ℕ => (w * q) ^ k * poch q q k) (F q (w * q))) :
    (1 - w) * F q w = 1 - w * q * F q (w * q) := by
  have ht : HasSum (fun k : ℕ => w ^ (k + 1) * poch q q (k + 1))
      (w * F q w - w * q * F q (w * q)) := by
    refine ((hw.mul_left w).sub (hwq.mul_left (w * q))).congr_fun ?_
    intro k
    simp only [poch, prod_range_succ, pow_succ, mul_pow]
    ring
  have h := ((hasSum_nat_add_iff' 1).mpr hw).unique ht
  simp only [sum_range_one, poch, range_zero, prod_empty, pow_zero, one_mul] at h
  linear_combination h

private noncomputable def term (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (-z) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / poch z q (n + 1)

private lemma term_succ (q : ℝ) (z : ℂ) (n : ℕ) :
    term q z (n + 1) =
      (-(z * (q : ℂ) ^ (n + 1)) / (1 - z * (q : ℂ) ^ (n + 1))) * term q z n := by
  have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
    omega
  unfold term poch
  rw [htri, pow_add, pow_succ (-z), prod_range_succ, div_mul_div_comm]
  congr 1 <;> ring

private lemma term_summable (hq : ‖(q : ℂ)‖ < 1) (z : ℂ) :
    Summable (term q z) := by
  have hx : Tendsto (fun n : ℕ => z * (q : ℂ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)).const_mul z
  have hr : Tendsto (fun n : ℕ =>
      ‖-(z * (q : ℂ) ^ (n + 1)) / (1 - z * (q : ℂ) ^ (n + 1))‖) atTop (𝓝 0) := by
    simpa [Pi.div_def] using
      (hx.neg.div (tendsto_const_nhds.sub hx) (show (1 : ℂ) - 0 ≠ 0 by simp)).norm
  apply summable_of_ratio_norm_eventually_le (show (1 : ℝ) / 2 < 1 by norm_num)
  filter_upwards [hr.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  rw [term_succ, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

private lemma evaluate (hq : ‖(q : ℂ)‖ < 1) (hz : ‖z‖ < 1)
    {C : ℝ} (hC : ∀ k, ‖poch q q k‖ ≤ C) :
    HasSum (fun k : ℕ => z ^ k * poch q q k) (F q z) ∧
      HasSum (term q z) (F q z) := by
  let x := fun n : ℕ => z * (q : ℂ) ^ n
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa only [x, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z
  have hg := (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right C
  have hdom (n k : ℕ) : ‖x n ^ k * poch q q k‖ ≤ ‖z‖ ^ k * C := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (shifted_norm hq z n) k)
      (hC k) (norm_nonneg _) (by positivity)
  have hs (n : ℕ) : HasSum (fun k : ℕ => x n ^ k * poch q q k) (F q (x n)) :=
    (hg.of_norm_bounded (hdom n)).hasSum
  constructor
  · simpa only [x, pow_zero, mul_one] using hs 0
  have hF : Tendsto (fun n => F q (x n)) atTop (𝓝 (F q 0)) := by
    unfold F
    refine tendsto_tsum_of_dominated_convergence hg ?_ (Eventually.of_forall hdom)
    intro k
    exact (hx.pow k).mul_const _
  have heq (n : ℕ) :
      (1 - x n) * F q (x n) = 1 - x (n + 1) * F q (x (n + 1)) := by
    have hn : x (n + 1) = x n * q := by simp [x, pow_succ, mul_assoc]
    rw [hn]
    exact shift_eq _ (hs n) (by rw [← hn]; exact hs (n + 1))
  have hv (n : ℕ) :
      term q z (n + 1) * (1 - x (n + 1)) = -(x (n + 1)) * term q z n := by
    rw [term_succ, mul_right_comm, div_mul_cancel₀ _ (factor_ne hq hz (n + 1))]
  /- 第 n 次迭代后的余项。两项之差恰好是变换后的第 n 项。 -/
  let R := fun n => term q z n * (1 - x n) * F q (x n)
  have hR0 : R 0 = F q z := by
    have hn : 1 - z ≠ 0 := by simpa using factor_ne hq hz 0
    simp [R, term, poch, x, hn]
  have hd (n : ℕ) : R n - R (n + 1) = term q z n := by
    dsimp only [R]
    rw [hv, mul_assoc (term q z n), heq]
    ring
  have hsum (m : ℕ) : ∑ n ∈ range m, term q z n = F q z - R m := by
    induction m with
    | zero => simp [hR0]
    | succ m ih => rw [sum_range_succ, ih, ← hd m]; ring
  have ht := term_summable hq z
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((ht.tendsto_atTop_zero.mul (tendsto_const_nhds.sub hx)).mul hF :
        Tendsto R atTop (𝓝 (0 * (1 - (0 : ℂ)) * F q 0)))
  rw [hasSum_iff_tendsto_nat_of_summable_norm ht.norm]
  simp_rw [hsum]
  simpa only [sub_zero] using hR.const_sub (F q z)

end QSeries

open QSeries

theorem OMA.solution : type_of% @OMA.S_mo_135671_c2.main := by
  intro q hpos hlt t
  let z := t * (q : ℂ)
  have hq : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hpos.le]
  obtain ⟨L, hL, hp⟩ := poch_limit hq
  obtain ⟨C, hC⟩ := hp.norm.bddAbove_range
  have heval (hz : ‖z‖ < 1) :=
    evaluate hq hz (C := C) (fun k => hC (Set.mem_range_self k))
  refine ⟨⟨?_, fun hz => (heval hz).1.summable⟩, fun hz => ⟨F q z, heval hz⟩⟩
  intro hs
  have ht := hs.tendsto_atTop_zero.div hp hL
  rw [zero_div] at ht
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hn : poch q q n ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => factor_ne hq hq j)
  exact mul_div_cancel_right₀ _ hn
