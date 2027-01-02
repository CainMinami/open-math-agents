import OMAStatements.S_mo_312770_c2

open Filter Topology MeasureTheory Finset
open OMA.S_mo_312770_c2

namespace Richardson

noncomputable section

/- 用 n 阶前向差分计算权重和，并用相邻两行的权重关系推导递推式。 -/
def w (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n - j) * n.choose j * ((j : ℝ) + 1) ^ n / n.factorial

lemma total (n : ℕ) : ∑ j ∈ range (n+1), w n j = 1 := by
  unfold w
  rw [← Finset.sum_div, div_eq_iff (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]
  have h := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := n)) 1
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, add_comm] using h

lemma weight_step (n j : ℕ) (hj : j ≤ n) :
    w (n+1) j * ((n : ℝ) + 1 - j) = -w n j * (j + 1 : ℝ) := by
  have h : (n.choose j : ℝ) * (n + 1 : ℝ) =
      ((n+1).choose j : ℝ) * (n + 1 - j : ℝ) := by
    have H := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n j)
    push_cast [Nat.cast_sub (show j ≤ n+1 by omega)] at H
    exact H
  unfold w
  rw [show n + 1 - j = n - j + 1 by omega, pow_succ, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination h

def u (r : ℝ) (j : ℕ) : ℝ := 1 / (1 + r * (j + 1 : ℝ))

/- 对每个固定的尾项 i，取 r = m / (i+1)。
   T 是把该尾项除以 (i+1)^{-k} 后得到的加权和。 -/
def T (r : ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), w n j * u r j ^ k

lemma kernel_step {r : ℝ} (hr : 0 < r) (k n : ℕ) :
    (1 + r * (n + 2 : ℝ)) * T r (k+1) (n+1) =
      T r (k+1) n + (T r k (n+1) - T r k n) := by
  have hu (j : ℕ) : (1 + r * (j + 1 : ℝ)) * u r j ^ (k+1) = u r j ^ k := by
    rw [pow_succ', ← mul_assoc]
    unfold u
    field_simp
  rw [show ∀ a b c d : ℝ, a = b + (c - d) ↔ a - c = b - d from
    fun a b c d => by constructor <;> intro h <;> linarith]
  unfold T
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_range_succ]
  have he : (1 + r * (n + 2 : ℝ)) * (w (n+1) (n+1) * u r (n+1) ^ (k+1)) -
      w (n+1) (n+1) * u r (n+1) ^ k = 0 := by
    rw [← hu (n+1)]
    push_cast
    ring
  rw [he, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [← hu j]
  linear_combination r * u r j ^ (k+1) * weight_step n j (Nat.le_of_lt_succ (mem_range.mp hj))

/- 同时估计加权和与它的一阶差分。差分估计中的 r(n+2) 因子
   恰好能由递推式左侧吸收，从而得到与 r 和 n 无关的界。 -/
lemma kernel_bound {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∀ n, |T r k n| ≤ 2 ^ k) ∧
    ∀ n, |T r k (n+1) - T r k n| ≤ r * (n + 2 : ℝ) * 2 ^ (k+1) := by
  induction k with
  | zero =>
    have h (n : ℕ) : T r 0 n = 1 := by simp [T, total]
    simp only [h, abs_one, pow_zero, le_refl, forall_const, sub_self, abs_zero, true_and]
    intro n
    positivity
  | succ k ih =>
    have bound : ∀ n, |T r (k+1) n| ≤ 2 ^ (k+1) := by
      intro n
      induction n with
      | zero =>
        simp only [T, zero_add, range_one, sum_singleton]
        have hw : w 0 0 = 1 := by simp [w]
        rw [hw, one_mul, abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        unfold u
        rw [abs_of_pos (by positivity)]
        apply (div_le_iff₀ (by positivity)).mpr
        simp only [Nat.cast_zero, zero_add, mul_one]
        linarith
      | succ n h =>
        have hd : 0 < 1 + r * (n + 2 : ℝ) := by positivity
        apply le_of_mul_le_mul_left _ hd
        rw [← abs_of_pos hd, ← abs_mul, kernel_step hr, abs_of_pos hd]
        exact (abs_add_le _ _).trans ((add_le_add h (ih.2 n)).trans_eq (by ring))
    refine ⟨bound, fun n => ?_⟩
    have hd : 0 < r * (n + 2 : ℝ) := by positivity
    rw [show T r (k+1) (n+1) - T r (k+1) n =
        (T r k (n+1) - T r k n) - r * (n + 2 : ℝ) * T r (k+1) (n+1) by
          linarith only [kernel_step hr k n]]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hd]
    exact (add_le_add (ih.2 n) (mul_le_mul_of_nonneg_left (bound (n+1)) hd.le)).trans_eq
      (by ring)

lemma kernel_limit {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Tendsto (T r (k+1)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => 1 + r * (n + 2 : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
    intro n
    linarith
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero_norm (fun n => ?_) (htop.const_div_atTop (2 ^ (k+1) + (2 ^ k + 2 ^ k)))
  have hd : 0 < 1 + r * (n + 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, le_div_iff₀ hd, mul_comm, ← abs_of_pos hd, ← abs_mul, kernel_step hr]
  exact (abs_add_le _ _).trans (add_le_add ((kernel_bound hr (k+1)).1 n)
    ((abs_sub _ _).trans (add_le_add ((kernel_bound hr k).1 (n+1)) ((kernel_bound hr k).1 n))))

def term (k i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) ^ k

lemma term_summable {k : ℕ} (hk : 2 ≤ k) : Summable (term k) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < k by omega))
  change Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ k)
  simpa using hs

lemma gamma_eval {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp (-(((i : ℝ) + 1) * t))) =
      (k-1).factorial * term k i := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (k : ℝ) by positivity) (show 0 < (i : ℝ) + 1 by positivity)
  have he : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hg : Real.Gamma (k : ℝ) = (k-1).factorial := by
    convert Real.Gamma_nat_eq_factorial (k-1) using 2
    linarith
  simp_rw [he, Real.rpow_natCast, hg, div_pow, one_pow] at h
  exact h.trans (mul_comm _ _)

/- 在正半轴上望远镜求和，再逐项使用 Gamma 积分。 -/
lemma partial_eval {k : ℕ} (hk : 2 ≤ k) (a : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
      (1 - Real.exp (-((a : ℝ) * t)))) =
      (k-1).factorial * ∑ i ∈ range a, term k i := by
  let f (i : ℕ) (t : ℝ) := t ^ (k - 1) * Real.exp (-(((i : ℝ) + 1) * t))
  have hi (i : ℕ) : Integrable (f i) (volume.restrict (Set.Ioi 0)) := by
    by_contra hn
    have h : (∫ t in Set.Ioi (0 : ℝ), f i t) = (k-1).factorial * term k i := gamma_eval hk i
    rw [integral_undef hn] at h
    exact (ne_of_gt (by unfold term; positivity : 0 < ((k-1).factorial : ℝ) * term k i)) h.symm
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ range a, f i t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have he : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
      rw [div_mul_eq_mul_div, div_eq_iff he, Finset.sum_mul]
      let g (i : ℕ) := t ^ (k - 1) * Real.exp (-((i : ℝ) * t))
      have step (i : ℕ) : f i t * (Real.exp t - 1) = g i - g (i+1) := by
        unfold f g
        rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
        push_cast
        rw [show -(((i : ℝ) + 1) * t) + t = -((i : ℝ) * t) by ring]
      simp_rw [step, Finset.sum_range_sub']
      simp [g, mul_sub]
    _ = ∑ i ∈ range a, ∫ t in Set.Ioi (0 : ℝ), f i t :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => gamma_eval hk i

def ratio (m i : ℕ) : ℝ := (m : ℝ) / (i + 1 : ℝ)

lemma ratio_pos {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 0 < ratio m i := by
  unfold ratio
  positivity

lemma term_shift (k m i j : ℕ) :
    term k (i + m * (j+1)) = term k i * u (ratio m i) j ^ k := by
  unfold term u ratio
  push_cast
  rw [← one_div_pow, ← one_div_pow, ← mul_pow]
  congr 1
  field_simp
  ring

/- 原式保留了完整的 ζ(k) 常数项。将剩余部分按尾项编号 i 重排。 -/
lemma decomposition (m n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    expression m k n = (∑' i, term k i) - ∑' i, term k i * T (ratio m i) k n := by
  have hs := term_summable hk
  have split (j : ℕ) : ∑ i ∈ range (m * (j+1)), term k i =
      (∑' i, term k i) - ∑' i, term k (i + m * (j+1)) :=
    eq_sub_of_add_eq (hs.sum_add_tsum_nat_add _)
  have ht (j : ℕ) : Summable (fun i => term k (i + m * (j+1))) :=
    (summable_nat_add_iff _).mpr hs
  have tail : (∑' i, term k i * T (ratio m i) k n) =
      ∑ j ∈ range (n+1), w n j * ∑' i, term k (i + m * (j+1)) := by
    let F (j i : ℕ) := w n j * term k (i + m * (j+1))
    calc
      _ = ∑' i, ∑ j ∈ range (n+1), F j i := by
        apply tsum_congr
        intro i
        rw [T, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold F
        rw [term_shift]
        ring
      _ = ∑ j ∈ range (n+1), ∑' i, F j i :=
        Summable.tsum_finsetSum (f := F) (fun j _ => (ht j).mul_left _)
      _ = _ := sum_congr rfl fun j _ => (ht j).tsum_mul_left _
  calc
    _ = ∑ j ∈ range (n+1), w n j * ∑ i ∈ range (m * (j+1)), term k i := by
      rw [expression, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [partial_eval hk, w]
      field_simp
    _ = _ := by
      simp_rw [split, mul_sub]
      rw [sum_sub_distrib, ← Finset.sum_mul, total, one_mul, tail]

lemma convergence {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    Tendsto (expression m k) atTop (𝓝 (∑' i, term k i)) := by
  have h : Tendsto (fun n => ∑' i, term k i * T (ratio m i) k n)
      atTop (𝓝 (∑' _i : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun n i => term k i * T (ratio m i) k n)
      ((term_summable hk).mul_right (2 ^ k)) ?_ ?_
    · intro i
      have ht : Tendsto (T (ratio m i) k) atTop (𝓝 0) := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        exact kernel_limit (ratio_pos hm i) a
      simpa only [mul_zero] using ht.const_mul (term k i)
    · refine Eventually.of_forall fun n i => ?_
      have hp : 0 < term k i := by unfold term; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left ((kernel_bound (ratio_pos hm i) k).1 n) hp.le
  rw [tsum_zero] at h
  have hc := (tendsto_const_nhds (x := ∑' i, term k i)).sub h
  rw [sub_zero] at hc
  exact hc.congr fun n => (decomposition m n hk).symm

end
end Richardson

open Richardson

theorem OMA.solution : type_of% @OMA.S_mo_312770_c2.main := by
  intro m k hm hk
  have h := convergence hm hk
  refine ⟨h, ?_⟩
  intro c hc hO
  have hp : 0 < c := by linarith
  have hz := hO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) ((div_lt_one hp).mpr hc))
  have hpos : 0 < ∑' i, term k i := (term_summable hk).tsum_pos
    (fun i => by unfold term; positivity) 0 (by unfold term; positivity)
  exact hpos.ne' (tendsto_nhds_unique h hz)

