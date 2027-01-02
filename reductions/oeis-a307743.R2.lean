import OMAStatements.S_oeis_a307743

-- OEIS A307743 (https://oeis.org/A307743). Prime powers and dyadic stability.
-- Credit: @kumagi
namespace OMA.R_oeis_a307743_R2
open OMA.S_oeis_a307743
open Filter Asymptotics Finset Real Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_apply)


/-- First-order mean of the prime terms only. No error rate is requested. -/
def H1 : Prop :=
  ∃ L : ℝ, L ≠ 2 ∧ Tendsto
    (fun n : ℕ => (∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ)) / n) atTop (nhds L)

/-- Cancellation between the two adjacent halves, with no unknown slope. -/
def H2 : Prop :=
  (fun n : ℕ => (∑ p ∈ Ioc 0 (2*n) with p.Prime, (q p : ℝ)) -
    2 * (∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ))) =O[atTop]
      (fun n : ℕ => √(n : ℝ))


/-- A step never more than halves the argument. If the least factor is odd,
the next argument is even, so two steps at least halve the argument. -/
lemma q_bounds (n : ℕ) (hn : 0 < n) : n ≤ 2 ^ q n ∧ 2 ^ q n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n ≤ 1
    · have : n = 1 := by omega
      subst n
      rw [q]
      norm_num
    let m := n - n / n.minFac
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hdiv : 0 < n / n.minFac :=
      Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have hmul := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have hh : n / n.minFac * 2 ≤ n := (Nat.mul_le_mul_left _ hp.two_le).trans_eq hmul
    have hm : m < n := by unfold m; omega
    have hm' : n ≤ 2*m := by unfold m; omega
    have hmpos : 0 < m := by omega
    have hrec : q n = 1 + q m := by rw [q, dif_neg ht]
    rw [hrec, pow_add, pow_one]
    constructor
    · exact hm'.trans (Nat.mul_le_mul_left _ (ih m hm hmpos).1)
    by_cases he : n.minFac = 2
    · rw [he] at hmul
      have hmn : 2*m = n := by unfold m; rw [he]; omega
      have hi := (ih m hm hmpos).2
      nlinarith
    have hev : 2 ∣ m := by
      have heq : m = n / n.minFac * (n.minFac - 1) := by
        rw [Nat.mul_sub, hmul, mul_one]
      rw [heq]
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (hp.even_sub_one he)) _
    have hstep : q m = 1 + q (m/2) := by
      rw [q, dif_neg (show ¬m ≤ 1 by omega), (Nat.minFac_eq_two_iff m).mpr hev,
        show m - m/2 = m/2 by omega]
    rw [hstep, pow_add, pow_one]
    have hi := (ih (m/2) (by omega) (by omega)).2
    have hhalf : 2*(m/2) ≤ n := by omega
    nlinarith [Nat.pow_le_pow_left hhalf 2]

lemma weight_bounds (k : ℕ) :
    vonMangoldt k ≤ (b k : ℝ) * log 2 ∧
    (b k : ℝ) * log 2 ≤ 2 * vonMangoldt k := by
  rw [vonMangoldt_apply, b, lamExp]
  split_ifs
  · obtain ⟨hl, hu⟩ := q_bounds k.minFac (Nat.minFac_pos k)
    have hpos : (0 : ℝ) < k.minFac := by exact_mod_cast Nat.minFac_pos k
    have hlo := log_le_log hpos (show (k.minFac : ℝ) ≤ 2 ^ q k.minFac by exact_mod_cast hl)
    have hhi := log_le_log (by positivity : (0:ℝ) < 2 ^ q k.minFac)
      (show (2:ℝ) ^ q k.minFac ≤ (k.minFac : ℝ)^2 by exact_mod_cast hu)
    rw [log_pow] at hlo
    rw [log_pow, log_pow] at hhi
    exact ⟨hlo, by simpa using hhi⟩
  · rw [q]
    norm_num


/-- Scale the entire difference by log 2. The lower bound also
retains the contribution of the squares of all prime powers. -/
lemma compare_tail (n : ℕ) :
    let T := (a n : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ)
    psi n - theta n ≤ T * log 2 ∧ T * log 2 ≤ 2 * (psi n - theta n) := by
  dsimp only
  have hi : Icc 1 n = Ioc 0 n := by ext k; simp; omega
  have hs : ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ) =
      ∑ p ∈ Ioc 0 n with p.Prime, (b p : ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    simp [b, lamExp, h.isPrimePow, h.minFac_eq]
  unfold a
  rw [hi, Nat.cast_sum, hs, ← sum_filter_add_sum_filter_not _ Nat.Prime (fun k => (b k : ℝ)),
    add_sub_cancel_left, psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    sum_mul, mul_sum]
  exact ⟨sum_le_sum fun k _ => (weight_bounds k).1,
    sum_le_sum fun k _ => (weight_bounds k).2⟩

lemma tail_order (n : ℕ) :
    psi (√(n : ℝ)) ≤ ((a n : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ)) * log 2 := by
  rw [sqrt_eq_rpow, one_div]
  have h := psi_sub_theta_ge_psi_add_psi_add_psi (Nat.cast_nonneg (α := ℝ) n)
  exact le_trans (le_trans (le_add_of_nonneg_right (psi_nonneg _))
    (le_add_of_nonneg_right (psi_nonneg _))) (h.trans (compare_tail n).1)

lemma tail_error :
    (fun n : ℕ => (a n : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ))
      =O[atTop] (fun n : ℕ => √(n : ℝ)) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine isBigO_iff.mpr ⟨2 * C / log 2, Eventually.of_forall fun n => ?_⟩
  obtain ⟨hl, hu⟩ := compare_tail n
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hpos := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (theta_le_psi n)).trans hl) hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (sqrt_nonneg _),
    div_mul_eq_mul_div, le_div_iff₀ hp]
  exact hu.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC n) (by norm_num))


lemma psi_lower_nat (n : ℕ) (hn : 6 ≤ n) : (n : ℝ)/2 * log 2 ≤ psi n := by
  have hx : (n+1)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (2:ℕ) n]
      nlinarith
  have hl := log_le_log (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)
    (show ((n:ℝ)+1)^2 ≤ 2^n by exact_mod_cast hx)
  rw [log_pow, log_pow] at hl
  norm_num at hl
  linarith [psi_ge n]

/-- The full sum has at least linear growth. -/
lemma a_lower (n : ℕ) (hn : 6 ≤ n) : (n : ℝ)/2 ≤ a n := by
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  apply (psi_lower_nat n hn).trans
  unfold a
  rw [Nat.cast_sum, sum_mul]
  have hi : Icc 1 n = Ioc 0 n := by ext k; simp; omega
  rw [hi]
  refine le_trans ?_ (sum_le_sum (s := Ioc 0 n) fun k _ => (weight_bounds k).1)
  simp [psi]

/-- The square-root scale of the removed terms is unavoidable. -/
lemma tail_lower (n : ℕ) (hn : 36 ≤ n) :
    (√(n : ℝ) - 1)/2 ≤ (a n : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ) := by
  have hs : (6 : ℝ) ≤ √(n : ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast hn)
  have hf : 6 ≤ ⌊√(n : ℝ)⌋₊ := Nat.le_floor (by simpa)
  have hp : 0 < log 2 := log_pos (by norm_num)
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ (tail_order n)
  rw [psi_eq_psi_coe_floor]
  apply le_trans _ (psi_lower_nat _ hf)
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one (√(n : ℝ))]) hp.le

lemma slope_lower (L : ℝ)
    (ha : (fun n : ℕ => (a n : ℝ) - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ))) :
    1/2 ≤ L := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp ha
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  by_contra! hL
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn', hw⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop (6:ℕ)).and
    (ht.eventually (eventually_gt_atTop (C / (1/2-L)))))).exists
  have hpos : 0 < √(n : ℝ) := by positivity
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by linarith : 0 < 1/2-L)).mp hw) hpos
  nlinarith [a_lower n hn', (abs_le.mp (hN n hn)).2, sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    congrArg (fun t => t*L) (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]


/-- On doubling the index the normalized error contracts by 1/√2.
The constant below is independent of the number of doublings. -/
lemma dyadic_bound (P : ℕ → ℝ) {C : ℝ} (hC : 0 < C) {N : ℕ}
    (h : ∀ n ≥ N, |P (2*n) - 2 * P n| ≤ C * √(n : ℝ))
    (j n : ℕ) (hn : N ≤ n) :
    |P n - P (2^j*n) / 2^j| ≤ 2 * C * √(n : ℝ) := by
  induction j generalizing n with
  | zero => simp; positivity
  | succ j ih =>
    have hprev := ih (2*n) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hprev
    have hroot : √(2:ℝ) ≤ 3/2 := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have hscale : 2*C*(√2*√(n : ℝ)) ≤ 3*C*√(n : ℝ) := by
      calc
        _ ≤ 2*C*(3/2*√(n : ℝ)) := by gcongr
        _ = _ := by ring
    have hsum := abs_sub_le (P n) (P (2*n) / 2) (P (2^(j+1)*n) / 2^(j+1))
    rw [show P n - P (2*n)/2 = -(P (2*n) - 2*P n)/2 by ring, abs_div, abs_neg,
      show P (2*n)/2 - P (2^(j+1)*n) / 2^(j+1) =
        (P (2*n) - P (2^j*(2*n)) / 2^j) / 2 by
          rw [pow_succ, mul_assoc, pow_succ, ← div_div]
          ring,
      abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hsum
    linarith [h n hn]

/-- First-order convergence identifies the limit on each doubling orbit.
No rate of convergence enters the resulting error bound. -/
lemma improve_rate (P : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => P n / n) atTop (nhds L))
    (hD : (fun n : ℕ => P (2*n) - 2*P n) =O[atTop] (fun n : ℕ => √(n : ℝ))) :
    (fun n : ℕ => P n - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ)) := by
  obtain ⟨C, hC, hd⟩ := isBigO_iff'.mp hD
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), eventually_atTop] at hd
  obtain ⟨N, hN⟩ := hd
  refine isBigO_iff.mpr ⟨2*C, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have ht : Tendsto (fun j : ℕ => 2^j*n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ hn')
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have hlim : Tendsto (fun j : ℕ => P (2^j*n) / 2^j) atTop (nhds (L*n)) := by
    refine ((hL.comp ht).mul_const (n : ℝ)).congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← div_div, div_mul_cancel₀ _ (by positivity)]
  exact le_of_tendsto (tendsto_const_nhds.sub hlim).abs
    (Eventually.of_forall fun j => dyadic_bound P hC hN j n hn)


/-- Necessity: both prime estimates also follow from a square-root
error for the full sum at any slope other than two. -/
lemma necessary (L : ℝ) (hne : L ≠ 2)
    (ha : (fun n : ℕ => (a n : ℝ) - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ))) :
    H1 ∧ H2 := by
  let P := fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ)
  have hp : (fun n : ℕ => P n - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ)) := by
    refine (ha.sub tail_error).congr_left (fun n => ?_)
    change (a n : ℝ) - L*n - ((a n : ℝ) - P n) = _
    ring
  obtain ⟨C, _, h⟩ := isBigO_iff'.mp hp
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  constructor
  · refine ⟨L, hne, ?_⟩
    change Tendsto (fun n : ℕ => P n / n) atTop (nhds L)
    have ht : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ ht
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hpos
    have hnr : (0:ℝ) < n := by positivity
    rw [Real.norm_eq_abs, div_sub' hnr.ne', mul_comm (n : ℝ) L, abs_div, abs_of_pos hnr]
    calc
      _ ≤ C * √(n : ℝ) / n := by gcongr; exact hN n hn
      _ = C / √(n : ℝ) := by
        apply (div_eq_div_iff hnr.ne' (by positivity)).mpr
        rw [mul_assoc, ← sq, sq_sqrt hnr.le]
  · refine isBigO_iff.mpr ⟨C * √2 + 2*C, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    change ‖P (2*n) - 2 * P n‖ ≤ _ * ‖√(n : ℝ)‖
    have hd := hN (2*n) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2,
      (abs_le.mp (hN n hn)).1, (abs_le.mp (hN n hn)).2])

/-- Totalized division adds no witnesses. Each witness in the original
parameterization also supplies both estimates separately. -/
lemma witness_constraints (c : ℝ)
    (hc : (fun n : ℕ => |(a n : ℝ) - 2 * (n : ℝ) * (c + 1) / c|)
      =O[atTop] (fun n : ℕ => √(n : ℝ))) : c ≠ 0 ∧ H1 ∧ H2 := by
  let L := 2 * (c+1) / c
  have he (n : ℕ) : 2 * (n : ℝ) * (c+1) / c = L*n := by unfold L; ring
  have ha : (fun n : ℕ => (a n : ℝ) - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ)) := by
    simp only [he, isBigO_iff, Real.norm_eq_abs, abs_abs] at hc ⊢
    exact hc
  have hz : c ≠ 0 := by
    intro h
    have hl := slope_lower L ha
    norm_num [L, h] at hl
  have hne : L ≠ 2 := by
    intro h
    have := (div_eq_iff hz).mp h
    linarith
  exact ⟨hz, necessary L hne ha⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307743.main := by
  rintro ⟨L, hne, hm⟩ hd
  let P := fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, (q p : ℝ)
  have h := tail_error.add (improve_rate P L hm hd)
  have he : (fun n : ℕ => (a n : ℝ) - L*n) =O[atTop] (fun n : ℕ => √(n : ℝ)) := by
    refine h.congr_left (fun n => ?_)
    change (a n : ℝ) - P n + (P n - L*n) = _
    ring
  let c := 2 / (L - 2)
  have hsub : L - 2 ≠ 0 := sub_ne_zero.mpr hne
  have eq (n : ℕ) : 2 * (n : ℝ) * (c + 1) / c = L*n := by
    unfold c
    field_simp
    ring
  refine ⟨c, ?_⟩
  simp only [eq, isBigO_iff, Real.norm_eq_abs, abs_abs] at he ⊢
  exact he

end OMA.R_oeis_a307743_R2

