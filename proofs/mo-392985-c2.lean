import OMAStatements.S_mo_392985_c2

open OMA.S_mo_392985_c2
open Filter Finset Real
open scoped Topology

noncomputable section

namespace PrimeDescentBounds

private theorem descent_iff {a b r : ℕ} (hab : a ≤ b) (hr : 0 < r) :
    b % r < a % r ↔ r ≤ a % r + (b - a) % r := by
  have ha := Nat.mod_lt a hr
  have hd := Nat.mod_lt (b - a) hr
  have he : b % r = (a % r + (b - a) % r) % r := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hab]
  rw [he]
  by_cases h : r ≤ a % r + (b - a) % r
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show a % r + (b - a) % r - r < r by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)]
    omega

private theorem carries {q a b : ℕ} (hq : q.Prime) (hab : a ≤ b) :
    gapDescents q a b = padicValNat q (b.choose a) := by
  let _ : Fact q.Prime := ⟨hq⟩
  unfold gapDescents
  rw [tsum_eq_sum (s := Ico 1 (Nat.log q b + 1)) ?_,
    padicValNat_choose hab (Nat.lt_succ_self (Nat.log q b)), card_filter]
  · refine sum_congr rfl fun m hm => ?_
    have hm' : 0 < m := (mem_Ico.mp hm).1
    simp only [hm', true_and, descent_iff hab (pow_pos hq.pos m)]
  · intro m hm
    refine if_neg fun h => ?_
    have hmb : Nat.log q b + 1 ≤ m := by
      simp only [mem_Ico] at hm
      omega
    have hb : b < q ^ m := (Nat.lt_pow_succ_log_self hq.one_lt b).trans_le
      (Nat.pow_le_pow_right hq.pos hmb)
    have hlt := h.2
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (hab.trans_lt hb)] at hlt
    exact hab.not_gt hlt

private def weight (q d : ℕ) : ℝ := ((q.digits d).sum : ℝ) / (q - 1 : ℝ)

-- 对三个阶乘同时使用 Legendre 公式，在自然数中保留完整的加法等式。
private theorem carry_weight {q a b : ℕ} (hq : q.Prime) (hab : a ≤ b) :
    (gapDescents q a b : ℝ) + weight q b = weight q a + weight q (b - a) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hv := congrArg (padicValNat q) (Nat.choose_mul_factorial_mul_factorial hab)
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hab) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.choose_ne_zero hab) (Nat.factorial_ne_zero _)] at hv
  have hv' := congrArg (fun k => (q - 1) * k) hv
  simp only [Nat.mul_add, sub_one_mul_padicValNat_factorial] at hv'
  have he : (q - 1) * gapDescents q a b + (q.digits b).sum =
      (q.digits a).sum + (q.digits (b - a)).sum := by
    rw [carries hq hab]
    have := Nat.digit_sum_le q a
    have := Nat.digit_sum_le q b
    have := Nat.digit_sum_le q (b - a)
    omega
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have he' : ((q : ℝ) - 1) * gapDescents q a b + (q.digits b).sum =
      ((q.digits a).sum : ℝ) + (q.digits (b - a)).sum := by
    have hcast := congrArg (fun i : ℕ => (i : ℝ)) he
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one] using hcast
  unfold weight
  rw [← add_div, eq_div_iff (by linarith : (q : ℝ) - 1 ≠ 0), add_mul,
    div_mul_cancel₀ _ (by linarith : (q : ℝ) - 1 ≠ 0), mul_comm]
  exact he'

private def gap (i : ℕ) := shiftedPrime (i + 1) - shiftedPrime i

private theorem step_lt (i : ℕ) : shiftedPrime i < shiftedPrime (i + 1) := by
  unfold shiftedPrime
  have := Nat.add_two_le_nth_prime i
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  omega

private theorem gap_pos (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (step_lt i)

private theorem start_eq : shiftedPrime 0 = 1 := by
  simp [shiftedPrime, Nat.nth_prime_zero_eq_two]

private theorem weight_pos {q d : ℕ} (hq : q.Prime) (hd : 0 < d) :
    1 / (q - 1 : ℝ) ≤ weight q d := by
  have hne : q.digits d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hd.ne'
  have hsum : 1 ≤ (q.digits d).sum :=
    List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem hne, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero q hd.ne')⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsum)
    (sub_nonneg.mpr (by exact_mod_cast hq.one_lt.le))

private theorem start_weight {q : ℕ} (hq : q.Prime) :
    weight q (shiftedPrime 0) = 1 / (q - 1 : ℝ) := by
  simp [weight, start_eq, Nat.digits_of_lt q 1 one_ne_zero hq.one_lt]

private theorem telescoping {q : ℕ} (hq : q.Prime) (n : ℕ) :
    ((∑ i ∈ range n, gapDescents q (shiftedPrime i) (shiftedPrime (i + 1)) : ℕ) : ℝ) +
      weight q (shiftedPrime n) =
    1 / (q - 1 : ℝ) + ∑ i ∈ range n, weight q (gap i) := by
  induction n with
  | zero => simp [start_weight hq]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_add, sum_range_succ, add_assoc, carry_weight hq (step_lt n).le,
      ← add_assoc, ih, add_assoc]
    rfl

private theorem sum_gaps (n : ℕ) :
    (∑ i ∈ range n, (gap i : ℝ)) + 1 = (shiftedPrime n : ℝ) := by
  induction n with
  | zero => simp [start_eq]
  | succ n ih =>
    rw [sum_range_succ, gap, Nat.cast_sub (step_lt n).le]
    linarith

-- Bertrand 公设控制越过实数截点的那一个素数。
private theorem last_le {x : ℝ} (hx : 1 ≤ x) :
    (shiftedPrime (Nat.primeCounting ⌊x⌋₊) : ℝ) ≤ 2 * x := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.ne_of_gt ((Nat.one_le_floor_iff x).mpr hx))
  have hn : Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊) ≤ p := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.count_monotone Nat.Prime (show ⌊x⌋₊ + 1 ≤ p from hlt))
    rwa [Nat.nth_count hp] at h
  have hs : shiftedPrime (Nat.primeCounting ⌊x⌋₊) ≤ 2 * ⌊x⌋₊ :=
    (Nat.sub_le _ _).trans (hn.trans hle)
  calc
    _ ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hs
    _ ≤ _ := by gcongr; exact Nat.floor_le (by linarith)

private theorem base_gt {q : ℕ} (hq : q.Prime) : 1 < (q : ℝ) := by
  exact_mod_cast hq.one_lt

private theorem log_base_ge {q : ℕ} (hq : q.Prime) : log 2 ≤ log (q : ℝ) :=
  log_le_log (by norm_num) (by exact_mod_cast hq.two_le)

private theorem shifted_pos (n : ℕ) : 0 < shiftedPrime n := by
  unfold shiftedPrime
  have := Nat.add_two_le_nth_prime n
  omega

private theorem weight_le {q d : ℕ} (hq : q.Prime) (hd : 0 < d) :
    weight q d ≤ 1 + log d / log q := by
  have hsum : (q.digits d).sum ≤ (Nat.log q d + 1) * (q - 1) := by
    have h := List.sum_le_card_nsmul (q.digits d) (q - 1)
      (fun _ hm => Nat.le_sub_one_of_lt (Nat.digits_lt_base hq.one_lt hm))
    rwa [smul_eq_mul, Nat.length_digits q d hq.one_lt hd.ne'] at h
  have hlog : (Nat.log q d : ℝ) ≤ log d / log q := by
    rw [le_div_iff₀ (log_pos (base_gt hq)), ← log_pow]
    apply log_le_log (by have := base_gt hq; positivity)
    exact_mod_cast Nat.pow_log_le_self q hd.ne'
  calc
    weight q d ≤ (Nat.log q d : ℝ) + 1 := by
      rw [weight, div_le_iff₀ (sub_pos.mpr (base_gt hq))]
      have hreal : ((q.digits d).sum : ℝ) ≤ ↑((Nat.log q d + 1) * (q - 1)) :=
        Nat.cast_le.mpr hsum
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq.one_lt.le, Nat.cast_one] using hreal
    _ ≤ _ := by linarith

-- 将 Chebyshev 的上下界写成便于控制平均间隔的形式。
private theorem prime_bounds :
    ∀ᶠ x : ℝ in atTop, x ≤ 2 * Nat.primeCounting ⌊x⌋₊ * log x ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x ≤ 3 * x := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 10 by norm_num),
    Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)] with x hx hlog hπ
  have hx' : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx'
  rw [Real.norm_of_nonneg hl.le, id_eq, Real.norm_of_nonneg hx0.le] at hlog
  constructor
  · have h := (div_le_iff₀ hl).mp (Chebyshev.pi_ge' hx')
    have hm := log_le_log (show 0 < x + 2 by linarith) (show x + 2 ≤ 2 * x by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at hm
    nlinarith [log_two_gt_d9, log_two_lt_d9]
  · have h := (le_div_iff₀ hl).mp hπ
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    nlinarith [log_two_lt_d9]

-- 在 y 处使用 log 的切线，求和后仅需知道所有间隔的总长度。
private theorem log_sum_le {n : ℕ} {y : ℝ} (hy : 0 < y)
    (hs : ∑ i ∈ range n, (gap i : ℝ) ≤ n * y) :
    ∑ i ∈ range n, log (gap i) ≤ n * log y := by
  have h : ∑ i ∈ range n, log (gap i) ≤
      ∑ i ∈ range n, (log y + (gap i : ℝ) / y - 1) := by
    refine sum_le_sum fun i _ => ?_
    have hd : 0 < (gap i : ℝ) := by exact_mod_cast gap_pos i
    have hl := log_le_sub_one_of_pos (div_pos hd hy)
    rw [Real.log_div hd.ne' hy.ne'] at hl
    linarith
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul] at h
  linarith [(div_le_iff₀ hy).mpr hs]

private theorem lower {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q - 1 : ℝ) - (log x / log q + 2) ≤
      (totalDescents x q : ℝ) := by
  let n := Nat.primeCounting ⌊x⌋₊
  have hq0 := sub_pos.mpr (base_gt hq)
  have hlog := log_pos (base_gt hq)
  have ht : (totalDescents x q : ℝ) + weight q (shiftedPrime n) =
      1 / (q - 1 : ℝ) + ∑ i ∈ range n, weight q (gap i) := telescoping hq n
  have hs : (n : ℝ) / (q - 1 : ℝ) ≤ ∑ i ∈ range n, weight q (gap i) := by
    have h := sum_le_sum (s := range n) fun i _ => weight_pos hq (gap_pos i)
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one_div] using h
  have he : weight q (shiftedPrime n) ≤ log x / log q + 2 := by
    have hp : 0 < (shiftedPrime n : ℝ) := by exact_mod_cast shifted_pos n
    have hl := log_le_log hp (last_le hx.le)
    rw [Real.log_mul (by norm_num) (by linarith : x ≠ 0)] at hl
    refine (weight_le hq (shifted_pos n)).trans ?_
    have hdiv : log (shiftedPrime n) / log q ≤ log x / log q + 1 := by
      rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
      linarith [log_base_ge hq]
    linarith
  change (n : ℝ) / (q - 1 : ℝ) - _ ≤ _
  linarith [one_div_pos.mpr hq0]

private theorem upper {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : 1 < x)
    (hπ : x ≤ 2 * Nat.primeCounting ⌊x⌋₊ * log x) :
    (totalDescents x q : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) *
      (1 + (log (log x) + log 4) / log q) := by
  let n := Nat.primeCounting ⌊x⌋₊
  have ht : (totalDescents x q : ℝ) + weight q (shiftedPrime n) =
      1 / (q - 1 : ℝ) + ∑ i ∈ range n, weight q (gap i) := telescoping hq n
  have hl := log_pos hx
  have hs : ∑ i ∈ range n, (gap i : ℝ) ≤ n * (4 * log x) := by
    have he : (shiftedPrime n : ℝ) ≤ 2 * x := last_le hx.le
    change x ≤ 2 * (n : ℝ) * log x at hπ
    linarith [sum_gaps n]
  have hlog := log_sum_le (by positivity) hs
  rw [Real.log_mul (by norm_num) hl.ne', add_comm (log 4)] at hlog
  calc
    (totalDescents x q : ℝ) ≤ ∑ i ∈ range n, weight q (gap i) := by
      linarith [weight_pos hq (shifted_pos n)]
    _ ≤ ∑ i ∈ range n, (1 + log (gap i) / log q) :=
      sum_le_sum fun i _ => weight_le hq (gap_pos i)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, mul_add,
        ← mul_div_assoc]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hlog (log_pos (base_gt hq)).le)

private theorem loglog_top : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

-- 消去 π(x)，得到只依赖 x 和 q 的两侧估计。
private theorem size {q : ℕ} (hq : q.Prime) :
    ∀ᶠ x : ℝ in atTop,
      x ≤ 4 * (q - 1 : ℝ) * log x * totalDescents x q ∧
      (totalDescents x q : ℝ) * log x ≤ 12 * log (log x) * x := by
  have hd : 0 < (q - 1 : ℝ) := sub_pos.mpr (base_gt hq)
  have hb : 1 / 2 < log (q : ℝ) := by linarith [log_base_ge hq, log_two_gt_d9]
  have hb0 := log_pos (base_gt hq)
  have herr := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show 0 < 1 / (16 * (q - 1 : ℝ)) by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    loglog_top.eventually (eventually_ge_atTop 10), prime_bounds, herr] with x hx hl hll hπ he
  have hx0 : 0 < x := by linarith
  have hl0 := log_pos hx
  constructor
  · rw [Real.norm_of_nonneg (sq_nonneg _), id_eq, Real.norm_of_nonneg hx0.le,
      one_div_mul_eq_div, le_div_iff₀ (by positivity)] at he
    have hc : log x / log q ≤ 2 * log x := by
      rw [div_le_iff₀ hb0]
      nlinarith
    have hn : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
        ((totalDescents x q : ℝ) + 4 * log x) * (q - 1 : ℝ) := by
      rw [← div_le_iff₀ hd]
      linarith [lower hq hx]
    linarith only [he, hπ.1, mul_le_mul_of_nonneg_right hn hl0.le]
  · have hc : 1 + (log (log x) + log 4) / log q ≤ 4 * log (log x) := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hb0]
      nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hn := (upper hq hx hπ.1).trans
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    have hll0 : 0 ≤ log (log x) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hn hl0.le, mul_le_mul_of_nonneg_right hπ.2 hll0]

private theorem log_bounds {q : ℕ} (hq : q.Prime) :
    ∀ᶠ x : ℝ in atTop,
      log (log x) - (log 12 + log (log (log x))) ≤ log (x / (totalDescents x q : ℝ)) ∧
      log (x / (totalDescents x q : ℝ)) ≤ log (4 * (q - 1 : ℝ)) + log (log x) := by
  filter_upwards [size hq, eventually_gt_atTop (1 : ℝ),
    loglog_top.eventually (eventually_gt_atTop 0)] with x h hx hll
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hd := sub_pos.mpr (base_gt hq)
  have ht : 0 < (totalDescents x q : ℝ) := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    have hs := h.1
    rw [hz, mul_zero] at hs
    exact hx0.not_ge hs
  constructor
  · have hr : log x / (12 * log (log x)) ≤ x / (totalDescents x q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ht]
      linarith only [h.2]
    have hm := log_le_log (by positivity) hr
    rwa [Real.log_div hl.ne' (by positivity), Real.log_mul (by norm_num) hll.ne'] at hm
  · have hr := (div_le_iff₀ ht).mpr h.1
    have hm := log_le_log (div_pos hx0 ht) hr
    rwa [Real.log_mul (by positivity) hl.ne'] at hm

private theorem limit {q : ℕ} (hq : q.Prime) :
    Tendsto (fun x : ℝ => log (x / (totalDescents x q : ℝ)) / log (log x)) atTop (𝓝 1) := by
  have hc (c : ℝ) : Tendsto (fun x : ℝ => c / log (log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loglog_top
  have ht : Tendsto (fun x : ℝ => log (log (log x)) / log (log x)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_top
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow := hone.sub ((hc (log 12)).add ht)
  have hupp := (hc (log (4 * (q - 1 : ℝ)))).add hone
  rw [add_zero, sub_zero] at hlow
  rw [zero_add] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [log_bounds hq, loglog_top.eventually (eventually_gt_atTop 0)] with x h hl
    have hm := div_le_div_of_nonneg_right h.1 hl.le
    rwa [sub_div, add_div, div_self hl.ne'] at hm
  · filter_upwards [log_bounds hq, loglog_top.eventually (eventually_gt_atTop 0)] with x h hl
    have hm := div_le_div_of_nonneg_right h.2 hl.le
    rwa [add_div, div_self hl.ne'] at hm

end PrimeDescentBounds

open PrimeDescentBounds in
theorem OMA.solution : type_of% @OMA.S_mo_392985_c2.main := by
  intro q hq
  refine ⟨?_, limit hq⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), prime_bounds, PrimeDescentBounds.size hq]
    with x hx hπ hs
  have hd := sub_pos.mpr (base_gt hq)
  have hl := log_pos hx
  refine ⟨lower hq hx, upper hq hx hπ.1, ?_, (le_div_iff₀ hl).mpr hs.2⟩
  rw [div_le_iff₀ (by positivity), mul_comm (totalDescents x q : ℝ)]
  exact hs.1

end
