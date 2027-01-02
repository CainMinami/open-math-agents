import OMAStatements.S_mo_355412_c2

open Filter Topology Finset Real
open OMA.S_mo_355412_c2

namespace RemainderSum

private lemma include_self (x : ℕ) : S x = ∑ q ∈ x.primesLE, x % q := by
  change S x = ∑ q ∈ (x + 1).primesBelow, x % q
  rw [Nat.primesBelow_succ]
  split
  · rw [sum_insert (Nat.notMem_primesBelow x), Nat.mod_self, zero_add]
    rfl
  · rfl

/- 对每个 q 计算其在 1 到 x 中的倍数个数。换序后只需要逐个累加
   各整数的不同素因子之和，即可同时处理所有待检验的素数。 -/
theorem prefix_identity (x : ℕ) :
    S x + (∑ m ∈ Ioc 0 x, ∑ q ∈ m.primeFactors, q) = x.primeCounting * x := by
  have hf : ∀ m ∈ Ioc 0 x, m.primeFactors = x.primesLE.filter (· ∣ m) := by
    intro m hm
    obtain ⟨h0, hm⟩ := mem_Ioc.mp hm
    ext q
    simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨(Nat.le_of_dvd h0 h.2.1).trans hm, h.1⟩, h.2.1⟩,
      fun h => ⟨h.1.2, h.2, h0.ne'⟩⟩
  have he : (∑ m ∈ Ioc 0 x, ∑ q ∈ m.primeFactors, q) =
      ∑ q ∈ x.primesLE, q * (x / q) := by
    calc
      _ = ∑ m ∈ Ioc 0 x, ∑ q ∈ x.primesLE, if q ∣ m then q else 0 := by
        refine sum_congr rfl fun m hm => ?_
        rw [hf m hm, sum_filter]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
  rw [he, include_self, ← sum_add_distrib]
  simp only [Nat.mod_add_div, sum_const, smul_eq_mul, Nat.primesLE_card_eq_primeCounting]

theorem divisibility_criterion (x : ℕ) :
    x ∣ S x ↔ x ∣ ∑ m ∈ Ioc 0 x, ∑ q ∈ m.primeFactors, q := by
  have hd := (prefix_identity x).symm ▸ (dvd_mul_left x x.primeCounting :
    x ∣ x.primeCounting * x)
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd, fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private lemma log_four : log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith [log_two_lt_d9]

/- 用 (1/8 + 1)^x 的第 k 项估计二项式系数。 -/
private lemma log_choose {x k : ℕ} (hk : k ≤ x) :
    log (x.choose k) ≤ (x : ℝ) / 8 + 3 * k := by
  have h : (1 / 8 : ℝ)^k * x.choose k ≤ (1 / 8 + 1 : ℝ)^x := by
    rw [add_pow]
    simpa using single_le_sum
      (f := fun i => (1 / 8 : ℝ)^i * 1^(x-i) * x.choose i)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hc : 0 < (x.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) hc.ne', log_pow, log_div (by norm_num) (by norm_num),
    log_one, log_pow, show (8 : ℝ) = 2^3 by norm_num, log_pow] at hl
  have hu := log_le_sub_one_of_pos (show (0 : ℝ) < 1/8+1 by norm_num)
  norm_num at hl hu
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) x),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

private def large (x k : ℕ) := x.primesLE.filter fun q => k ≤ x % q

/- 若 q > k 且余数小于 k，则 Lucas 定理说明 q 整除二项式系数。
   其余大素数各贡献至少 k。 -/
private lemma cover {x k : ℕ} (hk : k ≤ x) :
    primorial x ≤ primorial k * x.choose k * x^(large x k).card := by
  have hd : primorial x ∣ primorial k * x.choose k * ∏ q ∈ large x k, q := by
    rw [primorial_eq_prod_primesLE]
    apply prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primesLE hq).prime)
    intro q hq
    have hp := Nat.prime_of_mem_primesLE hq
    by_cases h : k ≤ x % q
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_filter.mpr ⟨hq, h⟩)) _
    apply dvd_mul_of_dvd_left
    by_cases hqk : q ≤ k
    · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hqk) _
    apply dvd_mul_of_dvd_right
    have : Fact q.Prime := ⟨hp⟩
    have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := x) (k := k)
    rw [Nat.mod_eq_of_lt (lt_of_not_ge hqk), Nat.choose_eq_zero_of_lt (lt_of_not_ge h),
      zero_mul] at hm
    exact Nat.modEq_zero_iff_dvd.mp hm
  have hpos : 0 < ∏ q ∈ large x k, q :=
    prod_pos fun _ h => (Nat.prime_of_mem_primesLE (mem_filter.mp h).1).pos
  refine (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (primorial_pos _) (Nat.choose_pos hk))
    hpos) hd).trans (Nat.mul_le_mul_left _ ?_)
  simpa using (prod_le_prod' (s := large x k) (f := fun q => q) (g := fun _ => x)
    fun q h => Nat.le_of_mem_primesLE (mem_filter.mp h).1)

private lemma small_log :
    ∀ᶠ x : ℕ in atTop, log (x : ℝ) ≤ 1/32 * √(x : ℝ) := by
  have ho := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show (0 : ℝ) < 1/32 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with x h
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (log_natCast_nonneg x)] at h

private lemma theta_lower :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / 2 ≤ Chebyshev.theta x := by
  filter_upwards [eventually_ge_atTop 128, small_log] with x hx h
  have hx' : (128 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hs := sq_sqrt (Nat.cast_nonneg (α := ℝ) x)
  have hs' : √(x : ℝ) ≤ x := by nlinarith
  have hl : log (x + 1 : ℝ) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) (by linarith : (x : ℝ) ≠ 0)]
    exact log_le_log (by positivity) (by linarith)
  refine le_trans ?_ (Chebyshev.theta_ge x)
  nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) x), mul_le_mul_of_nonneg_left h (sqrt_nonneg (x : ℝ))]

private lemma count_large {x k : ℕ} (hx : 0 < x) (hk : k * 64 ≤ x)
    (ht : (x : ℝ) / 2 ≤ Chebyshev.theta x) :
    (x : ℝ) / 4 ≤ (large x k).card * log x := by
  have hkx : k ≤ x := by omega
  have hk' : (k : ℝ) * 64 ≤ x := by exact_mod_cast hk
  have hc : 0 < (x.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkx
  have hp : 0 < (primorial k : ℝ) := by exact_mod_cast primorial_pos k
  have h := log_le_log (show 0 < (primorial x : ℝ) by exact_mod_cast primorial_pos x)
    (Nat.cast_le.mpr (cover hkx))
  push_cast at h
  rw [log_mul (by positivity) (by positivity), log_mul hp.ne' hc.ne', log_pow] at h
  have hu := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) k)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hu ht
  linarith [log_choose hkx, mul_le_mul_of_nonneg_right log_four (Nat.cast_nonneg (α := ℝ) k)]

/-- 下界对所有充分大的自然数成立，不需要 x 本身是素数。 -/
theorem growth_lower :
    ∀ᶠ x : ℕ in atTop, (x : ℝ)^2 ≤ 512 * S x * log x := by
  filter_upwards [theta_lower, eventually_ge_atTop 128] with x ht hx
  let k := x / 64
  have hc := count_large (by omega : 0 < x) (Nat.div_mul_le_self x 64) ht
  have hk : (x : ℝ) ≤ 128 * k := by
    exact_mod_cast (show x ≤ 128 * k by dsimp [k]; omega)
  have hs : (large x k).card * k ≤ S x := by
    rw [include_self]
    calc
      _ = ∑ _q ∈ large x k, k := by simp
      _ ≤ ∑ q ∈ large x k, x % q := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hs' : ((large x k).card : ℝ) * k ≤ S x := by exact_mod_cast hs
  change (x : ℝ) / 4 ≤ (large x k).card * log x at hc
  have hl := log_natCast_nonneg x
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) x),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hs' hl]

private lemma index_le (n : ℕ) : n ≤ p n := by
  unfold p
  exact le_trans (by omega) (Nat.add_two_le_nth_prime (n-1))

private lemma index_eq {n : ℕ} (hn : 1 ≤ n) : (p n).primeCounting = n := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_succ, if_pos (show (p n).Prime from Nat.prime_nth_prime _),
    card_insert_of_notMem (Nat.notMem_primesBelow _), Nat.primesBelow_card_eq_primeCounting',
    p, Nat.primeCounting'_nth_eq]
  omega

private lemma p_top : Tendsto p atTop atTop :=
  tendsto_atTop_mono index_le tendsto_id

private lemma index_bound :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * log (p n) ≤ 3 * p n := by
  have hu := Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp p_top).eventually hu,
    eventually_ge_atTop 2] with n h hn
  simp only [Function.comp_apply, Nat.floor_natCast, index_eq (show 1 ≤ n by omega)] at h
  have h1 : (1 : ℝ) < p n := by exact_mod_cast (show 1 < p n by have := index_le n; omega)
  exact ((le_div_iff₀ (log_pos h1)).mp h).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_four]) (Nat.cast_nonneg _))

theorem indexed_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * log n ≤ 4608 * S (p n) := by
  filter_upwards [p_top.eventually growth_lower, index_bound, eventually_ge_atTop 2]
    with n hg hu hn
  have h1 : (1 : ℝ) < p n := by exact_mod_cast (show 1 < p n by have := index_le n; omega)
  have hl := log_pos h1
  have hle : log n ≤ log (p n) := log_le_log (by positivity) (by exact_mod_cast index_le n)
  refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (n : ℝ))).trans ?_
  apply le_of_mul_le_mul_right _ hl
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  linarith

/-- 与下界合并可知真实量级是 n² log n。 -/
theorem indexed_upper :
    ∀ᶠ n : ℕ in atTop, (S (p n) : ℝ) ≤ 4 * (n : ℝ)^2 * log n := by
  filter_upwards [p_top.eventually theta_lower, p_top.eventually small_log,
    eventually_ge_atTop 2] with n ht hs hn
  have hi := index_eq (show 1 ≤ n by omega)
  have hu := Chebyshev.theta_le_pi_mul_log (p n)
  rw [hi] at hu
  have hp : 0 < (p n : ℝ) := by exact_mod_cast (show 0 < p n by have := index_le n; omega)
  have hsq := sq_sqrt hp.le
  have hroot : √(p n : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hp)
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]
  have hpn : (p n : ℝ) ≤ (n : ℝ)^2 := by
    simpa only [hsq] using pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
  have hl := log_le_log hp hpn
  rw [log_pow, Nat.cast_ofNat] at hl
  have hb : S (p n) ≤ n * p n := by
    rw [include_self]
    calc
      _ ≤ ∑ _q ∈ (p n).primesLE, p n := sum_le_sum fun q _ => Nat.mod_le _ q
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.primesLE_card_eq_primeCounting, hi]
  have hb' : (S (p n) : ℝ) ≤ (n : ℝ) * p n := by exact_mod_cast hb
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hpp : (p n : ℝ) ≤ 4 * n * log n := by
    linarith [mul_le_mul_of_nonneg_left hl hn']
  linarith [mul_le_mul_of_nonneg_left hpp hn']

/-- 原帖 (1) 的比值趋向正无穷。 -/
theorem ratio_diverges :
    Tendsto (fun n : ℕ => (S (p n) : ℝ) / ((n : ℝ)^2 * log (log n))) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  let c := |b| + 1
  have hc : 0 < c := by unfold c; positivity
  have ho := isLittleO_log_id_atTop.bound (show 0 < 1 / (4608 * c) by positivity)
  filter_upwards [indexed_lower, ht.eventually ho, ht.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop 2] with n hg h hn hn2
  have hlog := log_pos hn
  rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog,
    abs_of_pos (by linarith : 0 < log (n : ℝ)), one_div, inv_mul_eq_div] at h
  have hmul := (le_div_iff₀ (by positivity : 0 < 4608 * c)).mp h
  have hb : b ≤ c := by unfold c; linarith [le_abs_self b]
  refine hb.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left hmul (sq_nonneg (n : ℝ))]

end RemainderSum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355412_c2.main) := by
  intro h
  obtain ⟨n, hlarge, hsmall⟩ := ((RemainderSum.ratio_diverges.eventually
    (eventually_gt_atTop 2)).and (h.1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  exact (not_lt_of_ge hlarge.le) hsmall
