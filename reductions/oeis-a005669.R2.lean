import OMAStatements.S_oeis_a005669

-- Reduction oeis-a005669.R2 of A005669
-- Credit: @kumagi
-- Square-prefix averages of the logarithms of record-start primes.

namespace OMA.R_oeis_a005669_R2

open OMA.S_oeis_a005669 Filter Topology Finset
open scoped Classical

/-- Logarithmic rank comparison for all primes. -/
def H1 : Prop :=
  Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 1) /
    Real.log (Nat.nth Nat.Prime j : ℝ)) atTop (𝓝 1)

/-- Only the sums over the first k² record starts are needed. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    (∑ j ∈ range (k ^ 2), Real.log (Nat.nth Nat.Prime (Nat.nth IsRecordGap j) : ℝ)) /
      ((k : ℝ) ^ 2) ^ 2) atTop (𝓝 (1 / 4))

/-- The factorial block after (b+2)! forces a gap exceeding b. -/
theorem gaps_unbounded (b : ℕ) : ∃ i, b < primeGap i := by
  let N := (b + 2).factorial
  have hN : 0 < N := Nat.factorial_pos _
  let i := Nat.count Nat.Prime (N + 2) - 1
  have hc := Nat.count_strict_mono Nat.prime_two (show 2 < N + 2 by omega)
  have hl : Nat.nth Nat.Prime i < N + 2 :=
    Nat.nth_lt_of_lt_count (by unfold i; omega)
  let r := Nat.nth Nat.Prime (i + 1)
  have hr : N + 2 ≤ r := by
    unfold r
    rw [show i + 1 = Nat.count Nat.Prime (N + 2) by unfold i; omega]
    exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
  refine ⟨i, ?_⟩
  change b < r - Nat.nth Nat.Prime i
  by_contra h
  have hd : r - N ∣ N := Nat.dvd_factorial (by omega) (show r - N ≤ b + 2 by omega)
  have he : r - N ∣ r := by
    simpa [Nat.add_sub_of_le (show N ≤ r by omega)] using dvd_add hd (dvd_refl (r - N))
  have hp : Nat.Prime r := Nat.prime_nth_prime _
  rcases hp.eq_one_or_self_of_dvd _ he with h | h <;> omega

theorem records_infinite : (Set.ofPred IsRecordGap).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  let b := (range (k + 1)).sup primeGap
  have h := gaps_unbounded b
  refine ⟨Nat.find h, ?_, ?_⟩
  · intro j hj
    exact lt_of_le_of_lt (le_of_not_gt (Nat.find_min h hj)) (Nat.find_spec h)
  · by_contra! hn
    exact (Nat.find_spec h).not_ge (le_sup (f := primeGap) (mem_range.mpr (by omega)))

/-- Chebyshev already suffices for the logarithmic change of variables. -/
theorem rank_comparison : H1 := by
  let p := fun j : ℕ => (Nat.nth Nat.Prime j : ℝ)
  have hp : Tendsto p atTop atTop := tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hl := Real.tendsto_log_atTop.comp hp
  let c := Real.log 2 / 2
  have hc : 0 < c := half_pos (Real.log_pos (by norm_num))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsmall : Tendsto (fun j => Real.log (p j + 1) / (p j + 1)) atTop (𝓝 0) :=
    hlog.comp (tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) hp)
  have hlow : Tendsto (fun j => 1 + Real.log c / Real.log (p j) -
      Real.log (Real.log (p j)) / Real.log (p j)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log c)).div_atTop hl)).sub (hlog.comp hl)
  unfold H1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hc))] with j hj
    have hpj : 1 < p j := by
      unfold p; exact_mod_cast (Nat.prime_nth_prime j).one_lt
    have hlj := Real.log_pos hpj
    have hcount : Nat.primeCounting (Nat.nth Nat.Prime j) = j + 1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _
    have ht := Chebyshev.pi_ge (Nat.nth Nat.Prime j)
    rw [hcount, Nat.cast_add, Nat.cast_one] at ht
    change (p j * Real.log 2 - Real.log (p j + 1)) / Real.log (p j) ≤ _ at ht
    have hm := (div_lt_iff₀ (by linarith : 0 < p j + 1)).mp
      (show Real.log (p j + 1) / (p j + 1) < c / 2 from hj)
    have hb : c * p j ≤ ((j : ℝ) + 1) * Real.log (p j) := by
      apply le_trans _ ((div_le_iff₀ hlj).mp ht)
      have hh : Real.log 2 = c + c := by unfold c; ring
      rw [hh]
      nlinarith [mul_le_mul_of_nonneg_left hpj.le hc.le]
    have hp0 := lt_trans zero_lt_one hpj
    have hu := Real.log_le_log (mul_pos hc hp0) hb
    rw [Real.log_mul hc.ne' hp0.ne', Real.log_mul (by positivity) hlj.ne'] at hu
    change 1 + Real.log c / Real.log (p j) - _ ≤ _ / Real.log (p j)
    field_simp
    linarith
  · filter_upwards with j
    have hpj : 1 < p j := by unfold p; exact_mod_cast (Nat.prime_nth_prime j).one_lt
    apply (div_le_iff₀ (Real.log_pos hpj)).mpr
    rw [one_mul]
    exact Real.log_le_log (by positivity) (by
      have h := Nat.add_two_le_nth_prime j
      unfold p; exact_mod_cast (show j + 1 ≤ Nat.nth Nat.Prime j by omega))

/-- Square cutoffs near any fixed positive multiple of the index. -/
theorem sample_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ((⌊Real.sqrt (x * n)⌋₊ ^ 2 : ℕ) : ℝ) / n)
      atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (x * n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hx)
  have ht := ((tendsto_nat_floor_div_atTop.comp h).pow 2).mul_const x
  rw [one_pow, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ x * n)]
  field_simp

/-- Put all sampled sums on the same scale before differencing. -/
theorem prefix_limit (f : ℕ → ℝ)
    (hs : Tendsto (fun k : ℕ => (∑ j ∈ range (k ^ 2), f j) /
      ((k : ℝ) ^ 2) ^ 2) atTop (𝓝 (1 / 4))) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (∑ j ∈ range (⌊Real.sqrt (x * n)⌋₊ ^ 2), f j) /
      (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * x ^ 2)) := by
  have h : Tendsto (fun n : ℕ => ⌊Real.sqrt (x * n)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hx))
  refine ((hs.comp h).mul ((sample_limit x hx).pow 2)).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hk hn
  change 0 < ⌊Real.sqrt (x * n)⌋₊ at hk
  simp only [Function.comp_apply, Nat.cast_pow]
  field_simp

/-- A secant of the prefix sum gives a block average. -/
theorem block_limit (f : ℕ → ℝ)
    (hs : Tendsto (fun k : ℕ => (∑ j ∈ range (k ^ 2), f j) /
      ((k : ℝ) ^ 2) ^ 2) atTop (𝓝 (1 / 4))) (x y : ℝ) (hx : 0 < x) (hy : x < y) :
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Ico (⌊Real.sqrt (x * n)⌋₊ ^ 2) (⌊Real.sqrt (y * n)⌋₊ ^ 2), f j) /
      (((⌊Real.sqrt (y * n)⌋₊ ^ 2 : ℕ) : ℝ) -
        ((⌊Real.sqrt (x * n)⌋₊ ^ 2 : ℕ) : ℝ)) / n) atTop (𝓝 ((x + y) / 4)) := by
  have hy' := hx.trans hy
  have h := ((prefix_limit f hs y hy').sub (prefix_limit f hs x hx)).div
    ((sample_limit y hy').sub (sample_limit x hx)) (sub_pos.mpr hy).ne'
  rw [show (1 / 4 * y ^ 2 - 1 / 4 * x ^ 2) / (y - x) = (x + y) / 4 by
    apply (div_eq_iff (sub_pos.mpr hy).ne').mpr; ring] at h
  refine h.congr' ?_
  filter_upwards [(sample_limit x hx).eventually_lt (sample_limit y hy') hy,
    eventually_gt_atTop 0] with n hlt hn
  have hxy := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).mp hlt
  have hab : ⌊Real.sqrt (x * n)⌋₊ ^ 2 < ⌊Real.sqrt (y * n)⌋₊ ^ 2 := by exact_mod_cast hxy
  simp only [Pi.div_apply]
  rw [← sum_range_add_sum_Ico f hab.le]
  have hd := sub_pos.mpr hxy
  rw [← sub_div, ← sub_div, add_sub_cancel_left]
  field_simp

theorem compare_samples {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    ∀ᶠ n : ℕ in atTop, ⌊Real.sqrt (x * n)⌋₊ ^ 2 < ⌊Real.sqrt (y * n)⌋₊ ^ 2 := by
  filter_upwards [(sample_limit x hx).eventually_lt (sample_limit y (hx.trans hy)) hy,
    eventually_gt_atTop 0] with n h hn
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).mp h

theorem constant_block (m k : ℕ) (hm : m < k) (z : ℝ) :
    (∑ _j ∈ Ico m k, z) / ((k : ℝ) - m) = z := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm.le,
    mul_div_cancel_left₀ _ (sub_pos.mpr (Nat.cast_lt.mpr hm)).ne']

/-- Monotone density from square-prefix data by two bracketing secants. -/
theorem density (f : ℕ → ℝ) (hf : Monotone f)
    (hs : Tendsto (fun k : ℕ => (∑ j ∈ range (k ^ 2), f j) /
      ((k : ℝ) ^ 2) ^ 2) atTop (𝓝 (1 / 4))) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 (1 / 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨x, hx, hx1⟩ := exists_between (show max 0 (2 * z) < 1 by
      exact max_lt zero_lt_one (by linarith))
    obtain ⟨y, hy, hy1⟩ := exists_between hx1
    obtain ⟨hx0, hzx⟩ := max_lt_iff.mp hx
    filter_upwards [(block_limit f hs x y hx0 hy).eventually
      (lt_mem_nhds (show z < (x + y) / 4 by linarith)),
      compare_samples hx0 hy, (sample_limit y (hx0.trans hy)).eventually
        (gt_mem_nhds hy1), eventually_gt_atTop 0] with n h hxy hle hn
    have hpos : (0 : ℝ) < n := by positivity
    have hk : ⌊Real.sqrt (y * n)⌋₊ ^ 2 < n := by
      exact_mod_cast (div_lt_one hpos).mp hle
    refine lt_of_lt_of_le h (div_le_div_of_nonneg_right ?_ hpos.le)
    calc
      _ ≤ (∑ _j ∈ Ico (⌊Real.sqrt (x * n)⌋₊ ^ 2) (⌊Real.sqrt (y * n)⌋₊ ^ 2), f n) /
          (((⌊Real.sqrt (y * n)⌋₊ ^ 2 : ℕ) : ℝ) - ((⌊Real.sqrt (x * n)⌋₊ ^ 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (sum_le_sum fun j hj =>
          hf (((mem_Ico.mp hj).2.trans hk).le)) (sub_nonneg.mpr (Nat.cast_le.mpr hxy.le))
      _ = _ := constant_block _ _ hxy _
  · intro z hz
    obtain ⟨y, hy1, hyz⟩ := exists_between (show 1 < 2 * z by linarith)
    obtain ⟨x, hx1, hy⟩ := exists_between hy1
    have hx0 := zero_lt_one.trans hx1
    filter_upwards [(block_limit f hs x y hx0 hy).eventually
      (gt_mem_nhds (show (x + y) / 4 < z by linarith)),
      compare_samples hx0 hy, (sample_limit x hx0).eventually
        (lt_mem_nhds hx1), eventually_gt_atTop 0] with n h hxy hle hn
    have hpos : (0 : ℝ) < n := by positivity
    have hk : n < ⌊Real.sqrt (x * n)⌋₊ ^ 2 := by
      exact_mod_cast (one_lt_div hpos).mp hle
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hpos.le) h
    calc
      f n = (∑ _j ∈ Ico (⌊Real.sqrt (x * n)⌋₊ ^ 2) (⌊Real.sqrt (y * n)⌋₊ ^ 2), f n) /
          (((⌊Real.sqrt (y * n)⌋₊ ^ 2 : ℕ) : ℝ) - ((⌊Real.sqrt (x * n)⌋₊ ^ 2 : ℕ) : ℝ)) :=
        (constant_block _ _ hxy _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum fun j hj =>
        hf (hk.le.trans (mem_Ico.mp hj).1)) (sub_nonneg.mpr (Nat.cast_le.mpr hxy.le))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005669.main := by
  intro h1 h2
  let f := fun n => Real.log (Nat.nth Nat.Prime (Nat.nth IsRecordGap n) : ℝ)
  have hr := Nat.nth_strictMono records_infinite
  have hf : Monotone f := by
    intro i j hij
    have hp := (Nat.prime_nth_prime (Nat.nth IsRecordGap i)).pos
    apply Real.log_le_log (by exact_mod_cast hp)
    exact Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (hr.monotone hij))
  unfold H1 at h1
  have h := ((h1.comp hr.tendsto_atTop).mul (density f hf h2)).mul_const 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < f n := Real.log_pos (by
    exact_mod_cast (Nat.prime_nth_prime (Nat.nth IsRecordGap n)).one_lt)
  simp only [a, Nat.cast_add, Nat.cast_one]
  unfold f at *
  field_simp

/-- Only the square-prefix law remains as a mathematical input. -/
theorem from_sparse_average : H2 → type_of% @OMA.S_oeis_a005669.main :=
  main rank_comparison

end OMA.R_oeis_a005669_R2
