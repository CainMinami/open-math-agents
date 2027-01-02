import OMAStatements.S_mo_355437_c2

open Filter Real Finset Chebyshev OMA.S_mo_355437_c2
open scoped Topology

namespace ShortIntervals

/- 交换两个区间长度，增量之和的边界项保持不变。 -/
private lemma boundary (F : ℕ → ℝ) (N h : ℕ) :
    (∑ i ∈ range N, (F (i + 1 + h) - F (i + 1))) =
      ∑ i ∈ range h, (F (N + (i + 1)) - F (i + 1)) := by
  have e := sum_range_add (fun i => F (i + 1)) h N
  rw [add_comm h N, sum_range_add] at e
  rw [sum_sub_distrib, sum_sub_distrib]
  simp only [show ∀ i, i + 1 + h = h + i + 1 by intros; omega, ← add_assoc]
  linarith

private lemma endpoint (F : ℕ → ℝ) {N h : ℕ} (hN : 0 < N) (hh : 0 < h)
    (B : ℝ) (hb : ∀ j : ℕ, j ≤ h → |F (N + j) - F j - F N| ≤ B) :
    |avg N (fun i => F (i + 1 + h) - F (i + 1)) / h - F N / N| ≤ B / N := by
  have np : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  unfold avg
  rw [boundary]
  have e : (∑ i ∈ range h, (F (N + (i + 1)) - F (i + 1) - F N)) =
      (∑ i ∈ range h, (F (N + (i + 1)) - F (i + 1))) - (h : ℝ) * F N := by
    simp [sum_sub_distrib]
  have b := (abs_sum_le_sum_abs (fun i => F (N + (i + 1)) - F (i + 1) - F N)
      (range h)).trans (sum_le_sum (g := fun _ => B) fun i hi => hb (i + 1) (mem_range.mp hi))
  rw [e, sum_const, card_range, nsmul_eq_mul] at b
  rw [div_right_comm, ← sub_div, abs_div, abs_of_pos np]
  apply div_le_div_of_nonneg_right _ np.le
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  simpa [mul_comm] using b

private lemma piBound {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    |avg N (piInc h) / h - (Nat.primeCounting N : ℝ) / N| ≤ (h : ℝ) / N := by
  apply endpoint (fun n => (Nat.primeCounting n : ℝ)) hN hh h
  intro j hj
  have a : Nat.primeCounting (N + j) ≤ Nat.primeCounting N + j := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [show N + j + 1 = N + 1 + j by omega, Nat.count_add]
    exact Nat.add_le_add_left (Nat.count_le _) _
  have b : Nat.primeCounting j ≤ j := by
    have c : Nat.primeCounting (0 + j) ≤ Nat.primeCounting 0 + j := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [show 0 + j + 1 = 0 + 1 + j by omega, Nat.count_add]
      exact Nat.add_le_add_left (Nat.count_le _) _
    simpa using c
  have c := Nat.monotone_primeCounting (Nat.le_add_right N j)
  rw [abs_le]
  have a' : (Nat.primeCounting (N+j) : ℝ) ≤ Nat.primeCounting N + (h : ℝ) := by exact_mod_cast a.trans (Nat.add_le_add_left hj _)
  have b' : (Nat.primeCounting j : ℝ) ≤ h := by exact_mod_cast b.trans hj
  have c' : (Nat.primeCounting N : ℝ) ≤ Nat.primeCounting (N+j) := by exact_mod_cast c
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCounting j)]

open scoped ArithmeticFunction in
private lemma psiWindow {m j N : ℕ} (hm : m + j ≤ N^2) :
    psi ↑(m + j) - psi ↑m ≤ (j : ℝ) * (2 * log N) := by
  have e : Ioc 0 m ∪ Ioc m (m+j) = Ioc 0 (m+j) := by
    ext; simp only [mem_union, mem_Ioc]; omega
  have d : Disjoint (Ioc 0 m) (Ioc m (m+j)) := by
    simp only [disjoint_left, mem_Ioc]; omega
  rw [psi, psi, Nat.floor_natCast, Nat.floor_natCast, ← e, sum_union d, add_sub_cancel_left]
  calc
    _ ≤ ∑ _k ∈ Ioc m (m+j), 2 * log (N : ℝ) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨kl,ku⟩ := mem_Ioc.mp hk
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hkn : (k : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast ku.trans hm
      simpa [Real.log_pow] using Real.log_le_log hk0 hkn
    _ = _ := by simp

private lemma psiBound {N h : ℕ} (hN : 2 ≤ N) (hh : 0 < h) (hu : h ≤ N) :
    |avg N (psiInc h) / h - psi N / N| ≤ (h : ℝ) * (2 * log N) / N := by
  apply endpoint (fun n => psi n) (by omega) hh
  intro j hj
  have hl : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hj' : (j : ℝ) * (2 * log N) ≤ (h : ℝ) * (2 * log N) := by gcongr
  have b : N + j ≤ N^2 := by nlinarith
  have c := (psiWindow (m := 0) (j := j) (N := N) (by omega)).trans hj'
  simp only [zero_add, Nat.cast_zero, psi_zero, sub_zero] at c
  have p := psi_mono (show (N : ℝ) ≤ ↑(N+j) by exact_mod_cast Nat.le_add_right N j)
  rw [abs_le]
  constructor <;> linarith [(psiWindow b).trans hj', psi_nonneg j]

private lemma closeLimit {u v e : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, |u n - v n| ≤ e n) :
    Tendsto v atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hu.sub he : Tendsto (fun n => u n - e n) atTop (𝓝 1))
    (by simpa using hu.add he : Tendsto (fun n => u n + e n) atTop (𝓝 1)) ?_ ?_
  · filter_upwards [hb] with n hn
    linarith [(abs_le.mp hn).2]
  · filter_upwards [hb] with n hn
    linarith [(abs_le.mp hn).1]

/- 用 Chebyshev 的不等式和 Abel 求和公式从 ψ 的渐近式推出素数计数渐近式。 -/
private lemma toPi (hp : Tendsto (fun n : ℕ => psi n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n * log n) atTop (𝓝 1) := by
  have hi := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp
    (by simpa only [add_zero] using hp.add hi) ?_ ?_
  · filter_upwards with n
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (psi_le_primeCounting_mul_log n) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have np : (0 : ℝ) < n := by linarith
    have lp := log_pos (show (1 : ℝ) < n by linarith)
    have eq := primeCounting_eq_theta_div_log_add_integral h
    rw [Nat.floor_natCast] at eq
    dsimp only [Function.comp_def]
    rw [eq, add_div, add_mul]
    apply add_le_add
    · rw [div_right_comm, div_mul_cancel₀ _ lp.ne']
      exact div_le_div_of_nonneg_right (theta_le_psi _) np.le
    · exact le_of_eq (by field_simp)

private lemma piLimit {M H : ℕ → ℕ}
    (hp : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n * log n) atTop (𝓝 1))
    (hm : Tendsto M atTop atTop) (hh : ∀ᶠ n in atTop, 0 < H n)
    (he : Tendsto (fun n => (H n : ℝ) * log (M n) / M n) atTop (𝓝 0)) :
    Tendsto (fun n => avg (M n) (piInc (H n)) / ((H n : ℝ) / log (M n))) atTop (𝓝 1) := by
  apply closeLimit (hp.comp hm) he
  filter_upwards [hm.eventually (eventually_ge_atTop 1), hh] with n hn h
  have hl := log_nonneg (show (1 : ℝ) ≤ M n by exact_mod_cast hn)
  dsimp only [Function.comp_def]
  rw [abs_sub_comm, div_div_eq_mul_div, ← div_mul_eq_mul_div, ← sub_mul, abs_mul,
    abs_of_nonneg hl, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (piBound hn h) hl

/- 在前 M 个起点上应用 Cauchy–Schwarz，用均值差给出全样本方差的下界。 -/
private lemma prefixBound {M N : ℕ} (hm : 0 < M) (hmn : M ≤ N) (f : ℕ → ℝ) :
    (M : ℝ) * (avg M f - avg N f)^2 ≤ N * variance N f := by
  have mp : (0 : ℝ) < M := by exact_mod_cast hm
  have np : (0 : ℝ) < N := by exact_mod_cast hm.trans_le hmn
  let g := fun i => f i - avg N f
  have h : (∑ i ∈ range M, g i)^2 ≤ (M : ℝ) * ∑ i ∈ range N, (g i)^2 := by
    have a := sq_sum_le_card_mul_sum_sq (s := range M) (f := g)
    rw [card_range] at a
    exact a.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun i _ _ => sq_nonneg _)) mp.le)
  have e : (∑ i ∈ range M, g i) = (M : ℝ) * (avg M f - avg N f) := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
    unfold avg
    rw [mul_div_cancel₀ _ mp.ne']
  rw [e, mul_pow, sq (M : ℝ), mul_assoc] at h
  change _ ≤ (N : ℝ) * ((∑ i ∈ range N, (g i)^2) / N)
  rw [mul_div_cancel₀ _ np.ne']
  exact le_of_mul_le_mul_left h mp


private lemma scaleLimit {b δ : ℝ} (hb : 0 < b) (hd : 1 - δ < b)
    {M : ℕ → ℕ} (hm : ∀ n, M n = ⌊(n : ℝ)^b⌋₊) :
    Tendsto M atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ)^(1-δ) * log n / M n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => log (M n) / log n) atTop (𝓝 b) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop hb).comp hn
  have hM : Tendsto M atTop atTop := by
    exact (tendsto_nat_floor_atTop.comp hpow).congr (fun n => (hm n).symm)
  have hr : Tendsto (fun n : ℕ => (M n : ℝ) / (n : ℝ)^b) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hm] using tendsto_nat_floor_div_atTop.comp hpow
  refine ⟨hM, ?_, ?_⟩
  · have hz := (isLittleO_log_rpow_atTop (sub_pos.mpr hd)).tendsto_div_nhds_zero.comp hn
    have hz' := hz.div hr one_ne_zero
    rw [zero_div] at hz'
    refine hz'.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hM.eventually (eventually_gt_atTop 0)] with n n0 m0
    have np : (0 : ℝ) < n := by exact_mod_cast n0
    simp only [Pi.div_apply, Function.comp_def, rpow_sub np b (1-δ)]
    field_simp
  · have hl := (hr.log one_ne_zero).div_atTop (tendsto_log_atTop.comp hn)
    have hl' := hl.add (tendsto_const_nhds (x := b))
    rw [zero_add] at hl'
    refine hl'.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hM.eventually (eventually_gt_atTop 0)] with n n1 m0
    have np : (1 : ℝ) < n := by exact_mod_cast n1
    have nl := log_pos np
    simp only [Function.comp_def, log_div (by positivity : (M n : ℝ) ≠ 0)
      (by positivity : (n : ℝ)^b ≠ 0), log_rpow (by positivity : (0 : ℝ) < n)]
    field_simp
    ring

private lemma varLower {N M h : ℕ} (hm : 0 < M) (hmn : M ≤ N)
    (hh : 0 < h) (hn : h < N) (f : ℕ → ℝ) :
    (avg M f / ((h : ℝ) / log N) - avg N f / ((h : ℝ) / log N))^2 *
      (((N : ℝ) / h) * log N / M)⁻¹ ≤
      variance N f / ((h : ℝ) * log (N / (h : ℝ)) / (log N)^2) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have mp : (0 : ℝ) < M := by exact_mod_cast hm
  have np : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have nl := log_pos np
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hnl := log_pos ((one_lt_div hp).mpr (by exact_mod_cast hn : (h : ℝ) < N))
  have v : 0 ≤ variance N f := by unfold variance avg; positivity
  calc
    _ ≤ variance N f / ((h : ℝ) * log N / (log N)^2) := by
      rw [← sub_div]
      field_simp
      nlinarith only [prefixBound hm hmn f]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left v (by positivity)
      gcongr
      exact div_le_self (by positivity) h1

end ShortIntervals

open ShortIntervals

theorem OMA.solution : type_of% @OMA.S_mo_355437_c2.main := by
  intro δ hd H hr hpsi
  -- 取前缀长度 M，使它远大于 H 和 N/H，并使 log M / log N 趋于 b < 1。
  let b := 1 - min (δ / 2) (1 / 2)
  have bp : 0 < b := by unfold b; linarith [min_le_right (δ / 2) (1 / 2)]
  have bl : b < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have bd : 1 - δ < b := by unfold b; linarith [min_le_left (δ / 2) (1 / 2)]
  let M := fun n : ℕ => ⌊(n : ℝ)^b⌋₊
  obtain ⟨mt, small, logs⟩ := scaleLimit (M := M) bp bd (fun _ => rfl)
  have ok : ∀ᶠ n : ℕ in atTop, 1 < n ∧ 0 < H n ∧ H n < n ∧ 1 < M n ∧ M n ≤ n := by
    filter_upwards [hr, eventually_gt_atTop 1, mt.eventually (eventually_gt_atTop 1)]
      with n h n1 m1
    have np : (1 : ℝ) < n := by exact_mod_cast n1
    have lt : ∀ x : ℝ, x < 1 → (n : ℝ)^x < n := by
      intro x hx
      simpa using rpow_lt_rpow_of_exponent_lt np hx
    have hh : (0 : ℝ) < H n := lt_of_lt_of_le (by positivity) h.1
    have hn := h.2.trans_lt (lt _ (by linarith))
    have mn : (M n : ℝ) ≤ n := (Nat.floor_le (by positivity : 0 ≤ (n : ℝ)^b)).trans (lt b bl).le
    exact ⟨n1, by exact_mod_cast hh, by exact_mod_cast hn, m1, by exact_mod_cast mn⟩
  have pos := ok.mono (fun _ h => h.2.1)
  have err : Tendsto (fun n : ℕ => (H n : ℝ) * log n / n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' small ?_ ?_
    · filter_upwards [ok] with n hn
      have nl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn.1)
      positivity
    · filter_upwards [ok, hr] with n hn h
      have nl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn.1)
      have mp := hn.2.2.2.1
      have mn := hn.2.2.2.2
      have hu := h.2
      gcongr
  have errM : Tendsto (fun n => (H n : ℝ) * log (M n) / M n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' small ?_ ?_
    · filter_upwards [ok] with n hn
      have ml := log_pos (show (1 : ℝ) < M n by exact_mod_cast hn.2.2.2.1)
      positivity
    · filter_upwards [ok, hr] with n hn h
      have ml := log_pos (show (1 : ℝ) < M n by exact_mod_cast hn.2.2.2.1)
      have mp := hn.2.2.2.1
      have mn := hn.2.2.2.2
      have hu := h.2
      gcongr
  have pnt : Tendsto (fun n : ℕ => psi n / n) atTop (𝓝 1) := by
    have e := err.const_mul 2
    rw [mul_zero] at e
    apply closeLimit hpsi e
    filter_upwards [ok] with n hn
    refine (psiBound hn.1 hn.2.1 hn.2.2.1.le).trans ?_
    exact le_of_eq (by ring)
  have pp := toPi pnt
  have mean := piLimit (M := fun n => n) pp tendsto_id pos err
  have meanM := piLimit pp mt pos errM
  refine ⟨mean, ?_⟩

  have scaled : Tendsto (fun n : ℕ => avg (M n) (piInc (H n)) / ((H n : ℝ) / log n))
      atTop (𝓝 (1 / b)) := by
    refine (meanM.div logs bp.ne').congr' ?_
    filter_upwards [ok] with n hn
    have nl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn.1)
    have ml := log_pos (show (1 : ℝ) < M n by exact_mod_cast hn.2.2.2.1)
    have hp := hn.2.1
    simp only [Pi.div_apply]
    field_simp
  -- 前缀占比虽趋于零，但乘上 H / log N 后趋于无穷。
  have coeff : Tendsto (fun n : ℕ => (n : ℝ) / H n * log n / M n)
      atTop (𝓝[>] 0) := by
    have positive : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / H n * log n / M n := by
      filter_upwards [ok] with n hn
      obtain ⟨n1, hp, _, mp, _⟩ := hn
      have nl := log_pos (show (1 : ℝ) < n by exact_mod_cast n1)
      positivity
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.squeeze' small
      (positive.mono fun _ h => h.le) ?_, positive⟩
    filter_upwards [ok, hr] with n hn h
    have np : (1 : ℝ) < n := by exact_mod_cast hn.1
    have nl := log_pos np
    rw [rpow_sub (by positivity : (0 : ℝ) < n), rpow_one]
    have hl := h.1
    gcongr
  have big : Tendsto (fun n : ℕ => variance n (piInc (H n)) /
      ((H n : ℝ) * log (n / (H n : ℝ)) / (log n)^2)) atTop atTop := by
    have gap : 0 < 1 / b - 1 := sub_pos.mpr ((one_lt_div bp).mpr bl)
    have t := ((scaled.sub mean).pow 2).pos_mul_atTop (pow_pos gap 2)
      coeff.inv_tendsto_nhdsGT_zero
    refine tendsto_atTop_mono' _ ?_ t
    filter_upwards [ok] with n hn
    exact varLower (by have := hn.2.2.2.1; omega : 0 < M n) hn.2.2.2.2 hn.2.1 hn.2.2.1 _
  refine ⟨big, ?_⟩
  intro hv
  have v := hv.inv₀ one_ne_zero
  rw [inv_one] at v
  refine (big.atTop_mul_pos zero_lt_one v).congr' ?_
  filter_upwards [ok] with n hn
  have nl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn.1)
  have hp : (0 : ℝ) < H n := by exact_mod_cast hn.2.1
  have hl := log_pos ((one_lt_div hp).mpr (by exact_mod_cast hn.2.2.1 : (H n : ℝ) < n))
  field_simp
