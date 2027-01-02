import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R2

/-
Step GoodmanConjecture.goodman_conjecture.R2.H2:
Goodman-Robertson (1951) for `p = 2` and all `n > 2`:
every normalized 2-valent function with real Taylor coefficients and at most one sign change
`(cos θ - c) * (f (r * exp (I * θ))).im * sin θ ≥ 0` satisfies
`‖coeff f n‖ ≤ goodmanBound f 2 n = (n * (n^2 - 4) / 3) * ‖coeff f 1‖ + (n * (n^2 - 1) / 6) * ‖coeff f 2‖`.

Proof via Chebyshev polynomials of the second kind `U_k(c)`:
  1. Let `a m = (coeff f m).re * r ^ m` (`a 0 = 0`) and
     `d m = a (m + 1) - 2 * c * a m + a (m - 1)` for `m ≥ 1`.
  2. From the Fourier sine formula and `sin((m + 1) θ) + sin((m - 1) θ) = 2 * cos θ * sin(m θ)`,
     `π * d m = ∫_0^{2π} 2 * (cos θ - c) * Im(f(r e^{iθ})) * sin(m θ) dθ`,
     which immediately gives `|d m| ≤ m * d 1` (with `d 1 = a 2 - 2 * c * a 1 ≥ 0`).
  3. Exact Chebyshev convolution identity for all `n ≥ 3`:
     `a n = U_{n - 2}(c) * a 2 - U_{n - 3}(c) * a 1 + ∑_{m=2}^{n-1} U_{n - 1 - m}(c) * d m`.
  4. Using `|U_k(c)| ≤ k + 1` on `[-1, 1]` and `∑_{m=2}^{n-1} (n - m) * m = n*(n^2 - 1)/6 - (n - 1)`,
     `|a n| ≤ (n*(n^2 - 4)/3) * |a 1| + (n*(n^2 - 1)/6) * |a 2|`.
  5. Letting `r → 1⁻` yields `‖coeff f n‖ ≤ goodmanBound f 2 n`.
-/

namespace OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H2

open Complex Real MeasureTheory GoodmanConjecture
open OMA.R_GoodmanConjecture_goodman_conjecture_R2

/-- Chebyshev polynomials of the second kind `U_k(x)`. -/
private def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * chebU (k + 1) x - chebU k x

private lemma chebU_cos_mul_sin (k : ℕ) (θ : ℝ) :
    chebU k (Real.cos θ) * Real.sin θ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 =>
      simp only [chebU]
      rw [show (((1 + 1 : ℕ) : ℝ) * θ) = θ + θ by push_cast; ring, Real.sin_add]
      ring
    | k + 2 =>
      rw [chebU, sub_mul, mul_assoc, ih (k + 1) (by omega), ih k (by omega)]
      have h1 : (((k + 2 + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) + θ := by
        push_cast; ring
      have h2 : (((k + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) - θ := by
        push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring

private lemma chebU_one (k : ℕ) : chebU k 1 = (k + 1 : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 => norm_num [chebU]
    | k + 2 =>
      rw [chebU, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

private lemma chebU_neg_one (k : ℕ) : chebU k (-1) = (-1 : ℝ) ^ k * (k + 1 : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 => norm_num [chebU]
    | k + 2 =>
      rw [chebU, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rw [pow_succ, pow_succ]
      ring

/-- Sharp uniform bound `|U_k(c)| ≤ k + 1` on `[-1, 1]`. -/
private lemma abs_chebU_le (k : ℕ) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    |chebU k c| ≤ (k + 1 : ℝ) := by
  by_cases h1 : c = 1
  · subst h1; rw [chebU_one, abs_of_nonneg (by positivity)]
  · by_cases hm1 : c = -1
    · subst hm1
      rw [chebU_neg_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    · let θ := Real.arccos c
      have hcos : Real.cos θ = c := Real.cos_arccos hc1 hc2
      have hsin_pos : 0 < Real.sin θ := by
        rw [Real.sin_arccos]
        have hlo : -1 < c := lt_of_le_of_ne hc1 (Ne.symm hm1)
        have hhi : c < 1 := lt_of_le_of_ne hc2 h1
        have hlt : c ^ 2 < 1 := by nlinarith
        exact Real.sqrt_pos.mpr (by linarith)
      have hmul := chebU_cos_mul_sin k θ
      rw [hcos] at hmul
      have habs : |chebU k c| * |Real.sin θ| = |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| := by
        rw [← abs_mul, hmul]
      have hle := abs_sin_nat_mul_le (k + 1) θ
      rw [← habs, abs_of_pos hsin_pos] at hle
      have hle' : |chebU k c| * Real.sin θ ≤ ((k + 1 : ℝ)) * Real.sin θ := by
        simpa [Nat.cast_add, Nat.cast_one] using hle
      exact le_of_mul_le_mul_right hle' hsin_pos

/-- Exact Chebyshev convolution inversion of the second-order recurrence
    `d m = a (m + 1) - 2 * c * a m + a (m - 1)` with `a 0 = 0`. -/
private lemma cheb_inversion (a : ℕ → ℝ) (ha0 : a 0 = 0) (c : ℝ) :
    ∀ n : ℕ, a (n + 1) = chebU n c * a 1 +
      ∑ m ∈ Finset.Ico 1 (n + 1),
        chebU (n - m) c * (a (m + 1) - 2 * c * a m + a (m - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebU]
    | 1 =>
      have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
      rw [hIco, Finset.sum_singleton]
      simp [chebU, ha0]
    | n + 2 =>
      let d : ℕ → ℝ := fun m => a (m + 1) - 2 * c * a m + a (m - 1)
      have ih1 : a (n + 2) = chebU (n + 1) c * a 1 +
          ∑ m ∈ Finset.Ico 1 (n + 2), chebU (n + 1 - m) c * d m := ih (n + 1) (by omega)
      have ih0 : a (n + 1) = chebU n c * a 1 +
          ∑ m ∈ Finset.Ico 1 (n + 1), chebU (n - m) c * d m := ih n (by omega)
      have hrec : a (n + 3) = d (n + 2) + 2 * c * a (n + 2) - a (n + 1) := by
        simp only [d, show n + 2 - 1 = n + 1 by omega]; ring
      change a (n + 3) = chebU (n + 2) c * a 1 +
        ∑ m ∈ Finset.Ico 1 (n + 3), chebU (n + 2 - m) c * d m
      rw [hrec, ih1, ih0]
      have hsplit2 : Finset.Ico 1 (n + 3) = insert (n + 2) (Finset.Ico 1 (n + 2)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hsplit1 : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : n + 2 ∉ Finset.Ico 1 (n + 2) := by simp
      have hnot1 : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
      rw [hsplit2, Finset.sum_insert hnot2, hsplit1, Finset.sum_insert hnot1,
        Finset.sum_insert hnot1]
      simp only [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega]
      have hU0 : chebU 0 c = 1 := rfl
      have hU1 : chebU 1 c = 2 * c := rfl
      have hcheb_n2 : chebU (n + 2) c = 2 * c * chebU (n + 1) c - chebU n c := rfl
      have hsum_comb :
          2 * c * ∑ m ∈ Finset.Ico 1 (n + 1), chebU (n + 1 - m) c * d m -
          ∑ m ∈ Finset.Ico 1 (n + 1), chebU (n - m) c * d m =
          ∑ m ∈ Finset.Ico 1 (n + 1), chebU (n + 2 - m) c * d m := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        have h2 : n + 2 - m = (n - m) + 2 := by omega
        have h1 : n + 1 - m = (n - m) + 1 := by omega
        rw [h2, h1, chebU]
        ring
      rw [hU0, hU1, hcheb_n2]
      linarith

/-- Peeled Chebyshev inversion for `n ≥ 3`:
    `a n = U_{n - 2}(c) * a 2 - U_{n - 3}(c) * a 1 + ∑_{m=2}^{n-1} U_{n - 1 - m}(c) * d m`. -/
private lemma cheb_inversion_peeled (a : ℕ → ℝ) (ha0 : a 0 = 0) (c : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    a n = chebU (n - 2) c * a 2 - chebU (n - 3) c * a 1 +
      ∑ m ∈ Finset.Ico 2 n,
        chebU (n - 1 - m) c * (a (m + 1) - 2 * c * a m + a (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hinv := cheb_inversion a ha0 c (k + 2)
  have hsplit : Finset.Ico 1 (k + 3) = insert 1 (Finset.Ico 2 (k + 3)) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ Finset.Ico 2 (k + 3) := by simp
  rw [hsplit, Finset.sum_insert hnot1] at hinv
  have hsub1 : k + 3 - 2 = k + 1 := by omega
  have hsub2 : k + 3 - 3 = k := by omega
  have hsub3 : k + 3 - 1 = k + 2 := by omega
  rw [hsub1, hsub2, hsub3]
  have hsub4 : k + 2 - 1 = k + 1 := by omega
  rw [hsub4, ha0] at hinv
  have hcheb : chebU (k + 2) c = 2 * c * chebU (k + 1) c - chebU k c := rfl
  rw [hcheb] at hinv
  linarith

/-- Closed form `6 * ∑ m ∈ Ico 2 n, (n - m) * m = n * (n^2 - 1) - 6 * (n - 1)` for `n ≥ 2`. -/
private lemma sum_Ico_mul_sub (n : ℕ) (hn : 2 ≤ n) :
    6 * ∑ m ∈ Finset.Ico 2 n, (((n - m : ℕ) : ℝ) * (m : ℝ)) =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) - 6 * ((n : ℝ) - 1) := by
  have hrange : ∀ k : ℕ, 6 * ∑ m ∈ Finset.range k, (((k - m : ℕ) : ℝ) * (m : ℝ)) =
      (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega]
      simp only [Nat.cast_one, one_mul]
      have hsplit : ∑ m ∈ Finset.range k, (((k + 1 - m : ℕ) : ℝ) * (m : ℝ)) =
          ∑ m ∈ Finset.range k, (((k - m : ℕ) : ℝ) * (m : ℝ)) +
          ∑ m ∈ Finset.range k, (m : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have h1 : k + 1 - m = (k - m) + 1 := by omega
        rw [h1]
        push_cast
        ring
      have hsum_id : ∀ j : ℕ, 2 * ∑ m ∈ Finset.range j, (m : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [Finset.sum_range_succ, mul_add, ihj]
          push_cast; ring
      have hsum_k := hsum_id k
      rw [hsplit, mul_add, mul_add, ih]
      push_cast
      linarith
  have hr := hrange n
  have hpeel : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot0 : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 n) := by simp
  have hnot1 : (1 : ℕ) ∉ Finset.Ico 2 n := by simp
  rw [hpeel, Finset.sum_insert hnot0, Finset.sum_insert hnot1] at hr
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one, h1] at hr
  linarith

/-- For every `r ∈ (0, 1)` and `m ≥ 1`, `|d m| ≤ m * d 1`. -/
private lemma abs_d_le_mul_d1 {f : ℂ → ℂ} (hf : AnalyticOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {c r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsign : ∀ θ : ℝ,
      0 ≤ (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ)
    {m : ℕ} (hm : 1 ≤ m) :
    let a : ℕ → ℝ := fun k => (coeff f k).re * r ^ k
    |a (m + 1) - 2 * c * a m + a (m - 1)| ≤ (m : ℝ) * (a 2 - 2 * c * a 1) := by
  intro a
  have ha0 : a 0 = 0 := by simp [a, coeff, hf0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont_f : Continuous (fun θ : ℝ => (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr1
    have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
      ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf).differentiableOn).mono hsub
    have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      fun_prop
    exact Complex.continuous_im.comp (hdiff.continuousOn.comp_continuous hmap fun θ => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hint_sin : ∀ k : ℕ, IntervalIntegrable (fun θ : ℝ =>
      Real.sin ((k : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im)
      volume 0 (2 * Real.pi) := fun k =>
    ((by fun_prop : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ))).mul hcont_f).intervalIntegrable _ _
  have hfour : ∀ k : ℕ, Real.pi * a k = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((k : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [ha0]
    · have h := pi_mul_pow_mul_coeff_re hf hr0 hr1 (by omega : 1 ≤ k)
      simpa [a, mul_assoc, mul_left_comm, mul_comm] using h
  have hd_int : ∀ k : ℕ, 1 ≤ k →
      Real.pi * (a (k + 1) - 2 * c * a k + a (k - 1)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin ((k : ℝ) * θ) := by
    intro k hk
    have h1 := hfour (k + 1)
    have h2 := hfour k
    have h3 := hfour (k - 1)
    have hcomb : Real.pi * (a (k + 1) - 2 * c * a k + a (k - 1)) =
        Real.pi * a (k + 1) - 2 * c * (Real.pi * a k) + Real.pi * a (k - 1) := by ring
    rw [hcomb, h1, h2, h3, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_sin (k + 1)) ((hint_sin k).const_mul (2 * c)),
      ← intervalIntegral.integral_add ((hint_sin (k + 1)).sub ((hint_sin k).const_mul (2 * c)))
        (hint_sin (k - 1))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hp1 : (((k + 1 : ℕ) : ℝ) * θ) = (k : ℝ) * θ + θ := by push_cast; ring
    have hm1 : (((k - 1 : ℕ) : ℝ) * θ) = (k : ℝ) * θ - θ := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [hp1, hm1, Real.sin_add, Real.sin_sub]
    ring
  have hdm := hd_int m hm
  have hd1 := hd_int 1 le_rfl
  rw [ha0, add_zero] at hd1
  have h02 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_m : IntervalIntegrable (fun θ : ℝ =>
      (2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
        Real.sin ((m : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (Real.continuous_cos.sub continuous_const)).mul hcont_f).mul
      (by fun_prop : Continuous (fun θ : ℝ => Real.sin ((m : ℝ) * θ)))).intervalIntegrable _ _
  have hint_1 : IntervalIntegrable (fun θ : ℝ =>
      (m : ℝ) * ((2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
        Real.sin θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (((continuous_const.mul (Real.continuous_cos.sub continuous_const)).mul
      hcont_f).mul Real.continuous_sin)).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      ‖(2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin ((m : ℝ) * θ)‖ ≤
      (m : ℝ) * ((2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin θ) := by
    intro θ
    rw [Real.norm_eq_abs, abs_mul]
    have hsm := abs_sin_nat_mul_le m θ
    have hnonneg : 0 ≤ (2 * (Real.cos θ - c) *
        (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) * Real.sin θ := by
      have := hsign θ
      linarith
    have habs_eq : |2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| *
        |Real.sin θ| =
        (2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin θ := by
      rw [← abs_mul, abs_of_nonneg hnonneg]
    calc |2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| *
            |Real.sin ((m : ℝ) * θ)|
        ≤ |2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| *
            ((m : ℝ) * |Real.sin θ|) :=
          mul_le_mul_of_nonneg_left hsm (abs_nonneg _)
      _ = (m : ℝ) * (|2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im| *
            |Real.sin θ|) := by ring
      _ = (m : ℝ) * ((2 * (Real.cos θ - c) *
            (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) * Real.sin θ) := by
          rw [habs_eq]
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin ((m : ℝ) * θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (m : ℝ) * ((2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
          Real.sin θ) :=
    le_trans (intervalIntegral.norm_integral_le_integral_norm h02)
      (intervalIntegral.integral_mono_on h02 hint_m.norm hint_1 (fun θ _ => hpt θ))
  rw [← hdm, intervalIntegral.integral_const_mul] at hint_le
  have hd1' : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (2 * (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) *
        Real.sin θ) = Real.pi * (a 2 - 2 * c * a 1) := by
    simpa using hd1.symm
  rw [hd1', Real.norm_eq_abs, abs_mul, abs_of_pos hpi] at hint_le
  nlinarith

end OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H2

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R2.H2 := by
  intro f n hf hf' hn hreal ⟨c, hc1, hc2, hsign⟩
  open Complex Real GoodmanConjecture OMA.R_GoodmanConjecture_goodman_conjecture_R2
    OMA.Proof_GoodmanConjecture_goodman_conjecture_R2_H2 in
  have hnorm_eq : ∀ k : ℕ, ‖coeff f k‖ = |(coeff f k).re| := by
    intro k
    have hz : coeff f k = ((coeff f k).re : ℂ) := Complex.ext rfl (by simp [hreal k])
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hbound_r : ∀ r : ℝ, 0 < r → r < 1 →
      r ^ n * ‖coeff f n‖ ≤
        ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * (r * ‖coeff f 1‖) +
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * (r ^ 2 * ‖coeff f 2‖) := by
    intro r hr0 hr1
    let a : ℕ → ℝ := fun k => (coeff f k).re * r ^ k
    have ha0 : a 0 = 0 := by simp [a, coeff, hf'.map_zero]
    have hpeel := cheb_inversion_peeled a ha0 c (by omega : 3 ≤ n)
    have hsum_le : |∑ m ∈ Finset.Ico 2 n,
        chebU (n - 1 - m) c * (a (m + 1) - 2 * c * a m + a (m - 1))| ≤
        (∑ m ∈ Finset.Ico 2 n, (((n - m : ℕ) : ℝ) * (m : ℝ))) * (a 2 - 2 * c * a 1) := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
      rw [Finset.mem_Ico] at hm
      rw [abs_mul]
      have hU := abs_chebU_le (n - 1 - m) hc1 hc2
      have hU' : |chebU (n - 1 - m) c| ≤ ((n - m : ℕ) : ℝ) := by
        have hsub : n - 1 - m + 1 = n - m := by omega
        have : ((n - 1 - m : ℕ) : ℝ) + 1 = ((n - m : ℕ) : ℝ) := by
          exact_mod_cast hsub
        linarith
      have hd := abs_d_le_mul_d1 hf.analyticOn hf'.map_zero hr0 hr1 (hsign r hr0 hr1)
        (m := m) (by omega)
      have hdm : |a (m + 1) - 2 * c * a m + a (m - 1)| ≤ (m : ℝ) * (a 2 - 2 * c * a 1) := hd
      calc |chebU (n - 1 - m) c| * |a (m + 1) - 2 * c * a m + a (m - 1)|
          ≤ ((n - m : ℕ) : ℝ) * ((m : ℝ) * (a 2 - 2 * c * a 1)) :=
            mul_le_mul hU' hdm (abs_nonneg _) (by positivity)
        _ = ((n - m : ℕ) : ℝ) * (m : ℝ) * (a 2 - 2 * c * a 1) := by ring
    have hsum_val := sum_Ico_mul_sub n (by omega)
    have hS_eq : ∑ m ∈ Finset.Ico 2 n, (((n - m : ℕ) : ℝ) * (m : ℝ)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 - ((n : ℝ) - 1) := by linarith
    have hS_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 - ((n : ℝ) - 1) := by
      rw [← hS_eq]
      exact Finset.sum_nonneg fun m _ => by positivity
    have hd1_le : a 2 - 2 * c * a 1 ≤ |a 2| + 2 * |a 1| := by
      have hcabs : |c| ≤ 1 := abs_le.mpr ⟨hc1, hc2⟩
      have h1 : - (2 * c * a 1) ≤ 2 * |a 1| := by
        have : |2 * c * a 1| ≤ 2 * |a 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : 2 * |c| ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        linarith [neg_abs_le (2 * c * a 1)]
      linarith [le_abs_self (a 2)]
    have hU2 : |chebU (n - 2) c| ≤ (n : ℝ) - 1 := by
      have := abs_chebU_le (n - 2) hc1 hc2
      have hsub : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
      linarith
    have hU3 : |chebU (n - 3) c| ≤ (n : ℝ) - 2 := by
      have := abs_chebU_le (n - 3) hc1 hc2
      have hsub : ((n - 3 : ℕ) : ℝ) + 1 = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring
      linarith
    have han : |a n| ≤ ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * |a 1| +
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * |a 2| := by
      have htri : |a n| ≤ |chebU (n - 2) c| * |a 2| + |chebU (n - 3) c| * |a 1| +
          |∑ m ∈ Finset.Ico 2 n,
            chebU (n - 1 - m) c * (a (m + 1) - 2 * c * a m + a (m - 1))| := by
        rw [hpeel]
        have h1 := abs_add_le (chebU (n - 2) c * a 2 - chebU (n - 3) c * a 1)
          (∑ m ∈ Finset.Ico 2 n,
            chebU (n - 1 - m) c * (a (m + 1) - 2 * c * a m + a (m - 1)))
        have h2 := abs_sub (chebU (n - 2) c * a 2) (chebU (n - 3) c * a 1)
        simp only [abs_mul] at h2
        linarith
      have hm2 : |chebU (n - 2) c| * |a 2| ≤ ((n : ℝ) - 1) * |a 2| :=
        mul_le_mul_of_nonneg_right hU2 (abs_nonneg _)
      have hm1 : |chebU (n - 3) c| * |a 1| ≤ ((n : ℝ) - 2) * |a 1| :=
        mul_le_mul_of_nonneg_right hU3 (abs_nonneg _)
      have hsum_le2 : |∑ m ∈ Finset.Ico 2 n,
          chebU (n - 1 - m) c * (a (m + 1) - 2 * c * a m + a (m - 1))| ≤
          ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 - ((n : ℝ) - 1)) * (|a 2| + 2 * |a 1|) := by
        rw [hS_eq] at hsum_le
        exact le_trans hsum_le (mul_le_mul_of_nonneg_left hd1_le hS_nonneg)
      linarith
    have ha_abs : ∀ k : ℕ, |a k| = r ^ k * ‖coeff f k‖ := by
      intro k
      rw [hnorm_eq k]
      simp only [a, abs_mul, abs_of_pos (pow_pos hr0 k), mul_comm]
    rw [ha_abs n, ha_abs 1, ha_abs 2, pow_one] at han
    exact han
  rw [goodmanBound_two f hn]
  have htend : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2))
      Filter.atTop (nhds (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    simpa using tendsto_const_nhds.sub h0
  have hlhs : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ n * ‖coeff f n‖)
      Filter.atTop (nhds (‖coeff f n‖)) := by
    simpa using (htend.pow n).mul_const ‖coeff f n‖
  have hrhs : Filter.Tendsto (fun k : ℕ =>
      ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * (((1 : ℝ) - 1 / ((k : ℝ) + 2)) * ‖coeff f 1‖) +
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * (((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ 2 * ‖coeff f 2‖))
      Filter.atTop (nhds (((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * ‖coeff f 1‖ +
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * ‖coeff f 2‖)) := by
    have h1 : Filter.Tendsto (fun k : ℕ =>
        ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * (((1 : ℝ) - 1 / ((k : ℝ) + 2)) * ‖coeff f 1‖))
        Filter.atTop (nhds (((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * ‖coeff f 1‖)) := by
      simpa using tendsto_const_nhds.mul (htend.mul_const ‖coeff f 1‖)
    have h2 : Filter.Tendsto (fun k : ℕ =>
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * (((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ 2 * ‖coeff f 2‖))
        Filter.atTop (nhds (((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * ‖coeff f 2‖)) := by
      simpa using tendsto_const_nhds.mul ((htend.pow 2).mul_const ‖coeff f 2‖)
    exact h1.add h2
  refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k => ?_)
  have hk0 : (0 : ℝ) < (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hk1 : (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  exact hbound_r _ hk0 hk1
