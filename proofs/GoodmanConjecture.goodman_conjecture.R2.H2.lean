import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R2

/-
Step GoodmanConjecture.goodman_conjecture.R2.H2:
Goodman-Robertson (1951) for `p = 2` and all `n > 2`.

With `a m = (coeff f m).re * r ^ m` and `d m = a (m + 1) - 2 * c * a m + a (m - 1)`:
  1. The Fourier sine formula gives `|d m| ≤ m * (a 2 - 2 * c * a 1)`.
  2. Chebyshev polynomials `U_k` of the second kind invert the recurrence for `a`.
  3. `|U_k(c)| ≤ k + 1` on `[-1, 1]` gives the bound for `|a n|`.
  4. Let `r → 1⁻`.
-/

section

open Complex Real GoodmanConjecture Polynomial.Chebyshev
open OMA.R_GoodmanConjecture_goodman_conjecture_R2

/-- Sharp uniform bound `|U_k(c)| ≤ k + 1` on `[-1, 1]`. -/
private lemma abs_chebU_le (k : ℕ) {c : ℝ} (hc : |c| ≤ 1) : |(U ℝ k).eval c| ≤ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [U_eq_X_mul_U_add_T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_eval_T_real_le_one _ hc))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans ih

/-- Chebyshev inversion of the recurrence `a (m + 1) - 2 * c * a m + a (m - 1)`. -/
private lemma cheb_inversion (c : ℝ) (k : ℕ) : ∀ a : ℕ → ℝ,
    ∑ i ∈ Finset.range k, (U ℝ (k - 1 - i)).eval c * (a (i + 3) - 2 * c * a (i + 2) + a (i + 1)) =
      a (k + 2) - (U ℝ k).eval c * a 2 + (U ℝ (k - 1)).eval c * a 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a
    have h := ih fun i => a (i + 1)
    have e : ∀ i : ℕ, ((k + 1 : ℕ) : ℤ) - 1 - (i + 1 : ℕ) = k - 1 - i := by omega
    simp only [add_assoc, Nat.reduceAdd] at h
    simp only [Finset.sum_range_succ', e, add_assoc, Nat.reduceAdd, h]
    simp [U_add_one]
    ring

/-- `|d m| ≤ m * D` for the second differences `d m`, from the Fourier sine formula. -/
private lemma abs_d_le {a : ℕ → ℝ} {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g) (hc : |c| ≤ 1)
    (ha : a 0 = 0) (hf : ∀ k, 1 ≤ k → π * a k = ∫ θ in (0 : ℝ)..(2 * π), Real.sin (k * θ) * g θ)
    (hs : ∀ θ, 0 ≤ (Real.cos θ - c) * g θ * Real.sin θ) {m : ℕ} (hm : 1 ≤ m) :
    |a (m + 1) - 2 * c * a m + a (m - 1)| ≤ m * (|a 2| + 2 * |a 1|) := by
  have hf' : ∀ k : ℕ, π * a k = ∫ θ in (0 : ℝ)..(2 * π), Real.sin (k * θ) * g θ := fun k => by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [ha]
    · exact hf k hk
  have hi : ∀ F : ℝ → ℝ, Continuous F → IntervalIntegrable F MeasureTheory.volume 0 (2 * π) :=
    fun F hF => hF.intervalIntegrable _ _
  have hd : ∀ k : ℕ, 1 ≤ k → π * (a (k + 1) - 2 * c * a k + a (k - 1)) =
      ∫ θ in (0 : ℝ)..(2 * π), 2 * (Real.cos θ - c) * g θ * Real.sin (k * θ) := by
    intro k hk
    rw [mul_add, mul_sub, mul_left_comm, hf', hf', hf', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      ← intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    congr 1; ext θ
    push_cast [hk]
    rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring
  have hp : ∀ θ, ‖2 * (Real.cos θ - c) * g θ * Real.sin (m * θ)‖ ≤
      m * (2 * (Real.cos θ - c) * g θ * Real.sin θ) := fun θ => by
    rw [Real.norm_eq_abs, abs_mul, ← abs_of_nonneg
      (show 0 ≤ 2 * (Real.cos θ - c) * g θ * Real.sin θ by linarith [hs θ]),
      abs_mul _ (Real.sin θ), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le m θ) (abs_nonneg _)
  have key := intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * π)
    (.of_forall fun θ _ => hp θ) (hi _ (by fun_prop))
  have h1 := hd 1 le_rfl
  simp only [Nat.cast_one, one_mul, ha, add_zero, Nat.sub_self, Nat.reduceAdd] at h1
  rw [← hd m hm, intervalIntegral.integral_const_mul, ← h1, Real.norm_eq_abs, abs_mul,
    abs_of_pos pi_pos, mul_left_comm] at key
  refine (le_of_mul_le_mul_left key pi_pos).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have : |c * a 1| ≤ |a 1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  linarith [le_abs_self (a 2), neg_abs_le (c * a 1)]

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R2.H2 := by
  intro f n hf hf' hn hreal ⟨c, hc1, hc2, hsign⟩
  have hc : |c| ≤ 1 := abs_le.2 ⟨hc1, hc2⟩
  rw [goodmanBound_two f hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  suffices h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ (k + 3) * ‖coeff f (k + 3)‖ ≤
      (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) ^ 2 - 4) / 3) * (r ^ 1 * ‖coeff f 1‖) +
      (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) ^ 2 - 1) / 6) * (r ^ 2 * ‖coeff f 2‖) by
    simpa using le_on_closure h (by fun_prop) (by fun_prop)
      (show (1 : ℝ) ∈ closure (Set.Ioo 0 1) by simp)
  rintro r ⟨hr0, hr1⟩
  let a : ℕ → ℝ := fun k => (coeff f k).re * r ^ k
  have ha : ∀ k, |a k| = r ^ k * ‖coeff f k‖ := fun k => by
    simp only [a, abs_mul, abs_re_eq_norm.2 (hreal k), abs_of_pos (pow_pos hr0 k), mul_comm]
  have hg : Continuous fun θ : ℝ => (f (r * exp (I * θ))).im :=
    continuous_im.comp (hf.analyticOn.continuousOn.comp_continuous (by fun_prop) fun θ => by
      simpa [norm_exp, abs_of_pos hr0])
  have hd : ∀ m, 1 ≤ m → |a (m + 1) - 2 * c * a m + a (m - 1)| ≤ m * (|a 2| + 2 * |a 1|) :=
    fun m hm => abs_d_le hg hc (by simp [a, coeff, hf'.map_zero])
      (fun j hj => by
        rw [← pi_mul_pow_mul_coeff_re hf.analyticOn hr0 hr1 hj]; simp only [a]; ring)
      (hsign r hr0 hr1) hm
  have hS : ∀ (x : ℝ) (j : ℕ), ∑ i ∈ Finset.range j, (x - i) * (i + 2) =
      (3 * x * (j ^ 2 + 3 * j) - j * (j - 1) * (2 * j + 5)) / 6 := fun x j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum : |∑ i ∈ Finset.range (k + 1), (U ℝ ((k + 1 : ℕ) - 1 - i)).eval c *
        (a (i + 3) - 2 * c * a (i + 2) + a (i + 1))| ≤
      (∑ i ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) - i) * (i + 2)) * (|a 2| + 2 * |a 1|) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [abs_mul, hj, show ((i + j + 1 : ℕ) : ℤ) - 1 - i = j by omega,
      show ((i + j + 1 : ℕ) : ℝ) - i = j + 1 by push_cast; ring, mul_assoc ((j : ℝ) + 1)]
    exact mul_le_mul (abs_chebU_le j hc) (by exact_mod_cast hd (i + 2) (by omega))
      (abs_nonneg _) (by positivity)
  rw [cheb_inversion, hS, show ((k + 1 : ℕ) : ℤ) - 1 = k by omega] at hsum
  have h1 := mul_le_mul_of_nonneg_right (abs_chebU_le (k + 1) hc) (abs_nonneg (a 2))
  have h2 := mul_le_mul_of_nonneg_right (abs_chebU_le k hc) (abs_nonneg (a 1))
  rw [← abs_mul] at h1 h2
  simp only [← ha]
  have h3 := abs_add_three
    (a (k + 1 + 2) - (U ℝ (k + 1 : ℕ)).eval c * a 2 + (U ℝ k).eval c * a 1)
    ((U ℝ (k + 1 : ℕ)).eval c * a 2) (-((U ℝ k).eval c * a 1))
  rw [abs_neg, show ∀ x y z : ℝ, x - y + z + y + -z = x by intros; ring] at h3
  push_cast at h1 h2 h3 hsum ⊢
  linarith

end
