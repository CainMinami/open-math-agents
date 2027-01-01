import OMAStatements.S_oeis_a014176
open OMA.S_oeis_a014176 Finset Filter
open OMA.S_oeis_a014176 renaming triangle → T
def F (s n : ℕ) : ℕ := ∑ j ∈ range n, T (n - s * j) (j + 1)
lemma C {n k : ℕ} (h : n < k) : T n k = 0 := by
  rw [T]
  grind
lemma Z n : T n 0 = 0 := by
  rw [T]
  simp
lemma O n : T (n + 1) 1 = 1 := by
  rw [T]
  simp
lemma D n d : T n (d + 1 + 1) = ∑ j ∈ range (d + 1), (T (n - (j + 1)) (d + 1) + T (n - (j + 1)) (d + 1 + 1)) := by
  by_cases h : d + 1 < n
  · rw [T]
    simp [h]
    omega
  · rw [C (by omega), sum_eq_zero]
    intro j _
    simp (disch := omega) [C]
lemma P (n k : ℕ) (h : n ≠ 0 ∨ k ≠ 0) : T (n + 1) (k + 1) + (T (n - k) k + T (n - k) (k + 1)) = 2 * T n (k + 1) + T n k := by
  rcases k with _ | d
  · cases n <;> simp_all [O, Z]
  · have := sum_range_succ (λ j ↦ T (n - j) (d + 1) + T (n - j) (d + 1 + 1)) (d + 1)
    rw [sum_range_succ', ← D] at this
    rw [D (n + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero] at *
    omega
lemma Q (s n : ℕ) : F s (n + 2) + (F (s + 1) (n - s) + F (s + 1) (n + 1)) = 2 * F s (n + 1) + F s (n + 1 - s) := by
  have R s {n M : ℕ} (h : n ≤ M) : ∑ j ∈ range M, T (n - s * j) (j + 1) = F s n := eventually_constant_sum (λ j h ↦ C (by omega)) h
  have G s {n M : ℕ} (h : n - s ≤ M) : ∑ j ∈ range (M + 1), T (n - s * j) j = F s (n - s) := by
    rw [sum_range_succ', Z, ← R s h]
    simp [mul_add, Nat.sub_sub, add_comm]
  have := sum_congr rfl λ j (_ : j ∈ range (n + 2)) => P (n + 1 - s * j) j (by cases j <;> simp)
  have e j : T (n + 1 - s * j + 1) (j + 1) = T (n + 2 - s * j) (j + 1) := by
    by_cases h : s * j ≤ n + 1
    · congr 1
      omega
    · rw [C (n := n + 2 - _) (by omega), C]
      cases j <;> simp at *
      omega
  simp only [sum_add_distrib, ← mul_sum, e, Nat.sub_sub, ← add_one_mul] at this
  rw [R s (by simp), R s (by simp), R (s + 1) (by simp), G s (by simp), G (s + 1) (by omega)] at this
  simpa using this
lemma Q' (s n : ℕ) : F s (n + 2) = 2 * F s (n + 1) + F s (n + 1 - s) - (F (s + 1) (n - s) + F (s + 1) (n + 1)) :=
  Nat.eq_sub_of_add_eq (Q s n)
theorem OMA.solution : type_of% @OMA.S_oeis_a014176.main := by
  have I (m : ℕ) : 20 * (4 * F 2 (m + 18) + F 2 (m + 17) + 2 * F 2 (m + 16) : ℝ) ≤ (99 / 100) ^ m * (5 * F 1 (m + 18) + 2 * F 1 (m + 17)) ∧ |(F 1 (m + 18) : ℝ) - (1 + √2) * F 1 (m + 17)| ≤ (99 / 100) ^ m * (5 * F 1 (m + 18) + 2 * F 1 (m + 17)) ∧ (0 : ℝ) < F 1 (m + 17) ∧ (F 1 (m + 17) : ℝ) ≤ F 1 (m + 18) ∧ (F 1 (m + 18) : ℝ) ≤ 3 * F 1 (m + 17) := by
    have a := Real.one_lt_sqrt_two
    have b := Real.sqrt_two_lt_three_halves
    induction m with
    | zero =>
      have c s : F s 0 = 0 := by simp [F]
      have d s : F s 1 = 1 := by simp [F, O 0]
      norm_num [Q', c, d, abs_le]
      constructor <;> linarith
    | succ m h =>
      have p := Q 1 (m + 17)
      have q := Q 2 (m + 17)
      simp (disch := decide) [Nat.add_assoc, Nat.add_sub_assoc] at p q
      rify at p q
      have n s k : (0 : ℝ) ≤ F s k := by positivity
      have := n 2 (m + 16)
      have := n 2 (m + 17)
      have := n 2 (m + 18)
      have := n 3 (m + 15)
      have := n 3 (m + 18)
      rw [abs_le, pow_succ] at *
      have ⟨h, ⟨f, g⟩, i, j, k⟩ := h
      have z : 0 < (99 / 100 : ℝ) ^ m := by positivity
      have y : (99 / 100 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have y := mul_le_of_le_one_left (by linarith : 0 ≤ (5 * F 1 (m + 18) + 2 * F 1 (m + 17) : ℝ)) y
      have x := mul_le_mul_of_nonneg_left (by linarith : 91 / 40 * (5 * F 1 (m + 18) + 2 * F 1 (m + 17)) ≤ (5 * F 1 (m + 19) + 2 * F 1 (m + 18) : ℝ)) z.le
      have r := Real.sq_sqrt (zero_le_two (α := ℝ))
      have e : (F 1 (m + 19) : ℝ) - (1 + √2) * F 1 (m + 18) = (1 - √2) * (F 1 (m + 18) - (1 + √2) * F 1 (m + 17)) - (F 2 (m + 16) + F 2 (m + 18)) := by
        linear_combination p - r * F 1 (m + 17)
      refine ⟨by linarith, ⟨?_, ?_⟩, by linarith, by linarith, by linarith⟩
      all_goals rw [e]; nlinarith
  have : a179807 = F 1 := by ext; simp [a179807, F]
  refine (tendsto_add_atTop_iff_nat 16).1 (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (λ _ ↦ norm_nonneg _) (g := λ m ↦ 17 * (99 / 100) ^ m) (λ m ↦ ?_) ?_))
  · have ⟨_, h, i, j, k⟩ := I m
    rw [this, Real.norm_eq_abs, div_sub' i.ne', abs_div, abs_of_pos i, div_le_iff₀ i, mul_comm (F 1 _ : ℝ)]
    refine h.trans ?_
    rw [mul_comm 17, mul_assoc]
    gcongr
    linarith
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (17 : ℝ)
