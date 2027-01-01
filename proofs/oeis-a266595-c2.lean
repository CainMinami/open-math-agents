import OMAStatements.S_oeis_a266595_c2

open OMA.S_oeis_a266595_c2
open PowerSeries

private def evenRow (i : ℤ) : Bool := decide (-1 ≤ i ∧ i ≤ 1)
private def oddRow (i : ℤ) : Bool := decide (i < -2 ∨ 2 < i)

private theorem stepEven (i : ℤ) :
    eca 37 (evenRow (i - 1)) (evenRow i) (evenRow (i + 1)) = oddRow i := by
  rcases (show i < -2 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega)
    with h | h | h | h | h | h | h <;>
    unfold evenRow oddRow <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide

private theorem stepOdd (i : ℤ) :
    eca 37 (oddRow (i - 1)) (oddRow i) (oddRow (i + 1)) = evenRow i := by
  rcases (show i < -3 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 3 < i by omega)
    with h | h | h | h | h | h | h | h | h <;>
    unfold evenRow oddRow <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide

private theorem baseRow (i : ℤ) : state 2 i = evenRow i := by
  rcases (show i < -2 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega)
    with h | h | h | h | h | h | h <;>
    simp only [state, evenRow] <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide

private theorem rows (k : ℕ) :
    (∀ i, state (2 * k + 2) i = evenRow i) ∧
    (∀ i, state (2 * k + 3) i = oddRow i) := by
  induction k with
  | zero =>
    refine ⟨baseRow, fun i => ?_⟩
    change eca 37 (state 2 (i - 1)) (state 2 i) (state 2 (i + 1)) = oddRow i
    simpa only [baseRow] using stepEven i
  | succ k ih =>
    have he (i : ℤ) : state (2 * (k + 1) + 2) i = evenRow i := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, state]
      simp only [ih.2, stepOdd]
    refine ⟨he, fun i => ?_⟩
    change eca 37 (state (2 * (k + 1) + 2) (i - 1))
      (state (2 * (k + 1) + 2) i) (state (2 * (k + 1) + 2) (i + 1)) = oddRow i
    simp only [he, stepEven]

private theorem countEven (k : ℕ) : a (2 * k + 2) = 4 * k + 2 := by
  generalize ht : 2 * k + 2 = t
  have hr := (rows k).1
  rw [ht] at hr
  unfold a white
  simp only [hr]
  have hset : ((Finset.range (2 * t + 1)).filter fun i : ℕ =>
      ¬ evenRow ((i : ℤ) - (t : ℤ)) = false) = {t - 1, t, t + 1} := by
    ext i
    simp [evenRow]
    omega
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * t + 1)) (p := fun i : ℕ =>
      evenRow ((i : ℤ) - (t : ℤ)) = false)
  rw [hset, Finset.card_range] at hc
  have hcard : ({t - 1, t, t + 1} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, show t - 1 ≠ t by omega,
      show t - 1 ≠ t + 1 by omega, show t ≠ t + 1 by omega]
  omega

private theorem countOdd (k : ℕ) : a (2 * k + 3) = 5 := by
  generalize ht : 2 * k + 3 = t
  have hr := (rows k).2
  rw [ht] at hr
  unfold a white
  simp only [hr]
  have hset : ((Finset.range (2 * t + 1)).filter fun i : ℕ =>
      oddRow ((i : ℤ) - (t : ℤ)) = false) =
      {t - 2, t - 1, t, t + 1, t + 2} := by
    ext i
    simp [oddRow]
    omega
  rw [hset]
  simp [Finset.card_insert_of_notMem, show t - 2 ≠ t - 1 by omega,
    show t - 2 ≠ t by omega, show t - 2 ≠ t + 1 by omega,
    show t - 2 ≠ t + 2 by omega, show t - 1 ≠ t by omega,
    show t - 1 ≠ t + 1 by omega, show t - 1 ≠ t + 2 by omega,
    show t ≠ t + 1 by omega, show t ≠ t + 2 by omega, show t + 1 ≠ t + 2 by omega]

private theorem recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * (k + 2) + 2 ∨ n = 2 * (k + 2) + 3 := by
    refine ⟨(n - 6) / 2, ?_⟩
    omega
  · rw [hk, show 2 * (k + 2) + 2 - 2 = 2 * (k + 1) + 2 by omega,
      show 2 * (k + 2) + 2 - 4 = 2 * k + 2 by omega]
    simp only [countEven, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [hk, show 2 * (k + 2) + 3 - 2 = 2 * (k + 1) + 3 by omega,
      show 2 * (k + 2) + 3 - 4 = 2 * k + 3 by omega]
    norm_num [countOdd]

private theorem gen :
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  let A := mk (fun n => (a n : ℤ))
  change A * _ = _
  rw [show ((1 - X) ^ 2 * (1 + X) ^ 2 : PowerSeries ℤ) =
    1 - C 2 * X ^ 2 + X ^ 4 by simp <;> ring]
  rw [show (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) =
    C 2 * X ^ 1 + C 2 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 - C 3 * X ^ 5 by
    simp <;> ring]
  rw [mul_add, mul_sub, mul_one, ← mul_assoc A]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow,
    coeff_mul_X_pow', coeff_mul_C, coeff_C, A, coeff_mk]
  by_cases hn : 5 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_neg (show n - 1 ≠ 0 by omega), if_neg (show n - 2 ≠ 0 by omega),
      if_neg (show n - 4 ≠ 0 by omega), if_neg (show n - 5 ≠ 0 by omega),
      if_neg (show n ≠ 3 by omega)]
    linarith [recurrence n hn]
  · have h0 : a 0 = 0 := by decide
    have h1 : a 1 = 2 := by decide
    have h2 : a 2 = 2 := by decide
    have h3 : a 3 = 5 := by decide
    have h4 : a 4 = 6 := by decide
    have h5 : a 5 = 5 := by decide
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5]

theorem OMA.solution : type_of% @OMA.S_oeis_a266595_c2.main := by
  refine ⟨?_, recurrence, gen⟩
  intro n hn
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := by
    refine ⟨(n - 2) / 2, ?_⟩
    omega
  · rw [hk, countEven, pow_add, pow_mul]
    norm_num
    ring
  · rw [hk, countOdd, pow_add, pow_mul]
    norm_num
