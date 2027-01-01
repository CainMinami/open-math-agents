import OMAStatements.S_oeis_a266794_c2
open OMA.S_oeis_a266794_c2 PowerSeries Finset

private def oddRow (i : ℤ) : Bool :=
  !decide (i = -3 ∨ i = -1 ∨ i = 0 ∨ i = 1)
private def evenRow (i : ℤ) : Bool :=
  decide (i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 2)

private lemma exterior (n : ℕ) (i : ℤ) (h : i < -(n : ℤ) ∨ n < i) :
    row n i = decide (n % 2 = 1) := by
  induction n generalizing i with
  | zero => simp [row, show i ≠ 0 by omega]
  | succ n ih =>
    rw [row, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    by_cases e : n % 2 = 1
    · simp [e, show (n+1)%2 ≠ 1 by omega, rule]
    · simp [e, show (n+1)%2 = 1 by omega, rule]

private lemma start (i : ℤ) : row 5 i = oddRow i := by
  by_cases h : i < -5 ∨ 5 < i
  · rw [exterior 5 i (by omega)]
    simp [oddRow, show ¬(i = -3 ∨ i = -1 ∨ i = 0 ∨ i = 1) by omega]
  have l : -5 ≤ i := by omega
  have u : i ≤ 5 := by omega
  interval_cases i <;> decide +kernel

private lemma stepRows (i : ℤ) :
    rule (oddRow (i-1)) (oddRow i) (oddRow (i+1)) = evenRow i ∧
    rule (evenRow (i-1)) (evenRow i) (evenRow (i+1)) = oddRow (i+1) := by
  by_cases h : i < -4 ∨ 3 < i
  · have o (j : ℤ) (hj : j < -3 ∨ 2 < j) : oddRow j = true := by
      simp [oddRow, show ¬(j = -3 ∨ j = -1 ∨ j = 0 ∨ j = 1) by omega]
    have e (j : ℤ) (hj : j < -3 ∨ 2 < j) : evenRow j = false := by
      simp [evenRow, show ¬(j = -3 ∨ j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 2) by omega]
    simp only [o (i-1) (by omega), o i (by omega), o (i+1) (by omega),
      e (i-1) (by omega), e i (by omega), e (i+1) (by omega)]
    decide
  have l : -4 ≤ i := by omega
  have u : i ≤ 3 := by omega
  interval_cases i <;> decide

private lemma profiles (k : ℕ) :
    (∀ i, row (5+2*k) i = oddRow (i+k)) ∧
    (∀ i, row (6+2*k) i = evenRow (i+k)) := by
  have next (j : ℕ) (ho : ∀ i, row (5+2*j) i = oddRow (i+j)) (i : ℤ) :
      row (6+2*j) i = evenRow (i+j) := by
    rw [show 6+2*j = 5+2*j+1 by omega, row, ho, ho, ho,
      show i-1+j = i+j-1 by omega, show i+1+j = i+j+1 by omega]
    exact (stepRows _).1
  suffices ho : ∀ i, row (5+2*k) i = oddRow (i+k) from ⟨ho, next k ho⟩
  induction k with
  | zero => simpa using start
  | succ k ih =>
    intro i
    have he := next k ih
    rw [show 5+2*(k+1) = 6+2*k+1 by omega, row, he, he, he,
      show i-1+k = i+k-1 by omega, show i+1+k = i+k+1 by omega,
      show i+↑(k+1) = i+k+1 by omega]
    exact (stepRows _).2

private lemma oddCount (k : ℕ) : a (5+2*k) = 4 := by
  unfold a
  have h : (Icc (-((5+2*k : ℕ) : ℤ)) ((5+2*k : ℕ) : ℤ)).filter
      (fun i => row (5+2*k) i = false) =
      ({-3-(k : ℤ), -1-(k : ℤ), 0-(k : ℤ), 1-(k : ℤ)} : Finset ℤ) := by
    ext i
    simp [(profiles k).1, oddRow]
    omega
  rw [h]
  repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
  rfl

private lemma evenCount (k : ℕ) : a (6+2*k) = 2*((6+2*k : ℕ) : ℤ)-4 := by
  let s := Icc (-((6+2*k : ℕ) : ℤ)) ((6+2*k : ℕ) : ℤ)
  have h : s.filter (fun i => ¬ row (6+2*k) i = false) =
      ({-3-(k : ℤ), -2-(k : ℤ), -1-(k : ℤ), 0-(k : ℤ), 2-(k : ℤ)} : Finset ℤ) := by
    ext i
    simp [s, (profiles k).2, evenRow]
    omega
  have t := card_filter_add_card_filter_not (s := s) (fun i => row (6+2*k) i = false)
  rw [h] at t
  have hc : ({-3-(k : ℤ), -2-(k : ℤ), -1-(k : ℤ), 0-(k : ℤ), 2-(k : ℤ)} : Finset ℤ).card = 5 := by
    repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  rw [hc] at t
  unfold s at t
  rw [Int.card_Icc] at t
  unfold a
  omega

private lemma formula (n : ℕ) (hn : 4 < n) :
    a n = (n : ℤ) + (-1 : ℤ)^n * ((n : ℤ)-4) := by
  by_cases e : n % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 5+2*k := ⟨(n-5)/2, by omega⟩
    rw [oddCount, pow_add, pow_mul]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = 6+2*k := ⟨(n-6)/2, by omega⟩
    rw [evenCount, pow_add, pow_mul]
    norm_num
    ring

private lemma recA (n : ℕ) (hn : 8 < n) :
    a n = 2*a (n-2) - a (n-4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  rw [show k+4-2 = k+2 by omega, show k+4-4 = k by omega,
    formula _ (by omega), formula _ (by omega), formula k (by omega),
    pow_add, pow_add]
  push_cast
  ring

private lemma generatingFunction :
    PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      X * (1 + 3 * X - X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7) := by
  let A := PowerSeries.mk a
  rw [show A * ((1-X)^2*(1+X)^2) = A - A*X^2 - A*X^2 + A*X^4 by ring,
    show (X : PowerSeries ℤ)*(1+3*X-X^3+X^4+X^5-2*X^6+X^7) =
      X^1+X^2+X^2+X^2-X^4+X^5+X^6-X^7-X^7+X^8 by ring]
  ext n
  simp only [A, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : n ≤ 8
  · have h5 : a 5 = 4 := oddCount 0
    have h6 : a 6 = 8 := by have t := evenCount 0; norm_num at t; exact t
    have h7 : a 7 = 4 := oddCount 1
    have h8 : a 8 = 12 := by have t := evenCount 1; norm_num at t; exact t
    interval_cases n <;> norm_num [h5, h6, h7, h8, show a 0 = 0 by decide +kernel,
      show a 1 = 1 by decide +kernel, show a 2 = 3 by decide +kernel,
      show a 3 = 2 by decide +kernel, show a 4 = 5 by decide +kernel]
  · have r := recA n (by omega)
    split_ifs <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266794_c2.main) := by
  intro claim
  have h := claim.2.1 8 (by decide)
  change a (6+2*1) = 2*a (6+2*0) - a 4 at h
  rw [evenCount, evenCount, show a 4 = 5 by decide +kernel] at h
  norm_num at h
