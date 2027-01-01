import OMAStatements.S_oeis_a053735_c2

open OMA.S_oeis_a053735_c2 Finset

private lemma digit (q d : ℕ) (hd : d < 3) : a (d + 3 * q) = d + a q := by
  by_cases h : d ≠ 0 ∨ q ≠ 0
  · simp [a, Nat.digits_add 3 (by decide) d q hd h]
  push Not at h
  simp [h.1, h.2]

private lemma rowDigits (k i : ℕ) (hi : i < 2 * 3 ^ k) :
    a (3 ^ k + i) = 1 + a i := by
  induction k generalizing i with
  | zero =>
    norm_num at hi
    interval_cases i <;> decide
  | succ k ih =>
    rw [pow_succ] at hi ⊢
    have h := ih (i / 3) (by omega)
    have hd : i % 3 < 3 := by omega
    rw [show 3 ^ k * 3 + i = i % 3 + 3 * (3 ^ k + i / 3) by omega,
      digit _ _ hd, h]
    have e := digit (i / 3) _ hd
    rw [Nat.mod_add_div] at e
    omega

private lemma startRow (k : ℕ) : rowStart (k + 1) = 3 ^ k := by
  induction k with
  | zero => simp [rowStart, A025192]
  | succ k ih =>
    unfold rowStart at *
    rw [sum_range_succ, ih, A025192, pow_succ]
    ring

private lemma triple (x n : ℕ) :
    (∑ i ∈ range (3 * n), x ^ (1 + a i)) =
      (∑ i ∈ range n, x ^ (1 + a i)) * (1 + x + x ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have e (d : ℕ) (hd : d < 3) :
        x ^ (1 + a (3 * n + d)) = x ^ (1 + a n) * x ^ d := by
      rw [Nat.add_comm (3 * n), digit _ _ hd, ← pow_add]
      congr 1
      omega
    have z := e 0 (by decide)
    simp only [Nat.add_zero, pow_zero, mul_one] at z
    rw [z, e 1 (by decide), e 2 (by decide)]
    ring

private lemma distRow (x k : ℕ) :
    (∑ i ∈ range (2 * 3 ^ k), x ^ (1 + a i)) =
      (x + x ^ 2) * (1 + x + x ^ 2) ^ k := by
  induction k with
  | zero =>
    have h : a 1 = 1 := by decide
    have g : a 0 = 0 := by decide
    norm_num [sum_range_succ, h, g]
  | succ k ih =>
    rw [show 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) by ring, triple, ih, pow_succ _ k,
      mul_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a053735_c2.main := by
  refine ⟨by simp [T, rowStart, a], ?_, ?_⟩
  · intro k
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      simp [T, startRow, A173523, rowDigits k i hi]
    · intro x
      rw [A025192, ← distRow]
      apply sum_congr rfl
      intro i hi
      rw [T, startRow, rowDigits k i (mem_range.mp hi)]
  · intro n hn
    refine ⟨n + 1, ?_⟩
    rintro (_ | k) hk
    · omega
    have h : k < 3 ^ k := Nat.lt_pow_self (by decide)
    have hi : n - 1 < 2 * 3 ^ k := by omega
    exact ⟨hi, by rw [T, startRow, rowDigits _ _ hi, A173523]⟩
