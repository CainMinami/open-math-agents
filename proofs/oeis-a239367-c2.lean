import OMAStatements.S_oeis_a239367_c2
open OMA.S_oeis_a239367_c2 PowerSeries

private theorem oddForm (k n : ℕ) :
    27 * b k (2*n+1) = -1 + 4^(n+1) - 12*((n : ℤ)+1) + 36*((n : ℤ)+1)^2 := by
  induction n with
  | zero => norm_num [b]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, b, b]
    rw [show 2*n+1+1+k = (2*n+1+k)+1 by omega, pow_succ (2 : ℤ), pow_succ (4 : ℤ) (n+1)]
    push_cast
    linear_combination 4 * ih

private theorem form (k n : ℕ) :
    27 * a k n = -1 + 4^n - 12*n + 36*(n : ℤ)^2 := by
  cases n with
  | zero => norm_num [a,b]
  | succ n =>
    rw [a, show 2*(n+1)-1 = 2*n+1 by omega]
    push_cast
    exact oddForm k n

private theorem four (k n : ℕ) :
    a k (n+4) - 7*a k (n+3) + 15*a k (n+2) - 13*a k (n+1) + 4*a k n = 0 := by
  have h := form k (n+4)
  have i := form k (n+3)
  have j := form k (n+2)
  have l := form k (n+1)
  simp only [pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h i j l
  suffices 27 * (a k (n+4) - 7*a k (n+3) + 15*a k (n+2) - 13*a k (n+1) + 4*a k n) = 0 by omega
  linear_combination h - 7 * i + 15 * j - 13 * l + 4 * form k n

theorem OMA.solution : type_of% @OMA.S_oeis_a239367_c2.main := by
  constructor
  · intro i hi
    have same (n k : ℕ) : b k (2*n+1) = b 0 (2*n+1) := by
      have := oddForm k n
      have := oddForm 0 n
      omega
    constructor
    · intro h
      by_cases ho : Odd i
      · exact ho
      obtain ⟨n, rfl⟩ : ∃ n, i = 2*n+2 := by
        refine ⟨i/2-1, ?_⟩
        unfold Odd at ho
        push Not at ho
        specialize ho (i/2)
        omega
      specialize h 1
      rw [b, b, same n 1, pow_succ (2 : ℤ) (2*n+1), Nat.add_zero] at h
      have : (0 : ℤ) < 2^(2*n+1) := by positivity
      omega
    · rintro ⟨n, rfl⟩ k
      exact same n k
  intro k
  refine ⟨fun n _ => form k n, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
    rw [show m+5-1 = m+4 by omega, show m+5-2 = m+3 by omega,
      show m+5-3 = m+2 by omega, show m+5-4 = m+1 by omega, Nat.add_sub_cancel]
    have h := four k (m+1)
    simp only [Nat.add_assoc] at h
    norm_num at h ⊢
    linarith only [h, four k m]
  · let A : PowerSeries ℤ := mk (a k)
    rw [show mk (a k) * ((X-1)^3 * (4*X-1)) =
        A - (7:ℕ) • (A * X^1) + (15:ℕ) • (A * X^2) - (13:ℕ) • (A * X^3) +
        (4:ℕ) • (A * X^4) by dsimp [A]; simp only [nsmul_eq_mul]; push_cast; ring,
      show (-X * (7*X^2 + 2*X - 1) : PowerSeries ℤ) =
        X^1 - (2:ℕ) • X^2 - (7:ℕ) • X^3 by simp only [nsmul_eq_mul]; push_cast; ring]
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk]
    simp only [nsmul_eq_mul]
    by_cases hn : n < 4
    · have h0 := form k 0
      have h1 := form k 1
      have h2 := form k 2
      have h3 := form k 3
      norm_num at h0 h1 h2 h3
      interval_cases n <;> norm_num <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    simp only [if_pos (show 1 ≤ m+4 by omega), if_pos (show 2 ≤ m+4 by omega),
      if_pos (show 3 ≤ m+4 by omega), if_pos (show 4 ≤ m+4 by omega),
      if_neg (show m+4 ≠ 1 by omega), if_neg (show m+4 ≠ 2 by omega),
      if_neg (show m+4 ≠ 3 by omega)]
    rw [show m+4-1 = m+3 by omega, show m+4-2 = m+2 by omega,
      show m+4-3 = m+1 by omega, Nat.add_sub_cancel]
    norm_num
    exact four k m
