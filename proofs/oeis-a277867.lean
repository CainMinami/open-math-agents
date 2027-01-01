import OMAStatements.S_oeis_a277867

open OMA.S_oeis_a277867 PowerSeries Finset

lemma alive (n : ℕ) : ∀ x y, state n (x,y) ↔ if 2 ∣ n then x=0 ∧ y=0 else ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
  induction n <;> simp [state, rule, nbrs]
  grind

lemma value (n : ℕ) : (a n : ℚ) = if 2 ∣ n then 2^n else 2^n + (2^n-2)/2 := by
  have u (k : ℕ) : state n (k,0) ↔ k = 0 ∨ 1 < k ∧ ¬ 2 ∣ n := by rw [alive]; split <;> omega
  have s m : ∑ k∈range m, (2:ℚ)^(m-(k+1)) = 2^m-1 := by
    induction m <;> simp [sum_range_succ'] <;> grind
  rcases n with _|n
  · simp [a, u]
  · by_cases h : 2 ∣ n+1 <;> simp [a, u, h, sum_range_succ', s]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a277867.main := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|n) <;> simp [value, A, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · intro n
    rcases Nat.even_or_odd n with h|h <;> simp [value, h.neg_pow] <;> grind
