import OMAStatements.S_oeis_a277797

open OMA.S_oeis_a277797 PowerSeries Finset

lemma alive (n : ℕ) : ∀ x y, state n (x,y) ↔ if 2 ∣ n then x=0 ∧ y=0 else ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
  induction n <;> simp [state, rule, nbrs]
  grind

lemma value (n : ℕ) : (a n : ℚ) = if 2 ∣ n then 1 else (10^(n+1)-100)/9 := by
  have v : a n = ∑ k ∈ range (n+1), if state n (-(k:ℤ),0) then 10^k else 0 := by
    rw [a, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    simp at hk
    simp [show n - (n - k) = k by omega, Nat.cast_sub (show k ≤ n by omega)]
  have u (k : ℕ) : state n (-(k:ℤ),0) ↔ k = 0 ∧ 2 ∣ n ∨ 1 < k ∧ ¬ 2 ∣ n := by rw [alive]; split <;> omega
  have s m : ∑ k∈range m, (10:ℚ)^(k+1+1) = (10^(m+1+1)-100)/9 := by
    induction m <;> simp [sum_range_succ] <;> grind
  rw [v]
  rcases n with _|n
  · simp [u]
  · by_cases h : 2 ∣ n+1 <;> simp [u, h, sum_range_succ', s] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a277797.main := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|n) <;> simp [value, A, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · rintro (_|_|_|_|n) <;> (try qify) <;> simp [value] <;> grind
  · intro n
    rcases Nat.even_or_odd n with h|h <;> simp [value, h.neg_pow] <;> grind
