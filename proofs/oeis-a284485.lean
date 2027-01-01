import OMAStatements.S_oeis_a284485

open OMA.S_oeis_a284485 PowerSeries Finset

lemma alive (n : ℕ) (hn : 3 ≤ n) :
    ∀ x y, state n (x,y) ↔ if 2 ∣ n then ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∨ x = 0 ∧ y = 0) else ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  have h2 : ∀ x y, state 2 (x,y) ↔ ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h3 : ∀ x y, state 3 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  induction n, hn using Nat.le_induction with
  | base => simpa using h3
  | succ n hn ih =>
    intro x y
    rw [state]
    simp [rule, nbrs]
    grind (splits := 18)

lemma value (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = if 2 ∣ n then 2^n-1 else 2^n + (2^n-2)/2 := by
  have u (k : ℕ) : state n (k,0) ↔ 1 < k ∨ k = 0 ∧ ¬ 2 ∣ n ∨ k = 1 ∧ 2 ∣ n := by
    rw [alive _ hn]; split <;> omega
  have s m : ∑ k∈range m, (2:ℚ)^(m-(k+1)) = 2^m-1 := by
    induction m <;> simp [sum_range_succ'] <;> grind
  rcases n with _|n
  · omega
  · by_cases h : 2 ∣ n+1 <;> simp [a, u, h, sum_range_succ', s] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a284485.main := by
  have v : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 7 := by decide +kernel
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|_|_|n) <;> simp (disch := omega) [A, v, value, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · intro n hn
    rcases Nat.even_or_odd n with h|h <;> simp (disch := omega) [value, h.neg_pow] <;> grind
  · rintro (_|_|_|_|_|_|n) <;> (try qify) <;> simp (disch := omega) [value, v] <;> grind
