import OMAStatements.S_oeis_a284352

open OMA.S_oeis_a284352 PowerSeries Finset

lemma alive (n : ℕ) (hn : 1 ≤ n) :
    ∀ x y, state n (x,y) ↔ if 2 ∣ n then ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) else ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  induction n, hn using Nat.le_induction with
  | base => simpa using h1
  | succ n hn ih =>
    intro x y
    rw [state]
    simp [rule, nbrs]
    grind (splits := 18)

lemma value (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = if 2 ∣ n then (10^(n+1)-1)/9 else 10^n + (10^n-10)/90 := by
  have u (k : ℕ) : state n (k,0) ↔ k ≠ 1 ∨ 2 ∣ n := by
    rw [alive _ hn]; split <;> omega
  have s m : ∑ k∈range m, (10:ℚ)^(m-(k+1)) = (10^m-1)/9 := by
    induction m <;> simp [sum_range_succ'] <;> grind
  rcases n with _|n
  · omega
  · by_cases h : 2 ∣ n+1 <;> simp [a, u, h, sum_range_succ', s] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a284352.main := by
  have v : a 0 = 1 := by decide +kernel
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|n) <;> simp (disch := omega) [A, v, value, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · intro n
    rcases n with _|n
    · norm_num [v]
    rcases Nat.even_or_odd (n+1) with h|h <;> simp (disch := omega) [value, h.neg_pow] <;> grind
  · rintro (_|_|_|_|n) <;> (try qify) <;> simp (disch := omega) [value, v] <;> grind
