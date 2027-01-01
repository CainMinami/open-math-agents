import OMAStatements.S_oeis_a283650
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a283650.lean (via LTS Wiki)
open OMA.S_oeis_a283650 PowerSeries Finset

lemma alive (n : ℕ) (hn : 3 ≤ n) :
    ∀ x y, state n (x,y) ↔ if 2 ∣ n then x < -1 ∨ x > 1 ∨ y < -1 ∨ y > 1 else x < -1 ∨ x > 1 ∨ y < -1 ∨ y > 1 ∨ x = 0 ∧ y = 0 := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  have h2 : ∀ x y, state 2 (x,y) ↔ ¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h3 : ∀ x y, state 3 (x,y) ↔ x < -1 ∨ x > 1 ∨ y < -1 ∨ y > 1 ∨ x = 0 ∧ y = 0 := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  induction n, hn using Nat.le_induction with
  | base => simpa using h3
  | succ n hn ih =>
    intro x y
    rw [state]
    simp [rule, nbrs]
    grind (splits := 18)

lemma value (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = if 2 ∣ n then 2^(n+1)-4 else 2^(n+1)-3 := by
  have v : a n = ∑ k ∈ range (n+1), if state n (-(k:ℤ),0) then 2^k else 0 := by
    rw [a, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    simp at hk
    simp [show n - (n - k) = k by omega, Nat.cast_sub (show k ≤ n by omega)]
  have u (k : ℕ) : state n (-(k:ℤ),0) ↔ k = 0 ∧ ¬ 2 ∣ n ∨ 1 < k := by
    rw [alive _ hn]; split <;> omega
  have s m : ∑ k∈range m, (2:ℚ)^(k+1+1) = 2^(m+1+1)-4 := by
    induction m <;> simp [sum_range_succ] <;> grind
  rw [v]
  rcases n with _|n
  · omega
  · by_cases h : 2 ∣ n+1 <;> simp [u, h, sum_range_succ', s] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a283650.main := by
  have v : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 7 := by decide +kernel
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|_|_|n) <;> simp (disch := omega) [A, v, value, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · intro n hn hp
    simp (disch := omega) [value]
    grind
  · intro n hn hp
    simp (disch := omega) [value]
    grind
  · rintro (_|_|_|_|_|_|n) <;> (try qify) <;> simp (disch := omega) [value, v] <;> grind
