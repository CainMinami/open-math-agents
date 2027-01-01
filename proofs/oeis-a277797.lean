import OMAStatements.S_oeis_a277797

open OMA.S_oeis_a277797 PowerSeries Finset

lemma alive (n : ℕ) : ∀ x y, state n (x,y) ↔ if 2 ∣ n then x=0 ∧ y=0 else ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
  induction n <;> simp [state, rule, nbrs]
  grind

lemma value (n : ℕ) : (a n : ℚ) = if 2 ∣ n then 1 else (10^(n+1)-100)/9 := by
  have s m : ∑ k∈range m, (10:ℚ)^(k+1+1) = (10^(m+1+1)-100)/9 := by
    induction m <;> simp [sum_range_succ] <;> grind
  rw [a, ← sum_range_reflect]
  simp (disch := apply mem_range_succ_iff.mp; assumption) [Nat.cast_sub, Nat.sub_sub_self]
  rcases n with _|n
  · simp [alive]
  · by_cases h : 2 ∣ n+1 <;> simp [alive, h, sum_range_succ', s, show ∀ k : ℕ, (-1:ℤ)+(-1 + -↑k) ≠ 1 by intro; omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a277797.main := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · ext (_|_|_|_|n) <;> simp [value, A, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
  · rintro (_|_|_|_|n) <;> (try qify) <;> simp [value] <;> grind
  · intro n
    rcases Nat.even_or_odd n with h|h <;> simp [value, h.neg_pow] <;> grind
