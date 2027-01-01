import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1

/-
# The very small case u <= 75

If `u^2 + d^p = 2^(p*t)` and `d + a^2 = 2^t`, then `u^2 + d^p = (d + a^2)^p`.
The binomial theorem keeps the terms `d^p` and `p*d^(p-1)*a^2` of the expansion, so
`u^2 >= p*d^(p-1)*a^2 >= 37 * 7^36 > 75^2 >= u^2`.  Contradiction.
-/

private lemma binom_two_terms (d x p : ℕ) (hp : 2 ≤ p) :
    d ^ p + p * d ^ (p - 1) * x ≤ (d + x) ^ p := by
  rw [add_pow]
  have hsub : ({p, p - 1} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => d ^ k * x ^ (p - k) * p.choose k) (fun i _ _ => Nat.zero_le _)
  refine le_trans ?_ hle
  rw [Finset.sum_pair (show p ≠ p - 1 by omega)]
  have fp : d ^ p * x ^ (p - p) * p.choose p = d ^ p := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one]
  have fq : d ^ (p - 1) * x ^ (p - (p - 1)) * p.choose (p - 1) = p * d ^ (p - 1) * x := by
    have h1 : p - (p - 1) = 1 := by omega
    have h2 : p.choose (p - 1) = p := by
      rw [← Nat.choose_symm (by omega : p - 1 ≤ p), h1, Nat.choose_one_right]
    rw [h1, pow_one, h2]
    ring
  rw [fp, fq]

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro u d p t a hhi _ _ hd7 _ _ hp37 _ _ hapos _ _ hsum _ _ _ _ _ _ _ _ _ _ heq
  have h1 : (2 ^ t) ^ p = 2 ^ (p * t) := by
    rw [← pow_mul, mul_comm]
  have h2 : u ^ 2 + d ^ p = (d + a ^ 2) ^ p := by
    rw [heq, ← h1, hsum]
  have hb := binom_two_terms d (a ^ 2) p (by omega)
  have hsq : p * d ^ (p - 1) * a ^ 2 ≤ u ^ 2 := by omega
  have ha1 : 1 ≤ a ^ 2 := by nlinarith
  have hlow : 37 * 7 ^ 36 ≤ p * d ^ (p - 1) * a ^ 2 := by
    have hd1 : 7 ^ 36 ≤ d ^ (p - 1) := by
      have h1 : 7 ^ 36 ≤ 7 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
      have h2 : 7 ^ (p - 1) ≤ d ^ (p - 1) := Nat.pow_le_pow_left hd7 (p - 1)
      exact h1.trans h2
    have hmul : 37 * 7 ^ 36 ≤ p * d ^ (p - 1) := Nat.mul_le_mul hp37 hd1
    have hstep : p * d ^ (p - 1) * 1 ≤ p * d ^ (p - 1) * a ^ 2 :=
      Nat.mul_le_mul_left _ ha1
    rw [mul_one] at hstep
    exact hmul.trans hstep
  have hu2 : 37 * 7 ^ 36 ≤ u ^ 2 := hlow.trans hsq
  have hle : u ^ 2 ≤ 75 ^ 2 := Nat.pow_le_pow_left hhi 2
  norm_num at hu2 hle
  omega
