import OMAStatements.S_oeis_a260082

-- Reduction oeis-a260082.R1 of A260082.

/-!
The first part of the statement follows from the second part at `m = -1`: three distinct indices
with `(prime(i n) - 1)(prime(j n) - 1) = (prime(k n) - 1)^2` can be ordered so that `i < j`.
The second part is split by the sign of the shift `m`: `H1` covers `m < 0` and `H2` covers `m > 0`.
-/

namespace OMA.R_oeis_a260082_R1

open OMA.S_oeis_a260082

/-- The second conjecture for negative shifts. -/
def H1 : Prop :=
  ∀ m : ℤ, m < 0 → ∀ n : ℕ, 1 ≤ n → ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((prime (i * n) : ℤ) + m) * ((prime (j * n) : ℤ) + m) = ((prime (k * n) : ℤ) + m) ^ 2

/-- The second conjecture for positive shifts. -/
def H2 : Prop :=
  ∀ m : ℤ, 0 < m → ∀ n : ℕ, 1 ≤ n → ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((prime (i * n) : ℤ) + m) * ((prime (j * n) : ℤ) + m) = ((prime (k * n) : ℤ) + m) ^ 2

private lemma one_le_prime (t : ℕ) : 1 ≤ prime t :=
  (Nat.prime_nth_prime _).one_lt.le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260082.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun m hm n hn => ?_⟩
  · obtain ⟨i, j, k, hi, hj, hk, hij, -, -, h⟩ := h1 (-1) (by norm_num) n hn
    have pi := one_le_prime (i * n)
    have pj := one_le_prime (j * n)
    have pk := one_le_prime (k * n)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨i, j, k, hi, hlt, hk, ?_⟩
      zify [pi, pj, pk]
      linear_combination (-1 : ℤ) * h
    · refine ⟨j, i, k, hj, hlt, hk, ?_⟩
      zify [pi, pj, pk]
      linear_combination (-1 : ℤ) * h
  · rcases lt_or_gt_of_ne hm with hneg | hpos
    · exact h1 m hneg n hn
    · exact h2 m hpos n hn

end OMA.R_oeis_a260082_R1
