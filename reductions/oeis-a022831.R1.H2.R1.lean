import OMAReductions.R_oeis_a022831_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A022831 (conjecture of Thomas Ordowski)
-- The parent reduction by @adavidzh separates negative values.
-- Here we need control of small values only just before two additions.

namespace OMA.R_oeis_a022831_R1_H2_R1

open OMA.S_oeis_a022831

/-- Except at a double addition, one or two steps give a strictly
smaller nonnegative value. In the second case the drop is a prime gap. -/
def H1 : Prop :=
  let p : ℕ → ℤ := fun n => Nat.nth Nat.Prime n
  ∀ n : ℕ, 0 ≤ a n →
    (a n ≤ p n ∧ a n + p n ≤ p (n+1)) ∨
    (0 ≤ a (n+1) ∧ a (n+1) < a n) ∨ (0 ≤ a (n+2) ∧ a (n+2) < a n)

/-- A descent principle for a sequence with a distinguished set of indices. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℤ) (R : ℕ → Prop),
    (∀ n : ℕ, 0 ≤ u n → R n ∨
      (0 ≤ u (n+1) ∧ u (n+1) < u n) ∨ (0 ≤ u (n+2) ∧ u (n+2) < u n)) →
    ∀ n : ℕ, 0 ≤ u n → ∃ j ≥ n, R j ∧ 0 ≤ u j ∧ u j ≤ u n

/-- The remaining number-theoretic estimate, restricted to double additions. -/
def H3 : Prop :=
  let p : ℕ → ℤ := fun n => Nat.nth Nat.Prime n
  ∀ B : ℤ, {n : ℕ | (a n ≤ p n ∧ a n + p n ≤ p (n+1)) ∧
    0 ≤ a n ∧ a n ≤ B}.Finite

theorem main : H1 → H2 → H3 → OMA.R_oeis_a022831_R1.H2 := by
  intro step descent rare m hm
  let p : ℕ → ℤ := fun n => Nat.nth Nat.Prime n
  let R := fun n : ℕ => a n ≤ p n ∧ a n + p n ≤ p (n+1)
  obtain ⟨N, bound⟩ := (rare m).bddAbove
  refine (Set.finite_Iic N).subset ?_
  intro n hn
  change a n = m at hn
  obtain ⟨j, hj, hit, lo, hi⟩ := descent a R step n (by rw [hn]; exact le_of_not_gt hm)
  exact hj.trans (bound (show R j ∧ 0 ≤ a j ∧ a j ≤ m from ⟨hit, lo, hi.trans hn.le⟩))

end OMA.R_oeis_a022831_R1_H2_R1
