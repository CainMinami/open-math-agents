import OMAStatements.S_oeis_a152483
import Mathlib

-- Reduction oeis-a152483.R2
-- Credit: @TheBeems
-- The bounded subtraction check follows the finite direction of R1 by RicoMinovo.

namespace OMA.R_oeis_a152483_R2

open OMA.S_oeis_a152483
open scoped BigOperators

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
lemma excluded {n : ℕ}
    (hn : n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62} : Set ℕ)) :
    0 < n ∧ Even n ∧ ¬ ∃ a b : ℕ, IsOddSemiprime a ∧ IsOddSemiprime b ∧ n = a + b := by
  have check : ∀ a : ℕ, a ≤ n → ¬ (IsOddSemiprime a ∧ IsOddSemiprime (n-a)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro a ha
      interval_cases a <;> unfold IsOddSemiprime <;> decide +kernel
  have hne : ¬ ∃ a b : ℕ, IsOddSemiprime a ∧ IsOddSemiprime b ∧ n = a + b := by
    rintro ⟨a, b, ha, hb, he⟩
    exact check a (by omega) ⟨ha, by rwa [show n-a = b by omega]⟩
  refine ⟨?_, ?_, hne⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn <;>
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- Generic finite Fourier cancellation on an odd subset of the open interval.
With no pair summing to n, no pair sum is divisible by n. The full character
sum vanishes, while the modes zero and n/2 each contribute the squared size. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a ∧ a < n ∧ Odd a) →
    (∀ a ∈ A, ∀ b ∈ A, a + b ≠ n) →
    (∑ t ∈ ((Finset.range n).erase 0).erase (n / 2),
      ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * (a + (b : ℝ)) / n)) =
      -2 * (A.card : ℝ)^2

/- A quantitative one-sided bound for the nontrivial modes. The threshold
retains one quarter of the two principal modes. It is a signed sum, not an
absolute-value estimate. The summands need not have a fixed small factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    n ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62} : Set ℕ) →
    ∀ A : Finset ℕ, (∀ a, a ∈ A ↔ 0 < a ∧ a < n ∧ IsOddSemiprime a) →
    -(3/2 : ℝ) * (A.card : ℝ)^2 <
      ∑ t ∈ ((Finset.range n).erase 0).erase (n / 2),
        ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * (a + (b : ℝ)) / n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152483.main := by
  classical
  intro h₁ h₂
  apply Set.ext
  intro n
  constructor
  · rintro ⟨hn, he, hno⟩
    by_contra hbad
    let A := (Finset.range n).filter (fun a => 0 < a ∧ IsOddSemiprime a)
    have mem : ∀ a, a ∈ A ↔ 0 < a ∧ a < n ∧ IsOddSemiprime a := by
      intro a
      simp only [A, Finset.mem_filter, Finset.mem_range]
      tauto
    have hz := h₁ n hn he A (fun a ha =>
      ⟨((mem a).mp ha).1, ((mem a).mp ha).2.1, ((mem a).mp ha).2.2.1⟩)
      (fun a ha b hb hab =>
        hno ⟨a, b, ((mem a).mp ha).2.2, ((mem b).mp hb).2.2, hab.symm⟩)
    have hl := h₂ n hn he hbad A mem
    rw [hz] at hl
    linarith [sq_nonneg (A.card : ℝ)]
  · exact fun h => excluded h

end OMA.R_oeis_a152483_R2
