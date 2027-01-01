-- corrects: mo-301315
import Mathlib

/-!
MathOverflow 301315 asks how inserting the displayed divisor weight changes
the oscillation estimate. We ask whether the same uniform bound survives.
Natural cutoffs suffice since the sums use positive integer indices.
-/
namespace OMA.S_mo_301315_c2

noncomputable def psi (m n : ℕ) : ℂ :=
  (∑ d ∈ m.divisors, (jacobiSym n d : ℂ)) / 2 ^ m.primeFactors.card

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∀ a b : ℕ → ℂ, (∀ n ≥ 1, ‖a n‖ ≤ 1) → (∀ m ≥ 1, ‖b m‖ ≤ 1) →
    ‖∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 M,
      a n * b m * psi m n * (jacobiSym m n : ℂ)‖ ≤
    C * M * N * ((N : ℝ) ^ (-1/2 + ε) + (M : ℝ) ^ (-1/2 + ε)) := by sorry

end OMA.S_mo_301315_c2
