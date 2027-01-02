-- corrects: mo-267889
import Mathlib

/-!
# Exact expectations for the difference of two dependent random subsets

Source: https://mathoverflow.net/questions/267889
Credit: @LDJAI, @yhay81

The parent statement `mo-267889` stated only the proposed identity
`expectDiff n m = expectB n m * (1 - expectA n m / n)` (refuted in one line at `n = m = 2`),
without stating the exact formulas for `expectA`, `expectB`, and `expectDiff` asked by the source.
This statement states the exact closed-form formulas for `expectA n m`, `expectB n m`, and
`expectDiff n m` for all `n ≥ 2` and `m : ℕ`, together with the failure of the proposed identity
at `n = 2, m = 2`.

Not covered: asymptotic behavior as `n, m → ∞`.
-/

open Finset BigOperators
namespace OMA.S_mo_267889_c2

/-- Distinct values seen in `k` independent uniform samples from `Fin n`. -/
def sample {n k : ℕ} (f : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image f

/-- Exact mean of a rational-valued statistic of a uniformly chosen word. -/
def mean {n k : ℕ} (g : (Fin k → Fin n) → ℚ) : ℚ :=
  (∑ f : Fin k → Fin n, g f) / (n : ℚ) ^ k

/-- Expected size of the first sample. -/
def expectA (n m : ℕ) : ℚ := mean fun f : Fin m → Fin n => (sample f).card

/-- Expected size of the second sample, conditional on the first sample's distinct count. -/
def expectB (n m : ℕ) : ℚ :=
  mean fun f : Fin m → Fin n =>
    mean fun g : Fin (sample f).card → Fin n => (sample g).card

/-- Expected number of new distinct values in the second sample. -/
def expectDiff (n m : ℕ) : ℚ :=
  mean fun f : Fin m → Fin n =>
    mean fun g : Fin (sample f).card → Fin n => ((sample g) \ (sample f)).card

/-- Exact closed-form formulas for `expectA`, `expectB`, and `expectDiff` for all `n ≥ 2`,
together with the failure of the proposed product identity. -/
theorem main :
    (∀ n m : ℕ, 2 ≤ n →
      expectA n m = (n : ℚ) * (1 - ((n - 1 : ℚ) / (n : ℚ)) ^ m) ∧
      expectB n m = (n : ℚ) - (1 / (n : ℚ) ^ (n - 1)) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℚ) * ((n - 1 : ℚ) ^ (n - j)) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m ∧
      expectDiff n m = (n : ℚ) * ((n - 1 : ℚ) / (n : ℚ)) ^ m - (1 / (n : ℚ) ^ (n - 1)) *
        ∑ j ∈ Finset.range (n + 1),
          (j : ℚ) * (Nat.choose n j : ℚ) * ((n - 1 : ℚ) ^ (n - j)) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m) ∧
    expectDiff 2 2 ≠ expectB 2 2 * (1 - expectA 2 2 / 2) := by
  sorry

end OMA.S_mo_267889_c2
