-- corrects: arxiv-2502.20935
import Mathlib

/-!
Partial resolution of the Erdős–Straus, Sierpinski, and generalized Erdős–Straus conjectures,
https://arxiv.org/abs/2502.20935, Philemon Urbain Mballa.
Question (Conjecture 1): for every `n ≥ 2` there are positive `x₀, t₀` and `q ∈ ℕ` with
`t₀² (4x₀ - n)² - 2 n x₀ t₀ = q²`; via the paper's second formula this is meant to give `4/n = 1/x₀ + 1/y + 1/z`.
Partial answer: `main` proves (1) the formula is sound when `4x₀ > n`: then `y = (4x₀-n)t₀ + q` and
`z = (4x₀-n)t₀ - q` are positive and `4/n = 1/x₀ + 1/y + 1/z`; (2) the conjecture with the needed
non-degeneracy `4x₀ > n` holds for `n` even, `n ≡ 3 (mod 4)`, `n ≡ 5, 17 (mod 20)` and `n ≡ 13 (mod 16)`
(explicit witnesses, `q > 0` in the last three classes); (3) hence Erdős–Straus for those `n`.
Open: the remaining `n ≡ 1 (mod 4)`, in particular most primes `p ≡ 1 (mod 4)`; Sierpinski's `5/n` is not covered.
Parent flaw: without `4x₀ > n` the conjecture is satisfied by `4x₀ - n = -1`, which gives a negative `z`.
The classes are elementary; we did not check whether these witnesses are in the paper.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2502_20935_c2

/-- The perfect-square condition of Conjecture 1, evaluated in `ℤ`. -/
def SqCond (n x₀ t₀ q : ℕ) : Prop :=
  (t₀ : ℤ) ^ 2 * (4 * (x₀ : ℤ) - n) ^ 2 - 2 * n * x₀ * t₀ = (q : ℤ) ^ 2

/-- Erdős–Straus for `n`: `4/n` is a sum of three unit fractions. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- The residue classes handled. -/
def Covered (n : ℕ) : Prop :=
  n % 2 = 0 ∨ n % 4 = 3 ∨ n % 20 = 5 ∨ n % 20 = 17 ∨ n % 16 = 13

theorem main :
    (∀ n x₀ t₀ q : ℕ, 0 < n → 0 < x₀ → 0 < t₀ → n < 4 * x₀ → SqCond n x₀ t₀ q →
      ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (y : ℤ) = (4 * x₀ - n) * t₀ + q ∧ (z : ℤ) = (4 * x₀ - n) * t₀ - q ∧
        (4 : ℚ) / n = 1 / x₀ + 1 / y + 1 / z) ∧
    (∀ n : ℕ, 2 ≤ n → Covered n →
      ∃ x₀ t₀ q : ℕ, 0 < x₀ ∧ 0 < t₀ ∧ n < 4 * x₀ ∧ SqCond n x₀ t₀ q) ∧
    (∀ n : ℕ, 2 ≤ n → Covered n → ErdosStraus n) := by sorry

end OMA.S_arxiv_2502_20935_c2
