-- corrects: mo-81667
import Mathlib

/-!
# Jacobi's four-square theorem, its Lambert series, and modular-invariant values

Source: https://mathoverflow.net/questions/81667 (question body and comments by
François and the asker; score 11, 0 answers, 4 comments).

Parent issue: `statements/mo-81667.lean` (PR #132262 by `@vince-gonzalez`; proof PR #223059 by
`@Matthew-Eucaristo`; flagged `2026-12-13`, referencing PR #179251) states only
Lagrange's four-square theorem (`∀ n, ∃ a b c d : ℕ, a^2 + b^2 + c^2 + d^2 = n`),
omitting Jacobi's exact formula for `r₄(n)`, the generating-function identity, and the
observations discussed in the post and comments.

What is stated here (in `theorem main`):
1. Parent statement verbatim: `∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n`.
2. Exact membership characterization of the finite set `r4Set n` of all integer quadruples
   `(a, b, c, d) ∈ ℤ⁴` with `a² + b² + c² + d² = n`, defining `r4 n := (r4Set n).card`.
3. Jacobi's four-square theorem: for every `n ≥ 1`,
   `r4 n = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d`.
4. The formal power series identity in `PowerSeries ℤ`:
   - `∀ m ≥ 1, (1 + (-1)^m * X^m)^2 * lambertTerm m = X^m`;
   - `PowerSeries.mk (fun n => (r4 n : ℤ)) = theta3 ^ 4`;
   - `theta3 ^ 4 = 1 + 8 * lambertSum` (where `lambertSum` has `n`-th coefficient
     `∑ m ∈ n.divisors, (lambertTerm m).coeff n`, the exact formal sum of
     `q^m / (1 + (-1)^m q^m)^2`).
5. Concrete observations from the question and comments:
   - `r4 100 = 744` and `∀ ℓ ≥ 1, r4 (2 ^ ℓ * 25) = 744` (the constant term `c₀ = 744` of `J(q)`);
   - `∀ n ≥ 1, 8 ∣ r4 n` and `¬ ∃ n ≥ 1, r4 n = 196884` (`c₁ = 196884`);
   - `∀ ℓ : ℕ, r4 (2 ^ ℓ * 1212642294) = 20245856256` (`c₄ = 20245856256`).

Note: the asker's comment writes `r₄(n) = σ(n) - 4 σ(n/4)`, omitting the factor of `8`;
the exact formula `8 * (σ(n) - 4 σ(n/4)) = 8 * ∑_{d | n, 4 ∤ d} d` is stated here.
Not covered: the open question of whether infinitely many coefficients `c_m` of `J(q)` equal
some `r₄(n)` (nor the general question about pairs of modular forms of different weights).

Credit: @vince-gonzalez, @yhay81
-/

namespace OMA.S_mo_81667_c2

/-- The finite set of all integer quadruples `(a, b, c, d)` with `a² + b² + c² + d² = n`. -/
noncomputable def r4Set (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let R : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (R ×ˢ R ×ˢ R ×ˢ R).filter fun q =>
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = (n : ℤ)

/-- Number of ordered representations of `n` as a sum of four integer squares. -/
noncomputable def r4 (n : ℕ) : ℕ := (r4Set n).card

/-- The theta series `∑_{k ∈ ℤ} q^(k²)` in `PowerSeries ℤ`. -/
def theta3 : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else if Nat.sqrt n * Nat.sqrt n = n then 2 else 0

/-- The `m`-th Lambert term `q^m / (1 + (-1)^m q^m)²` in `PowerSeries ℤ`. -/
def lambertTerm (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if m ∣ n ∧ 0 < n then (-1 : ℤ) ^ ((m + 1) * (n / m - 1)) * (n / m : ℤ) else 0

/-- The formal sum `∑_{m ≥ 1} q^m / (1 + (-1)^m q^m)²` in `PowerSeries ℤ`. -/
noncomputable def lambertSum : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ n.divisors, PowerSeries.coeff n (lambertTerm m)

open PowerSeries in
theorem main :
    (∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) ∧
    (∀ n : ℕ, ∀ a b c d : ℤ,
      (a, b, c, d) ∈ r4Set n ↔ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → r4 n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d) ∧
    (∀ m : ℕ, 1 ≤ m → (1 + (-1 : PowerSeries ℤ) ^ m * X ^ m) ^ 2 * lambertTerm m = X ^ m) ∧
    mk (fun n => (r4 n : ℤ)) = theta3 ^ 4 ∧
    theta3 ^ 4 = 1 + 8 * lambertSum ∧
    r4 100 = 744 ∧
    (∀ l : ℕ, 1 ≤ l → r4 (2 ^ l * 25) = 744) ∧
    (∀ n : ℕ, 1 ≤ n → 8 ∣ r4 n) ∧
    (¬ ∃ n : ℕ, 1 ≤ n ∧ r4 n = 196884) ∧
    (∀ l : ℕ, r4 (2 ^ l * 1212642294) = 20245856256) := by
  sorry

end OMA.S_mo_81667_c2
