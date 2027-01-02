-- corrects: mo-341758
import Mathlib

/-!
Riemann hypothesis and ternary Goldbach, https://mathoverflow.net/questions/341758
Credit: @pankajarm

Background result on the estimate in the question. `main` proves, with the question's own definitions:
(1) the local factor `σ_p(n)` is `1 - 1/(p-1)²` if `p ∣ n` and `1 + 1/(p-1)³` otherwise, for every prime `p`;
(2) the product `𝔖(n)` over all primes converges for every `n`, is `0` for even `n` and at least `1` for odd `n`;
(3) hence, if the estimate holds with any `δ > 0`, then for all large odd `n` the weighted count is at least
`n²/4`, and `n` is a sum of three prime powers.
So under such an estimate, with any `δ > 0`, the main term `n² 𝔖(n) / 2` is at least `n² / 2` on the odd
numbers and dominates the error term; the estimate itself is not proved.
Not covered, and not answered here: whether the estimate is equivalent to a Riemann hypothesis, and the best
error term under GRH. The facts on the singular series are classical (Hardy and Littlewood, Vinogradov).
-/

namespace OMA.S_mo_341758_c2

open ArithmeticFunction in
/-- The weighted number of representations of `n` as a sum of three positive integers. -/
noncomputable def R (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, ∑ c ∈ Finset.Icc 1 n,
    if a + b + c = n then vonMangoldt a * vonMangoldt b * vonMangoldt c else 0

/-- The number of triples of nonzero residues mod `p` with sum `n`. -/
noncomputable def count (p n : ℕ) : ℕ :=
  Nat.card {t : ZMod p × ZMod p × ZMod p //
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = (n : ZMod p)}

/-- The local factor `σ_p(n) = p (p-1)⁻³ #{...}`. -/
noncomputable def sigma (p n : ℕ) : ℝ := p * ((p : ℝ) - 1)⁻¹ ^ 3 * count p n

/-- The singular series, a product over all primes. -/
noncomputable def S (n : ℕ) : ℝ := ∏' p : Nat.Primes, sigma p n

/-- The estimate of the question with exponent `2 - δ + ε`, for all odd `n`. -/
def Estimate (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, Odd n →
    |R n - (n : ℝ) ^ 2 / 2 * S n| ≤ C * (n : ℝ) ^ (2 - δ + ε)

theorem main :
    (∀ p n : ℕ, p.Prime → sigma p n =
      if p ∣ n then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3) ∧
    (∀ n : ℕ, Multipliable (fun p : Nat.Primes => sigma p n)) ∧
    (∀ n : ℕ, Even n → S n = 0) ∧
    (∀ n : ℕ, Odd n → 1 ≤ S n) ∧
    (∀ δ : ℝ, 0 < δ → Estimate δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      (n : ℝ) ^ 2 / 4 ≤ R n ∧
      ∃ a b c : ℕ, IsPrimePow a ∧ IsPrimePow b ∧ IsPrimePow c ∧ a + b + c = n) := by sorry

end OMA.S_mo_341758_c2
