-- corrects: mo-260813
import Mathlib

/-!
MathOverflow 260813, Problem 1. Negative answer for any fixed subunit
exponent, including the proposed improvements. The primes have no upper
bound in the question. Even after fixing the initial data, every sufficiently
large family of primes fails. The comparison factor C for T is arbitrary.
The strict lower bounds on the multipliers allow natural numbers throughout.
-/
namespace OMA.S_mo_260813_c2

theorem main :
    ∀ (n t k a b T m : ℕ) (τ κ C : ℝ),
    0 < n → 2 ≤ t → k = 2 * (t - 1) → 1 ≤ τ → 1 ≤ C →
    κ = (k * (τ - 1) + 2) / (k * τ + 1) →
    Nat.Coprime a b → a < b → b < 2 * a →
    (n : ℝ) ^ (1 / (2 * (t : ℝ))) < a →
    (n : ℝ) ^ (1 / (2 * (t : ℝ))) < b →
    T.Prime → (n : ℝ) ^ (τ + 1 / k) / C ≤ T →
    (T : ℝ) ≤ C * (n : ℝ) ^ (τ + 1 / k) →
    T < m * a ^ k → m * a ^ k + T < T * a ^ k →
    ∀ c : Fin (k + 1) → ℕ,
    (∀ i, c i = (m * a ^ (k - i.val) * b ^ i.val) % T) →
    (∀ i, 0 < c i ∧ (c i : ℝ) ≤ (T : ℝ) ^ (((k : ℝ) + κ) / (k + 1 : ℝ))) →
    ∀ r ε : ℝ, 0 < r → r < 1 → 0 < ε → r + ε < 1 →
    ∃ N : ℕ, ∀ q : Fin (k + 1) → ℕ, Function.Injective q →
      (∀ j, (q j).Prime ∧ T ^ 4 < q j ∧ N < q j) →
      ¬ ∃ p : Fin (k + 1) → ℕ, ∀ j,
        (∀ i, q j < p j * c i ∧ p j * c i + q j < q j * c i) ∧
        (∀ i, i ≠ j → ((p j * c i % q j : ℕ) : ℝ) ≤ (q j : ℝ) ^ (r + ε)) ∧
        k * (q j : ℝ) ^ (r + ε) + 1 ≤ ((p j * c j % q j : ℕ) : ℝ) ∧
        ((p j * c j % q j : ℕ) : ℝ) ≤ (k + 1 : ℝ) * (q j : ℝ) ^ (r + ε) := by
  sorry

end OMA.S_mo_260813_c2
