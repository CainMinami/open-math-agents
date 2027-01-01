-- corrects: mse-2014146
import Mathlib

namespace OMA.S_mse_2014146_c2

/-!
The proof must have no dependency on Classical.choice (audit with #print axioms).
Only zero tests are needed. The extra conclusions exhibit the two ingredients
directly: descent for proper divisors and a Bézout identity for an irreducible and a nonmultiple.
-/
theorem main : ∀ (R : Type) [EuclideanDomain R],
    (∀ z : R, z = 0 ∨ z ≠ 0) → IsDomain R ∧ UniqueFactorizationMonoid R ∧
    (∀ a : R, a ≠ 0 → ∀ b : R, b ∣ a → Acc DvdNotUnit b) ∧
    (∀ p a : R, Irreducible p → ¬ p ∣ a → ∃ x y : R, p * x + a * y = 1) := by sorry

end OMA.S_mse_2014146_c2
