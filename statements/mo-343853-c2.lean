-- corrects: mo-343853
import Mathlib

/-!
For surjective generalized norms as in MathOverflow 343853, equivalence means
inducing the same comparisons on rationals. The criterion only tests order
compatibility, growth on natural numbers and addition inside the open unit ball.
Absorption by zero in the semiring follows already from surjectivity and
multiplicativity. The rational norms on the right have their usual real order.
-/
namespace OMA.S_mo_343853_c2

def SameOrder {Λ : Type} [LinearOrder Λ] (ν : ℚ → Λ) (f : ℚ → ℚ) : Prop :=
  ∀ x y, ν x < ν y ↔ f x < f y

def Criterion {Λ : Type} [CommSemiring Λ] [LinearOrder Λ] (ν : ℚ → Λ) : Prop :=
  (∀ x : ℚ, x ≠ 0 → 0 < ν x) ∧
  (∀ x y z : ℚ, z ≠ 0 → ν x < ν y → ν (x * z) < ν (y * z)) ∧
  (∃ n : ℕ, n ≠ 0 ∧ ν n ≠ 1) ∧
  (StrictMono (fun n : ℕ => ν n) ∨
    ((∀ n : ℕ, ν n ≤ 1) ∧ ∀ x y : ℚ, ν x < 1 → ν y < 1 → ν (x + y) < 1))

theorem main : ∀ (Λ : Type) [CommSemiring Λ] [LinearOrder Λ]
    (ν : ℚ →*₀ Λ), Function.Surjective ν →
    (∀ x y, ν (x + y) ≤ ν x + ν y) → (∀ x, ν x = 0 → x = 0) →
    (Criterion ν ↔ SameOrder ν (fun x => |x|) ∨
      ∃ p : ℕ, p.Prime ∧ SameOrder ν (padicNorm p)) := by
  sorry

end OMA.S_mo_343853_c2
