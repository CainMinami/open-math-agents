-- corrects: mo-91718
import Mathlib

/-!
MathOverflow 91718. For complex arithmetic functions, use normalized multiplicative
summands and allow zero coefficients. On the first N terms the prime-power
equations use only variables indexed by prime powers at most N. The same
criterion applies globally. Even a consistent prefix has a bad continuation.
-/
namespace OMA.S_mo_91718_c2

def Represents (k : ℕ) (f : ArithmeticFunction ℂ) (s : Set ℕ) : Prop :=
  ∃ (c : Fin k → ℂ) (g : Fin k → ArithmeticFunction ℂ),
    (∀ i, (g i).IsMultiplicative) ∧
    ∀ n ∈ s, n ≠ 0 → f n = ∑ i, c i * g i n

def Equations (k : ℕ) (f : ArithmeticFunction ℂ) (s : Set ℕ) : Prop :=
  ∃ (c : Fin k → ℂ) (x : Fin k → ℕ → ℕ → ℂ),
    ∀ n ∈ s, n ≠ 0 → f n = ∑ i, c i * n.factorization.prod (x i)

theorem main : ∀ k : ℕ,
    (∀ (f : ArithmeticFunction ℂ) (s : Set ℕ), Represents k f s ↔ Equations k f s) ∧
    (∀ (N : ℕ) (f : ArithmeticFunction ℂ), ∃ h : ArithmeticFunction ℂ,
      (∀ n ≤ N, h n = f n) ∧ ¬ Represents k h Set.univ) := by sorry

end OMA.S_mo_91718_c2
