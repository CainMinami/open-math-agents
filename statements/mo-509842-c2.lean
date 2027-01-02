-- corrects: mo-509842
import Mathlib

/-!
MathOverflow 509842. Write the rational polynomial as P / D.
The sums of squared fibre sizes count ordered collisions modulo D.
For M ≤ D and at most K occurrences of each value of P modulo D on [0,N),
the estimate gives |S| ≤ √(D M K N), saving whenever M N > D K.
For example P(X) = X and M,N ≤ D allow K = 1.
-/
namespace OMA.S_mo_509842_c2
open Finset

theorem main : ∀ (P : Polynomial ℤ) (D M N : ℕ) [NeZero D],
    let A := fun r : ZMod D => (((range M).filter fun m : ℕ => (m : ZMod D) = r).card : ℝ)
    let B := fun r : ZMod D =>
      (((range N).filter fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ZMod D) = r).card : ℝ)
    ‖∑ m ∈ range M, ∑ n ∈ range N, Complex.exp
      (2 * Real.pi * Complex.I * ((m : ℂ) * ((P.eval (n : ℤ) : ℤ) : ℂ)) / (D : ℂ))‖ ^ 2 ≤
      (∑ r, A r ^ 2) * ((D : ℝ) * ∑ r, B r ^ 2) := by sorry
end OMA.S_mo_509842_c2
