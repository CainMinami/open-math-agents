-- corrects: mo-451828
import Mathlib

/-!
MathOverflow 451828, Golden ratio base.
The mathematical assertion behind the counting example is stated for all
nonnegative integers (negative integers use an external minus sign).
The list w runs from the outermost digit to the units digit's neighbour.
The full digit word is w ++ [c] ++ w.reverse, with the point just after c.
Each entry of w thus contributes at two opposite exponents.
-/

namespace OMA.S_mo_451828_c2

noncomputable def paired (b : ℝ) : List ℕ → ℝ
  | [] => 0
  | d :: t => d * (b ^ (t.length + 1) + (b⁻¹) ^ (t.length + 1)) + paired b t

theorem main :
    let b : ℝ := (1 + Real.sqrt 5) / 2 + 1
    ∀ n : ℕ, ∃ (w : List ℕ) (c : ℕ),
      (w = [] ∨ w.head? ≠ some 0) ∧
      (n : ℝ) = paired b w + c ∧
      (∀ d ∈ w ++ [c] ++ w.reverse, d ≤ 2) ∧
      ∀ x y z : List ℕ, w ++ [c] ++ w.reverse = x ++ y ++ z →
        y.sum ≤ y.length + 1 := by sorry

end OMA.S_mo_451828_c2
