-- corrects: mo-319167
import Mathlib

/-!
Constructing an infinite chain of subsets of 'hyper' algebraic numbers?,
https://mathoverflow.net/questions/319167
Credit: @pankajarm
This is a partial answer. S F is the set of real roots of generalized polynomials with coefficients
and exponents in F, where a power x^e is allowed only when it is defined as a real number: x > 0, or
e an integer with x ≠ 0 or e ≥ 0. A 0 = ℚ, A (n+1) = S (A n). Proved: A 1 is exactly the set of real
algebraic numbers (so it is a field); A 0 ⊊ A 1; A 1 ⊊ A 2 as soon as one power a^b with a > 0 and
a, b real algebraic is transcendental (the Gelfond-Schneider theorem supplies this; it is a hypothesis
here, not proved); A n ⊆ A (n+1) for all n; and the union of the chain is the least set that contains
ℚ and is closed under S. Strictness for n ≥ 2, and whether e lies in the union, are not covered.
-/

namespace OMA.S_mo_319167_c2

/-- The power `x ^ e` is defined as a real number. -/
def PowDefined (x e : ℝ) : Prop := 0 < x ∨ ∃ k : ℤ, e = k ∧ (x ≠ 0 ∨ 0 ≤ k)

/-- Real roots of `∑_{e ∈ E} a_e x^e`, `E ⊆ F` a nonempty finite set, `a_e ∈ F` nonzero. -/
def S (F : Set ℝ) : Set ℝ :=
  {x | ∃ (E : Finset ℝ) (a : ℝ → ℝ), E.Nonempty ∧
    (∀ e ∈ E, e ∈ F ∧ a e ∈ F ∧ a e ≠ 0 ∧ PowDefined x e) ∧ ∑ e ∈ E, a e * x ^ e = 0}

/-- The chain `A 0 = ℚ`, `A (n + 1) = S (A n)`. -/
def A : ℕ → Set ℝ
  | 0 => Set.range ((↑) : ℚ → ℝ)
  | n + 1 => S (A n)

theorem main :
    A 1 = {x : ℝ | IsAlgebraic ℚ x} ∧
    A 0 ⊂ A 1 ∧
    ((∃ a b : ℝ, 0 < a ∧ IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ Transcendental ℚ (a ^ b)) →
      A 1 ⊂ A 2) ∧
    (∀ n, A n ⊆ A (n + 1)) ∧
    IsLeast {T : Set ℝ | A 0 ⊆ T ∧ S T ⊆ T} (⋃ n, A n) := by sorry

end OMA.S_mo_319167_c2
