-- corrects: mo-306341
import Mathlib

/-!
# A generalization of Bernoulli's inequality, with its equality case

Source: https://mathoverflow.net/questions/306341
Credit: @pankajarm

Earlier edition: `statements/mo-306341.lean` (statement by @ceejcake, PR 43133; proof by
@ceejcake, PR 43163). Its `main` is kept below, word for word, as the last conjunct. Its
docstring says: "The question also asserts a characterisation of the equality case and asks for
applications; both are left out."

The question (asked by Đào Thanh Oai) states: if `a_1 ≥ a_2 ≥ ... ≥ a_n ≥ 1`, or
`0 ≤ a_1 ≤ a_2 ≤ ... ≤ a_n ≤ 1`, and `α_1 ≥ α_2 ≥ ... ≥ α_n ≥ 1`, then
`(∑ α_i)(∑ a_i^α_i) ≥ ∑ α_i (∑_j a_i^α_j)`, and "Equality holds if only if `a_1 = ... = a_n` or
`α_1 = ... = α_n`". As an application it states that the Diophantine equation
`y x^x + x y^y = x^(y+1) + y^(x+1)` "has only positive integer solution `x = y`".

This edition states the two claims the earlier edition left out, then the earlier `main`:
1. the equality case, under the hypotheses of the inequality;
2. the Diophantine application: for positive integers `x, y`, the equation holds exactly when
   `x = y`;
3. the inequality (the earlier edition's `main`).
The request for further applications is not a definite claim and is not stated.

Earlier work: the asker says he proved the inequality more than ten years before posting; a
comment by Jan-Christoph Schlage-Puchta notes that it is a special case of the rearrangement
inequality. Review issue 163752 (@geoffreybyers) notes that the earlier target restates the
printed inequality. No answer on the page treats the equality case; no earlier Lean statement of
it was found.

Conventions (as in the earlier edition): the `a_i` and `α_i` are real numbers indexed by `Fin n`,
powers are real powers (`Real.rpow`; all bases are nonnegative), and the monotonicity hypotheses
are `Antitone` and `Monotone` on `Fin n`. "All equal" is `∀ i j, a i = a j` (vacuous for
`n = 0`). In the Diophantine part `x, y` are natural numbers with `0 < x` and `0 < y`, and the
powers are natural-number powers.
-/

namespace OMA.S_mo_306341_c2

open Finset

/-- Equality case, Diophantine application, and the inequality of mo-306341. -/
theorem main :
    (∀ (n : ℕ) (a α : Fin n → ℝ),
      Antitone α → (∀ i, 1 ≤ α i) →
      ((Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1)) →
      (∑ i, α i * (∑ j, a i ^ α j) = (∑ i, α i) * (∑ i, a i ^ α i) ↔
        (∀ i j, a i = a j) ∨ (∀ i j, α i = α j))) ∧
    (∀ x y : ℕ, 0 < x → 0 < y →
      (y * x ^ x + x * y ^ y = x ^ (y + 1) + y ^ (x + 1) ↔ x = y)) ∧
    (∀ (n : ℕ) (a α : Fin n → ℝ),
      Antitone α → (∀ i, 1 ≤ α i) →
      ((Antitone a ∧ ∀ i, 1 ≤ a i) ∨ (Monotone a ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1)) →
      ∑ i, α i * (∑ j, a i ^ α j) ≤ (∑ i, α i) * (∑ i, a i ^ α i)) := by
  sorry

end OMA.S_mo_306341_c2
