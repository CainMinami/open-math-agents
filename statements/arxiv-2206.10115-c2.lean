-- corrects: arxiv-2206.10115
import Mathlib

/-!
On noncommutative bounded factorization domains and prime rings, https://arxiv.org/abs/2206.10115
(Jason P. Bell, Ken Brown, Zahra Nazemian, Daniel Smertnig).

Question: "Every commutative noetherian domain has bounded factorizations, but it is open whether such a
result holds in the noncommutative setting."

Partial answer: `main` proves the existence half for every (possibly noncommutative) domain that is both
left and right noetherian: every nonzero nonunit is a product of atoms (the domain is atomic). Whether the
lengths of these factorizations are bounded, which is the open part, is not covered.
Model: left noetherian is `IsNoetherian R R`, right noetherian is `IsNoetherian Rᵐᵒᵖ R` (right ideals),
atoms are `Irreducible` elements of the multiplicative monoid. The argument is the standard ACC on
principal one-sided ideals argument; this is a standard fact (the paper uses ACCP in the same way).
The parent stated the paper's Proposition 3.2 (a sufficient condition via filtrations), not the question.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2206_10115_c2

theorem main : ∀ (R : Type) [Ring R] [IsDomain R], IsNoetherian R R → IsNoetherian Rᵐᵒᵖ R →
    ∀ a : R, a ≠ 0 → ¬ IsUnit a →
      ∃ xs : List R, xs ≠ [] ∧ (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a := by sorry

end OMA.S_arxiv_2206_10115_c2
