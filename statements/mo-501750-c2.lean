-- corrects: mo-501750
import Mathlib

/-!
A question on the spectral large sieve, https://mathoverflow.net/questions/501750
Credit: @pankajarm
Background result: the duality (Schur-test) bound that is a standard route to large sieve
inequalities of the shape asked about. For a finite family `a f` of coefficient vectors indexed by
the forms `f` and the spectral kernel `K n m = ∑_f a f n · conj (a f m)`, if every row of `|K|` has
mass at most `Λ`, then `∑_f |∑_{n ≤ X} α_n a_f(n)|² ≤ Λ ‖α‖₂²` for every coefficient sequence `α`.
The sought bound (1) would follow from this with `Λ ≪ Q³ + X` for the family `B(q, χ)`, `q ∼ Q`; the
hypothesis is sufficient for (1), not equivalent to it.
This is a partial answer: the arithmetic input (Kuznetsov/Petersson for that family, hence the value
`Q³ + X` and Iwaniec–Li's obstruction for individual prime levels named by Matt Young) and the
sum (2) with the inner spectral sum are not covered.
-/

namespace OMA.S_mo_501750_c2

open Finset Complex

theorem main : ∀ (ι X : Type) (_ : Fintype ι) (_ : Fintype X) (a : ι → X → ℂ) (Λ : ℝ),
    (∀ n : X, ∑ m, ‖∑ f, a f n * (starRingEnd ℂ) (a f m)‖ ≤ Λ) →
    ∀ α : X → ℂ, ∑ f, ‖∑ n, α n * a f n‖ ^ 2 ≤ Λ * ∑ n, ‖α n‖ ^ 2 := by
  sorry

end OMA.S_mo_501750_c2
