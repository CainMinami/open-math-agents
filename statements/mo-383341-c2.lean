-- corrects: mo-383341
import Mathlib

/-!
A conjecture of Adams on the mod p cohomology of classifying spaces of Lie groups,
https://mathoverflow.net/questions/383341
Credit: @pankajarm
Background result on why the question's hypotheses matter (Tim Campion's comment). Let `p` be prime and `A` an
abelian group with `p^k • x = 0` for all `x` (e.g. any finite abelian `p`-group). Every elementary abelian
subgroup lies in `A[p] = {x | p • x = 0}`. Proved: restriction `Hom(A, ℤ/p) → Hom(A[p], ℤ/p)` is injective iff
`p • x = 0` for all `x`, i.e. iff `A` is itself elementary abelian. So, reading `H^1(−; 𝔽_p)` as `Hom(−, 𝔽_p)`
(not formalized), degree-1 classes are detected by elementary abelian subgroups only for elementary abelian `A`.
Adams' conjecture itself, its source and status, and higher degrees are not covered.
-/

namespace OMA.S_mo_383341_c2

theorem main : ∀ (p : ℕ), p.Prime → ∀ (A : Type) [AddCommGroup A] (k : ℕ),
    (∀ x : A, p ^ k • x = 0) →
    ((∀ f : A →+ ZMod p, (∀ x : A, p • x = 0 → f x = 0) → f = 0) ↔ ∀ x : A, p • x = 0) := by
  sorry

end OMA.S_mo_383341_c2
