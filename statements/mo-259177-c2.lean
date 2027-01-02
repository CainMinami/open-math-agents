-- corrects: mo-259177
import Mathlib

/-!
How small can the nonzero sum of O(log n) distinct n-th roots of unity be?
https://mathoverflow.net/questions/259177
Credit: @pankajarm
Background result for the question's prime case: for `n = p` prime and `ζ` a primitive `p`-th
root of unity in `ℂ`, a sum `∑_{i ∈ S} ζ^i` of distinct `p`-th roots is zero iff `S` is empty or
all of `Fin p`; so every sum of `k` roots with `1 ≤ k < p` is nonzero. How small such a sum can
be (the question) is not covered.
-/

namespace OMA.S_mo_259177_c2

theorem main : ∀ (p : ℕ), p.Prime → ∀ z : ℂ, IsPrimitiveRoot z p →
    ∀ S : Finset (Fin p), (∑ i ∈ S, z ^ i.val = 0 ↔ S = ∅ ∨ S = Finset.univ) := by sorry

end OMA.S_mo_259177_c2
