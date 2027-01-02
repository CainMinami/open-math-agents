-- corrects: mo-451789
import Mathlib

/-!
Ado's theorem and the reduction to positive characteristic, https://mathoverflow.net/questions/451789
Credit: @pankajarm

Background result: step 2 of Jacobson's characteristic `p` proof recalled in the question. Let `K`
be a field of prime characteristic `p`, `R` an associative `K`-algebra (for instance `U(𝔤)`), `V`
a finite-dimensional subspace (for instance the image of `𝔤`) and `x ∈ R` with `[x, V] ⊆ V`.
Then there are scalars `c 0, ..., c m`, not all zero, with `m = dim V`, such that
`z = ∑ c i x^(p^i)` commutes with every element of `V`. The proof uses `ad_x^(p^i) = ad_(x^(p^i))`
and the Cayley-Hamilton theorem for `ad_x` on `V`. The question itself, whether Ado's theorem in
characteristic `0` can be deduced from characteristic `p`, is not covered.
-/

namespace OMA.S_mo_451789_c2

theorem main :
    ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (R : Type) [Ring R] [Algebra K R]
      (V : Submodule K R) [FiniteDimensional K V] (x : R),
      (∀ y ∈ V, x * y - y * x ∈ V) →
      ∃ c : Fin (Module.finrank K V + 1) → K, c ≠ 0 ∧
        ∀ y ∈ V, (∑ i, c i • x ^ (p ^ (i : ℕ))) * y = y * (∑ i, c i • x ^ (p ^ (i : ℕ))) := by
  sorry

end OMA.S_mo_451789_c2
