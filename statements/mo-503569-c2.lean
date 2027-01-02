-- corrects: mo-503569
import Mathlib

/-!
Finite index subgroups of transcendental Galois groups, https://mathoverflow.net/questions/503569
Credit: @pankajarm
Background result: the step in the question "if `H` has finite index in `G = Aut(K/k)` then `K^H = k`". For any
field extension `K / k` with `k` algebraically closed and `K^G = k` (the question takes this as known), every element
fixed by a finite-index subgroup `H` lies in `k`: its `G`-orbit is finite, so it is a root of a monic polynomial
with `G`-fixed coefficients. Whether `H` must equal `G`, the actual question, is not covered.
-/

namespace OMA.S_mo_503569_c2

theorem main :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k],
      (∀ y : K, (∀ g : K ≃ₐ[k] K, g y = y) → y ∈ Set.range (algebraMap k K)) →
      ∀ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex →
        ∀ y : K, (∀ h ∈ H, h y = y) → y ∈ Set.range (algebraMap k K) := by
  sorry

end OMA.S_mo_503569_c2
