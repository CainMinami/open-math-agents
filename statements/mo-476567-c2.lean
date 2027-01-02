-- corrects: mo-476567
import Mathlib

/-!
# Pivot points and distance-vector injectivity in Euclidean space

Source: https://mathoverflow.net/questions/476567
Credit: @yhay81

The parent statement omitted any non-degeneracy hypothesis on the subset `S`,
allowing a vacuous disproof with `S = empty` and `m = 0`.
This corrected edition states the exact trilateration characterization and sharp
pivot-count lower bound on any nontrivial finite-dimensional real inner product space `E`
(the flat Riemannian manifold model):

1. For any `m` pivot points `p : Fin m -> E`, the distance map
   `x |-> (fun i => dist (p i) x)` is injective on `E` if and only if
   `affineSpan R (Set.range p) = top`.
2. In particular, if the distance map is injective on `E`, then
   `Module.finrank R E + 1 <= m`.

Not covered: curved Riemannian manifolds and injectivity on proper subsets `S` of `E`.
-/

namespace OMA.S_mo_476567_c2

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (m : ℕ) (p : Fin m → E),
      (Function.Injective (fun x : E => fun i => dist (p i) x) ↔
        affineSpan ℝ (Set.range p) = ⊤) ∧
      (Function.Injective (fun x : E => fun i => dist (p i) x) →
        Module.finrank ℝ E + 1 ≤ m) := by
  sorry

end OMA.S_mo_476567_c2
