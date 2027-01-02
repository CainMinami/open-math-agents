-- corrects: mo-290131
import Mathlib

/-!
Fourier Transforms of Convolutions, https://mathoverflow.net/questions/290131
Credit: @pankajarm
Background result on why property (1) fails for `f ↦ tr π(f)` (Kimball's comment: trace is not
multiplicative). For any group `G` and finite-dimensional complex representation `ρ` on `V`, extended to the
group algebra `ℂ[G]` (convolution = multiplication), `main` proves: `tr ρ(a ⋆ b) = tr ρ(a) · tr ρ(b)` for all
`a, b ∈ ℂ[G]` iff `dim V ≤ 1`. The Hecke-algebra question with `1_K` for reductive groups (is there `g` with
`tr π(g ⋆ 1_K) = tr π(f) · tr π(1_K)`) is not covered.
-/

namespace OMA.S_mo_290131_c2

theorem main : ∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V),
    (∀ a b : MonoidAlgebra ℂ G,
      LinearMap.trace ℂ V (ρ.asAlgebraHom (a * b)) =
        LinearMap.trace ℂ V (ρ.asAlgebraHom a) * LinearMap.trace ℂ V (ρ.asAlgebraHom b)) ↔
    Module.finrank ℂ V ≤ 1 := by
  sorry

end OMA.S_mo_290131_c2
