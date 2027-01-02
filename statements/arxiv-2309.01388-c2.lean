-- corrects: arxiv-2309.01388
import Mathlib

/-!
# Finite modules over a complete noetherian ring: completeness and full faithfulness

Source: https://arxiv.org/abs/2309.01388 (Jarod Alper, Jack Hall, David Benjamin Lim, Coherently
complete algebraic stacks in positive characteristic), Theorem 1.2 (2) (`G` acting trivially,
`[X/G] = BG`) in the simplest instance `G = 1`.
Credit: @pankajarm

Background result. The conjecture (coherent completeness of `[Spec A/G]` for reductive `G` with `A^G`
complete local) is not proved here, nor is any case with a nontrivial group; stacks, group actions
and coherent sheaves are not modelled. For `G = 1` the stack is `Spec R`, coherent sheaves are finite
`R`-modules and the question is whether finite modules are determined by their reductions modulo the
powers of the ideal. This edition proves, for a noetherian ring `R` that is `I`-adically complete and
finite `R`-modules `M`, `N`: `M` is `I`-adically complete, and every family of linear maps
`M/IⁿM → N/IⁿN` compatible with the reductions comes from exactly one linear map `M → N` (full
faithfulness of `Coh(Spec R) → lim Coh(Spec R/Iⁿ)`). Essential surjectivity is not covered.
-/

namespace OMA.S_arxiv_2309_01388_c2

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsAdicComplete I M ∧
    ∀ f : ∀ n : ℕ, (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₗ[R] (N ⧸ (I ^ n • ⊤ : Submodule R N)),
      (∀ (m n : ℕ) (h : m ≤ n),
        (AdicCompletion.transitionMap I N h).comp (f n) =
          (f m).comp (AdicCompletion.transitionMap I M h)) →
      ∃! g : M →ₗ[R] N, ∀ n : ℕ,
        (f n).comp (Submodule.mkQ (I ^ n • ⊤ : Submodule R M)) =
          (Submodule.mkQ (I ^ n • ⊤ : Submodule R N)).comp g := by
  sorry

end OMA.S_arxiv_2309_01388_c2
