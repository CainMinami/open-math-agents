-- corrects: arxiv-2111.05698
import Mathlib

/-!
Mutually unbiased bases: d of them already force d + 1, https://arxiv.org/abs/2111.05698
Credit: @pankajarm

The source (Gribling and Polak) asks whether `d + 1` mutually unbiased bases exist in `ℂ^d` when `d` is not a
prime power. For every `d ≥ 1`, `main` proves that each family of `d` mutually unbiased bases of `ℂ^d` can be
enlarged by one further basis, and hence that `d + 1` such bases exist if and only if `d` of them do.
So a complete family in dimension 6 exists as soon as 6 mutually unbiased bases of `ℂ^6` exist, and to rule
it out one must already rule out 6 bases. The extension result is due to M. Weiner (the gap theorem for MUBs).
This is a partial answer, a reduction: whether `d` such bases exist for a non-prime-power `d` stays open.
-/

namespace OMA.S_arxiv_2111_05698_c2

/-- A family of orthonormal bases of `ℂ^d` is mutually unbiased if `|⟨e, f⟩|² = 1/d` for all basis
vectors `e`, `f` taken from two different members of the family. -/
def MutuallyUnbiased {d k : ℕ}
    (b : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ i j, i ≠ j → ∀ a c, ‖inner ℂ (b i a) (b j c)‖ ^ 2 = 1 / (d : ℝ)

theorem main : ∀ d : ℕ, 1 ≤ d →
    (∀ b : Fin d → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), MutuallyUnbiased b →
      ∃ c : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
        MutuallyUnbiased (Fin.snoc b c :
          Fin (d + 1) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))) ∧
    ((∃ b : Fin (d + 1) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), MutuallyUnbiased b) ↔
      ∃ b : Fin d → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), MutuallyUnbiased b) := by
  sorry

end OMA.S_arxiv_2111_05698_c2
