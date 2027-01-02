-- corrects: arxiv-1804.08475
import Mathlib

/-!
# Twisted actions on a homogeneous space G/H fixing the base point

Source: https://arxiv.org/abs/1804.08475
Credit: @pankajarm; the question and the descent framework are from Mikhail Borovoi.

Background result, the group-theoretic skeleton of the easiest case of the question for a
homogeneous space Y = G/H, with the Galois group modelled as an abstract group acting on G
by automorphisms through sigma (no varieties, fields or topology). It proves: G/H carries an action
of the group, compatible with sigma in the sense that the map for s sends g x to (sigma s g)(map x),
and fixing the base coset, exactly when H is stable under every sigma s. The Galois-cohomological
criterion of the paper, models that move the base point, and varieties are not covered.
-/

namespace OMA.S_arxiv_1804_08475_c2

theorem main :
    ∀ {Γ G : Type} [Group Γ] [Group G] (σ : Γ →* MulAut G) (H : Subgroup G),
      (∃ μ : Γ → G ⧸ H → G ⧸ H,
          (∀ x, μ 1 x = x) ∧ (∀ s t x, μ (s * t) x = μ s (μ t x)) ∧
          (∀ s (g : G) x, μ s (g • x) = σ s g • μ s x) ∧
          ∀ s, μ s (QuotientGroup.mk 1) = QuotientGroup.mk 1) ↔
        ∀ s, ∀ h ∈ H, σ s h ∈ H := by
  sorry

end OMA.S_arxiv_1804_08475_c2
