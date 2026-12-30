-- corrects: arxiv-2306.10387
import Mathlib

/-!
# Projective and external saturation problem for posets: external saturation of the antichain

Source: https://arxiv.org/abs/2306.10387 (Definition 1.8, Proposition 1.10 and the remark after it).

What was corrected (issue #347656): the original edition asserted Proposition 1.10, the external
saturation number of the k-antichain equals k - 1, for all n and k ≥ 2; the merged disproof shows
this fails when 2^n < k - 1: the tested face itself (2^n < k sets, so k-antichain-free, with
distinct traces) is then external saturated with fewer than k - 1 members.
Right after Proposition 1.10 the paper states the value |P| - 1 for posets with an isolated vertex
in the comparability graph "provided 2^n ≥ |P| - 1"; for P = A_k this is k - 1 ≤ 2^n. This edition
adds exactly that hypothesis. The definitions Base, HasAntichain, External are unchanged.
-/

namespace OMA.S_arxiv_2306_10387_c2

/-- The ground set of the original Boolean lattice in the larger ambient lattice. -/
def Base (n N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x => x.val < n

/-- A family contains a k-element antichain for inclusion. -/
def HasAntichain {N : ℕ} (k : ℕ) (F : Finset (Finset (Fin N))) : Prop :=
  ∃ H : Finset (Finset (Fin N)), H ⊆ F ∧ H.card = k ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → ¬ A ⊆ B

/-- External saturation for the k-antichain, as in Definition 1.8.
The tested face consists of the sets between A and A ∪ Base n N. -/
def External {N : ℕ} (n k : ℕ) (F : Finset (Finset (Fin N))) : Prop :=
  ∃ A : Finset (Fin N), Disjoint A (Base n N) ∧ ¬ HasAntichain k F ∧
    (∀ X : Finset (Fin N), A ⊆ X → X ⊆ A ∪ Base n N → X ∉ F →
      HasAntichain k (insert X F)) ∧
    ∀ X ∈ F, ∀ Y ∈ F, X ∩ Base n N = Y ∩ Base n N → X = Y

/-- Proposition 1.10 of Projective and External Saturation Problem for Posets
(arXiv:2306.10387), the minimum k - 1 for the k-antichain, under the paper's own proviso
2^n ≥ |P| - 1 (stated right after Proposition 1.10 for posets whose comparability graph has an
isolated vertex, which includes the antichain A_k, k ≥ 2). -/
theorem main : ∀ n k : ℕ, 2 ≤ k → k - 1 ≤ 2 ^ n →
    (∃ N, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)), External n k F ∧ F.card = k - 1) ∧
    ∀ N, n ≤ N → ∀ F : Finset (Finset (Fin N)), External n k F → k - 1 ≤ F.card := by
  sorry

end OMA.S_arxiv_2306_10387_c2
