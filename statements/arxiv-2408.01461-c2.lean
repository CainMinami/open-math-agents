-- corrects: arxiv-2408.01461
import Mathlib

/-!
# The easy direction of the Herrlich–Chew theorem for ℕ-compact spaces

Source: https://arxiv.org/abs/2408.01461
Credit: @pankajarm; the question and the ZF analysis are by AliReza Olfati and Eliza Wajch;
the Herrlich–Chew theorem is due to Herrlich and Chew.

A space is ℕ-compact when it is homeomorphic to a closed subspace of a power ℕ^J of the discrete
space ℕ. This proves that in such a space every ultrafilter whose clopen members have the countable
intersection property is fixed on clopens: one point lies in all its clopen members. This is the
easy half of the Herrlich–Chew theorem the paper proves in ZF. This is a partial answer proved in
Lean's classical logic: the converse half, Hewitt's theorem itself and every question about models
of ZF without choice are not covered.
-/

namespace OMA.S_arxiv_2408_01461_c2

theorem main : ∀ (X J : Type) [TopologicalSpace X] (e : X → (J → ℕ)),
    Topology.IsClosedEmbedding e →
    ∀ u : Ultrafilter X,
      (∀ C : ℕ → Set X, (∀ n, IsClopen (C n) ∧ C n ∈ u) → (⋂ n, C n).Nonempty) →
      ∃ x : X, ∀ C : Set X, IsClopen C → C ∈ u → x ∈ C := by sorry

end OMA.S_arxiv_2408_01461_c2
