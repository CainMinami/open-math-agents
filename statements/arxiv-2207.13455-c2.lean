-- corrects: arxiv-2207.13455
import Mathlib

/-!
Compactness and Symmetric Well Orders, https://arxiv.org/abs/2207.13455
Question: "The equivalence of Stäckel-compactness with countable compactness remains open."
A Hausdorff space is Stäckel-compact if some linear order on its points, not assumed related to the topology,
gives every non-empty closed set a least and a greatest element.

Partial answer: `main` proves the full equivalence, in both directions, for two classes of Hausdorff spaces:
Lindelöf spaces and metrizable spaces. In each class a space is Stäckel-compact if and only if it is countably
compact, and both are equivalent to compactness.
This is a known and easy case: Corollary 3.4 of the paper already says that a Lindelöf or paracompact Hausdorff
space, in particular a metrizable one, is Stäckel-compact if and only if it is compact.
The equivalence for arbitrary Hausdorff spaces stays open; countably compact spaces that are not compact
are not treated in the direction towards Stäckel-compactness.

The parent statement had only the implication from Stäckel-compact to countably compact.
The two ingredients (compact spaces are Stäckel-compact, Stäckel-compact spaces are countably compact) are results
of the paper; that countable compactness and compactness agree in the two classes is a standard fact.
Countable compactness is Mathlib's `CountablyCompactSpace`; for it, countable open covers have finite subcovers.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2207_13455_c2

/-- `X` is Stäckel-compact: some linear order `le` on the set `X` gives every non-empty closed set a
least and a greatest element. -/
def IsStackelCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∃ le : X → X → Prop, IsLinearOrder X le ∧ ∀ F : Set X, IsClosed F → F.Nonempty →
    (∃ a ∈ F, ∀ c ∈ F, le a c) ∧ (∃ b ∈ F, ∀ c ∈ F, le c b)

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    (LindelofSpace X ∨ TopologicalSpace.MetrizableSpace X) →
      (IsStackelCompact X ↔ CountablyCompactSpace X) ∧
      (IsStackelCompact X ↔ CompactSpace X) := by sorry

end OMA.S_arxiv_2207_13455_c2
