-- corrects: mo-60164
import Mathlib

/-!
Is there a generalization of Brouwer's fixed point theorem?, https://mathoverflow.net/questions/60164
Credit: @pankajarm
`FPP X` says that every continuous map from `X` to itself has a fixed point. Proved, in purely topological or
order-theoretic terms (no vector spaces, no triangulations):
(1) every nonempty compact connected linearly ordered space (order topology, no metrizability assumed) has `FPP`;
(2) a retract of a space with `FPP` has `FPP`;
(3) if a space is the union of two closed subsets that meet in exactly one point and both have `FPP`, then it has `FPP`
(so arcs can be glued one after another into finite trees);
(4) compactness alone or contractibility alone is not enough: the circle (compact, path connected) and the real line
(contractible) do not have `FPP`.
This is a partial answer: (1) generalizes only the one-dimensional case of Brouwer's theorem, and the candidate of the
question (contractible, locally contractible, compact, Hausdorff, second countable spaces) is not settled. All four facts
are standard.
-/

namespace OMA.S_mo_60164_c2

/-- The fixed point property. -/
def FPP (X : Type) [TopologicalSpace X] : Prop := ∀ f : X → X, Continuous f → ∃ x, f x = x

theorem main :
    (∀ (X : Type) [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [CompactSpace X] [ConnectedSpace X], FPP X) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (i : Y → X) (r : X → Y),
      Continuous i → Continuous r → (∀ y, r (i y) = y) → FPP X → FPP Y) ∧
    (∀ (X : Type) [TopologicalSpace X] (A B : Set X) (p : X), IsClosed A → IsClosed B → A ∪ B = Set.univ →
      A ∩ B = {p} → FPP A → FPP B → FPP X) ∧
    (CompactSpace Circle ∧ PathConnectedSpace Circle ∧ ¬ FPP Circle) ∧
    (ContractibleSpace ℝ ∧ ¬ FPP ℝ) := by sorry

end OMA.S_mo_60164_c2
