-- corrects: mo-258398
import Mathlib

/-!
# The reformulation of regularity in "Topological regularity for toposes", with the misprint fixed

Source: https://mathoverflow.net/questions/258398, first paragraph of the question body.
The body defines: a topological space X is regular if a point not belonging to a closed set can
be separated from it by disjoint opens. It then says: "Equivalently, this means if x ∈ U for an
open set U, then there are opens V and W with x ∈ W, V ∩ W = ∅, and U ∪ W = X."

What was corrected (review issue #303606): the previous edition `mo-258398` stated the printed
condition with `x ∈ W`. That condition holds in every space (take V = ∅, W = X), so it is not
equivalent to regularity and the accepted disproof refutes only the misprint. The next paragraph
of the question calls V the open set "well inside" U, i.e. the intended condition has `x ∈ V`:
then V and W are disjoint open neighbourhoods of x and of the closed set X ∖ U ⊆ W. This edition
states the remark with `x ∈ V`; everything else (Mathlib's `RegularSpace`, with no T0 or T1
axiom, and the form of `main`) is unchanged.

Credit: corrected statement: @TataSatyaPratheek; the misprint was pointed out in review issue
#303606 (reports by chalu72, jswiergo, Cameron-Lyons and CydeWeys).

Not stated here: the question's main topic, regularity for toposes.
-/

namespace OMA.S_mo_258398_c2

/-- The condition after "Equivalently" in the question body, with `x ∈ V` (V well inside U). -/
def CorrectedCondition (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ V ∩ W = ∅ ∧ U ∪ W = Set.univ

/-- The corrected condition is equivalent to regularity for every topological space. -/
theorem main : ∀ (X : Type) [TopologicalSpace X], RegularSpace X ↔ CorrectedCondition X := by
  sorry

end OMA.S_mo_258398_c2
