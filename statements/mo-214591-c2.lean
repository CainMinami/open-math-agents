-- corrects: mo-214591
import Mathlib

/-!
# Topological subset take-away on arbitrary finite spaces

Source https://mathoverflow.net/questions/214591

A static parity criterion on the inclusion order of the proper nonempty opens.
Form a graph on subcollections of these opens, joining a collection to the
result of deleting a principal down-set. Count vertex families containing the
full collection in which every other member has a larger neighbour in the
family. The second player wins exactly when this count is odd.

The count uses no strategy or recursive outcome labels. It can be large even
for small spaces. The graph condition forces every counted vertex to be an
upper set in the original order, by following larger neighbours to the top.
-/

namespace OMA.S_mo_214591_c2

variable {X : Type} [Fintype X]

noncomputable def legal (t : TopologicalSpace X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter fun U =>
    U.Nonempty ∧ U ≠ Finset.univ ∧ @IsOpen X t (U : Set X)

variable [DecidableEq X]

def after (A : Finset (Finset X)) (U : Finset X) : Finset (Finset X) :=
  A.filter fun V => ¬ V ⊆ U

/-- Normal play, with no legal choice counting as a loss. -/
def MoverWins (A : Finset (Finset X)) : Prop :=
  ∃ U, ∃ _ : U ∈ A, ¬ MoverWins (after A U)
termination_by A.card
decreasing_by
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨U, by assumption, by simp⟩)

/-- The smaller collection is obtained by deleting a principal down-set. -/
def Link (A B : Finset (Finset X)) : Prop :=
  ∃ U ∈ A, B = A.filter (fun V => ¬ V ⊆ U)

noncomputable def rooted (R : Finset (Finset X)) :
    Finset (Finset (Finset (Finset X))) := by
  classical
  exact R.powerset.powerset.filter fun F =>
    R ∈ F ∧ ∀ B ∈ F, B ≠ R → ∃ A ∈ F, Link A B

theorem main : ∀ (X : Type) [Fintype X] [DecidableEq X] (t : TopologicalSpace X),
    (legal t).Nonempty → (¬ MoverWins (legal t) ↔ Odd (rooted (legal t)).card) := by
  sorry

end OMA.S_mo_214591_c2
