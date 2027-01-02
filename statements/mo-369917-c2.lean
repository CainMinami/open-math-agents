-- corrects: mo-369917
import Mathlib

/-!
About Tarski number 7, https://mathoverflow.net/questions/369917
Credit: @pankajarm

For MSMalekan's paradoxical decompositions: the two labelled families may be exchanged, and
neither family can consist of fewer than two pieces, so a group of Tarski number seven admits
a (2+5) or a (3+4) decomposition, and then also the reversed one.
Partial answer: it shows that the asker's two candidates are the only splittings of seven that
can occur; which of the two does occur is not covered (as MSMalekan notes in a comment, no
group of Tarski number seven is known).
-/

namespace OMA.S_mo_369917_c2

open scoped Pointwise

/-- A paradoxical decomposition with two labeled families of pieces. -/
def P (G : Type) [Group G] (m n : ℕ) : Prop :=
  ∃ (A : Fin m ⊕ Fin n → Set G) (x : Fin m → G) (y : Fin n → G),
    (∀ k, (A k).Nonempty) ∧ Set.univ.PairwiseDisjoint A ∧
    (⋃ k, A k) = Set.univ ∧
    (⋃ i, (x i) • A (Sum.inl i)) = Set.univ ∧
    (⋃ j, (y j) • A (Sum.inr j)) = Set.univ

/-- The minimum over all sizes of paradoxical decompositions is seven. -/
def HasTarskiNumberSeven (G : Type) [Group G] : Prop :=
  (∃ m n : ℕ, m + n = 7 ∧ P G m n) ∧
    ∀ m n : ℕ, P G m n → 7 ≤ m + n

theorem main : ∀ (G : Type) [Group G],
    (∀ m n : ℕ, P G m n ↔ P G n m) ∧
    (∀ m n : ℕ, P G m n → 2 ≤ m ∧ 2 ≤ n) ∧
    (HasTarskiNumberSeven G →
      (P G 2 5 ∧ P G 5 2) ∨ (P G 3 4 ∧ P G 4 3)) := by sorry

end OMA.S_mo_369917_c2
