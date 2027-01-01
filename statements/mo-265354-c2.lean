-- corrects: mo-265354
import Mathlib

/-!
MathOverflow 265354 asks which subsets satisfy the fiber dimension formula.
We give a criterion in terms of finite families of closed sets in the three
subspace topologies. It applies also to locally compact subsets of cubes.
At each level k the test uses exactly k + 1 closed sets. A family with empty
intersection is essential if it cannot be enlarged, keeping empty intersection,
to cover the space. Level zero is automatic on nonempty spaces.

The criterion requires that every essential family on S can be matched in
size (with one index shared) by essential families on the image and uniformly
on the fibers, and conversely. The families need not vary continuously.
-/

namespace OMA.S_mo_265354_c2

open Set

def OpenCover {Y I : Type} [TopologicalSpace Y] (U : I → Set Y) : Prop :=
  (∀ i, IsOpen (U i)) ∧ ∀ y, ∃ i, y ∈ U i

/-- Finite open refinements with multiplicity at most n + 1. -/
def HasCoveringDimensionLE (Y : Type) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (U : I → Set Y), OpenCover U →
    ∃ (J : Type) (_ : Fintype J) (V : J → Set Y), OpenCover V ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧
      ∀ (e : Fin (n + 2) ↪ J) (y : Y), ∃ i, y ∉ V (e i)

noncomputable def coveringDimension (Y : Type) [TopologicalSpace Y] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasCoveringDimensionLE Y n), (n : ℕ∞)

def EssentialFamily (Y : Type) [TopologicalSpace Y] (k : ℕ) : Prop :=
  ∃ F : Fin (k + 1) → Set Y, (∀ i, IsClosed (F i)) ∧ (∀ y, ∃ i, y ∉ F i) ∧
    ∀ G : Fin (k + 1) → Set Y, (∀ i, IsClosed (G i)) →
      (∀ i, F i ⊆ G i) → (∀ y, ∃ i, y ∉ G i) → ∃ y, ∀ i, y ∉ G i

def coordinateProjection {X : Type} {m n : ℕ} (ι : Fin m ↪ Fin n)
    (x : Fin n → X) : Fin m → X := fun i => x (ι i)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (n m : ℕ) (ι : Fin m ↪ Fin n) (S : Set (Fin n → X)), S.Nonempty →
      let p := coordinateProjection (X := X) ι
      let B := p '' S
      let F := fun a : B => {x ∈ S | p x = a.val}
      (coveringDimension S = coveringDimension B + ⨅ a : B, coveringDimension (F a)) ↔
        ∀ k : ℕ, EssentialFamily S k ↔
          ∃ r s : ℕ, r + s = k ∧ EssentialFamily B r ∧ ∀ a : B, EssentialFamily (F a) s := by
  sorry

end OMA.S_mo_265354_c2
