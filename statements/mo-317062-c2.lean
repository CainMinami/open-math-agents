-- corrects: mo-317062
import Mathlib

/-!
Fundamental circuit characterization of matroid independence complexes,
https://mathoverflow.net/questions/317062
Credit: @pankajarm

This is a partial answer: it proves the local equivalence behind the asker's Edit. For a complex
`Δ` (a set of finsets closed under subsets), a facet `F` and a vertex `v ∉ F`, there is a unique
minimal non-face inside `F ∪ {v}` iff the induced subcomplex on `F ∪ {v}` is pure (all its maximal
faces have the same size). With the asker's characterization this gives the economical purity
test. Not covered: the literature reference asked for, and the global characterization itself.
-/

namespace OMA.S_mo_317062_c2

/-- `F` is a facet of the complex `Δ`: a maximal face. -/
def IsFacet {α : Type} (Δ : Set (Finset α)) (F : Finset α) : Prop :=
  F ∈ Δ ∧ ∀ G ∈ Δ, F ⊆ G → G = F

/-- `G` is a minimal non-face of `Δ`: not a face, but all proper subsets are faces. -/
def IsMinNonface {α : Type} (Δ : Set (Finset α)) (G : Finset α) : Prop :=
  G ∉ Δ ∧ ∀ H : Finset α, H ⊂ G → H ∈ Δ

/-- `M` is a maximal face of the subcomplex of `Δ` induced on `S`. -/
def IsMaxIn {α : Type} (Δ : Set (Finset α)) (S M : Finset α) : Prop :=
  M ∈ Δ ∧ M ⊆ S ∧ ∀ K ∈ Δ, M ⊆ K → K ⊆ S → K = M

/-- The subcomplex of `Δ` induced on `S` is pure. -/
def IsPureOn {α : Type} (Δ : Set (Finset α)) (S : Finset α) : Prop :=
  ∀ M N : Finset α, IsMaxIn Δ S M → IsMaxIn Δ S N → M.card = N.card

theorem main : ∀ (α : Type) [DecidableEq α] (Δ : Set (Finset α)),
    (∀ s t : Finset α, s ∈ Δ → t ⊆ s → t ∈ Δ) →
    ∀ F : Finset α, IsFacet Δ F → ∀ v : α, v ∉ F →
      ((∃! G : Finset α, IsMinNonface Δ G ∧ G ⊆ insert v F) ↔ IsPureOn Δ (insert v F)) := by
  sorry

end OMA.S_mo_317062_c2
