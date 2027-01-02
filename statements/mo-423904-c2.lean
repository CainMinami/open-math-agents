-- corrects: mo-423904
import Mathlib

/-!
Gluing isotopic smoothings, https://mathoverflow.net/questions/423904
Credit: @pankajarm
M is a topological space covered by open sets U and V, with smooth atlases AU on U and AV on V (sets of charts to R^m with C^infinity
transitions). Proved about Question 1:
(1) Let F be a self-homeomorphism of U that maps the overlap to itself. Then F restricts to a diffeomorphism of the overlap from the
U-structure to the V-structure if and only if M has a smooth atlas that contains AV and the charts of AU transported by F.
This is the gluing step in Connor Malin's answer.
(2) Let f be a self-homeomorphism of the overlap that is a diffeomorphism from the U-structure to the V-structure, and the identity
outside a subset C of the overlap that is closed in M. Then M has a smooth atlas that contains AV and is compatible with AU outside C.
No isotopy and no condition on the dimension are needed in (2).
This is a partial answer: a general f isotopic to the identity need not be the identity near the boundary of the overlap in U, and
extending it to U (by the concordance extension theorem, dimension at least 6, in that answer) is not proved here; Questions 2 and 3
are not treated.
The earlier statement records that compositions and products of smooth maps are smooth; the question asks for a smooth structure on M.
-/

namespace OMA.S_mo_423904_c2

open scoped Manifold ContDiff

/-- Charts from open subsets of `M` to `R^m`. -/
abbrev Chart (m : ℕ) (M : Type) [TopologicalSpace M] := OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))

/-- The transition `e` is a `C^∞` diffeomorphism between open subsets of `R^m`. -/
def Smooth {m : ℕ} (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) : Prop :=
  e ∈ contDiffGroupoid ∞ (𝓡 m)

/-- `A` is a smooth atlas on the subset `W` of `M`. -/
def IsSmoothAtlas {m : ℕ} {M : Type} [TopologicalSpace M] (W : Set M) (A : Set (Chart m M)) : Prop :=
  (∀ φ ∈ A, φ.source ⊆ W) ∧ (∀ x ∈ W, ∃ φ ∈ A, x ∈ φ.source) ∧ ∀ φ ∈ A, ∀ ψ ∈ A, Smooth (φ.symm.trans ψ)

theorem main : ∀ (m : ℕ) (M : Type) [TopologicalSpace M] (U V : Set M) (AU AV : Set (Chart m M)),
    IsOpen U → IsOpen V → U ∪ V = Set.univ → IsSmoothAtlas U AU → IsSmoothAtlas V AV →
    (∀ F : OpenPartialHomeomorph M M, F.source = U → F.target = U → (∀ x ∈ U, F x ∈ V ↔ x ∈ V) →
      ((∀ φ ∈ AU, ∀ ψ ∈ AV, Smooth (φ.symm.trans (F.trans ψ))) ↔
        ∃ A : Set (Chart m M), IsSmoothAtlas Set.univ A ∧ AV ⊆ A ∧ ∀ φ ∈ AU, F.symm.trans φ ∈ A)) ∧
    (∀ (f : OpenPartialHomeomorph M M) (C : Set M), f.source = U ∩ V → f.target = U ∩ V →
      (∀ φ ∈ AU, ∀ ψ ∈ AV, Smooth (φ.symm.trans (f.trans ψ))) →
      IsClosed C → C ⊆ U ∩ V → (∀ x ∈ (U ∩ V) \ C, f x = x) →
      ∃ A : Set (Chart m M), IsSmoothAtlas Set.univ A ∧ AV ⊆ A ∧
        ∀ φ ∈ AU, ∀ ψ ∈ A, Smooth ((φ.restr Cᶜ).symm.trans ψ)) := by sorry

end OMA.S_mo_423904_c2
