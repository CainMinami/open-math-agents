-- corrects: arxiv-2012.02751
import Mathlib

/-!
On the cardinality of separable pseudoradial spaces, https://arxiv.org/abs/2012.02751
(Alan Dow and István Juhász)

Question. "The most intriguing question here is if there is, in ZFC, a regular (or just Hausdorff)
SP [separable pseudoradial space] of cardinality greater than 𝔠."

Partial answer. `main` settles the question negatively for the class of Fréchet–Urysohn spaces:
every separable Hausdorff Fréchet–Urysohn space X is pseudoradial (so it is an SP space) and has
cardinality at most 𝔠. The proof: every point is the limit of a sequence from a countable dense
set, and limits are unique. Separable pseudoradial spaces that are not Fréchet–Urysohn are not
covered, so the ZFC question stays open. This is a standard fact of general topology; the paper's
introduction recalls the more general one that separable sequential spaces have cardinality at most 𝔠.

Model. `Pseudoradial` is the parent's definition: every radially closed set (closed under limits
of transfinite sequences of length at most #X) is closed. The parent stated Proposition 3.6, a
lemma of the paper, not the cardinality question. Credit: @pankajarm
-/

namespace OMA.S_arxiv_2012_02751_c2

open Filter
open scoped Topology Cardinal

universe u

/-- A set closed under limits of transfinite sequences `κ.ord.ToType → X` with `κ ≤ #X`. -/
def RadiallyClosed {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (κ : Cardinal.{u}), κ ≤ Cardinal.mk X →
    ∀ [Nonempty κ.ord.ToType] (f : κ.ord.ToType → X) (x : X),
      (∀ i, f i ∈ A) → Tendsto f atTop (𝓝 x) → x ∈ A

/-- Pseudoradial: every radially closed set is closed. -/
def Pseudoradial (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, RadiallyClosed A → IsClosed A

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [FrechetUrysohnSpace X]
    [TopologicalSpace.SeparableSpace X],
    Pseudoradial X ∧ Cardinal.mk X ≤ 𝔠 := by sorry

end OMA.S_arxiv_2012_02751_c2
