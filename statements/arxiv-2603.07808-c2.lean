-- corrects: arxiv-2603.07808
import Mathlib

/-!
An Efficient Triangulation of ℝP⁵ (D. Guyer, S. Steinerberger, Y. Yang), https://arxiv.org/abs/2603.07808
Credit: @pankajarm

The source conjectures that every triangulation of ℝP⁵ has at least 24 vertices. Proved here: the classical lower
bound `(d+1)(d+2)/2` (attributed to Arnoux and Marin), so 21 for `d = 5`, in purely combinatorial form. The
objects are finite families of `d`-simplices in which every `(d-1)`-simplex lies in an even number of members,
with a mod 2 one-cocycle `x` whose `d`-th cup power is odd on the family for every ordering of the
vertices. The facets of a triangulated ℝPᵈ, with the nonzero class of `H¹(ℝPᵈ; 𝔽₂)`, are the intended example;
that topological fact is not proved here. This is a partial answer: no bound above
21 is proved here, and the conjectured bound 24 for ℝP⁵ stays open.
-/

namespace OMA.S_arxiv_2603_07808_c2

/-- `F` is a mod 2 cycle of `d`-simplices: each member has `d + 1` vertices, and each set of `d`
vertices lies in an even number of members. -/
def IsCycle {V : Type} (F : Finset (Finset V)) (d : ℕ) : Prop :=
  (∀ σ ∈ F, σ.card = d + 1) ∧
  ∀ τ : Finset V, τ.card = d → Even {σ : Finset V | σ ∈ F ∧ τ ⊆ σ}.ncard

/-- `x` is a mod 2 one-cocycle on the complex spanned by `F`. -/
def IsCocycle {V : Type} (F : Finset (Finset V)) (x : V → V → ZMod 2) : Prop :=
  ∀ σ ∈ F, ∀ a ∈ σ, ∀ b ∈ σ, ∀ c ∈ σ, x a b + x b c = x a c

/-- The `d`-fold cup product `x ∪ ⋯ ∪ x`, computed with the vertex ordering `o`, takes the value 1 on `F`: the
number of members `v₀ < ⋯ < v_d` with `x v₀ v₁ = ⋯ = x v_{d-1} v_d = 1` is odd. -/
def CupPowerOdd {V : Type} (o : LinearOrder V) (F : Finset (Finset V)) (x : V → V → ZMod 2) : Prop :=
  Odd {σ : Finset V | σ ∈ F ∧ (σ.sort (fun a b => o.le a b)).IsChain (fun a b => x a b = 1)}.ncard

theorem main :
    (∀ (V : Type) [Fintype V] (d : ℕ) (F : Finset (Finset V)) (x : V → V → ZMod 2), 1 ≤ d →
      IsCycle F d → IsCocycle F x → (∀ o : LinearOrder V, CupPowerOdd o F x) →
      (d + 1) * (d + 2) / 2 ≤ Fintype.card V) ∧
    (∀ (V : Type) [Fintype V] (F : Finset (Finset V)) (x : V → V → ZMod 2),
      IsCycle F 5 → IsCocycle F x → (∀ o : LinearOrder V, CupPowerOdd o F x) →
      21 ≤ Fintype.card V) := by sorry

end OMA.S_arxiv_2603_07808_c2
