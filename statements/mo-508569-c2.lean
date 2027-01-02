-- corrects: mo-508569
import Mathlib

/-!
What is the functorial connection between metric polyhedron and homotopy class of topological space?,
https://mathoverflow.net/questions/508569
Credit: @pankajarm
Background result: the simplex-level fact behind "continuous maps give distance decreasing maps". A vertex map
φ : α → β of finite sets pushes barycentric coordinates forward; this sends the standard simplex to the standard
simplex, respects identities and composition, does not increase the ℓ¹ distance, and preserves it when φ is
injective (face inclusions). Gromov's polyhedron and the functor on homotopy classes are not constructed here.
-/

namespace OMA.S_mo_508569_c2

/-- Pushforward of barycentric coordinates along a vertex map. -/
def push {α β : Type} [Fintype α] [DecidableEq β] (φ : α → β) (x : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => φ a = b), x a

/-- The ℓ¹ distance of coordinate vectors. -/
def l1 {α : Type} [Fintype α] (x y : α → ℝ) : ℝ := ∑ a, |x a - y a|

theorem main : ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (φ : α → β) (ψ : β → γ) (x y : α → ℝ),
    ((∀ a, 0 ≤ x a) → ∑ a, x a = 1 → (∀ b, 0 ≤ push φ x b) ∧ ∑ b, push φ x b = 1) ∧
    push id x = x ∧
    push (ψ ∘ φ) x = push ψ (push φ x) ∧
    l1 (push φ x) (push φ y) ≤ l1 x y ∧
    (Function.Injective φ → l1 (push φ x) (push φ y) = l1 x y) := by
  sorry

end OMA.S_mo_508569_c2
