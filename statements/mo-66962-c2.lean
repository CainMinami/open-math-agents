-- corrects: mo-66962
import Mathlib

/-!
"Unknot" algebraic set defined by two mutually dependent set of variables,
https://mathoverflow.net/questions/66962
Credit: @pankajarm
`V n` is the set of (a, b) ∈ ℂ^n × ℂ^(n-1) with d/dx ∏ (x - a_k) = n ∏ (x - b_k), as in the post.
This is a partial answer: (1) for every n the projection of V n onto the a-coordinates is
onto ℂ^n (the derivative splits over ℂ); (2) for n = 2, V 2 is exactly the image of the polynomial
map y ↦ (y, (y₀ + y₁)/2). The post's case n ≥ 4 (whether V n is a rational image, or a finite
union of such) is not covered.
-/

namespace OMA.S_mo_66962_c2

open Polynomial

/-- The algebraic set of the post. -/
def V (n : ℕ) : Set ((Fin n → ℂ) × (Fin (n - 1) → ℂ)) :=
  {p | derivative (∏ k, (X - C (p.1 k))) = C (n : ℂ) * ∏ k, (X - C (p.2 k))}

theorem main :
    (∀ (n : ℕ), ∀ a : Fin n → ℂ, ∃ b : Fin (n - 1) → ℂ, (a, b) ∈ V n) ∧
    V 2 = Set.range (fun y : Fin 2 → ℂ => (y, fun _ : Fin (2 - 1) => (y 0 + y 1) / 2)) := by
  sorry

end OMA.S_mo_66962_c2
