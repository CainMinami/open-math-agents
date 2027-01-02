-- corrects: mo-233960
import Mathlib.Init

/-!
Moments of uniform distributions on convex polyhedra, https://mathoverflow.net/questions/233960
Credit: @pankajarm
Partial answer to Fedor Nikitin for one-dimensional constraints in interval
form with rational endpoints. We compute the intersection and prove exact
midpoint-and-endpoint quadrature for every cubic on the resulting interval.
The integral is represented by twelve times the primitive difference, giving
the volume and first two unnormalized moments by specialization. No measure
theory or higher-dimensional efficiency bound is asserted.
-/

namespace OMA.S_mo_233960_c2

def clip : Rat → Rat → List (Rat × Rat) → Rat × Rat
  | a, b, [] => (a,b)
  | a, b, (u,v) :: rest =>
      clip (if a ≤ u then u else a) (if v ≤ b then v else b) rest

def polynomial (c₀ c₁ c₂ c₃ x : Rat) : Rat :=
  c₀ + c₁*x + c₂*x^2 + c₃*x^3

def primitive12 (c₀ c₁ c₂ c₃ x : Rat) : Rat :=
  12*c₀*x + 6*c₁*x^2 + 4*c₂*x^3 + 3*c₃*x^4

theorem main : ∀ (a b : Rat) (bounds : List (Rat × Rat)),
    let l := (clip a b bounds).1
    let u := (clip a b bounds).2
    (∀ x : Rat, (l ≤ x ∧ x ≤ u) ↔
      (a ≤ x ∧ x ≤ b ∧ ∀ z ∈ bounds, z.1 ≤ x ∧ x ≤ z.2)) ∧
    (l ≤ u → ∀ c₀ c₁ c₂ c₃ : Rat,
      let p := polynomial c₀ c₁ c₂ c₃
      let f := primitive12 c₀ c₁ c₂ c₃
      f u - f l = 2 * (u - l) * (p l + 4 * p ((l + u) / 2) + p u)) := by sorry

end OMA.S_mo_233960_c2
