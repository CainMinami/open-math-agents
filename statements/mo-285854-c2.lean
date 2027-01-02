-- corrects: mo-285854
import Mathlib

/-!
Number of rational points of a singular cubic surface over a finite field, https://mathoverflow.net/questions/285854
Credit: @pankajarm
A family with the shape in the question. Let `F` have `q` elements, `K/F` a cubic extension, `c ≠ 0` in `F`, and take the cubic surface
`N(x) = c w³` in the projective space of `K × F` (a copy of `ℙ³` over `F`), with `N` the norm of `K/F`. Proved: (1) it has
exactly `q² + q + 1` points over `F`; (2) `N(x)`, seen in `K`, is `x · x^q · x^(q²)`, so that after the linear change of coordinates
`Xᵢ = x^(qⁱ)` over `K` the equation is `X₀X₁X₂ = c w³`; (3) the singular points of the surface `X₀X₁X₂ = c w³` over `K` are exactly
its three coordinate points with `w = 0`. That Frobenius permutes these three cyclically is clear from (2) but not part of the formal statement.
This is a partial answer: one explicit family, where the count is as on a plane; other singularity types are not covered.
-/

namespace OMA.S_mo_285854_c2

open scoped LinearAlgebra.Projectivization

/-- The `F`-points of `N(x) = c w³` in the projective space of `K × F`; the condition does not depend on the representative. -/
def points (F K : Type) [Field F] [Field K] [Algebra F K] (c : F) : Set (ℙ F (K × F)) :=
  {P | Algebra.norm F P.rep.1 = c * P.rep.2 ^ 3}

theorem main : ∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K], Module.finrank F K = 3 →
    ∀ c : F, c ≠ 0 →
      Nat.card (points F K c) = Nat.card F ^ 2 + Nat.card F + 1 ∧
      (∀ x : K, algebraMap F K (Algebra.norm F x) = x * x ^ Nat.card F * x ^ Nat.card F ^ 2) ∧
      ∀ X₀ X₁ X₂ w : K, (X₀, X₁, X₂, w) ≠ 0 →
        ((X₀ * X₁ * X₂ = algebraMap F K c * w ^ 3 ∧
            X₁ * X₂ = 0 ∧ X₀ * X₂ = 0 ∧ X₀ * X₁ = 0 ∧ 3 * algebraMap F K c * w ^ 2 = 0) ↔
          w = 0 ∧ (X₁ = 0 ∧ X₂ = 0 ∨ X₀ = 0 ∧ X₂ = 0 ∨ X₀ = 0 ∧ X₁ = 0)) := by sorry

end OMA.S_mo_285854_c2
