-- corrects: mo-330150
import Mathlib

/-!
MathOverflow 330150, bounded convex case, with surjective linear projections.
As in the displayed question, the requested map sends R onto Q. Commutation
with the two projections onto P is not required.

For each choice of lifts of the target vertices, append the chosen source
points to the source list. Mod out tuples by the span of the coordinate
rows of this augmented configuration tensored with target vectors.
The resulting classes record precisely the defects in linear dependencies.
The criterion is that the origin belongs to the convex hull of the finite
set of defects of vertex colourings with the appended colours fixed.
It uses only the two point configurations, with no unknown projection.
-/
namespace OMA.S_mo_330150_c2

open Set
abbrev Vec (n : ℕ) := Fin n → ℝ
def hull {n k : ℕ} (p : Fin k → Vec n) := convexHull ℝ (range p)

abbrev Config (b m n : ℕ) := (Fin m → Vec b) × (Fin n → Vec b)

def rows {c m n : ℕ} (b : ℕ) (r : Fin m → Vec c) (σ : Fin n → Fin m) :
    Submodule ℝ (Config b m n) :=
  Submodule.span ℝ (range fun kv : Fin c × Vec b =>
    ((fun i => r i kv.1 • kv.2), (fun j => r (σ j) kv.1 • kv.2)))

theorem main : ∀ (a b c m n : ℕ), a ≤ b → b ≤ c →
    ∀ (r : Fin m → Vec c) (q : Fin n → Vec b)
      (P : Set (Vec a)) (π₁ : Vec b →ₗ[ℝ] Vec a) (π₂ : Vec c →ₗ[ℝ] Vec a),
    π₁ '' hull q = P → π₂ '' hull r = P →
    (∀ j, q j ∈ (hull q).extremePoints ℝ) →
    Submodule.span ℝ (range q) = ⊤ →
    ((∃ L : Vec c →ₗ[ℝ] Vec b, Function.Surjective L ∧ L '' hull r = hull q) ↔
      ∃ σ : Fin n → Fin m, (0 : Config b m n ⧸ rows b r σ) ∈
        convexHull ℝ (range fun τ : Fin m → Fin n =>
          (rows b r σ).mkQ (q ∘ τ, q))) := by sorry

end OMA.S_mo_330150_c2
