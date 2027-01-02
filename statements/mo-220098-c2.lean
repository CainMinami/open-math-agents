-- corrects: mo-220098
import Mathlib

/-!
MathOverflow 220098. Global search with a convex optimization oracle.
Use the entrywise maximum norm, so a nearest point query minimizes a scalar
t subject to the original convex constraints and entrywise linear bounds
-t ≤ X i j - Q i j ≤ t. One may enumerate all rational matrices as q.
Run the searches for integer radii in parallel, sharing the projections.
Every sufficiently large radius recovers the unique optimizer in the limit.
-/
namespace OMA.S_mo_220098_c2
open Filter Topology
open scoped Matrix.Norms.Elementwise

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def feasible {n m : ℕ} (A : Mat n →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ)
    (f : Mat n → ℝ) : Set (Mat n) :=
  {X | X.PosSemidef ∧ A X = b ∧ f X ≤ 1}

def projects {n : ℕ} (D : Set (Mat n)) (p : Mat n → Mat n) : Prop :=
  ∀ Q, p Q ∈ D ∧ ∀ Y ∈ D, dist Q (p Q) ≤ dist Q Y

noncomputable def search {n : ℕ} (f : Mat n → ℝ) (s : ℕ → Mat n)
    (R : ℕ) : ℕ → Mat n
  | 0 => s 0
  | k + 1 =>
    let X := search f s R k
    if dist (s (k + 1)) (s 0) ≤ (R : ℝ) ∧ f X < f (s (k + 1)) then s (k + 1) else X

theorem main : ∀ (n m : ℕ), 0 < n → ∀ (A : Mat n →ₗ[ℝ] (Fin m → ℝ))
    (b : Fin m → ℝ) (f : Mat n → ℝ),
    ConvexOn ℝ {X : Mat n | X.PosSemidef} f →
    ContinuousOn f {X : Mat n | X.PosSemidef} →
    let D := feasible A b f
    (∃! X, X ∈ D ∧ ∀ Y ∈ D, f Y ≤ f X) →
    Convex ℝ D ∧ (∃ p, projects D p) ∧
    ∀ p, projects D p → ∀ q : ℕ → Mat n, DenseRange q →
      ∃ X, (X ∈ D ∧ ∀ Y ∈ D, f Y ≤ f X) ∧
        (∀ R k, search f (p ∘ q) R k ∈ D) ∧
        ∀ᶠ R : ℕ in atTop, Tendsto (search f (p ∘ q) R) atTop (𝓝 X) := by sorry

end OMA.S_mo_220098_c2
