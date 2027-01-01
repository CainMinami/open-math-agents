-- corrects: mo-430877
import Mathlib

/-!
# Volume of a real algebraic submanifold

For an embedded smooth d-manifold we use the metric definition of Euclidean
d-volume, Hausdorff measure normalized by the volume of a d-ball of diameter one.
Mathlib uses unnormalized diameter powers.

The formula uses compact covers of the entire ambient space, independent of
the input equations. In each patch take the limiting diameter of the points
where the maximum absolute polynomial residual is below ε as ε decreases to
zero. Charge the patch only if such points exist at every tolerance (important
in dimension zero). The scale bound applies to the limiting diameters.
No regularity of the defining equations at their zeros is required.

Source https://mathoverflow.net/questions/430877
-/

namespace OMA.S_mo_430877_c2

open MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def unitFactor (d : ℕ) : ℝ≥0∞ :=
  volume (ball (0 : E d) (1 / 2))

noncomputable def residual {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (x : E n) : ℝ :=
  ‖fun i => MvPolynomial.eval x.ofLp (P i)‖

noncomputable def small {n : ℕ} (f : E n → ℝ) (K : Set (E n)) (ε : ℝ) :=
  {x ∈ K | f x < ε}

noncomputable def width {n : ℕ} (f : E n → ℝ) (K : Set (E n)) : ℝ≥0∞ :=
  ⨅ ε : ℝ, ⨅ _ : 0 < ε, ediam (small f K ε)

noncomputable def cost {n : ℕ} (d : ℕ) (f : E n → ℝ) (K : Set (E n)) : ℝ≥0∞ :=
  ⨆ _ : ∀ ε : ℝ, 0 < ε → (small f K ε).Nonempty, width f K ^ d

noncomputable def coverFormula {n : ℕ} (d : ℕ) (f : E n → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0∞) (_ : 0 < r),
    ⨅ (K : ℕ → Set (E n)) (_ : ∀ j, IsCompact (K j))
      (_ : ⋃ j, K j = univ) (_ : ∀ j, width f (K j) ≤ r),
        ∑' j, cost d f (K j)

theorem main : ∀ (n m : ℕ) (_hm : m ≤ n) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (M : Set (E n)) [ChartedSpace (E (n - m)) M]
    [IsManifold 𝓘(ℝ, E (n - m)) ∞ M]
    (_hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, E (n - m)) 𝓘(ℝ, E n) ∞
      (Subtype.val : M → E n))
    (hM : ∀ x, x ∈ M ↔ ∀ i, MvPolynomial.eval x.ofLp (P i) = 0),
    unitFactor (n - m) * μH[((n - m : ℕ) : ℝ)] M =
      unitFactor (n - m) * coverFormula (n - m) (residual P) := by sorry

end OMA.S_mo_430877_c2
