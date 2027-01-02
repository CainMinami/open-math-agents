-- corrects: mo-260021
import Mathlib

namespace OMA.S_mo_260021_c2

open MeasureTheory Filter Set
open scoped Topology ComplexOrder Matrix ComplexConjugate

noncomputable section

abbrev V (m : ℕ) := EuclideanSpace ℂ (Fin m)

def density {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (a x : V m) : ℝ :=
  Real.exp (-(∑ i, conj (x i) * (∑ j, G i j * x j)).re +
    2 * (∑ i, conj (x i) * a i).re)

def mesh {d : ℕ} (n : ℕ) (k : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (k i : ℝ) / ((n : ℝ) + 1)

/-- Gaussian ball quadrature in any real orthonormal frame of complex m-space.
At level n only integer vectors with each coordinate of absolute value at most
(n+1) sqrt R can contribute for R ≥ 0. For R < 0 the sum is empty.
https://mathoverflow.net/questions/260021 -/
theorem main : ∀ (m : ℕ) [NeZero m] (G : Matrix (Fin m) (Fin m) ℂ),
    G.PosDef → ∀ (a : V m) (R : ℝ) (b : OrthonormalBasis (Fin (2*m)) ℝ (V m)),
    Tendsto (fun n : ℕ =>
      ∑' k : Fin (2*m) → ℤ,
        (1 / ((n : ℝ) + 1)) ^ (2*m) *
          ({x : V m | ‖x‖ ^ 2 ≤ R}.indicator (density G a)
            (b.repr.symm (WithLp.toLp 2 (mesh n k)))))
      atTop (𝓝 (∫ x in {x : V m | ‖x‖ ^ 2 ≤ R}, density G a x)) := by
  sorry

end
end OMA.S_mo_260021_c2
