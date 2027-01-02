-- corrects: mo-184542-c2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exponentially narrow entropy windows for Gibbs-distributed pure states

Source https://mathoverflow.net/questions/184542
See https://github.com/lefttosolve2/open-math-agents/issues/429000.

Use the sampling law of the question, relative to rotation-invariant
surface area in real dimension 2NM. The quotient normalizes the law.
The preceding edition tested the entropy of the canonical matrix marginal.
Here z is *any* deterministic centre, including the entropy of the actual
ensemble marginal. It can depend on the entire sequence of Hamiltonians.

We give the negative answer for all fixed positive aspect ratios a:b,
all fixed positive inverse temperatures and every sequence with
subexponential scaled spectral diameter. This includes bounded and
polynomially growing spectral widths. For every C,c > 0 the chance of
entropy error at most C exp(-cn) tends to zero, with an explicit rate.
The total mass is strictly positive and finite for all large n.

Cameron-Lyons already gave a conditional beta distribution argument for
anti-concentration at arbitrary centres, with a stronger exponent in the
window width, at https://github.com/lefttosolve2/open-math-agents/issues/429000#issuecomment-8280852933.
Here we use finite grids and Euclidean volume comparisons.
-/

namespace OMA.S_mo_184542_c3

open MeasureTheory Filter Matrix
open scoped ENNReal Topology

/- Adapted from kent234535, https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/statements/mo-184542-c2.lean#L14-L44 -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Space (ι κ : Type) [Fintype ι] [Fintype κ] := EuclideanSpace ℂ (ι × κ)

abbrev Pure (ι κ : Type) [Fintype ι] [Fintype κ] := Metric.sphere (0 : Space ι κ) 1

/-- Coefficients in a product basis of the bipartite Hilbert space. -/
noncomputable def amp (x : Space ι κ) : Matrix ι κ ℂ := Matrix.of fun i j => x (i,j)

/-- Entropy in nats, with zero contribution at a zero eigenvalue. -/
noncomputable def entropy (p : ι → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

/-- The eigenvalues of A A† are those of the first reduced density matrix. -/
noncomputable def entanglement [DecidableEq ι] (ψ : Pure ι κ) : ℝ :=
  entropy (Matrix.isHermitian_mul_conjTranspose_self (amp ψ.val)).eigenvalues

def window (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (t ε : ℝ) : Set (Pure ι κ) :=
  {ψ | |entanglement ψ - t| ≤ ε}

/-- A Hermitian operator in spectral coordinates. The isometry takes a vector
to its coefficients in an arbitrary orthonormal eigenbasis. -/
structure Hamiltonian (ι κ : Type) [Fintype ι] [Fintype κ] where
  coord : Space ι κ ≃ₗᵢ[ℂ] Space ι κ
  E : ι × κ → ℝ

noncomputable def energy (H : Hamiltonian ι κ) (ψ : Pure ι κ) : ℝ :=
  ∑ i, H.E i * ‖H.coord ψ.val i‖^2

noncomputable def weight (H : Hamiltonian ι κ) (β : ℝ) (ψ : Pure ι κ) : ℝ :=
  Real.exp (-β * energy H ψ)

noncomputable def tilted (H : Hamiltonian ι κ) (β : ℝ) : Measure (Pure ι κ) :=
  (volume : Measure (Space ι κ)).toSphere.withDensity
    (fun ψ => ENNReal.ofReal (weight H β ψ))

end

theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ β : ℝ, 0 < β →
    ∀ H : (n : ℕ) → Hamiltonian (Fin (a*n)) (Fin (b*n)),
      (∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
        ∀ i j, β * |(H n).E i - (H n).E j| ≤ Real.exp (d*n)) →
    ∀ z : ℕ → ℝ, ∀ C c : ℝ, 0 < C → 0 < c →
      (∀ᶠ n : ℕ in atTop, 0 < (tilted (H n) β).real Set.univ ∧
        (tilted (H n) β).real (window _ _ (z n) (C * Real.exp (-(c*n)))) /
          (tilted (H n) β).real Set.univ ≤
          24 * Real.exp 1 * Real.exp (-(c/48*n))) ∧
      Tendsto (fun n : ℕ =>
        (tilted (H n) β).real (window _ _ (z n) (C * Real.exp (-(c*n)))) /
          (tilted (H n) β).real Set.univ) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_184542_c3
