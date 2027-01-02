-- corrects: arxiv-2201.00410
import Mathlib

/-!
Thresholds and more bands of A.C. spectrum for the Molchanov-Vainberg Schrödinger operator with a more general
long range condition, https://arxiv.org/abs/2201.00410 (Marc-Adrien Mandich)

Question (abstract): "We conjecture that the spectrum of `D + V` in dimension 2 is void of singular continuous
spectrum, and that consecutive thresholds constitute endpoints of a band of a.c. spectrum."

Partial answer, for potentials that vanish on one of the two sublattices `{n₁ + n₂ even}`, `{n₁ + n₂ odd}` of `ℤ²`,
with arbitrary values on the other one. For every site `p` of the sublattice where `V = 0`, the spectral measure of
`D + V` at the unit vector `δ_p` is absolutely continuous, is carried by `[-1, 1]`, and charges every open set that
meets `[-1, 1]`. So for these `V` all of `[-1, 1] = σ(D)`, hence every interval between two consecutive thresholds,
lies in the absolutely continuous spectrum. For `V = 0` this applies to all sites and is the known fact that `D` has
purely absolutely continuous spectrum `[-1, 1]`.

The reason is elementary: `D` moves both coordinates by one, so it preserves each sublattice. Hence the part of
`D + V` on the sublattice where `V` is not zero is left completely open here: nothing is said about singular
continuous spectrum there, and general potentials with the long range condition of the paper are not treated. We did
not check whether this remark is in the literature.

Modelling: `D u (n) = (1/4) ∑ u(n₁ ± 1, n₂ ± 1)` and `H V u = D u + V u` act on functions `ℤ × ℤ → ℝ`; the spectral
measure at `δ_p` is given by its moments `⟨δ_p, (D + V)^k δ_p⟩ = ((H V)^k δ_p)(p) = ∫ x^k dμ` (a compactly supported
measure on `ℝ` is determined by its moments).
The parent statement was only a lemma on brackets of Chebyshev polynomials.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2201_00410_c2

open MeasureTheory

/-- The Molchanov-Vainberg Laplacian in dimension 2. -/
noncomputable def D (u : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ := fun n =>
  (u (n.1 + 1, n.2 + 1) + u (n.1 + 1, n.2 - 1) + u (n.1 - 1, n.2 + 1) + u (n.1 - 1, n.2 - 1)) / 4

/-- The Schrödinger operator `D + V`. -/
noncomputable def H (V : ℤ × ℤ → ℝ) (u : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ := fun n => D u n + V n * u n

/-- The unit vector at the site `p`. -/
noncomputable def delta (p : ℤ × ℤ) : ℤ × ℤ → ℝ := fun n => if n = p then 1 else 0

theorem main : ∀ (V : ℤ × ℤ → ℝ) (p : ℤ × ℤ),
    (∀ n : ℤ × ℤ, Even ((n.1 + n.2) - (p.1 + p.2)) → V n = 0) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ k : ℕ, ((H V)^[k] (delta p)) p = ∫ x, x ^ k ∂μ) ∧
      μ ≪ volume ∧
      μ (Set.Icc (-1) 1)ᶜ = 0 ∧
      (∀ U : Set ℝ, IsOpen U → (U ∩ Set.Icc (-1) 1).Nonempty → 0 < μ U) := by sorry

end OMA.S_arxiv_2201_00410_c2
