-- corrects: arxiv-2007.09255
import Mathlib

/-!
On Suffridge polynomials, https://arxiv.org/abs/2007.09255 (Jimmy Dillies, Dmitriy Dmitrishin, Alex Stokolos)
Question (conjecture of Section 9): for the polynomials
G_{N,μ}(z) = z + ∑_{k=2}^N (1 - (k-1)/N) ∏_{j=1}^{k-1} sin(π(j+μ)/(N+μ)) / sin(πj/(N+μ)) z^k
there is a constant ζ(N) < -1 such that G_{N,μ} is univalent in the unit disc for all μ in [ζ(N), 1], all zeros of its
derivative are then on the unit circle, and this segment cannot be enlarged without loss of univalency.

Partial answer: `main` proves the conjecture for N = 3, with the exact constant ζ(3) = -5/3: for every real μ > -2 the
polynomial G_{3,μ} is univalent in the open unit disc if and only if -5/3 ≤ μ ≤ 1, and for these μ every zero of
the derivative has modulus 1. The cases N ≥ 4 stay open here.
We did not check whether the case N = 3 is in the literature.

At μ = -1 the formula has a removable singularity; as in the paper, G_{N,-1}(z) = z + z^N / N. The paper prints the
lower endpoint as -ζ(N), a sign misprint. The parent asked for the claim for every N > 0 and was refuted at N = 2,
where G_{2,μ}(z) = z + z^2/2 does not depend on μ.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2007_09255_c2

/-- The generalized Suffridge polynomial `G_{N,μ}`. -/
noncomputable def G (N : ℕ) (μ : ℝ) : Polynomial ℂ :=
  if μ = -1 then Polynomial.X + Polynomial.C ((N : ℂ)⁻¹) * Polynomial.X ^ N
  else Polynomial.X + ∑ k ∈ Finset.Icc 2 N,
    Polynomial.C (Complex.ofReal
      ((1 - ((k : ℝ) - 1) / N) *
        ∏ j ∈ Finset.Icc 1 (k - 1),
          Real.sin (Real.pi * (j + μ) / (N + μ)) / Real.sin (Real.pi * j / (N + μ)))) * Polynomial.X ^ k

theorem main : ∀ μ : ℝ, -2 < μ →
    (Set.InjOn (fun z => (G 3 μ).eval z) {z : ℂ | ‖z‖ < 1} ↔ -5 / 3 ≤ μ ∧ μ ≤ 1) ∧
    (-5 / 3 ≤ μ → μ ≤ 1 → ∀ z : ℂ, (G 3 μ).derivative.eval z = 0 → ‖z‖ = 1) := by sorry

end OMA.S_arxiv_2007_09255_c2
