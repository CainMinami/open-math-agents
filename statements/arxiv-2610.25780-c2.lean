-- corrects: arxiv-2610.25780
import Mathlib

/-!
Conservation laws and score dissipation for the Landau particle system, https://arxiv.org/abs/2610.25780
Credit: @pankajarm
Background result for the particle system of Y. Kim, D. Lee, S.-J. Son at a fixed number of particles. No limit is
taken: neither the joint limit of particle number and score regularization nor the Coulomb limit of the paper is addressed.
The collision matrix is the actual Landau matrix
`A_γ(x) = c |x|^γ (|x|² I - x ⊗ x)`, for every real `γ` (Coulomb `γ = -3` included) and `c > 0`, with `A_γ(0) = 0`.
For a prescribed score path `s`, with no regularity assumed on it, every solution on `[0, T]` keeps its momentum and its kinetic
energy; if there are two particles, it also keeps their distance. One implicit midpoint step keeps momentum and energy exactly.
The sum `∑ i, ⟪s (z i), F i⟫` is at most zero, and it is zero exactly when `s (z i) - s (z j)` is a multiple of `z i - z j`
for all distinct velocities. Existence and uniqueness of solutions, the absence of collisions for three or more
particles, and the convergence theorem of the paper are not covered.
-/

namespace OMA.S_arxiv_2610_25780_c2

open scoped InnerProductSpace

abbrev Velocity (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Landau collision matrix `c |x|^γ (|x|² I - x ⊗ x)` applied to `v`. Its value at `x = 0` is `0`. -/
noncomputable def landau {d : ℕ} (c γ : ℝ) (x v : Velocity d) : Velocity d :=
  (c * ‖x‖ ^ γ) • (‖x‖ ^ 2 • v - ⟪x, v⟫_ℝ • x)

/-- The particle force `F_i(Z; s) = -(1/N) ∑_j A_γ(z_i - z_j) (s(z_i) - s(z_j))`. -/
noncomputable def force {d N : ℕ} (c γ : ℝ) (s : Velocity d → Velocity d)
    (z : Fin N → Velocity d) (i : Fin N) : Velocity d :=
  (-(N : ℝ)⁻¹) • ∑ j, landau c γ (z i - z j) (s (z i) - s (z j))

theorem main : ∀ (d N : ℕ) (c γ : ℝ), 0 < c →
    -- conservation along solutions
    (∀ (T : ℝ) (s : ℝ → Velocity d → Velocity d) (z : ℝ → Fin N → Velocity d),
      (∀ t ∈ Set.Icc 0 T, ∀ i,
        HasDerivWithinAt (fun u => z u i) (force c γ (s t) (z t) i) (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Icc 0 T,
        ∑ i, z t i = ∑ i, z 0 i ∧
        ∑ i, ‖z t i‖ ^ 2 = ∑ i, ‖z 0 i‖ ^ 2 ∧
        (N = 2 → ∀ i j, ‖z t i - z t j‖ = ‖z 0 i - z 0 j‖)) ∧
    -- conservation in one implicit midpoint step of size `h`
    (∀ (h : ℝ) (s : Velocity d → Velocity d) (z z' : Fin N → Velocity d),
      (∀ i, z' i = z i + h • force c γ s (fun k => (1 / 2 : ℝ) • (z k + z' k)) i) →
        ∑ i, z' i = ∑ i, z i ∧ ∑ i, ‖z' i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2) ∧
    -- dissipation of the score, with the equality case
    (∀ (s : Velocity d → Velocity d) (z : Fin N → Velocity d),
      ∑ i, ⟪s (z i), force c γ s z i⟫_ℝ ≤ 0 ∧
      (∑ i, ⟪s (z i), force c γ s z i⟫_ℝ = 0 ↔
        ∀ i j, z i ≠ z j → ∃ r : ℝ, s (z i) - s (z j) = r • (z i - z j))) := by sorry

end OMA.S_arxiv_2610_25780_c2
