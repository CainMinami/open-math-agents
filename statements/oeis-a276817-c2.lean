-- corrects: oeis-a276817
import Mathlib

/-!
OEIS A276817, parity-symmetric conjecture. The source's TrigReduce test
extracts the mean over a revolution. Pointwise the angular rate varies.
Only even powers occur in the effective potential, including the quadratic
term. In the energy coordinate u, V = u²/2. On the energy circle write
(u,p) = (b cos x, b sin x). Since dq/dt = p, dx/dt = -du/dq.
Thus dy/dx is the negative of the angular momentum factor divided by du/dq.
The full turn integral is invariant under this change of phase.
-/
namespace OMA.S_oeis_a276817_c2

open Real

noncomputable def vEven (R : ℝ) (k : ℕ) : ℝ := R ^ (k - 1) * (2 * (k : ℝ) / 8)

noncomputable def energyCoord (R q : ℝ) : ℝ := q / (1 - R * q^2)

noncomputable def slope (R q : ℝ) : ℝ := (1 + R * q^2) / (1 - R * q^2)^2

noncomputable def displacement (R u : ℝ) : ℝ := 2*u / (1 + √(1 + 4*R*u^2))

noncomputable def precession (R b x : ℝ) : ℝ :=
  let q := displacement R (b * cos x)
  (-1) / (√(1/R) + q)^2 / slope R q

theorem main : ∀ R : ℝ, 0 < R →
    (∀ q : ℝ, R*q^2 < 1 →
      HasSum (fun k : ℕ => 2 * vEven R k * q^(2*k)) ((energyCoord R q)^2 / 2) ∧
      HasDerivAt (energyCoord R) (slope R q) q) ∧
    (∀ u : ℝ, R*(displacement R u)^2 < 1 ∧ energyCoord R (displacement R u) = u) ∧
    (∀ b : ℝ, 0 < b → (∫ x in (0 : ℝ)..2*π, precession R b x) = -R * (2*π)) := by
  sorry

end OMA.S_oeis_a276817_c2
