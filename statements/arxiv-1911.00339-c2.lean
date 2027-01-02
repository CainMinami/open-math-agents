-- corrects: arxiv-1911.00339
import Mathlib

/-!
Backward self-similar solutions for compressible Navier-Stokes equations, https://arxiv.org/abs/1911.00339
Authors: Pierre Germain, Tsukasa Iwabuchi, Tristan Léger

Question (Conjecture 1.3): "There are no backward self-similar solutions of (cNS) with radial symmetry."
With the ansatz (1.2) the solutions are given by profiles P ≥ 0, U, Θ ≥ 0 on (0, ∞) solving the system (1.4),
with the expected far field (1.3): P → P∞, r U → U∞, r² Θ → Θ∞.

Partial answer: `main` proves the conjecture when the far-field density P∞ is 0, and when the total mass is
finite, in every dimension d ≥ 1 and without any smallness assumption: then P, U and Θ vanish identically.
Equivalently, a nontrivial radial backward self-similar solution must have P∞ > 0 and infinite mass.
What stays open: the case P∞ > 0, and profiles without the far field (1.3), which `main` assumes.
(The paper's Theorem 1.2 assumes instead finite energy, which involves U and
Θ; Theorem 1.1 assumes smallness and that P does not decay too fast.)

Modelling: the profiles are C¹ (P) and C² (U, Θ) on (0, ∞). `RegularAtOrigin` records what differentiability of
the radial fields at x = 0 forces: P stays bounded, U → 0 and Θ' → 0 as r → 0. The parent statement had no
condition at r = 0, which admits a point source at the origin in dimension 1; this is why it could be refuted.
The proof is a mass balance argument; we did not check whether this case is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1911_00339_c2

open Filter Set Topology

/-- Dimension and physical constants: `C_V, R, κ > 0`, `2μ + λ > 0`. -/
structure Params where
  d : ℕ
  CV : ℝ
  R : ℝ
  κ : ℝ
  μ : ℝ
  lam : ℝ
  d_pos : 1 ≤ d
  CV_pos : 0 < CV
  R_pos : 0 < R
  κ_pos : 0 < κ
  visc_pos : 0 < 2 * μ + lam

/-- The system (1.4) at every `r > 0`: conservation of mass, momentum and energy. -/
def SolvesProfileSystem (p : Params) (P U Θ : ℝ → ℝ) : Prop :=
  ∀ r > 0,
    let e : ℝ → ℝ := fun s => U s ^ 2 / 2 + p.CV * Θ s
    let D : ℝ := (p.d - 1) / r
    let lapU : ℝ := deriv (deriv U) r + D * deriv U r - (p.d - 1) / r ^ 2 * U r
    1 / 2 * r * deriv P r + deriv P r * U r + P r * (deriv U r + D * U r) = 0 ∧
    1 / 2 * P r * U r + 1 / 2 * r * deriv (fun s => P s * U s) r + deriv (fun s => P s * U s ^ 2) r
      + D * P r * U r ^ 2 + deriv (fun s => P s * p.R * Θ s) r = (2 * p.μ + p.lam) * lapU ∧
    P r * e r + 1 / 2 * r * deriv (fun s => P s * e s) r
      + deriv (fun s => U s * P s * e s + U s * P s * p.R * Θ s) r
      + D * (U r * P r * e r + U r * P r * p.R * Θ r) - p.κ * (deriv (deriv Θ) r + D * deriv Θ r)
      = 2 * p.μ * (deriv U r ^ 2 + (p.d - 1) / r ^ 2 * U r ^ 2) + p.lam * (deriv U r + D * U r) ^ 2
        + (2 * p.μ + p.lam) * lapU * U r

/-- Differentiability of the radial density, velocity and temperature fields at the origin. -/
def RegularAtOrigin (P U Θ : ℝ → ℝ) : Prop :=
  (∃ B, ∀ᶠ r in 𝓝[>] 0, P r ≤ B) ∧ Tendsto U (𝓝[>] 0) (𝓝 0) ∧ Tendsto (deriv Θ) (𝓝[>] 0) (𝓝 0)

theorem main : ∀ (p : Params) (P U Θ : ℝ → ℝ) (Pinf Uinf Tinf : ℝ),
    ContDiffOn ℝ 1 P (Ioi 0) → ContDiffOn ℝ 2 U (Ioi 0) → ContDiffOn ℝ 2 Θ (Ioi 0) →
    (∀ r > 0, 0 ≤ P r ∧ 0 ≤ Θ r) → SolvesProfileSystem p P U Θ → RegularAtOrigin P U Θ →
    Tendsto P atTop (𝓝 Pinf) → Tendsto (fun r => r * U r) atTop (𝓝 Uinf) →
    Tendsto (fun r => r ^ 2 * Θ r) atTop (𝓝 Tinf) →
    (Pinf = 0 ∨ MeasureTheory.IntegrableOn (fun r => r ^ (p.d - 1) * P r) (Ioi 0)) →
    ∀ r > 0, P r = 0 ∧ U r = 0 ∧ Θ r = 0 := by sorry

end OMA.S_arxiv_1911_00339_c2
