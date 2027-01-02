-- corrects: mo-326854
import Mathlib

/-!
# Nonuniqueness for the Kolmogorov equation without a growth restriction

MathOverflow 326854, Joker123 (CC BY-SA 4.0), https://mathoverflow.net/questions/326854
Adapted from the statement by @dzako.

For constant Lipschitz coefficients σ = √2, μ = 0 and continuous zero initial data,
the one-dimensional equation is the heat equation. We address the question about
additional solutions by exhibiting nonuniqueness among classical solutions, with
no growth restriction. The witness must differ from zero at a strictly positive
time in the domain of the PDE. Values at negative times play no role.
-/

namespace OMA.S_mo_326854_c2

/-- The diffusion coefficient of the example, `σ ≡ √2`. -/
noncomputable def σ (_x : ℝ) : ℝ := Real.sqrt 2

/-- The drift of the example, `μ ≡ 0`. -/
def μ (_x : ℝ) : ℝ := 0

/-- The initial value of the example, `φ ≡ 0`. -/
def φ (_x : ℝ) : ℝ := 0

/-- `u` (a function of time `t` and space `x`) is a classical solution on `[0, ∞) × ℝ` of
`u_t = ½ σ² u_xx + μ u_x` with `u(0, ·) = φ`. -/
def IsClassicalSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ x : ℝ, u 0 x = φ x) ∧
  (∀ t : ℝ, 0 < t → ∀ x : ℝ, DifferentiableAt ℝ (fun s => u s x) t ∧
    DifferentiableAt ℝ (fun y => u t y) x ∧ DifferentiableAt ℝ (deriv (fun y => u t y)) x) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u p.1 y) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (fun y => u p.1 y)) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s => u s x) t =
    1 / 2 * σ x ^ 2 * deriv (deriv (fun y => u t y)) x + μ x * deriv (fun y => u t y) x

theorem main :
    IsClassicalSolution (fun _ _ => 0) ∧
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution u ∧ ∃ t x : ℝ, 0 < t ∧ u t x ≠ 0 := by
  sorry

end OMA.S_mo_326854_c2
