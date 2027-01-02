-- corrects: arxiv-2105.00737
import Mathlib

/-!
Quasi-stationary solutions of the surface quasi-geostrophic equation, https://arxiv.org/abs/2105.00737 (Zhi-Min Chen)
Credit: @pankajarm

Question: for the supercritical dissipative SQG equation `∂ₜθ + u·∇θ + κ(-Δ)^α θ = 0`, `u = (∂_y, -∂_x)(-Δ)^{-1/2}θ`,
`κ > 0`, `0 ≤ α < 1/2`, "the problem on the existence of large global regular solutions remains open": do smooth
initial data of arbitrary size have global smooth solutions?

Partial answer: yes, with no size restriction, for one special class of data on the torus. `main` says: if the initial
datum is a real trigonometric polynomial such that any two of its frequencies `k, l` are parallel or have equal length,
then there is a global smooth solution with this datum, namely the one in which each mode decays by the factor
`exp(-κ |k|^{2α} t)`. The amplitudes `a k`, `b k` are arbitrary. (Concretely: all nonzero frequencies lie on one line
through the origin, or all on one circle around it.) For these data the nonlinear term cancels, so the theorem says nothing about data
for which it does not; general smooth data remain open, and uniqueness is not claimed. This is a mild variant of
Theorem 2.1 of the paper, which treats frequencies on a line (also infinitely many) and up to eight modes on a circle; here every finite set of
frequencies on a circle is allowed, and the operators are defined on arbitrary functions.

Modelling: functions of `(x, y)` with period `2π` in both variables. `(-Δ)^s` acts through the Fourier coefficients
(integrals over `[0, 2π]²`) by the multiplier `|k|^{2s}`; `(-Δ)^{-1/2}` has multiplier `1/|k|`, and 0 at `k = 0`. At `α = 0`
the dissipation is `κθ`. A global smooth solution is a `C^∞` function of `(t, x, y)`, periodic in `x` and `y`, that
satisfies the equation pointwise for all `t ≥ 0`.
The parent stated the cancellation of a double series from the proof of Theorem 2.1, without the equation itself.
-/

namespace OMA.S_arxiv_2105_00737_c2

/-- Length of a frequency. -/
noncomputable def len (k : ℤ × ℤ) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- The Fourier mode `exp(i(k₁x + k₂y))`. -/
noncomputable def mode (k : ℤ × ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y))

/-- Fourier coefficient on the torus `[0, 2π]²`. -/
noncomputable def coeff (f : ℝ → ℝ → ℝ) (k : ℤ × ℤ) : ℂ :=
  (∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, (f x y : ℂ) * mode (-k) x y) /
    (2 * Real.pi) ^ 2

/-- Fourier multiplier operator with real symbol `m`. -/
noncomputable def multiplier (m : ℤ × ℤ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∑' k : ℤ × ℤ, (m k : ℂ) * coeff f k * mode k x y).re

/-- `(-Δ)^α`. -/
noncomputable def fracLap (α : ℝ) : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
  multiplier fun k => len k ^ (2 * α)

/-- `(-Δ)^{-1/2}`, with value 0 on constants. -/
noncomputable def invSqrtLap : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
  multiplier fun k => (len k)⁻¹

/-- Advection term `u·∇θ` with `u = (∂_y, -∂_x)(-Δ)^{-1/2}θ`. -/
noncomputable def advection (θ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' => invSqrtLap θ x y') y * deriv (fun x' => θ x' y) x -
    deriv (fun x' => invSqrtLap θ x' y) x * deriv (fun y' => θ x y') y

/-- Global smooth solutions `θ t x y` of the dissipative SQG equation on the torus. -/
def IsGlobalSmoothSolution (κ α : ℝ) (θ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => θ p.1 p.2.1 p.2.2) ∧
  (∀ t x y, θ t (x + 2 * Real.pi) y = θ t x y ∧ θ t x (y + 2 * Real.pi) = θ t x y) ∧
  ∀ t x y, 0 ≤ t →
    deriv (fun s => θ s x y) t + advection (θ t) x y + κ * fracLap α (θ t) x y = 0

/-- The trigonometric polynomial with frequencies in `S` and coefficients `a`, `b`. -/
noncomputable def trigPoly (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ) (x y : ℝ) : ℝ :=
  ∑ k ∈ S, (a k * Real.cos (k.1 * x + k.2 * y) + b k * Real.sin (k.1 * x + k.2 * y))

theorem main :
    ∀ (κ α : ℝ), 0 < κ → 0 ≤ α →
    ∀ (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ),
      (∀ k ∈ S, ∀ l ∈ S, k.1 * l.2 = k.2 * l.1 ∨ k.1 ^ 2 + k.2 ^ 2 = l.1 ^ 2 + l.2 ^ 2) →
      ∃ θ : ℝ → ℝ → ℝ → ℝ, IsGlobalSmoothSolution κ α θ ∧ θ 0 = trigPoly S a b ∧
        ∀ t, θ t = trigPoly S (fun k => Real.exp (-κ * len k ^ (2 * α) * t) * a k)
          (fun k => Real.exp (-κ * len k ^ (2 * α) * t) * b k) := by sorry

end OMA.S_arxiv_2105_00737_c2
