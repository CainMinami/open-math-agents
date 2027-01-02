-- corrects: arxiv-1811.10975
import Mathlib

/-!
# Laser flash inversion: the intensity enters linearly and can be profiled out exactly

Source: https://arxiv.org/abs/1811.10975
Credit: @pankajarm; the model (explicit time stepping for the discretized heat equation, unknown
conductivity and laser intensity, rear-face temperature record) is from James Rynn, Simon Cotter,
Catherine E Powell and Louise Wright.

`main` proves: the rear-face record is the intensity times polynomials in the conductivity (the
structure behind the surrogate), and for each fixed conductivity with a nonzero unit-intensity
record the least-squares misfit in the intensity `a` exceeds its value at the explicit intensity
`a0 = (sum y g) / (sum g^2)` by exactly `(sum g^2) (a - a0)^2`, so `a0` is the unique minimizer.
This is a partial, structural result: posterior sampling, the surrogate error and the actual
determination of the diffusivity from data are not covered.
-/

namespace OMA.S_arxiv_1811_10975_c2

/-- Explicit time steps of the discretized heat equation, as in the parent statement.
The parameter is (conductivity, intensity). -/
noncomputable def temp {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (p : ℝ × ℝ) : ℕ → Fin d → ℝ
  | 0, _ => 0
  | t+1, i => temp dt D H b p t i + dt * (p.2 * b t i -
      ∑ j, (p.1 * D i j + H i j) * temp dt D H b p t j)

/-- The weighted rear-face record at the observation times. -/
noncomputable def record {d n : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (times : Fin n → ℕ) (p : ℝ × ℝ) (k : Fin n) : ℝ :=
  ∑ i, w i * temp dt D H b p (times k) i

/-- Sum of squared residuals. -/
noncomputable def misfit {d n : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (times : Fin n → ℕ) (y : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ k, (y k - record dt D H b w times p k) ^ 2

theorem main : ∀ (d n : ℕ) (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (times : Fin n → ℕ),
    (∃ P : Fin n → Polynomial ℝ, ∀ (p : ℝ × ℝ) k,
      record dt D H b w times p k = p.2 * (P k).eval p.1) ∧
    ∀ (κ : ℝ) (y : Fin n → ℝ),
      let g := fun k => record dt D H b w times (κ, 1) k
      let a0 := (∑ k, y k * g k) / (∑ k, g k ^ 2)
      (∑ k, g k ^ 2) ≠ 0 →
      ∀ a : ℝ, misfit dt D H b w times y (κ, a) =
        misfit dt D H b w times y (κ, a0) + (∑ k, g k ^ 2) * (a - a0) ^ 2 ∧
        (misfit dt D H b w times y (κ, a) = misfit dt D H b w times y (κ, a0) → a = a0) := by
  sorry

end OMA.S_arxiv_1811_10975_c2
