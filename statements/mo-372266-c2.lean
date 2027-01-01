-- corrects: mo-372266
import Mathlib

/-!
MathOverflow 372266, Length of the arc of a Fourier series.
The author asks for a more compact expression for numerical evaluation of (1).
Index k represents harmonic k+1. Precompute the complex coefficients once.
At each integration point evaluate one unit phasor z and use N Horner steps
with this same z. This eliminates both the double sum and the separate
trigonometric evaluations for each harmonic. The identity is exact on [0,1]
even when that interval does not contain a whole number of periods.
-/
namespace OMA.S_mo_372266_c2

noncomputable def omega (P : ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℕ) * (2 * Real.pi / P)

noncomputable def light (N : ℕ) (m P : ℝ) (A φ : ℕ → ℝ) (t : ℝ) : ℝ :=
  m + ∑ k ∈ Finset.range N, A k * Real.sin (omega P k * t + φ k)

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

noncomputable def coeff (P : ℝ) (A φ : ℕ → ℝ) (k : ℕ) : ℂ :=
  ↑(A k * omega P k) * phase (φ k)

noncomputable def horner (z : ℂ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => z * (c 0 + horner z (fun k => c (k + 1)) n)

theorem main : ∀ (N : ℕ) (m P : ℝ), 0 < P → ∀ (A φ : ℕ → ℝ),
    let c := coeff P A φ
    (∫ t in (0 : ℝ)..1, Real.sqrt (1 + deriv (light N m P A φ) t ^ 2)) =
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 +
      (horner (phase (2 * Real.pi / P * t)) c N).re ^ 2) := by sorry

end OMA.S_mo_372266_c2
