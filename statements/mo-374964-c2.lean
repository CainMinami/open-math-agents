-- corrects: mo-374964
import Mathlib

/-!
Singularity of reproducing kernel for elliptic operator, https://mathoverflow.net/questions/374964
Credit: @pankajarm
Scalar model in a flat chart around `p = 0`. Let `h` be a nowhere zero `C²` harmonic function on an open set `Ω` containing
`0`, and let `L f = Δf + b · ∇f` with `b = 2∇h/h`. Proved: `G = h log|z|` satisfies the formal adjoint equation
`div(∇G - bG) = 0` at every point of `Ω` other than `0`; `G - h(0) log|z|` tends to `0` at the pole; and `G` has the guessed form
`c log|z| + H` near `0` with `H` differentiable at `0` if and only if `c = h(0)` and the drift `b` vanishes at `0`.
So in this family the logarithm with a constant coefficient is the right leading term, but the remainder is not
smooth when `b(0)` is nonzero. This is a partial answer: bundles, general first order terms, and the integral identity
defining the kernel are not covered. The parent statement treats `h = 1 + x`, whose idea is reused here.
-/

namespace OMA.S_mo_374964_c2

/-- Partial derivative in the first coordinate. -/
noncomputable def dx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => F (t, p.2)) p.1

/-- Partial derivative in the second coordinate. -/
noncomputable def dy (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => F (p.1, t)) p.2

/-- `log|z|` with the Euclidean norm. -/
noncomputable def logNorm (p : ℝ × ℝ) : ℝ := Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

/-- The drift `b = 2∇h/h`. -/
noncomputable def drift (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (2 * dx h p / h p, 2 * dy h p / h p)

/-- The formal adjoint `div(∇G - bG)` of `L f = Δf + b · ∇f`. -/
noncomputable def adjoint (b : ℝ × ℝ → ℝ × ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dx (fun q => dx G q - (b q).1 * G q) p + dy (fun q => dy G q - (b q).2 * G q) p

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ), IsOpen Ω → (0 : ℝ × ℝ) ∈ Ω → ContDiffOn ℝ 2 h Ω →
    (∀ p ∈ Ω, h p ≠ 0) → (∀ p ∈ Ω, dx (dx h) p + dy (dy h) p = 0) →
    (∀ p ∈ Ω, p ≠ 0 → adjoint (drift h) (fun q => h q * logNorm q) p = 0) ∧
    Filter.Tendsto (fun p => h p * logNorm p - h 0 * logNorm p) (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
    ∀ c : ℝ, (∃ H : ℝ × ℝ → ℝ, DifferentiableAt ℝ H 0 ∧
        ∀ᶠ p in nhdsWithin (0 : ℝ × ℝ) {0}ᶜ, h p * logNorm p = c * logNorm p + H p) ↔
      c = h 0 ∧ drift h 0 = 0 := by sorry

end OMA.S_mo_374964_c2
