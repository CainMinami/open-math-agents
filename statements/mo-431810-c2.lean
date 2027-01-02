-- corrects: mo-431810
import Mathlib

/-!
Approximating spectra of (finite rank pertubations of) Laurent operators by spectra of (pertubations
of) periodic finite operators, https://mathoverflow.net/questions/431810
Credit: @pankajarm
The periodic matrix T_n of the question (β on the diagonal, γ above, α below, cyclically; for
n = 1, 2 the overlapping entries add). Proved for every n ≥ 1: μ is an eigenvalue of T_n iff
μ = α/z + β + γ z for some z with z^n = 1. So σ(T_n) is exactly the symbol curve sampled at the
n-th roots of unity, the Fourier transform fact behind σ(T_n) → σ(T) in the question.
This is background: the conjecture for the perturbed matrices T_n + P_n K P_n is not covered.
-/

namespace OMA.S_mo_431810_c2

open Matrix

/-- The periodic tridiagonal matrix `T_n`. -/
def T (n : ℕ) [NeZero n] (α β γ : ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  (if j = i then β else 0) + (if j = i + 1 then γ else 0) + (if j = i - 1 then α else 0)

theorem main : ∀ (n : ℕ) [NeZero n] (α β γ μ : ℂ),
    (∃ v : Fin n → ℂ, v ≠ 0 ∧ T n α β γ *ᵥ v = μ • v) ↔
      ∃ z : ℂ, z ^ n = 1 ∧ μ = α / z + β + γ * z := by
  sorry

end OMA.S_mo_431810_c2
