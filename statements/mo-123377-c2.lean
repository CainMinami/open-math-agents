-- corrects: mo-123377
import Mathlib

/-!
MathOverflow 123377 (jqka). Take g = sin with period 2T.
Reflection of the endpoint-inclusive grid leaves only real cosine sums.
The scalar polynomial below specifies the full spectrum with multiplicities.
-/
namespace OMA.S_mo_123377_c2
open Matrix Polynomial

noncomputable def phase (m : ℕ) (K : ℝ) (j : Fin m) : ℝ :=
  Real.pi * Real.sin (-K + j.val * (2*K / ((m : ℝ)-1)))

noncomputable def samples (n m : ℕ) (K : ℝ) : Matrix (Fin n) (Fin m) ℂ :=
  .of fun i j => Complex.exp (((i.val * phase m K j : ℝ) : ℂ) * Complex.I)

noncomputable def moment (m : ℕ) (K d : ℝ) : ℝ :=
  ∑ j : Fin m, Real.cos (d * phase m K j)

noncomputable def spectralPoly (n m : ℕ) (K : ℝ) : ℂ[X] :=
  ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
    ∏ i : Fin n, (if σ i = i then X - C (m : ℂ)
      else -C (moment m K ((↑(σ i).val : ℝ) - i.val) : ℂ))

theorem main : ∀ (n m : ℕ) (K T : ℝ), 0 < n → n < m → 0 < K → K ≤ T →
    Function.Periodic Real.sin (2*T) →
    let G := samples n m K * (samples n m K)ᴴ
    G.charpoly = spectralPoly n m K ∧
    ∀ z : ℂ, Module.End.HasEigenvalue G.toLin' z ↔ (spectralPoly n m K).IsRoot z := by sorry

end OMA.S_mo_123377_c2
