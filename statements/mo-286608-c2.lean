-- corrects: mo-286608
import Mathlib

/-!
MathOverflow 286608. For each extreme real root of det(A - tI), test the
cofactors within each row. Their common modulus must be strictly positive.
The eigenvector condition concerns every nonzero vector in the eigenspace.
-/

namespace OMA.S_mo_286608_c2

open Matrix

def Flat {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ i j, ‖v i‖ = ‖v j‖

def RealSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {t | (A - (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0}

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (_ : A.IsHermitian) (t : ℝ),
    (IsLeast (RealSpectrum A) t ∨ IsGreatest (RealSpectrum A) t) →
    ((∀ v : Fin n → ℂ, v ≠ 0 → A *ᵥ v = (t : ℂ) • v → Flat v) ↔
      ∀ k : Fin n, (let B := A - (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
        B.adjugate k k ≠ 0 ∧ ∀ i j, ‖B.adjugate i k‖ = ‖B.adjugate j k‖)) := by
  sorry

end OMA.S_mo_286608_c2
