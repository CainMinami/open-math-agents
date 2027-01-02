-- corrects: mo-76036
import Mathlib

/-!
For MathOverflow 76036, use the elementary symmetric coordinates of the orbit
product. The inverse of the fundamental theorem is applied to a formal polynomial
built from M alone. Its evaluation at signed characteristic coefficients needs
neither eigenvalues nor a choice of ordering, even at repeated roots.
-/
namespace OMA.S_mo_76036_c2

open MvPolynomial
noncomputable section
variable {n : ℕ}

def orbitPoly (M : Matrix (Fin n) (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∏ σ : Equiv.Perm (Fin n), rename σ
    (M.map (C : ℂ →+* MvPolynomial (Fin n) ℂ) - Matrix.diagonal X).det

def signedCoeffs (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ :=
  (-1) ^ (i.val + 1) * M.charpoly.coeff (n - (i.val + 1))

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    ∃ h : (orbitPoly M).IsSymmetric, ∀ l : Fin n → ℂ,
      M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i)) →
      ∏ σ : Equiv.Perm (Fin n), (M - Matrix.diagonal (fun i => l (σ i))).det =
        aeval (signedCoeffs M)
          ((esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).symm ⟨orbitPoly M, h⟩) := by sorry

end
end OMA.S_mo_76036_c2
