-- corrects: mo-495692
import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.S_mo_495692_c2

/-- The Loewner order on complex square matrices: `X ≼ Y` iff `Y - X` is positive
semidefinite. -/
def LoewnerLE {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (Y - X).PosSemidef

/-- Ando's set for the pair `(A, B)`: the Hermitian matrices `X` such that the block matrix
`[[A, X], [X, B]]` is positive semidefinite. -/
def AndoSet {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {X | X.IsHermitian ∧ (fromBlocks A X X B).PosSemidef}

/-- For positive definite `A, B`, the geometric mean `A # B` is the unique positive definite
solution `X` of the Riccati equation `X A⁻¹ X = B`; equivalently
`A # B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`. -/
def IsPDGeomMean {m : ℕ} (A B X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  X.PosDef ∧ X * A⁻¹ * X = B

/-- Replace zero eigenvalues of the positive square root by one. -/
noncomputable def scale {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :=
  cfc (fun x : ℝ => if x = 0 then 1 else x) R

/-- Reciprocal spectral scaling, including the identity on the kernel. -/
noncomputable def unscale {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :=
  cfc (fun x : ℝ => if x = 0 then 1 else x⁻¹) R

/-- A finite spectral formula. The normalized summands add to a projection
and commute, even when the inputs have different ranges. -/
noncomputable def exactMean {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :=
  let R := CFC.sqrt (A + B)
  let U := unscale R
  scale R * CFC.sqrt ((U * A * U) * (U * B * U)) * scale R

/-- The explicit formula gives both the Ando maximum and the regularized mean. -/
theorem main :
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (_ : A.PosSemidef) (_ : B.PosSemidef),
      let G := exactMean A B
      G ∈ AndoSet A B ∧ (∀ X ∈ AndoSet A B, LoewnerLE X G) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X, IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) X) ∧
      ∀ g : ℝ → Matrix (Fin m) (Fin m) ℂ,
        (∀ ε : ℝ, 0 < ε → IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) (g ε)) →
        Tendsto g (𝓝[>] 0) (𝓝 G) := by sorry

end OMA.S_mo_495692_c2
