-- corrects: mo-445329
import Mathlib

/-!
What's the purpose of the operator (Δ⁻¹+λ)⁻¹ in Tomita-Takesaki modular theory?, https://mathoverflow.net/questions/445329
Credit: @pankajarm
Partial answer: the correct form of the resolvent relation, with its norm bound, for the algebra of n × n matrices only.
The algebra acts by left multiplication on the n × n matrices with the Hilbert-Schmidt inner product, and Ω = W is any
invertible matrix. The relation is about vectors: for each A and t > 0 there is exactly one C, acting by right
multiplication (so in the commutant), with (SS* + t)(ΩC) = AΩ, and the operator norms satisfy 2 √t ‖C‖ ≤ ‖A‖.
`main` also checks S(BΩ) = B*Ω, that `F` is the antilinear adjoint of S, that the commutant is exactly the right
multiplications, and the formula A = W*⁻¹ C W* + t W C W⁻¹. General von Neumann algebras are not treated.
-/

namespace OMA.S_mo_445329_c2

open scoped Matrix.Norms.L2Operator
open Matrix

/-- The Hilbert-Schmidt inner product, antilinear in the first variable. -/
def hs {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, star (X i j) * Y i j

/-- The Tomita operator `BΩ ↦ B*Ω` for `Ω = W` invertible, so `B = X W⁻¹` for the vector `X`. -/
noncomputable def S {n : ℕ} (W X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (X * W⁻¹)ᴴ * W

/-- The antilinear adjoint `S*` of `S`. -/
noncomputable def F {n : ℕ} (W Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := W * (W⁻¹ * Y)ᴴ

theorem main : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ), IsUnit W →
    (∀ B, S W (B * W) = Bᴴ * W) ∧
    (∀ X Y, hs (S W X) Y = hs (F W Y) X) ∧
    (∀ T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      (∀ B X : Matrix (Fin n) (Fin n) ℂ, T (B * X) = B * T X) ↔ ∃ C, ∀ X, T X = X * C) ∧
    ∀ t : ℝ, 0 < t → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ∃ C, S W (F W (W * C)) + (t : ℂ) • (W * C) = A * W ∧
        (∀ C', S W (F W (W * C')) + (t : ℂ) • (W * C') = A * W → C' = C) ∧
        A = (Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹) ∧
        2 * √t * ‖C‖ ≤ ‖A‖ := by sorry

end OMA.S_mo_445329_c2
