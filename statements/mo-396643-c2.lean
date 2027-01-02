-- corrects: mo-396643
import Mathlib

/-!
Is there any physics theory which is similar to these analogies?, https://mathoverflow.net/questions/396643
Credit: @pankajarm
This is a partial answer for the question's kernel `k(a,b) = gcd(a,b)² / (a b)`: in ordinary quantum mechanics the Gram
matrix `G` of `n` numbers, divided by `n`, is a density matrix (positive semidefinite, trace one). Proved:
(1) `G` is strictly positive definite for distinct positive integers, so it is a point of the space of SPD matrices;
(2) there are unit vectors `φ i` with `⟨φ i, φ j⟩ = k(x i, x j)` such that `G / n` and the density matrix
`(1/n) ∑ |φ i⟩⟨φ i|` of the equal mixture of these pure states are density matrices with the same characteristic
polynomial, hence the same measured values with multiplicity;
(3) reordering the numbers does not change the characteristic polynomial, and multiplying all of them by `c > 0` does
not change `G`.
The other kernel `2 gcd(a,b)/(a+b)`, the Riemannian geometry of the SPD matrices and the wider physical analogy are not
covered. Modelling: real matrices indexed by `Fin n`, `vecMulVec v v` is `|v⟩⟨v|`.
-/

namespace OMA.S_mo_396643_c2

open Matrix

/-- The Gram matrix of the kernel `gcd(a,b)² / (a b)` at the numbers `x 0, ..., x (n-1)`. -/
noncomputable def gcdGram {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Nat.gcd (x i) (x j) : ℝ) ^ 2 / ((x i : ℝ) * (x j : ℝ))

/-- A density matrix: positive semidefinite of trace one. -/
def IsDensity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

theorem main : ∀ (n : ℕ) (x : Fin n → ℕ), 0 < n → (∀ i, 0 < x i) →
    (Function.Injective x → (gcdGram x).PosDef) ∧
    (∃ φ : Fin n → (Fin n → ℝ), (∀ i j, φ i ⬝ᵥ φ j = gcdGram x i j) ∧ (∀ i, φ i ⬝ᵥ φ i = 1) ∧
      IsDensity ((n : ℝ)⁻¹ • gcdGram x) ∧ IsDensity ((n : ℝ)⁻¹ • ∑ i, vecMulVec (φ i) (φ i)) ∧
      ((n : ℝ)⁻¹ • gcdGram x).charpoly = ((n : ℝ)⁻¹ • ∑ i, vecMulVec (φ i) (φ i)).charpoly) ∧
    (∀ σ : Equiv.Perm (Fin n), (gcdGram (x ∘ σ)).charpoly = (gcdGram x).charpoly) ∧
    (∀ c : ℕ, 0 < c → gcdGram (fun i => c * x i) = gcdGram x) := by sorry

end OMA.S_mo_396643_c2
