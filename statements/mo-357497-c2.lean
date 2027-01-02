-- corrects: mo-357497
import Mathlib

/-!
Signature of a non-compact manifold, https://mathoverflow.net/questions/357497
Credit: @pankajarm
`M` is glued from `n` pieces by integers `m₁, ..., m_{n-1}` read off from `v₀, ..., v_n ∈ ℤ²` with
`det(v_{k-1}, v_k) = (-1)^k`. The source asks for the signature of `M` and names the spheres `R₁, ..., R_{n-1}` that
form a basis of `H₂(M)`. Oriented suitably, `R_k` and `R_{k+1}` meet once, `R_k · R_k = (-1)^k m_k`, all other
intersections are empty. `main` takes the quadratic form with this matrix and proves, for every `n ≥ 1`:
its signature is `∑_{k=1}^{n-1} (-1)^k sgn(det(v₀, v_k) det(v₀, v_{k+1}))`, and it is nondegenerate (the positive and
negative index add up to `n - 1`) exactly when `det(v₀, v_n) ≠ 0`.
This is a partial answer: it is the algebraic computation. That this matrix is the intersection form of `M` (up to the
choice of orientation of `M`, which changes the overall sign) is explained here but not formalized.
-/

namespace OMA.S_mo_357497_c2

/-- The matrix with columns `x` and `y`. -/
def colMat (x y : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![x 0, y 0; x 1, y 1]

/-- `v₀, ..., v_n` satisfy the determinant condition and `m₁, ..., m_{n-1}` are the gluing integers of the source. -/
def IsGluingData (n : ℕ) (v : ℕ → Fin 2 → ℤ) (m : ℕ → ℤ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ n → (colMat (v (k - 1)) (v k)).det = (-1) ^ k) ∧
  ∀ k, 1 ≤ k → k + 1 ≤ n → (colMat (v (k - 1)) (v k))⁻¹ * colMat (v k) (v (k + 1)) = !![0, 1; 1, m k]

/-- The intersection matrix of the spheres `R₁, ..., R_{n-1}`; the index `i : Fin (n - 1)` stands for `R_{i+1}`. -/
def intersectionMatrix (n : ℕ) (m : ℕ → ℤ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun i j =>
  if i = j then (-1) ^ (i.val + 1) * (m (i.val + 1) : ℝ)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- The intersection form on `H₂(M; ℝ)` in the basis `R₁, ..., R_{n-1}`. -/
noncomputable def intersectionForm (n : ℕ) (m : ℕ → ℤ) : QuadraticForm ℝ (Fin (n - 1) → ℝ) :=
  (intersectionMatrix n m).toQuadraticForm'

theorem main : ∀ (n : ℕ) (v : ℕ → Fin 2 → ℤ) (m : ℕ → ℤ), 1 ≤ n → IsGluingData n v m →
    (sigPos (intersectionForm n m) : ℤ) - (sigNeg (intersectionForm n m) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (-1) ^ k * ((colMat (v 0) (v k)).det * (colMat (v 0) (v (k + 1))).det).sign ∧
    (sigPos (intersectionForm n m) + sigNeg (intersectionForm n m) = n - 1 ↔
      (colMat (v 0) (v n)).det ≠ 0) := by sorry

end OMA.S_mo_357497_c2
