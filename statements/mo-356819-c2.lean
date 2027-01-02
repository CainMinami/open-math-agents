-- corrects: mo-356819
import Mathlib

/-!
Computing powers of a special matrix fast, https://mathoverflow.net/questions/356819
Credit: @pankajarm
This is a partial answer: the case of pairwise distinct diagonal entries, over any field (so over F_p). For an
upper triangular n x n matrix M with diagonal d_1, ..., d_n pairwise distinct, set
C_i = prod_{j != i} (d_i - d_j)^{-1} (M - d_j I) (the factors commute). Then M^k = sum_i d_i^k C_i for every k. So after computing
the n numbers (C_i)_{1n} once, each query (M^k)_{1n} = sum_i d_i^k (C_i)_{1n} costs n scalar powers, that is
O(n log k) field operations. The proof uses Lagrange interpolation and Cayley-Hamilton. The cost of the
preprocessing is not formalized, and repeated diagonal entries (as in the example) are not covered.
-/

namespace OMA.S_mo_356819_c2

/-- The Lagrange idempotent `C_i = ∏_{j ≠ i} (d_i - d_j)⁻¹ (M - d_j I)`. -/
noncomputable def proj {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    Matrix (Fin n) (Fin n) F :=
  (((List.finRange n).filter (· ≠ i)).map fun j => (M i i - M j j)⁻¹ • (M - M j j • 1)).prod

theorem main : ∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F),
    (∀ i j, j < i → M i j = 0) → Function.Injective (fun i => M i i) →
    ∀ k : ℕ, M ^ k = ∑ i, M i i ^ k • proj M i := by sorry

end OMA.S_mo_356819_c2
