-- corrects: mo-321210
import Mathlib

/-!
For https://mathoverflow.net/questions/321210 we take preservation in the
additive sense of the trace example. One associative, commutative operation
on matrices of the original size works simultaneously for all the coefficients.
Mathlib uses det(tI - M), so the sign for the k-th coefficient is (-1)^k.
-/
namespace OMA.S_mo_321210_c2

open Polynomial

noncomputable def sigma {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) : R :=
  (-1 : R)^k * M.charpoly.coeff (n - k)

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
    ∃ op : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R →
        Matrix (Fin n) (Fin n) R,
      (∀ A B, op A B = op B A) ∧
      (∀ A B C, op (op A B) C = op A (op B C)) ∧
      (∀ A B, (op A B).charpoly = A.charpoly + B.charpoly - X^n) ∧
      (∀ A B k, 1 ≤ k → k ≤ n → sigma (op A B) k = sigma A k + sigma B k) := by sorry

end OMA.S_mo_321210_c2
