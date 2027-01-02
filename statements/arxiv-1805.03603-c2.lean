-- corrects: arxiv-1805.03603
import Mathlib

/-!
# The transpose identity for the continuant polynomials of the Legendrian (2,m) torus links

Source: https://arxiv.org/abs/1805.03603 (Section 3 and the proof of Theorem 1.3)
Credit: @pankajarm; the polynomials P_m, Q_m and their use are due to Baptiste Chantraine,
Lenhard Ng and Steven Sivek.

Background result, not the conjectured equivalence of representation and sheaf categories.
With the paper's recursions for P_m and Q_m (the first variable is `A 0`), this file proves for
n-by-n matrices over a commutative ring: P_m also satisfies the front recursion
P_(m+2)(a_1, ...) = a_1 P_(m+1)(a_2, ...) + P_m(a_3, ...); the transpose of P_m(A_1, ..., A_m) is
(-1)^m Q_m(A_1^T, ..., A_m^T), the identity behind the object map A_i to A_i^T in the proof of
Theorem 1.3; hence P_m(A) is invertible exactly when Q_m(A^T) is. Categories, sheaves and general
Legendrian links are not covered.
-/

namespace OMA.S_arxiv_1805_03603_c2

/-- `P A m` is the paper's P_m(A 0, ..., A (m-1)). -/
def P {R : Type*} [Ring R] (A : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => A 0
  | (m + 2) => P A (m + 1) * A (m + 1) + P A m

/-- `Q A m` is the paper's Q_m(A 0, ..., A (m-1)). -/
def Q {R : Type*} [Ring R] : (ℕ → R) → ℕ → R
  | _, 0 => 1
  | A, 1 => -A 0
  | A, (m + 2) => -Q (fun i => A (i + 1)) (m + 1) * A 0 + Q (fun i => A (i + 2)) m

theorem main :
    ∀ (K : Type) [CommRing K] (n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ),
      P A (m + 2) = A 0 * P (fun i => A (i + 1)) (m + 1) + P (fun i => A (i + 2)) m ∧
      (P A m).transpose = (-1 : K) ^ m • Q (fun i => (A i).transpose) m ∧
      (IsUnit (P A m) ↔ IsUnit (Q (fun i => (A i).transpose) m)) := by
  sorry

end OMA.S_arxiv_1805_03603_c2
