-- corrects: mo-405409
import Mathlib

/-!
The calculation of permanent of a matrix, https://mathoverflow.net/questions/405409
Credit: @pankajarm
Partial answer: cheap facts that settle some cases of "is perm A zero?" for a (1,-1,0)-matrix `A`, following
comments of Max Alekseyev. Proved: perm A ≡ det A and perm A ≡ perm |A| (mod 2); |perm A| ≤ perm |A|; perm |A| is
the number of permutations σ with every `A (σ i) i` nonzero; so an odd determinant forces perm A ≠ 0.
A decision method for all matrices is not covered. `Matrix.permanent` sums `∏ i, A (σ i) i` over all σ.
-/

namespace OMA.S_mo_405409_c2

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, A i j = 1 ∨ A i j = -1 ∨ A i j = 0) →
        (2 ∣ A.permanent - A.det) ∧
        (2 ∣ A.permanent - (Matrix.of fun i j => |A i j|).permanent) ∧
        |A.permanent| ≤ (Matrix.of fun i j => |A i j|).permanent ∧
        (Matrix.of fun i j => |A i j|).permanent =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, A (σ i) i ≠ 0).card : ℤ) ∧
        (Odd A.det → A.permanent ≠ 0) := by
  sorry

end OMA.S_mo_405409_c2
