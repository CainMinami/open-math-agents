-- corrects: mo-368623
import Mathlib

namespace OMA.S_mo_368623_c2

open scoped Matrix.Norms.Operator

noncomputable def root (x : ℝ) (n : ℕ) := x ^ (1 / (n : ℝ))

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def Jump (C : ℝ) (A : M 2) : Prop :=
  C * root ‖A ^ 2‖ 2 < root ‖A ^ 3‖ 3

/-! Every submultiplicative matrix norm is covered. Only positivity away
from zero, vanishing at zero and submultiplicativity are needed.
The two unbounded jumps use the induced infinity norm. -/
theorem main :
    (∀ (d : ℕ) (N : M d → ℝ), N 0 = 0 →
      (∀ X, X ≠ 0 → 0 < N X) → (∀ X Y, N (X * Y) ≤ N X * N Y) →
      ∃ f : M d → ℝ, ∀ A, 1 ≤ f A ∧ ∀ n m : ℕ, 0 < n → n < m →
        root (N (A ^ m)) m ≤ f A * root (N (A ^ n)) n) ∧
    (∀ C : ℝ, 0 < C →
      (∃ A : M 2, (∀ i j, 0 ≤ A i j) ∧ Jump C A) ∧
      (∃ A : M 2, (∃ i j, A i j < 0) ∧ (∃ i j, 0 < A i j) ∧ Jump C A)) := by
  sorry

end OMA.S_mo_368623_c2
