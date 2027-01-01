-- corrects: mo-245652
import Mathlib

namespace OMA.S_mo_245652_c2

def Admissible {r : ℕ} (x : Fin r → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, 0 < x i ∧ x i < 1) ∧ LinearIndependent ℚ x

noncomputable def value {r N : ℕ} (x : Fin r → ℝ) (a : Fin r → Fin (N+1)) : ℝ :=
  ∑ i, ((a i).val : ℝ) * x i

def Gaps {r : ℕ} (N : ℕ) (x : Fin r → ℝ) : Set ℝ :=
  {d | ∃ a b : Fin r → Fin (N+1), a ≠ b ∧ |value x a - value x b| = d}

/-!
For the question at https://mathoverflow.net/questions/245652, the optimal
separation is a supremum. Compute it to arbitrary accuracy by enumerating
weakly increasing digit tuples k and maximizing the minimum gap at k/M.
In a winning cell choose coordinates from right to left, above their lower
endpoints, below both their upper endpoints and the next coordinate, avoiding
the rational span of the coordinates already chosen. Every admissible choice
in this cell is within 2rN/M of the global optimum.
-/

noncomputable def sep {r : ℕ} (N : ℕ) (x : Fin r → ℝ) := sInf (Gaps N x)

noncomputable def grid {r M : ℕ} (k : Fin r → Fin M) (i : Fin r) : ℝ :=
  (k i).val / (M : ℝ)

def Cell {r M : ℕ} (k : Fin r → Fin M) (x : Fin r → ℝ) : Prop :=
  Admissible x ∧ ∀ i, grid k i < x i ∧ x i < grid k i + 1 / (M : ℝ)

theorem main :
    ∀ (r N : ℕ), 5 ≤ r → 5 ≤ N →
    ∃ S : ℝ, IsLUB {d | ∃ x : Fin r → ℝ, Admissible x ∧ sep N x = d} S ∧
      (∀ x : Fin r → ℝ, Admissible x →
        IsLeast (Gaps N x) (sep N x) ∧ 0 < sep N x ∧ sep N x < S) ∧
      ∀ M : ℕ, 0 < M →
        (∃ k : Fin r → Fin M, Monotone k ∧
          ∀ j : Fin r → Fin M, Monotone j → sep N (grid j) ≤ sep N (grid k)) ∧
        ∀ k : Fin r → Fin M, Monotone k →
          (∀ j : Fin r → Fin M, Monotone j → sep N (grid j) ≤ sep N (grid k)) →
          |sep N (grid k) - S| ≤ (r : ℝ) * N / M ∧
          (∃ x, Cell k x) ∧
          ∀ x, Cell k x → S - sep N x ≤ 2 * (r : ℝ) * N / M := by sorry

end OMA.S_mo_245652_c2
