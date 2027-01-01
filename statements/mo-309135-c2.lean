-- corrects: mo-309135
import Mathlib

/-!
Richard Stanley, https://mathoverflow.net/questions/309135

The question asks what is known in the entire intermediate range. We give
two-sided bounds for every such k and determine the maximum exactly for k = 2.
Complex eigenvalues are counted with algebraic multiplicity, as in the
nonsingularity endpoint. No exact formula for k > 2 is claimed.
-/

namespace OMA.S_mo_309135_c2

noncomputable def nonzeroCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (· ≠ 0)).card

def dimensions (n k : ℕ) : Set ℕ :=
  {d | ∃ V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
    (∀ A ∈ V, A ≠ 0 → k ≤ nonzeroCount A) ∧ Module.finrank ℝ V = d}

theorem main :
    ∀ n k : ℕ, 1 < k → k < n →
      ∃ r : ℕ, IsGreatest (dimensions n k) r ∧
        n - k + 1 ≤ r ∧ r ≤ n.choose 2 + (n - k + 1) ∧
        (k = 2 → r = n.choose 2 + (n - 1)) := by
  sorry

end OMA.S_mo_309135_c2
