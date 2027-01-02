-- corrects: mo-124631
import Mathlib

/-!
MathOverflow 124631, Simon Lentner. Reduction to mixed integer linear programming.
An assignment labels each indivisible job with its session and processor.
The original number of sessions m is unrestricted. The linear formulation uses
n²p binary variables and n continuous variables, with objective to minimize
the sum of the continuous variables. Equivalence at every budget B preserves
the optimum and infeasibility.
-/

namespace OMA.S_mo_124631_c2

variable {n m p : ℕ}

noncomputable def load (w : Fin n → ℝ) (a : Fin n → Fin m × Fin p)
    (s : Fin m) (k : Fin p) : ℝ :=
  ∑ j, if a j = (s, k) then w j else 0

noncomputable def duration (w : Fin n → ℝ) (a : Fin n → Fin m × Fin p)
    [NeZero p] (s : Fin m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (load w a s)

def Scheduled (w : Fin n → ℝ) (p : ℕ) [NeZero p] (W B : ℝ) : Prop :=
  ∃ (m : ℕ) (a : Fin n → Fin m × Fin p),
    (∀ s k, load w a s k ≤ W) ∧ (∑ s, duration w a s) ≤ B

def MILP (w : Fin n → ℝ) (p : ℕ) (W B : ℝ) : Prop :=
  ∃ (x : Fin n → Fin n × Fin p → ℝ) (t : Fin n → ℝ),
    (∀ j q, x j q = 0 ∨ x j q = 1) ∧
    (∀ j, ∑ q, x j q = 1) ∧
    (∀ s k, ∑ j, w j * x j (s, k) ≤ t s) ∧
    (∀ s, 0 ≤ t s ∧ t s ≤ W) ∧
    (∑ s, t s) ≤ B

theorem main :
    ∀ (n p : ℕ) [NeZero p] (w : Fin n → ℝ) (W B : ℝ),
      (∀ j, 0 ≤ w j) → 0 ≤ W →
      (Scheduled w p W B ↔ MILP w p W B) := by sorry

end OMA.S_mo_124631_c2
