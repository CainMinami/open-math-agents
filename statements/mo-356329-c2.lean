-- corrects: mo-356329
import Mathlib

/-!
MathOverflow 356329. Indices distinguish repeated values. Each item chooses one
group (equivalently a row of one-hot binary variables). In the indicator MILP,
group sizes are column totals and each binary choice switches between two
linear equations for z. Only stages 0 through n are used. Maximize y n.
We compare the full sets of attainable objective values. For arbitrary signed
inputs even an unlimited algorithm cannot guarantee a strict fraction of OPT
in the usual sense output ≥ c * OPT, 0 < c < 1. This does not address the
different problem with nonnegative inputs or the running time of exact search.
-/
namespace OMA.S_mo_356329_c2
open Finset

def Balanced (m n : ℕ) (p : Fin (m*n) → Fin n) : Prop :=
  ∀ j < n, (univ.filter fun i => (p i).val = j).card = m

noncomputable def score (m n : ℕ) (a : Fin (m*n) → ℝ) (p : Fin (m*n) → Fin n) : ℝ :=
  ∏ j ∈ range n, ∑ i ∈ univ.filter (fun i => (p i).val = j), a i

def indicatorModel (m n : ℕ) (a : Fin (m*n) → ℝ) (v : ℝ) : Prop :=
  ∃ (p : Fin (m*n) → Fin n) (y : ℕ → ℝ) (z : ℕ → Fin (m*n) → ℝ),
    Balanced m n p ∧ y 0 = 1 ∧ y n = v ∧
    ∀ j < n, (∀ i, z j i = if (p i).val = j then y j else 0) ∧
      y (j+1) = ∑ i, a i * z j i

theorem main :
    (∀ m n : ℕ, 0 < m → 0 < n → ∀ (a : Fin (m*n) → ℝ) (v : ℝ),
      (∃ p, Balanced m n p ∧ score m n a p = v) ↔ indicatorModel m n a v) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      ¬ ∃ A : ∀ m n : ℕ, (Fin (m*n) → ℝ) → Fin (m*n) → Fin n,
        ∀ m n : ℕ, 0 < m → 0 < n → ∀ a,
          Balanced m n (A m n a) ∧
          ∀ p, Balanced m n p → c * score m n a p ≤ score m n a (A m n a)) := by sorry

end OMA.S_mo_356329_c2
