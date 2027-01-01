-- corrects: mo-214771
import Mathlib

/-!
MathOverflow 214771. We interpret “much less” as little-o for the
numbers of distinct entries in the two tables.
-/
namespace OMA.S_mo_214771_c2

def table (op : ℕ → ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun p => op p.1 p.2)

theorem main :
    Filter.Tendsto (fun n : ℕ =>
      ((table Nat.lcm n).card : ℝ) / ((table Nat.mul n).card : ℝ))
      Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_214771_c2
