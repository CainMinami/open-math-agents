-- corrects: mo-359597
import Mathlib

namespace OMA.S_mo_359597_c2

/-- Distinct sums in [1,n] of exactly i positive k-smooth integers strictly below n.
The same summand may occur several times. -/
noncomputable def sumsetBelow (k n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun t =>
    ∃ a : Fin i → ℕ, (∀ j, a j < n ∧ a j ∈ Nat.smoothNumbers (k + 1)) ∧
      ∑ j, a j = t

/-- Explicit two-sided bounds for every number of summands, including i = 2.
For fixed k ≥ 2 and i ≥ 1 both bounds have order (log n)^(π(k) * i).
For k < 2 they coincide at 1 throughout the feasible range. -/
theorem main : ∀ k n i : ℕ,
    if 2 ≤ n ∧ 1 ≤ i ∧ i ≤ n then
      (Nat.log (primorial k) n / i) ^ ((Nat.primesLE k).card * i) ≤
        (sumsetBelow k n i).card ∧
      (sumsetBelow k n i).card ≤
        min (n + 1 - i) ((Nat.log 2 n + 1) ^ ((Nat.primesLE k).card * i))
    else (sumsetBelow k n i).card = 0 := by
  sorry

end OMA.S_mo_359597_c2
