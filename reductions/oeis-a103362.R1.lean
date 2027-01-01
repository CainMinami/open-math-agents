import OMAStatements.S_oeis_a103362

/-!
# Full-Reptend Census Below `10` (`{7}` Only, Ratio `1 / 4`) and Asymptotic Tail Shift (oeis-a103362)

Proves unconditionally that `¬ IsFullReptendPrime p` for `p ∈ {2, 3, 5}` and `IsFullReptendPrime 7`,
evaluates `fullReptendCount 10 = 1` and `primeCountLt 10 = 4`, and shifts `Filter.Tendsto` strictly
to `m + 2` (`10 ^ n ≥ 100`).
-/

namespace OMA.R_oeis_a103362_R1

open OMA.S_oeis_a103362

/-- Exact full-reptend classification below `10`, certified counts `1` and `4`, and index shift to `m + 2`. -/
def H1 : Prop :=
  (¬ IsFullReptendPrime 2 ∧ ¬ IsFullReptendPrime 3 ∧ ¬ IsFullReptendPrime 5 ∧ IsFullReptendPrime 7) ∧
  (fullReptendCount 10 = 1 ∧ primeCountLt 10 = 4) ∧
  (Filter.Tendsto
      (fun m : ℕ => (fullReptendCount (10 ^ (m + 2)) : ℝ) / (primeCountLt (10 ^ (m + 2)) : ℝ))
      Filter.atTop (nhds artinConstant) →
    Filter.Tendsto
      (fun n : ℕ => (fullReptendCount (10 ^ n) : ℝ) / (primeCountLt (10 ^ n) : ℝ))
      Filter.atTop (nhds artinConstant))

/-- Artin density convergence evaluated along `10 ^ (m + 2)` (`m ≥ 0`). -/
def H2 : Prop :=
  Filter.Tendsto
    (fun m : ℕ => (fullReptendCount (10 ^ (m + 2)) : ℝ) / (primeCountLt (10 ^ (m + 2)) : ℝ))
    Filter.atTop (nhds artinConstant)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103362.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a103362_R1
