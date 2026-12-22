import OMAStatements.S_oeis_a368161

/-!
# Exact Perfect-Power Enumeration (`1, 4, 8, 9, 16`) Discharging `n = 1` and `n = 2` (oeis-a368161)

Evaluates `Nat.nth PPow 0..4 = [1, 4, 8, 9, 16]`, unconditionally discharging `n = 1` (`i = 0`, sum `1 = 1^2`)
and `n = 2` (`i = 3`, sum `9 + 16 = 25 = 5^2`) and reducing `oeis-a368161` strictly to `3 ≤ n`.
-/

namespace OMA.R_oeis_a368161_R1

open OMA.S_oeis_a368161

/-- Unconditional verification of `∃ i, PPow (∑_{k < n} Nat.nth PPow (i + k))` for `n = 1` and `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∃ i : ℕ, PPow (∑ k ∈ Finset.range n, Nat.nth PPow (i + k))

/-- Consecutive perfect-power sum conjecture restricted strictly to `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ i : ℕ, PPow (∑ k ∈ Finset.range n, Nat.nth PPow (i + k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368161.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a368161_R1
