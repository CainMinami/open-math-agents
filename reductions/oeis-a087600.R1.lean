import OMAStatements.S_oeis_a087600

/-!
# Certified Non-Vanishing Prefix (`1 ≤ n ≤ 3`) for Digit-Difference Triangular Numbers (oeis-a087600)

Evaluates `a 1 ≠ 0`, `a 2 ≠ 0`, and `a 3 ≠ 0`, unconditionally discharging `1`-digit, `2`-digit, and
`3`-digit blocks and reducing `oeis-a087600` strictly to `4 ≤ n`.
-/

namespace OMA.R_oeis_a087600_R1

open OMA.S_oeis_a087600

/-- Non-vanishing `a n ≠ 0` across `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → a n ≠ 0

/-- Non-vanishing `a n ≠ 0` restricted strictly to `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087600.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a087600_R1
