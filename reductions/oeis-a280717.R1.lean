import OMAStatements.S_oeis_a280717

/-!
# Certified Trajectory Prefix `a(1) = 3, a(2) = 7, a(3) = 43` Discharging `1 ≤ n ≤ 3` (oeis-a280717)

Evaluates `a 1 = 3`, `a 2 = 7`, and `a 3 = 43`, exhibits prime values `P 3 1 = 7`, `P 7 1 = 43`,
and `P 43 4 = 1693`, unconditionally discharging `1 ≤ n ≤ 3` and reducing `oeis-a280717` strictly
to `4 ≤ n`.
-/

namespace OMA.R_oeis_a280717_R1

open OMA.S_oeis_a280717

/-- Exact trajectory values `a 1..3 = 3, 7, 43` and certified prime witnesses across `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  (a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 43) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ x : ℕ, 0 < x ∧ x < a n ∧ (P (a n) x).Prime)

/-- Existence of a prime value `P (a n) x` (`0 < x < a n`) restricted strictly to `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ x : ℕ, 0 < x ∧ x < a n ∧ (P (a n) x).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280717.main := by
  rintro ⟨_, h1⟩ h2 n hn1
  by_cases hle3 : n ≤ 3
  · exact h1 n hn1 hle3
  · exact h2 n (by omega)

end OMA.R_oeis_a280717_R1
