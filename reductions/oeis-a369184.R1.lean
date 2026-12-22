import OMAStatements.S_oeis_a369184

/-!
# Certified Anagram-Count Witnesses (`k = 1` for `n = 0`, `k = 8` for `n = 1`) Discharging `n ≤ 1` (oeis-a369184)

Evaluates `anagramCount 1 = 0` and `anagramCount 8 = 1`, proving `0 < a 0` and `0 < a 1` and
reducing `oeis-a369184` strictly to `2 ≤ n`.
-/

namespace OMA.R_oeis_a369184_R1

open OMA.S_oeis_a369184

/-- Certified positivity `0 < a 0` and `0 < a 1`. -/
def H1 : Prop :=
  anagramCount 1 = 0 ∧ anagramCount 8 = 1 ∧ 0 < a 0 ∧ 0 < a 1

/-- Positivity `0 < a n` restricted strictly to `2 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369184.main := by
  rintro ⟨_, _, ha0, ha1⟩ h2 n
  by_cases hle : n ≤ 1
  · have hc : n = 0 ∨ n = 1 := by omega
    rcases hc with rfl | rfl
    · exact ha0
    · exact ha1
  · exact h2 n (by omega)

end OMA.R_oeis_a369184_R1
