import OMAStatements.S_oeis_a086553

/-!
# Exact Greedy Prefix `a 0..5 = [1, 2, 6, 10, 4, 18]` Discharging All Primes `p ≤ 11` and `p = 19` (oeis-a086553)

Evaluates the first six terms `a 0 = 1`, `a 1 = 2`, `a 2 = 6`, `a 3 = 10`, `a 4 = 4`, and `a 5 = 18`,
unconditionally constructing `p - 1` for every prime `p ∈ {2, 3, 5, 7, 11, 19}` and reducing `oeis-a086553`
strictly to primes `13 ≤ p` with `p ≠ 19`.
-/

namespace OMA.R_oeis_a086553_R1

open OMA.S_oeis_a086553

/-- Exact prefix `a 0..5` and unconditional attainment of `p - 1` for all primes `p ≤ 11` and `p = 19`. -/
def H1 : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 10 ∧ a 4 = 4 ∧ a 5 = 18 ∧
  ∀ p : ℕ, p.Prime → (p ≤ 11 ∨ p = 19) → ∃ n : ℕ, a n = p - 1

/-- Surjectivity onto shifted primes `p - 1` restricted strictly to `13 ≤ p ∧ p ≠ 19`. -/
def H2 : Prop :=
  ∀ p : ℕ, 13 ≤ p → p ≠ 19 → p.Prime → ∃ n : ℕ, a n = p - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086553.main := by
  rintro ⟨_, _, _, _, _, _, hbase⟩ h2 p hp
  by_cases hle : p ≤ 11 ∨ p = 19
  · exact hbase p hp hle
  · have hne12 : p ≠ 12 := by rintro rfl; norm_num at hp
    exact h2 p (by omega) (by omega) hp

end OMA.R_oeis_a086553_R1
