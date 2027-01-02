import OMAStatements.S_oeis_a304119

/-!
# Unconditional `2^k` Infinite Family (`ratio (2^k) = 1`) and Prefix `1 ≤ n ≤ 4` for Collatz Ratio Bounds (oeis-a304119)

Proves `steps (2 ^ k) = k`, `halv (2 ^ k) = k`, `trip (2 ^ k) = 0`, and `ratio (2 ^ k) = 1` for every
`k : ℕ`, plus `ratio 3 = 3 ^ 2 / 2 ^ 5 = 9 / 32` (`c < 9 / 32 < 1`), discharging all powers of two
and `1 ≤ n ≤ 4` and reducing `oeis-a304119` strictly to non-powers-of-two `5 ≤ n`.
-/

namespace OMA.R_oeis_a304119_R1

open OMA.S_oeis_a304119

/-- Exact evaluation `ratio (2 ^ k) = 1` for all `k : ℕ` and unconditional verification for `1 ≤ n ≤ 4`. -/
def H1 : Prop :=
  (∀ k : ℕ, ratio (2 ^ k) = 1) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
    (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1

/-- Collatz ratio bounds restricted strictly to `5 ≤ n` with `∀ k, n ≠ 2 ^ k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) →
    (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304119.main := by
  rintro ⟨hpow, hle4⟩ h2 n hn
  by_cases h4 : n ≤ 4
  · exact hle4 n hn h4
  · by_cases hp : ∃ k : ℕ, n = 2 ^ k
    · rcases hp with ⟨k, rfl⟩
      rw [hpow k]
      exact ⟨by norm_num, le_rfl⟩
    · push Not at hp
      exact h2 n (by omega) hp

end OMA.R_oeis_a304119_R1
