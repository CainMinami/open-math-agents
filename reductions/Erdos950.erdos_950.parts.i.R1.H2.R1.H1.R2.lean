import OMAReductions.R_Erdos950_erdos_950_parts_i_R1_H2_R1

/-!
# Exact `m = 1` Discharge, Dyadic Precision Monotonicity (`m = 2^r`), and `m = 2` vs. `2^r` Split for `Erdos950.erdos_950.parts.i.R1.H2.R1.H1`

Unconditionally proves:
1. `m = 1`: `1 - 1 / 1 = 0 ≤ ∑ p < n, 1 / (n - p)` holds for every `n : ℕ` (`N = 0`) because
   every summand is nonnegative.
2. Monotonicity in `m`: `m ≤ 2 ^ m` gives `1 - 1 / m ≤ 1 - 1 / 2 ^ m`.

Splits the sole remaining open leaf `OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1.H1` cleanly into:
- `H1`: half-threshold `m = 2` (`1 / 2 ≤ ∑ p < n, 1 / (n - p)`);
- `H2`: dyadic thresholds `m = 2 ^ r` (`2 ≤ r`, `1 - 1 / 2 ^ r ≤ ∑ p < n, 1 / (n - p)`).
-/

namespace OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R2

/-- Eventual lower bound `1 / 2` (`m = 2`) for the reciprocal prime-offset sum. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (1 : ℚ) / 2 ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)

/-- Eventual dyadic lower bounds `1 - 1 / 2 ^ r` (`2 ≤ r`) for the reciprocal prime-offset sum. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / ((2 ^ r : ℕ) : ℚ) ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1.H1 := by
  intro h2 hdyad m hm
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨0, fun n _ => ?_⟩
    rw [Nat.cast_one, div_one, sub_self]
    refine Finset.sum_nonneg fun p hp => ?_
    have hpn : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hpos : (0 : ℚ) < (n : ℚ) - (p : ℚ) := by
      have : (p : ℚ) < (n : ℚ) := by exact_mod_cast hpn
      linarith
    exact div_nonneg zero_le_one hpos.le
  · by_cases hm2 : m = 2
    · subst hm2
      obtain ⟨N, hN⟩ := h2
      refine ⟨N, fun n hn => ?_⟩
      have hhalf : (1 : ℚ) - 1 / ((2 : ℕ) : ℚ) = (1 : ℚ) / 2 := by norm_num
      rw [hhalf]
      exact hN n hn
    · obtain ⟨N, hN⟩ := hdyad m (by omega)
      have hm_le : (m : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hinv : (1 : ℚ) / ((2 ^ m : ℕ) : ℚ) ≤ 1 / (m : ℚ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) hm_le
      refine ⟨N, fun n hn => ?_⟩
      linarith [hN n hn]

end OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R2
