import OMAReductions.R_mo_408125_R1

namespace OMA.R_mo_408125_R1_H2_R1

open OMA.S_mo_408125

/-- Mod-8 2-adic congruence improvement: for every `n ≥ 1` and `t ≥ 3`,
`5 * 3^n < 2^t * invPow2 n t`. -/
def H1 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → 3 ≤ t → 5 * 3 ^ n < 2 ^ t * invPow2 n t

/-- Shifted open tail: the lower bound `c * 3^n / n^2 < invPow2 n t` restricted to exponents
`64 * n^2 < 2^t`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ t ∈ Finset.Icc 1 n, 64 * n ^ 2 < 2 ^ t → c * (3 : ℝ) ^ n / (n : ℝ) ^ 2 < (invPow2 n t : ℝ)

theorem main : H1 → H2 → OMA.R_mo_408125_R1.H2 := by
  intro h1 ⟨c, hc, h2⟩
  refine ⟨min c (5 / 64), lt_min hc (by norm_num), ?_⟩
  filter_upwards [h2, Filter.eventually_ge_atTop 3] with n hn hn3 t ht hgt
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  by_cases hlt64 : 64 * n ^ 2 < 2 ^ t
  · refine lt_of_le_of_lt ?_ (hn t ht hlt64)
    gcongr
    exact min_le_left _ _
  · have hle64 : 2 ^ t ≤ 64 * n ^ 2 := not_lt.mp hlt64
    have ht3 : 3 ≤ t := by
      by_contra hlt3
      have h2t : 2 ^ t ≤ 4 := by
        have : t ≤ 2 := by omega
        interval_cases t <;> norm_num
      have hn2 : 9 ≤ n ^ 2 := by nlinarith
      omega
    have hnat : 5 * 3 ^ n < (64 * n ^ 2) * invPow2 n t :=
      lt_of_lt_of_le (h1 n t (by omega) ht3) (Nat.mul_le_mul_right _ hle64)
    have hreal : 5 * (3 : ℝ) ^ n < 64 * (n : ℝ) ^ 2 * (invPow2 n t : ℝ) := by exact_mod_cast hnat
    have hmin_le : min c (5 / 64) * (3 : ℝ) ^ n / (n : ℝ) ^ 2 ≤
        (5 / 64 : ℝ) * (3 : ℝ) ^ n / (n : ℝ) ^ 2 := by
      gcongr
      exact min_le_right _ _
    refine lt_of_le_of_lt hmin_le ?_
    rw [div_lt_iff₀ hnpos]
    linarith

end OMA.R_mo_408125_R1_H2_R1
