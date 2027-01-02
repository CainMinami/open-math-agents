import OMAStatements.S_oeis_a134876
import Mathlib

/-!
# Reduction R1 for oeis-a134876

Credit: @svengeboers

Splits Ordowski's asymptotic equivalence `a n ~ (1 / (2 * log 2)) * 2 ^ n / n` into
division-cleared eventual lower (`H1`) and upper (`H2`) `ε`-bounds on
`(a n : ℝ) * (2 * Real.log 2 * n)`.
-/

namespace OMA.R_oeis_a134876_R1

open OMA.S_oeis_a134876

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (1 - ε) * (2 : ℝ) ^ n ≤ (a n : ℝ) * (2 * Real.log 2 * (n : ℝ))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (a n : ℝ) * (2 * Real.log 2 * (n : ℝ)) ≤ (1 + ε) * (2 : ℝ) ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134876.main := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε, Filter.eventually_ge_atTop 1] with n hlo hhi hn1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < 2 * Real.log 2 * (n : ℝ) := by positivity
  have hg_eq : 1 / (2 * Real.log 2) * (2 : ℝ) ^ n / (n : ℝ) =
      (2 : ℝ) ^ n / (2 * Real.log 2 * (n : ℝ)) := by ring
  have hg_pos : 0 < (2 : ℝ) ^ n / (2 * Real.log 2 * (n : ℝ)) := by positivity
  simp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hg_eq, abs_of_pos hg_pos, abs_le]
  have hmul : ((a n : ℝ) - (2 : ℝ) ^ n / (2 * Real.log 2 * (n : ℝ))) *
      (2 * Real.log 2 * (n : ℝ)) =
      (a n : ℝ) * (2 * Real.log 2 * (n : ℝ)) - (2 : ℝ) ^ n := by field_simp
  have hmul_eps : (ε * ((2 : ℝ) ^ n / (2 * Real.log 2 * (n : ℝ)))) *
      (2 * Real.log 2 * (n : ℝ)) = ε * (2 : ℝ) ^ n := by field_simp
  constructor <;> nlinarith

end OMA.R_oeis_a134876_R1
