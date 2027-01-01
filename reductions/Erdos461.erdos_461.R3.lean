import FormalConjectures.ErdosProblems.«461»

/-!
# Zero-Length Discharge and Shift-vs-Length Split of Erdos Problem 461

Unconditionally discharges `t = 0` and splits positive intervals `t ≥ 1` into small shifts
(`n < t`) and large shifts (`t ≤ n`), combining the resulting positive constants via `min`.
-/

namespace OMA.R_Erdos461_erdos_461_R3

open Erdos461

/-- Linear lower bound for small shifts `n < t` with `1 ≤ t`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, 1 ≤ t → n < t → c * (t : ℝ) ≤ (f n t : ℝ)

/-- Linear lower bound for large shifts `t ≤ n` with `1 ≤ t`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, 1 ≤ t → t ≤ n → c * (t : ℝ) ≤ (f n t : ℝ)

theorem main : H1 → H2 → type_of% @Erdos461.erdos_461 := by
  intro h1 h2
  rcases h1 with ⟨c₁, hc₁, hsmall⟩
  rcases h2 with ⟨c₂, hc₂, hlarge⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun n t => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · by_cases hnt : n < t
    · calc min c₁ c₂ * (t : ℝ) ≤ c₁ * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg t)
        _ ≤ (f n t : ℝ) := hsmall n t ht hnt
    · calc min c₁ c₂ * (t : ℝ) ≤ c₂ * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg t)
        _ ≤ (f n t : ℝ) := hlarge n t ht (Nat.le_of_not_lt hnt)

end OMA.R_Erdos461_erdos_461_R3
