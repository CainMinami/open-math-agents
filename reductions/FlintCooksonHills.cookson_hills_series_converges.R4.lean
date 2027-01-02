import FormalConjectures.Wikipedia.FlintCooksonHills

namespace OMA.R_FlintCooksonHills_cookson_hills_series_converges_R4

/-- Non-resonant Cookson Hills subseries where `cos(n + 1)^2 ≥ 1 / (2 * (n + 1))`. -/
def H1 : Prop :=
  Summable (fun n : ℕ =>
    if (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 then
      1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.cos ((n + 1 : ℕ) : ℝ) ^ 2))
    else 0)

/-- Resonant Cookson Hills subseries where `cos(n + 1)^2 < 1 / (2 * (n + 1))`. -/
def H2 : Prop :=
  Summable (fun n : ℕ =>
    if Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 < (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) then
      1 / ((((n + 1 : ℕ) : ℝ) ^ 3) * (Real.cos ((n + 1 : ℕ) : ℝ) ^ 2))
    else 0)

theorem main : H1 → H2 → type_of% @FlintCooksonHills.cookson_hills_series_converges := by
  intro h1 h2
  have hsum := h1.add h2
  refine hsum.congr (fun n => ?_)
  by_cases hc : (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ Real.cos ((n + 1 : ℕ) : ℝ) ^ 2
  · have hnc : ¬ Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 < (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) :=
      not_lt.mpr hc
    rw [if_pos hc, if_neg hnc, add_zero]
    push_cast
    rfl
  · have hlt : Real.cos ((n + 1 : ℕ) : ℝ) ^ 2 < (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) :=
      lt_of_not_ge hc
    rw [if_neg hc, if_pos hlt, zero_add]
    push_cast
    rfl

end OMA.R_FlintCooksonHills_cookson_hills_series_converges_R4
