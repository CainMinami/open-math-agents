-- corrects: mo-19905
import Mathlib

namespace OMA.S_mo_19905_c2

/-! In the uniform guessing model of Sune Jakobsen's answer to MO 19905,
belief in the correct option means knowledge. Other beliefs are mistakes.
Both estimated rates are fractions of all respondents. -/
structure Population where
  guess : ℝ
  belief : Fin 4 → ℝ
  hg : 0 ≤ guess
  hb : ∀ i, 0 ≤ belief i
  total : guess + ∑ i, belief i = 1

noncomputable def response (P : Population) (i : Fin 4) : ℝ := P.belief i + P.guess / 4

noncomputable def chance (q : Fin 4 → ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty q) / 2

noncomputable def knowledge (q : Fin 4 → ℝ) (c : Fin 4) : ℝ := q c - chance q

/-- Expected absolute error from n independent responses, allowing even
estimators that use the full ordered sample. -/
noncomputable def risk (n : ℕ) (T : (Fin n → Fin 4) → ℝ) (P : Population) (target : ℝ) : ℝ :=
  ∑ x : Fin n → Fin 4, (∏ j, response P (x j)) * |T x - target|

/-- Plug-in estimates from observed frequencies with simultaneous error bounds.
At exact frequencies the radius is sharp even among arbitrary point estimates.
For either target no sample size can reduce worst-case mean absolute error below 1/8. -/
theorem main : ∀ c : Fin 4,
    (∀ (P : Population) (q : Fin 4 → ℝ) (ε : ℝ),
      (∀ i, |q i - response P i| ≤ ε) →
      |chance q - P.guess / 4| ≤ chance q + ε ∧
      |knowledge q c - P.belief c| ≤ chance q + 2 * ε) ∧
    (∀ (P : Population) (a b : ℝ), ∃ Q : Population, response Q = response P ∧
      chance (response P) ≤ max |a - Q.belief c| |b - Q.guess / 4|) ∧
    (∀ (n : ℕ) (T : (Fin n → Fin 4) → ℝ),
      (∃ P : Population, 1 / 8 ≤ risk n T P (P.belief c)) ∧
      (∃ P : Population, 1 / 8 ≤ risk n T P (P.guess / 4))) := by sorry

end OMA.S_mo_19905_c2
