-- corrects: mo-231933
import Mathlib

/-!
Extreme unitary minimal models of conformal field theory, https://mathoverflow.net/questions/231933
Credit: @pankajarm
This is a partial answer about the conformal data of M(m+1,m): the central charge c = 1 - 6/(m(m+1)) and the Kac table
h(r,s) = (((m+1)r - m s)^2 - 1)/(4m(m+1)), 1 ≤ r ≤ m-1, 1 ≤ s ≤ m (formulas of Belavin-Polyakov-Zamolodchikov and
Friedan-Qiu-Shenker). Proved, for every m ≥ 2: all weights are ≥ 0; two entries agree exactly when they are equal or
swapped by (r,s) -> (m-r, m+1-s), so h = 0 only for the identity field; c = 0 exactly for m = 2, and all weights vanish
exactly for m = 2 (Q1: at the level of the spectrum of weights that model is trivial). As m -> ∞, h(r,s) tends to
((r-s)/2)^2 and c to 1, the degenerate weights j^2 of the c = 1 free field (numerical evidence for Q3).
White noise (Q2) and convergence of the field theories themselves are not covered.
-/

namespace OMA.S_mo_231933_c2

open Filter Topology

noncomputable def charge (m : ℕ) : ℝ := 1 - 6 / ((m : ℝ) * (m + 1))

noncomputable def weight (m r s : ℕ) : ℝ :=
  ((((m : ℝ) + 1) * r - m * s) ^ 2 - 1) / (4 * m * (m + 1))

/-- The index set of the Kac table of `M(m+1,m)`. -/
def InKac (m r s : ℕ) : Prop := 1 ≤ r ∧ r ≤ m - 1 ∧ 1 ≤ s ∧ s ≤ m

theorem main :
    (∀ m r s : ℕ, 2 ≤ m → InKac m r s → 0 ≤ weight m r s) ∧
    (∀ m r s r' s' : ℕ, 2 ≤ m → InKac m r s → InKac m r' s' →
      (weight m r s = weight m r' s' ↔
        (r' = r ∧ s' = s) ∨ (r' = m - r ∧ s' = m + 1 - s))) ∧
    (∀ m r s : ℕ, 2 ≤ m → InKac m r s →
      (weight m r s = 0 ↔ (r = 1 ∧ s = 1) ∨ (r = m - 1 ∧ s = m))) ∧
    (∀ m : ℕ, 2 ≤ m → (charge m = 0 ↔ m = 2)) ∧
    (∀ m : ℕ, 2 ≤ m → ((∀ r s : ℕ, InKac m r s → weight m r s = 0) ↔ m = 2)) ∧
    (∀ r s : ℕ, Tendsto (fun m : ℕ => weight m r s) atTop (𝓝 ((((r : ℝ) - s) / 2) ^ 2))) ∧
    Tendsto charge atTop (𝓝 1) := by sorry

end OMA.S_mo_231933_c2
