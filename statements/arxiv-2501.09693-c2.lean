-- corrects: arxiv-2501.09693
import Mathlib

/-!
# Faber-Krahn inequality for the heat content of metric graphs at large times, from spectral data

Source: https://arxiv.org/abs/2501.09693
Credit: @pankajarm; the problem and the argument are from Patrizio Bifulco and Matthias Täufer.

`pathHeat L t` is the heat content at time `t` of the path of length `L` with a Dirichlet end and
a Neumann end, written by Mercer's formula: eigenvalues `((2k+1)π/(2L))^2` and squared mean
coefficients `8L/((2k+1)^2 π^2)`. A graph enters only through its spectral data: eigenvalues
`lam k` with least one `lam 0`, coefficients `c k = |⟨φ_k, 1⟩|^2 ≥ 0` summing to its length `L`,
heat content `∑ c k exp(-t lam k)`. Proved: if `lam 0 > π^2/(4L^2)` (Nicaise's strict
inequality for graphs other than the path, taken as a hypothesis), the graph's heat content is
strictly below `pathHeat L t` for all large `t` (the paper's Theorem 2.6(i), proof of Section 5).
This is a partial answer: Mercer's formula and Nicaise's inequality are assumptions, and the small
time regime and the open question for all times `t` are not covered.
-/

namespace OMA.S_arxiv_2501_09693_c2

/-- Heat content of the Dirichlet-Neumann path of length `L` at time `t`, by Mercer's formula. -/
noncomputable def pathHeat (L t : ℝ) : ℝ :=
  ∑' k : ℕ, 8 * L / ((2 * k + 1) ^ 2 * Real.pi ^ 2) *
    Real.exp (-t * ((2 * k + 1) * Real.pi / (2 * L)) ^ 2)

theorem main : ∀ (L : ℝ) (lam c : ℕ → ℝ), 0 < L → (∀ k, 0 ≤ c k) → Summable c →
    ∑' k, c k = L → (∀ k, lam 0 ≤ lam k) → Real.pi ^ 2 / (4 * L ^ 2) < lam 0 →
    ∃ T : ℝ, ∀ t ≥ T, ∑' k, c k * Real.exp (-t * lam k) < pathHeat L t := by
  sorry

end OMA.S_arxiv_2501_09693_c2
