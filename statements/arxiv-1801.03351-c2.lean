-- corrects: arxiv-1801.03351
import Mathlib

/-!
# Discontinuity of the conjectured Ayed-Kuo solution versus the Russo-Vallois solution

Source: https://arxiv.org/abs/1801.03351
Credit: @pankajarm; the formulas and the conjecture are due to Joan C. Bastons and Carlos Escudero.

The source conjectures (formula 6.3) that the Ayed-Kuo problem with anticipating initial value
`S₁(0) = M 1{B(T) > c}`, `c = (ρ - μ + σ²/2)T/σ`, is solved by
`S₁(t) = M 1{B(T) - σ t > c} exp((μ - σ²/2)t + σ B(t))`, and remarks that this process has
discontinuous sample paths with positive probability, while the Russo-Vallois solution
`M 1{B(T) > c} exp((μ - σ²/2)t + σ B(t))` has continuous paths.
This is a partial answer: it proves that path dichotomy. For any process `W` with continuous paths
whose value at time `T` has law `N(0, T)`, the Russo-Vallois formula has continuous paths on `[0, T]`;
the conjectured formula is discontinuous on `[0, T]` exactly when `c < W(T) ≤ c + σT`; and that event
has positive probability. Whether formula 6.3 solves the Ayed-Kuo equation is not covered: no
stochastic integral is defined here.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_1801_03351_c2

/-- The threshold `c = (ρ - μ + σ²/2) T / σ` of the source. -/
noncomputable def thr (μ ρ σ T : ℝ) : ℝ := (ρ - μ + σ ^ 2 / 2) * T / σ
/-- The conjectured Ayed-Kuo solution, formula 6.3 of the source, along the path `W ω`. -/
noncomputable def akConj {Ω : Type} (W : Ω → ℝ → ℝ) (M μ ρ σ T : ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  if W ω T - σ * t > thr μ ρ σ T then M * Real.exp ((μ - σ ^ 2 / 2) * t + σ * W ω t) else 0
/-- The Russo-Vallois solution with the same initial value, along the path `W ω`. -/
noncomputable def rvSol {Ω : Type} (W : Ω → ℝ → ℝ) (M μ ρ σ T : ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  if W ω T > thr μ ρ σ T then M * Real.exp ((μ - σ ^ 2 / 2) * t + σ * W ω t) else 0

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℝ → ℝ) (M μ ρ σ T : ℝ), 0 < M → 0 < σ → 0 < T →
      (∀ ω, Continuous (W ω)) →
      P.map (fun ω => W ω T) = gaussianReal 0 T.toNNReal →
      (∀ ω, ContinuousOn (rvSol W M μ ρ σ T ω) (Set.Icc 0 T)) ∧
      (∀ ω, ¬ ContinuousOn (akConj W M μ ρ σ T ω) (Set.Icc 0 T) ↔
        thr μ ρ σ T < W ω T ∧ W ω T ≤ thr μ ρ σ T + σ * T) ∧
      0 < P {ω | ¬ ContinuousOn (akConj W M μ ρ σ T ω) (Set.Icc 0 T)} := by
  sorry

end OMA.S_arxiv_1801_03351_c2
