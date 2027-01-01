-- corrects: mo-81728
import Mathlib

namespace OMA.S_mo_81728_c2

open MeasureTheory Filter Set
open scoped ENNReal

/-!
One period is the time unit. Yesterday's independent uniform phases have joint
density one on the unit cube. Today includes a full cycle. A task runs on
half-open intervals starting at its phase and repeating every unit of time.
At time u the relevant start is either in this cycle or in the previous one.
Source: https://mathoverflow.net/questions/81728
-/

def overlap (N m : ℕ) (p : ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ i, x i ∈ Ico (0 : ℝ) 1) ∧
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ s : Finset (Fin N), m ≤ s.card ∧
      ∀ i ∈ s, ∃ b : Fin 2, x i ≤ u + b.val ∧ u + b.val < x i + p}

/-- Successful assignments to k equal phase bins. For a chosen set of tasks,
the latest possible start must precede every earliest possible finish.
The two inequalities in u are just a finite interval intersection test. -/
noncomputable def successful (N m k : ℕ) (p : ℝ) : Finset (Fin N → Fin k) := by
  classical
  exact Finset.univ.filter fun a : Fin N → Fin k =>
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ s : Finset (Fin N), m ≤ s.card ∧
      ∀ i ∈ s, ∃ b : Fin 2,
        ((a i).val + 1 : ℝ) / k ≤ u + b.val ∧
        u + b.val < (a i).val / (k : ℝ) + p

/-- The probability of simultaneous execution at some time today is the
limit of the fractions of successful bin assignments. -/
theorem main : ∀ (N m : ℕ) (t l : ℝ), 0 < t → 0 < l → l ≤ t →
    Tendsto (fun k : ℕ => ((successful N m k (l / t)).card : ℝ≥0∞) * (ENNReal.ofReal (1 / (k : ℝ))) ^ N)
      atTop (nhds (volume (overlap N m (l / t)))) := by
  sorry

end OMA.S_mo_81728_c2
