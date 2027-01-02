-- corrects: arxiv-2006.08171
import Mathlib

/-!
# Symmetric dependent series with bounded partial sums need not converge

Source: https://arxiv.org/abs/2006.08171
Credit: @pankajarm; the question is posed by Safari Mukeru.

The question asks for conditions under which a series of dependent symmetric Hilbert-space
valued random variables converges almost surely. For independent symmetric terms, bounded
partial sums already force almost sure convergence (Lévy, Itô-Nisio). This partial answer shows
that symmetry alone cannot replace independence: with one fair sign `ε` on `Ω = Bool`, the
terms `X n = (-1)^n ε` (real valued; `ℝ` is a Hilbert space) form a jointly symmetric
sequence (its law equals that of `-X`), every partial sum has absolute value at most `1`,
and yet for every `ω` the partial sums do not converge. Positive conditions are not covered.
-/

namespace OMA.S_arxiv_2006_08171_c2

open MeasureTheory Filter

/-- The fair coin on `Bool`. -/
noncomputable def μ : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The sign `ε`: `+1` on `true`, `-1` on `false`. -/
def ε (ω : Bool) : ℝ := if ω then 1 else -1

/-- The terms `X n = (-1)^n ε`. -/
def X (n : ℕ) (ω : Bool) : ℝ := (-1) ^ n * ε ω

theorem main :
    Measure.map (fun ω n => X n ω) μ = Measure.map (fun ω n => -X n ω) μ ∧
    (∀ ω N, |∑ n ∈ Finset.range N, X n ω| ≤ 1) ∧
    (∀ ω, ¬ ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ Finset.range N, X n ω) atTop (nhds L)) := by
  sorry

end OMA.S_arxiv_2006_08171_c2
