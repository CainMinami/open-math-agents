-- corrects: mo-96878
import Mathlib

/-!
Modelling a GI/G/1 queue with exceptional first vacation and multiple vacations,
https://mathoverflow.net/questions/96878
Credit: @pankajarm
Mean waiting time for questions 1 and 3. When the server becomes idle it takes vacations `v 0, v 1, ...` (the first
may have any law of its own, no independence or equality of laws is assumed), and after each of them it watches the
queue for a fixed time `h`. Let `I` be the time from the start of idleness to the next arrival and `R` the further
wait of that customer. If the waiting time `W` is stationary, all second moments are finite and `W` is independent of
`S - A` (service minus interarrival time), then
`E W = (E (S-A)² + E(R² - I²)) / (2 (E A - E S))` and `E A - E S = E(I + R)`. If all vacations are at most `B`, then
`E W ≤ E (S-A)² / (2 (E A - E S)) + B/2`. This extends Marshall's formula for GI/G/1 (the case `R = 0`).
This is a partial answer: existence of the stationary state is a hypothesis, the laws of `I` and `R` are not
computed, and the mean number in system and non-stationary arrivals are not covered.
-/

namespace OMA.S_mo_96878_c2

open MeasureTheory ProbabilityTheory

/-- Start of the `n`-th vacation, counted from the moment the server becomes idle. -/
noncomputable def vacStart (h : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (v i + h)

/-- Index of the first vacation-plus-watch phase that ends at or after the arrival time `r`. -/
noncomputable def phase (h : ℝ) (v : ℕ → ℝ) (r : ℝ) : ℕ := sInf {n | r ≤ vacStart h v (n + 1)}

/-- Time at which service starts again, for an arrival at time `r`: at once if the server is watching,
otherwise at the end of the running vacation. -/
noncomputable def serviceStart (h : ℝ) (v : ℕ → ℝ) (r : ℝ) : ℝ :=
  max r (vacStart h v (phase h v r) + v (phase h v r))

/-- Time `I` the server is idle before the next arrival: previous wait `w`, service `s`, interarrival time `a`. -/
noncomputable def idle (w s a : ℝ) : ℝ := max (a - (w + s)) 0

/-- Wait `R` of a customer who arrives at an empty system, caused by a vacation; `0` if the server is busy. -/
noncomputable def vacWait (h : ℝ) (v : ℕ → ℝ) (w s a : ℝ) : ℝ :=
  if 0 < a - (w + s) then serviceStart h v (a - (w + s)) - (a - (w + s)) else 0

/-- Waiting time of the next customer. -/
noncomputable def nextWait (h : ℝ) (v : ℕ → ℝ) (w s a : ℝ) : ℝ :=
  max (w + s - a) 0 + vacWait h v w s a

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W S A : Ω → ℝ) (V : Ω → ℕ → ℝ) (h : ℝ),
    MemLp W 2 P → MemLp S 2 P → MemLp A 2 P →
    IndepFun W (fun ω => S ω - A ω) P →
    IdentDistrib (fun ω => nextWait h (V ω) (W ω) (S ω) (A ω)) W P P →
    ∫ ω, S ω ∂P < ∫ ω, A ω ∂P →
    (∫ ω, A ω ∂P - ∫ ω, S ω ∂P =
      ∫ ω, (idle (W ω) (S ω) (A ω) + vacWait h (V ω) (W ω) (S ω) (A ω)) ∂P) ∧
    (∫ ω, W ω ∂P = (∫ ω, (S ω - A ω) ^ 2 ∂P +
        ∫ ω, (vacWait h (V ω) (W ω) (S ω) (A ω) ^ 2 - idle (W ω) (S ω) (A ω) ^ 2) ∂P) /
      (2 * (∫ ω, A ω ∂P - ∫ ω, S ω ∂P))) ∧
    (∀ B : ℝ, (∀ ω i, 0 ≤ V ω i ∧ V ω i ≤ B) →
      ∫ ω, W ω ∂P ≤ (∫ ω, (S ω - A ω) ^ 2 ∂P) / (2 * (∫ ω, A ω ∂P - ∫ ω, S ω ∂P)) + B / 2) := by sorry

end OMA.S_mo_96878_c2
