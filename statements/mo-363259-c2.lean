-- corrects: mo-363259
import Mathlib

/-!
# Uniform approximation by nonempty subset sums

MathOverflow 363259, https://mathoverflow.net/questions/363259

Take E = ℝ and r = 1/2 for the original interval, or E = EuclideanSpace ℝ (Fin m)
for the ball question. The joint law is the product of the normalized restrictions
of Haar volume to the closed unit ball.

Write R = max(r,1/2), t = min(ε/5,(1-R)/2), d = t^m and q = 1-(1-R)^m/2.
For positive ε the failure probability is at most the smaller of
(1-d)^n / d and (q^k / d²)^⌊n/k⌋. The first estimate uses singletons.
The second uses all subset sums within independent blocks of length k.
In particular for the interval and k = n, when 0 < ε ≤ 1 the second
error is 25 (3/4)^n / ε², exponentially small even at ε = exp(-n/100).
No sharpness is asserted. At zero tolerance we give the universal lower bound zero.
-/

namespace OMA.S_mo_363259_c2

open MeasureTheory Metric

def covers {E : Type} [NormedAddCommGroup E] {n : ℕ} (k : ℕ) (r ε : ℝ)
    (z : Fin n → E) : Prop :=
  ∀ x : E, ‖x‖ ≤ r → ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ k ∧
    ‖(∑ i ∈ S, z i) - x‖ ≤ ε

noncomputable def lowerBound (m n k : ℕ) (r ε : ℝ) : ℝ :=
  let R := max r (1/2)
  let d := (min (ε/5) ((1-R)/2)) ^ m
  let q := 1 - (1-R)^m / 2
  if 0 < ε then max 0 (1 - min ((1-d)^n / d) ((q^k / d^2)^(n/k))) else 0

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
      (V : Measure E) [Measure.IsAddHaarMeasure V]
      (n k : ℕ) (r ε : ℝ), 0 < n → 1 ≤ k → k ≤ n → 0 ≤ r → r < 1 → 0 ≤ ε →
      lowerBound (Module.finrank ℝ E) n k r ε ≤
        (Measure.pi fun _ : Fin n => ProbabilityTheory.cond V (closedBall 0 1)).real
          {z | covers k r ε z} := by sorry

end OMA.S_mo_363259_c2
