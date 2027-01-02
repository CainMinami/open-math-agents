-- corrects: oeis-a137777
import Mathlib

/-!
A137777 and A129825. We characterize p by clearing the denominator
in t exp(Xt)/(exp(t)-1). The ordinary coefficient of t^n in dp/dt
is (n+1)[t^(n+1)]p, so n! converts it to the exponential coefficient.
Mathar's derivative rows start at [-2,4], after the extra constant row [2].
-/
namespace OMA.S_oeis_a137777_c2
open Finset Polynomial

def Generates (p : PowerSeries ℚ[X]) : Prop :=
  p * (PowerSeries.exp ℚ[X] - 1) =
    PowerSeries.X * PowerSeries.rescale X (PowerSeries.exp ℚ[X])

noncomputable def entry (p : PowerSeries ℚ[X]) (n k : ℕ) : ℚ :=
  2 * (n+2).factorial * n.factorial * ((n : ℚ)+1) *
    (PowerSeries.coeff (n+1) p).coeff k

noncomputable def target (m : ℕ) : ℚ :=
  if m = 0 then 0 else if m ≤ 2 then 1 else (m.factorial : ℚ) * _root_.bernoulli (m-1)

theorem main : (∃! p, Generates p) ∧
    ∀ p, Generates p → ∀ n : ℕ, ∑ k ∈ range (n+2), entry p n k = 2 * target (n+2) := by sorry

end OMA.S_oeis_a137777_c2
