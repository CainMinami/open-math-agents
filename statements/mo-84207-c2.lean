-- corrects: mo-84207
import Mathlib

/-!
# Asymptotic growth of antichains in divisibility posets
Source: https://mathoverflow.net/questions/84207

The question asks for the number of all antichains, including the empty one.
We give the exponential asymptotic log p(n) = c n + o(n) and determine c by
smooth-number series with error at most log(2)/k, following Angelo's method
(https://math.colgate.edu/~integers/s25/s25.pdf).
-/

namespace OMA.S_mo_84207_c2

open Finset Filter Topology

def antichains (s : Finset ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun t => ∀ x ∈ t, ∀ y ∈ t, x ∣ y → x = y

def p (n : ℕ) : ℕ := (antichains (Icc 1 n)).card

noncomputable def smoothLog (k m : ℕ) : ℝ :=
  Real.log (antichains (Nat.smoothNumbersUpTo m (k+1))).card

/-- Each smooth multiplier contributes the change in the log count when added
to the preceding smooth multipliers. The density of coprime bases supplies the weight. -/
noncomputable def rate (k : ℕ) : ℝ :=
  ∑' a : Nat.smoothNumbers (k+1),
    (smoothLog k a.val - smoothLog k (a.val - 1)) *
      ((Nat.factorial k).totient / ((Nat.factorial k : ℝ) * a.val) : ℝ)

theorem main : ∃ c : ℝ,
    Tendsto (fun n : ℕ => Real.log (p n) / n) atTop (𝓝 c) ∧
    ∀ k : ℕ, 0 < k → c ≤ rate k ∧ rate k ≤ c + Real.log 2 / k := by
  sorry

end OMA.S_mo_84207_c2
