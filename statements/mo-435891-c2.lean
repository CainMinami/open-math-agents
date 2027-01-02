-- corrects: mo-435891
import Mathlib

/-!
# A smooth regularization of the alternating square-factorial series

https://mathoverflow.net/questions/435891

The post asks for an assignment linked to the series by an equation. We use a
system of functional equations for its normalized tails, with multipliers given
by consecutive coefficient ratios. A fixed smooth cutoff at shrinking scales
makes the recursion terminate at each nonzero real argument. For each level
the uncut equation holds on a neighborhood of zero, and the formal tails obey
that same equation in the power series ring. The scales need not be canonical.

The post uses the coefficients also as derivatives. To distinguish these two
normalizations, b = false denotes the original ordinary series and b = true
its formal Borel transform (divide by n!). We require both assignments with
the same cutoffs. The latter gives the literal derivatives requested in the
post, while the former has the given series as its Taylor series.
-/

namespace OMA.S_mo_435891_c2

open PowerSeries Filter
open scoped ContDiff Topology

noncomputable def weight (b : Bool) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((n ^ 2).factorial : ℝ) / (if b then (n.factorial : ℝ) else 1)

noncomputable def ratio (b : Bool) (k : ℕ) : ℝ :=
  weight b (k + 1) / weight b k

noncomputable def formalTail (b : Bool) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n = 0 then 0 else weight b (k + n) / weight b k

def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def IsAssignment (r : ℕ → ℝ) (b : Bool) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ k x, F k x = ratio b k * x * cutoff (r k * x) * (1 + F (k + 1) x)

theorem main :
    (∀ b k, formalTail b k =
      C (ratio b k) * (X * (1 + formalTail b (k + 1)))) ∧
    ∃ (r : ℕ → ℝ) (F : Bool → ℕ → ℝ → ℝ),
      1 ≤ r 0 ∧ (∀ k, 2 * r k ≤ r (k + 1)) ∧
      (∀ b, IsAssignment r b (F b) ∧
        (∀ G, IsAssignment r b G → G = F b) ∧
        ∀ k, ContDiff ℝ ∞ (F b k) ∧ F b k 0 = 0 ∧
          (∀ᶠ x in 𝓝 (0 : ℝ), F b k x = ratio b k * x * (1 + F b (k + 1) x)) ∧
          ∀ n, iteratedDeriv n (F b k) 0 = (n.factorial : ℝ) * coeff n (formalTail b k)) ∧
      ∀ n : ℕ, 0 < n →
        iteratedDeriv n (F false 0) 0 =
          (n.factorial : ℝ) * ((-1 : ℝ) ^ n * ((n ^ 2).factorial : ℝ)) ∧
        iteratedDeriv n (F true 0) 0 = (-1 : ℝ) ^ n * ((n ^ 2).factorial : ℝ) := by
  sorry

end OMA.S_mo_435891_c2
