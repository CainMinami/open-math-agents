-- corrects: mo-84247
import Mathlib

/-!
# A dyadic regularization of power sums

Source: https://mathoverflow.net/questions/84247

The question asks for another motivation for the proposed values. Here is
one possible answer, independent of requiring polynomial identities among
the values. Compare the right-endpoint quadratures of x^k exp(-t x) on
meshes 1 and 1/2, with r = exp(-t/2). Take twice their difference, so that
the original integer samples have weight one after the shared samples
cancel. Equivalently subtract the midpoint samples from the integer samples.

For every k the requirement of a finite limit uniquely determines the
subtraction coefficient in this two-scale prescription. The resulting
limit gives exactly the values in the question. This is a proposed
regularization, not a claim that the post specified a cutoff method.
-/

namespace OMA.S_mo_84247_c2

open Filter
open scoped Topology

noncomputable def damped (k : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) ^ k * r ^ (n + 1)

theorem main :
    ∀ k : ℕ, ∀ c L : ℝ,
      Tendsto (fun r : ℝ => 2 * damped k (r ^ 2) - c * damped k r)
        (𝓝[<] 1) (𝓝 L) ↔
      c = ((2 : ℝ) ^ k)⁻¹ ∧
      (L : ℂ) = (2 - ((2 : ℂ) ^ k)⁻¹) * riemannZeta (-(k : ℂ)) := by
  sorry

end OMA.S_mo_84247_c2
