-- corrects: arxiv-1910.03037
import Mathlib

/-!
# In characteristic p, p-divisible power subgroups of 1-units are not open

Source: https://arxiv.org/abs/1910.03037
Credit: @pankajarm; the question and the criterion are due to Maike Ella Elisabeth Frantzen.

The source proves that for rank one A-motives the image of Galois is open exactly when the
virtual dimension is prime to the characteristic, and its Example 5.4 computes power classes of
units of `k[[t]]`. Background result: for any field `k` of characteristic `p` and any exponent
`d` divisible by `p`, in every neighbourhood `1 + t^N k[[t]]` of `1` there is a power series
(namely `1 + t^{pN+1}`) that is not a `d`-th power in `k[[t]]`, so the subgroup of `d`-th powers
of the 1-units is not open. The proof compares formal derivatives. This is the local mechanism
behind non-openness when `p` divides the exponent; the statement about A-motives and Galois
images, and the prime-to-`p` direction, are not covered.
-/

namespace OMA.S_arxiv_1910_03037_c2

theorem main : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (d : ℕ), p ∣ d →
    ∀ N : ℕ, ∃ f : PowerSeries k,
      (∀ i < N, PowerSeries.coeff i f = PowerSeries.coeff i (1 : PowerSeries k)) ∧
      PowerSeries.constantCoeff f = 1 ∧
      ∀ u : PowerSeries k, u ^ d ≠ f := by
  sorry

end OMA.S_arxiv_1910_03037_c2
