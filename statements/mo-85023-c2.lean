-- corrects: mo-85023
import Mathlib

/-!
MathOverflow 85023, https://mathoverflow.net/questions/85023
The author corrected the bound in a comment on the answer by dividing
by the minimum of Gamma on the positive real axis.
For a = -n, the terminating Kummer series has coefficient
choose(n,k) * (-1)^k * Gamma(b) / Gamma(b+k), since
(-n)_k / k! = (-1)^k choose(n,k) and (b)_k = Gamma(b+k) / Gamma(b).
-/

namespace OMA.S_mo_85023_c2

noncomputable def kummerNeg (n : ℕ) (b x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-x) ^ k * (n.choose k : ℝ) * (Real.Gamma b / Real.Gamma (b + k))

noncomputable def gammaMin : ℝ := sInf (Real.Gamma '' Set.Ioi 0)

theorem main :
    ∀ (n : ℕ) (b x : ℝ), 0 < n → 0 < b →
      kummerNeg n b x ≤ Real.Gamma b / gammaMin * (1 + |x|) ^ n := by
  sorry

end OMA.S_mo_85023_c2
