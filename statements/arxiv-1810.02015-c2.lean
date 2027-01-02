-- corrects: arxiv-1810.02015
import Mathlib

/-!
# Inverting a Hecke generator and the rank-one Kazhdan–Lusztig element

Source: https://arxiv.org/abs/1810.02015 (On Lusztig's asymptotic Hecke algebra for SL₂)
Credit: @pankajarm, and the source author Stefan Dawydiak

The source expands the basis elements t_w of Lusztig's asymptotic Hecke algebra in the standard
basis T_w of the affine Hecke algebra of SL₂ and asks for the properties of this expansion beyond
SL₂. This is a background result on the rank-one building block only. Over ℤ[q, q⁻¹], in any algebra
where a generator T satisfies the Hecke relation (T + 1)(T - q²) = 0: T is invertible with
T⁻¹ = q⁻² T - (1 - q⁻²) on both sides, and C = T + 1 satisfies C² = (1 + q²) C, so C is a
quasi-idempotent. The expansion of t_w and the conjectured sign and regularity properties for
groups beyond SL₂ are not covered.
-/

namespace OMA.S_arxiv_1810_02015_c2

/-- The Laurent polynomial ring ℤ[q, q⁻¹]; `LaurentPolynomial.T k` is q^k. -/
abbrev Coeff := LaurentPolynomial ℤ

theorem main :
    ∀ (H : Type) [Ring H] [Algebra Coeff H] (T : H),
      (T + 1) * (T - algebraMap Coeff H (LaurentPolynomial.T 2)) = 0 →
      let qm := algebraMap Coeff H (LaurentPolynomial.T (-2))
      let q2 := algebraMap Coeff H (LaurentPolynomial.T 2)
      T * (qm * T - (1 - qm)) = 1 ∧ (qm * T - (1 - qm)) * T = 1 ∧
        (T + 1) * (T + 1) = (1 + q2) * (T + 1) := by
  sorry

end OMA.S_arxiv_1810_02015_c2
