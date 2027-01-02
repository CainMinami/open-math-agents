-- corrects: arxiv-1807.11899
import Mathlib

/-!
# The formal inverse of the period-doubling sequence (arXiv:1807.11899, Lemma 9 & Proposition 10)

Source: https://arxiv.org/abs/1807.11899 (Narad Rampersad and Manon Stipulanti,
"The Formal Inverse of the Period-Doubling Sequence", Lemma 9 and Proposition 10).
Credit: @yhay81

The period-doubling sequence `d = (d_n)_{n ≥ 0}` is defined by `d_n = ν_2(n + 1) mod 2`
(where `ν_2` is the 2-adic valuation), with generating series `D(X) = ∑_{n ≥ 0} d_n X^n ∈ F_2[[X]]`.

**What was wrong in `arxiv-1807.11899`:**
The parent statement formalized only the preparatory Lemma 9 (`X (1 + X^2) D^2 + (1 + X^2) D + X = 0`)
and omitted the formal inverse `U(X)` of `D(X)` and its algebraic equations (Proposition 10),
which are the central subject of the paper.

**What changed in `arxiv-1807.11899-c2`:**
`main` states Lemma 9 together with the existence and uniqueness of the compositional inverse
`U ∈ F_2[[X]]` (`constantCoeff U = 0`, `D.subst U = X`) and both algebraic equations of
Proposition 10:
1. `X^2 U^3 + X U^2 + (X^2 + 1) U + X = 0`,
2. `X^3 U^4 + X^3 U^2 + U + X = 0`.

Not covered: the recurrence for the coefficients of `U` in terms of binary representations,
the 2-automaticity / DFAO construction, and the open problem on the zero positions of `U`.
-/

namespace OMA.S_arxiv_1807_11899_c2

open PowerSeries

/-- The period-doubling sequence over `F_2`: `d_n = ν_2(n + 1) mod 2`. -/
def d (n : ℕ) : ZMod 2 := (padicValNat 2 (n + 1) : ZMod 2)

/-- The generating series `D(X) = ∑_{n ≥ 0} d_n X^n` of the period-doubling sequence over `F_2`. -/
noncomputable def D : PowerSeries (ZMod 2) := PowerSeries.mk d

/-- Lemma 9 and Proposition 10 of Rampersad & Stipulanti (arXiv:1807.11899):
`D` satisfies `X (1 + X^2) D^2 + (1 + X^2) D + X = 0`, and there exists a unique formal power
series `U ∈ F_2[[X]]` with zero constant term and `D.subst U = X`, which satisfies both
`X^2 U^3 + X U^2 + (X^2 + 1) U + X = 0` and `X^3 U^4 + X^3 U^2 + U + X = 0`. -/
theorem main :
    ((X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2 + (1 + X ^ 2) * D + X = 0) ∧
    ∃! U : PowerSeries (ZMod 2),
      constantCoeff U = 0 ∧
      D.subst U = X ∧
      X ^ 2 * U ^ 3 + X * U ^ 2 + (X ^ 2 + 1) * U + X = 0 ∧
      X ^ 3 * U ^ 4 + X ^ 3 * U ^ 2 + U + X = 0 := by
  sorry

end OMA.S_arxiv_1807_11899_c2
