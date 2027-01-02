-- corrects: arxiv-2102.12383
import Mathlib

/-!
# The one-variable quadratic Legendre sum behind quadratic denominator reduction

Source: https://arxiv.org/abs/2102.12383
Credit: @pankajarm; Oliver Schnetz and Karen Yeats (the paper, Definition 2.8 and its quadratic reduction step).

Background result. With the paper's Legendre symbol (number of square roots in `𝔽_q`, minus one), for every
finite field `F` of odd characteristic and all `b, c ∈ F`, the Legendre sum of the monic quadratic
`x² + b x + c` over `x ∈ F` equals `q - 1` if the discriminant `b² - 4c` vanishes and `-1` otherwise. This is
the elementary one-variable identity that quadratic denominator reduction applies to eliminate a variable in
which a Legendre sum is quadratic. The conjecture that no `c₂` invariant of a `φ⁴` graph is a weight-2
modular form is not covered.
-/

namespace OMA.S_arxiv_2102_12383_c2

open Finset

/-- The Legendre symbol of Definition 2.8: the number of square roots of `a` in `F`, minus one. -/
def legendre (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  ((univ.filter fun x : F => x ^ 2 = a).card : ℤ) - 1

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∀ b c : F, (∑ x : F, legendre F (x ^ 2 + b * x + c)) =
      if b ^ 2 - 4 * c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  sorry

end OMA.S_arxiv_2102_12383_c2
