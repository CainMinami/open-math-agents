import OMAReductions.R_oeis_a247225_R1_H2_R1
import Mathlib

/-!
The step asks that every odd prime factor of an even block anchor has already occurred.
Two earlier attempts stalled at the same place: the greedy step only forces an odd prime `p`
to occur when `p` divides the anchor three places back, and nothing local handles the case
where `p` enters the anchor as a fresh factor.

The way past that is an invariant stated by size rather than by divisibility, since an odd
prime dividing an even number is at most half of it: `2 * p` divides the anchor, so
`2 * p ≤ anchor` whenever the anchor is nonzero. `H1` is that invariant - every odd prime at
most half the anchor has already occurred, together with the degenerate anchor `0` - and is
the part an induction along the blocks has to supply. `H2` is the divisor bound itself.
-/

namespace OMA.R_oeis_a247225_R1_H2_R1_H2_R1

open OMA.S_oeis_a247225

/-- Size invariant at the block anchors: every odd prime at most half the anchor has already
occurred. -/
def H1 : Prop := ∀ n p : ℕ,
  Even ((terms (3 * n)).getD 2 0) → p.Prime → Odd p →
  ((terms (3 * n)).getD 2 0 = 0 ∨ 2 * p ≤ (terms (3 * n)).getD 2 0) →
  p ∈ terms (3 * n)

/-- An odd prime divisor of a nonzero even number is at most half of it. -/
def H2 : Prop := ∀ m p : ℕ,
  Even m → p.Prime → Odd p → p ∣ m → m = 0 ∨ 2 * p ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R1.H2 := by
  intro h1 h2 n p he hp hodd hdvd
  exact h1 n p he hp hodd (h2 _ p he hp hodd hdvd)

end OMA.R_oeis_a247225_R1_H2_R1_H2_R1
