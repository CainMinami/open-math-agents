-- corrects: oeis-a227369
import Mathlib

/-!
# A227369: first appearances in A227183

Sources: https://oeis.org/A227369, https://oeis.org/A227368,
https://oeis.org/A227370 and https://oeis.org/A227183.
The composition in the original edition is reversed (review #258972,
also discussed in #294188). A227370 takes a zero-based rank to the value
seen there. A227368 takes that value to its earliest code. For example
rank 3 gives value 4 at code 4. No involution hypothesis is needed.

Use the first-occurrence predicate directly and enumerate without a finite
cutoff. This requires justifying that there are infinitely many firsts.
-/

namespace OMA.S_oeis_a227369_c2

/-- Read bits from the low end. Equal neighbors increase the current part,
and a transition emits it, including the final transition to zero. -/
def decode (code part : ℕ) : ℕ :=
  if code = 0 then 0 else
    if code % 2 = (code / 2) % 2 then decode (code / 2) (part + 1)
    else part + decode (code / 2) part
termination_by code
decreasing_by all_goals omega

def partitionSum (i : ℕ) : ℕ := decode i 1

noncomputable def leastCode (v : ℕ) : ℕ := sInf {i | partitionSum i = v}

def firstAt (i : ℕ) : Prop := ∀ j < i, partitionSum j ≠ partitionSum i

noncomputable def newPosition (n : ℕ) : ℕ := Nat.nth firstAt n

noncomputable def newSum (n : ℕ) : ℕ := partitionSum (newPosition n)

/-- A227369(n) = A227368(A227370(n)), all three offsets zero. -/
theorem main : ∀ n : ℕ, newPosition n = leastCode (newSum n) := by
  sorry

end OMA.S_oeis_a227369_c2
