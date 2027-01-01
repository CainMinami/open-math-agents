-- corrects: oeis-a285130
import Mathlib

/-!
Clark Kimberling, OEIS A285130 and A285128 (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A285130 and https://oeis.org/A285128

A285130 has offset 1. Its example explicitly lists positions 1,3,5,7,13.
We use the odd iterates specified by A285128, whose Position[s, 1] program
identifies A285130. The A285139 cross-reference in the title conflicts with
that example and refers to a different morphism.

Each odd iterate is a prefix of the next since the third iterate extends
the first and substitution preserves prefixes. Their lengths grow at least
twofold per substitution. Thus every occurrence in the limit appears in
a finite prefix with its final rank. For a digit at zero-based index i,
the position is i+1 and its rank is one plus the number of preceding ones.
The decimal prefix of r specifies an interval, without assuming a formula.
-/

namespace OMA.S_oeis_a285130_c2

def subst : Bool → List Bool
  | false => [true, false]
  | true => [false, false, false, false]

def oddWord (k : ℕ) : List Bool :=
  (fun w : List Bool => w.flatMap subst)^[2*k+1] [false]

def rankAt (w : List Bool) (i : ℕ) : ℕ :=
  (w.take i).count true + 1

theorem main : ∃ r : ℝ, 35621 / 10000 ≤ r ∧ r < 35622 / 10000 ∧
    ∀ k i : ℕ, (oddWord k)[i]? = some true →
      -1 < (rankAt (oddWord k) i : ℝ) * r - ((i + 1 : ℕ) : ℝ) ∧
      (rankAt (oddWord k) i : ℝ) * r - ((i + 1 : ℕ) : ℝ) < 3 := by sorry

end OMA.S_oeis_a285130_c2
