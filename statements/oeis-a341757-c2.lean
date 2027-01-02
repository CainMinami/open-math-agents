-- corrects: oeis-a341757
import Mathlib

/-!
# Two formulas for the records of OEIS A341755 (A341757)

Source: OEIS A341757, formula section: "Conjecture: | a(3n+3)/10 - a(3n) | <= 1 for n >= 1;
specifically: a(3n + 1) = 9*10^n + 4*(10^n-1)/9 (= 94...4 with n '4's), and a(3n + 3) = 48...86 with
n '8's, for n >= 1."

**What was wrong.** The earlier statement asked for the inequality and for the two formulas
together. The inequality as printed is false at n = 2: a(9) = 4886 and a(6) = 486, so the difference
is 2.6. The second formula contradicts it in the same way.

**What changed.** Only the two formulas after the word "specifically" are stated. The printed
inequality is left out, it is not repaired here.

Notes.
* A341755(n) is the length of the longest chain n, n + 1, ... in which every two consecutive numbers
  k, k + 1 share with their sum 2k + 1 a digit of k or of k + 1. It is 0 if the pair n, n + 1
  already fails.
* A341757 lists in increasing order the n at which A341755 reaches a new strict maximum: 0, 9, 48,
  94, ... with a(1) = 0.
* In Lean 0 has no decimal digits. This does not matter: the pair 0, 1 has the sum 1, which is a
  digit of 1.
* The terms a(3n + 2) are not covered by the conjecture.
* Checked by computer: the definition gives the first 18 listed terms, and all 25 listed terms fit
  the two formulas.
-/

namespace OMA.S_oeis_a341757_c2

/-- A digit of `k` or of `k + 1` is also a digit of their sum `2k + 1`. -/
def good (k : ℕ) : Prop :=
  ∃ d, (d ∈ Nat.digits 10 k ∨ d ∈ Nat.digits 10 (k + 1)) ∧ d ∈ Nat.digits 10 (2 * k + 1)

open Classical in
/-- A341755: the length of the chain that starts at `n`, or `0` if the first pair fails. -/
noncomputable def chain (n : ℕ) : ℕ :=
  if sInf {j : ℕ | ¬ good (n + j)} = 0 then 0 else sInf {j : ℕ | ¬ good (n + j)} + 1

/-- `n` is the position of a strict record of `chain`. -/
def IsRecord (n : ℕ) : Prop := ∀ m < n, chain m < chain n

/-- A341757, with `a 1 = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- The two formulas conjectured in OEIS A341757: `94…4` with `n` fours, and `48…86` with `n`
eights. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a (3 * n + 1) = 9 * 10 ^ n + 4 * ((10 ^ n - 1) / 9) ∧
      a (3 * n + 3) = Nat.ofDigits 10 (6 :: (List.replicate n 8 ++ [4])) := by
  sorry

end OMA.S_oeis_a341757_c2
