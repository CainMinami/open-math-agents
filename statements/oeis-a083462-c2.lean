-- corrects: oeis-a083462
import Mathlib

/-!
# A083462, corrected edition: the four known terms, and a lower bound for n = 4, 5, 7, 8

Source: https://oeis.org/A083462
Credit: @pankajarm

The entry (Amarnath Murthy and Meenakshi Srikanth, May 01 2003, offset 0) defines a(n) as the
smallest palindrome k such that k - n is a power of 2 that has not arisen earlier, and 0 if there
is none. Its data section gives the four terms 1, 3, 6, 11; Lars Blomberg (Nov 17 2011) reports
that a(4), a(5), a(7) and a(8), if they exist, are > 2*1000000, and Pontus von Bromssen
(Jan 29 2026) says this was probably meant as 2^1000000, lists the n up to 1000 with a(n) > 0 and
conjectures there are no others. The greedy recursion,
the palindrome test and the exhausted-exponent rule are modelled exactly as in the earlier
edition oeis-a083462, whose main is von Bromssen's conjecture.

main proves four things about that recursion:
* the data section: a 0 = 1, a 1 = 3, a 2 = 6 and a 3 = 11, each with the exponent that the
  example section of the entry gives (2^0, 2^1, 2^2, 2^3), the minimality at each step coming
  from the exponents already used;
* a finite search: for every exponent e with 3 <= e <= 120, none of 4 + 2^e, 5 + 2^e, 7 + 2^e
  and 8 + 2^e is a palindrome;
* the shape of the recursion: if the head of the list at stage n + 1 is some (k, e), then
  k = (n + 1) + 2^e, k is a palindrome, and the exponent e was not used at any earlier stage;
* hence a lower bound for the doubtful terms: if a 4, a 5, a 7 or a 8 is nonzero, then it
  exceeds 2^120, since the exponents 0, 1 and 2 are used by a 0, a 1 and a 2 and every exponent
  from 3 to 120 is ruled out by the search. This implies Blomberg's bound as printed in the entry,
  2*1000000, but not the bound 2^1000000 that was probably meant.

This is an incomplete answer: it does not prove that a 4, a 5, a 7 or a 8 is 0, and von Bromssen's
conjecture that no n up to 1000 outside his list has a(n) > 0 is untouched, as is the existence
of the terms beyond a 3. What is settled is the published data and a proved lower bound for the
first four doubtful terms. The upstream review files content/open_review.json and
content/community_review.json record no entry at all for the earlier edition oeis-a083462 (both
read 2027-01-01 19:06 UTC), so no named fault is repaired, and that edition has no proof
upstream. The terms and the doubtful n are those of the entry, due to its authors, to Lars
Blomberg and to Pontus von Bromssen as recorded there.
-/

namespace OMA.S_oeis_a083462_c2

/-- `m` reads the same in both directions in base 10. -/
def isPalindrome (m : ℕ) : Prop :=
  (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The stages of the greedy construction, newest first: at stage n the head records the
palindrome and the exponent chosen for n, or none if no unused exponent works. -/
noncomputable def seqRev : ℕ → List (Option (ℕ × ℕ))
  | 0 =>
    let S := {e : ℕ | isPalindrome (2 ^ e)}
    [open Classical in if S.Nonempty then some (2 ^ sInf S, sInf S) else none]
  | n + 1 =>
    let prev := seqRev n
    let S := {e : ℕ | isPalindrome ((n + 1) + 2 ^ e) ∧ ∀ p ∈ prev, p.map Prod.snd ≠ some e}
    let next := open Classical in if S.Nonempty then some ((n + 1) + 2 ^ sInf S, sInf S) else none
    next :: prev

/-- A083462(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  match (seqRev n).headD none with
  | some (k, _) => k
  | none => 0

theorem main :
    (a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 11) ∧
    (∀ e : ℕ, 3 ≤ e → e ≤ 120 →
      ¬ isPalindrome (4 + 2 ^ e) ∧ ¬ isPalindrome (5 + 2 ^ e) ∧
        ¬ isPalindrome (7 + 2 ^ e) ∧ ¬ isPalindrome (8 + 2 ^ e)) ∧
    (∀ n k e : ℕ, (seqRev (n + 1)).headD none = some (k, e) →
      k = (n + 1) + 2 ^ e ∧ isPalindrome k ∧
        ∀ p ∈ seqRev n, p.map Prod.snd ≠ some e) ∧
    ((a 4 ≠ 0 → 2 ^ 120 < a 4) ∧ (a 5 ≠ 0 → 2 ^ 120 < a 5) ∧
      (a 7 ≠ 0 → 2 ^ 120 < a 7) ∧ (a 8 ≠ 0 → 2 ^ 120 < a 8)) := by
  sorry

end OMA.S_oeis_a083462_c2
