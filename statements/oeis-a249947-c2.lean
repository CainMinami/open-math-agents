-- corrects: oeis-a249947
import Mathlib

/-!
# OEIS A249947: the antidiagonal law of the subshell table, instead of a check of 19 terms

Source: https://oeis.org/A249947
Credit: @pankajarm

## What the source says

A249947 (Max Alweiss, Nov 08 2014), Number of available orbitals at increasing subshells in
multi-electron atoms, has 19 terms: 1, 1, 3, 1, 3, 1, 5, 3, 1, 5, 3, 1, 7, 5, 3, 1, 7, 5, 3.  Its
comment fixes the order: 1s, 2s, 2p, 3s, 3p, 4s, 3d, 4p, 5s, 4d, 5p, 6s, 4f, 5d, 6p, 7s, 5f, 6d, 7p,
and each s subshell holds 1 orbital, each p holds 3, each d holds 5 and each f holds 7.  The example
block prints the table of subshells with one row per shell (1s / 2s 2p / 3s 3p 3d / 4s 4p 4d 4f /
5s 5p 5d 5f / 6s 6p 6d / 7s 7p / (8s)) and ends with the instruction: Read antidiagonals.  The only
further remark is that, theoretically, the integers follow the pattern infinitely, but
(conjecturally) the subshells stop after 7p, with 8s not existing as predicted.

## What the parent got wrong

The parent statements/oeis-a249947.lean is flagged in content/open_review.json (2026-12-13, pull
request 181967): the remark that the subshells stop after 7p is a physics comment, not a
mathematical problem, and the parent's Lean statement only checks the first 19 terms of the
orbital counts by computation.  A check of 19 listed numbers against a table of the same 19 numbers
establishes nothing about the table the entry tabulates.  This edition keeps away from the physics
remark and replaces the computation by the arithmetic law of that table, which is what makes the
19 terms come out as they do.

## What main proves

A subshell is a pair (n, l) of the shell number n >= 1 and the azimuthal number l with l < n; it
holds 2l + 1 orbitals and sits on antidiagonal n + l of the entry's table, so that reading
antidiagonals in increasing order n + l, each from the smallest shell number up, is exactly the
order the entry's comment lists.  With shells s the finite set of subshells on antidiagonal s and
diagRead s the reading of that antidiagonal, main is the conjunction of:
* antidiagonal s carries exactly (s + 1) / 2 subshells, that is, the integer part of (s + 1) / 2;
* the orbitals on antidiagonal s number ((s + 1) / 2) ^ 2 in total, so antidiagonal s holds
  2 * ((s + 1) / 2) ^ 2 electrons, that is 2, 2, 8, 8, 18, 18, 32, 32 for s = 1 to 8;
* the reading of antidiagonal s has as many entries as that antidiagonal has subshells, the same
  total, and exactly the same set of orbital counts, so the reading loses and repeats nothing;
* the reading of the first S antidiagonals has (S + 1) ^ 2 / 4 entries, which says where in the
  sequence each antidiagonal begins;
* the entry's 19 published terms are precisely the reading of antidiagonals 1 to 7 followed by the
  first three entries of antidiagonal 8, the entry's table being cut off exactly where its example
  puts (8s) in brackets.

Scope: this is a background result.  It settles the counting law of the table that the entry
tabulates and identifies the entry's 19 terms inside it, and nothing more.  The entry's only
conjecture, that the subshells stop after 7p so that 8s does not exist, is a claim about atoms and
is NOT settled here; the statement above is about the table alone and takes no position on which
subshells are occupied in nature.  The Aufbau or Madelung order itself is assumed here as the
entry's reading rule, not derived from quantum mechanics.

## Earlier work

* The sequence, the table and the reading rule are Max Alweiss's (A249947, Nov 08 2014); the
  subshell order and the orbital counts per subshell type are standard chemistry, cited in the
  entry to the ChemWiki pages on electron configurations and quantum numbers.
* That the subshells with n + l = s hold 2 * ceil(s / 2) ^ 2 electrons (2, 2, 8, 8, 18, 18, 32, 32,
  the row lengths of the left-step periodic table) is familiar; this edition claims only its Lean formalization
  for the entry's own table, together with the count and the position facts that place the entry's
  19 terms in it.
* The parent statement's flag is open review of 2026-12-13 on pull request 181967.
* No Lean treatment of this entry or of the subshell table was found.
-/

namespace OMA.S_oeis_a249947_c2

/-- The subshells on antidiagonal s of the entry's table: (n, l) with n + l = s and l < n. -/
def shells (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1))).filter (fun p => p.1 + p.2 = s ∧ p.2 < p.1)

/-- The number of orbitals of the subshell (n, l), namely 2l + 1. -/
def orbCount (p : ℕ × ℕ) : ℕ := 2 * p.2 + 1

/-- Antidiagonal s read as the entry's comment reads it, from the smallest shell number up
(the largest azimuthal number first). -/
def diagRead (s : ℕ) : List ℕ := ((List.range ((s + 1) / 2)).map (fun l => 2 * l + 1)).reverse

/-- The reading of antidiagonals 1 to S, which is the entry's sequence. -/
def readUpTo (S : ℕ) : List ℕ := (List.range S).flatMap (fun i => diagRead (i + 1))

theorem main :
    (∀ s : ℕ, (shells s).card = (s + 1) / 2) ∧
    (∀ s : ℕ, ∑ p ∈ shells s, orbCount p = ((s + 1) / 2) ^ 2) ∧
    (∀ s : ℕ, (diagRead s).length = (shells s).card ∧
      (diagRead s).sum = ∑ p ∈ shells s, orbCount p ∧
      (diagRead s).toFinset = (shells s).image orbCount) ∧
    (∀ S : ℕ, (readUpTo S).length = (S + 1) ^ 2 / 4) ∧
    readUpTo 7 ++ (diagRead 8).take 3 =
      [1, 1, 3, 1, 3, 1, 5, 3, 1, 5, 3, 1, 7, 5, 3, 1, 7, 5, 3] := by
  sorry

end OMA.S_oeis_a249947_c2
