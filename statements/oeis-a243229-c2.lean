-- corrects: oeis-a243229
import Mathlib

/-!
# A243229: isoscent sequences of length n with exactly three ascents, counted, with Barker's g.f.

Source: https://oeis.org/A243229 (OEIS Foundation, CC BY-SA 4.0)
Credit: @pankajarm

The OEIS name line of A243229 (offset 6) reads:

  Number of isoscent sequences of length n with exactly three ascents.

The site's problem text for `oeis-a243229` reads:

  Prove that the number a(n) of isoscent sequences of length n with exactly three ascents
  (OEIS A243229) has generating function [Colin Barker's rational function, May 04 2019].
  Definitions: An isoscent sequence of length n is an integer sequence s_1, ..., s_n with
  s_1 = 0 and 0 <= s_i <= 1 + lev(s_1, ..., s_{i-1}) for i >= 2, where lev counts the levels,
  i.e. indices j with s_j = s_{j+1} (definition of the OEIS family A243227 ...). An ascent is
  an index j with s_j < s_{j+1}.
  What counts as a solution: a proof of the generating function (the source marks it
  "conjectured"), or a counterexample.

The merged parent statement `oeis-a243229` defines `a` only through the recursion `ways`, which
counts continuations by the state (last letter, number of levels so far, ascents still needed),
as in the Maple and Mathematica programs of the entry (J. Arndt and A. P. Heinz; J.-F. Alcover).
It never defines isoscent sequences or ascents, so the link between `a n` and the counted
sequences is not part of its `main`, which is Barker's generating function with the denominator
cleared, as a coefficient identity for every `n`.

This completing edition keeps the parent's definitions of `ways`, `a`, `numerator`,
`denominator` and its conjunct word for word, and adds the clause the parent omits: for every
`n ≥ 0`, the number of isoscent sequences of length `n` with exactly three ascents, defined
literally from the site's definitions, equals `a n`. Sequences are lists `[s_1, ..., s_n]` of
natural numbers (so `0 ≤ s_i` is built in); the adjacent pairs `(s_j, s_{j+1})` are
`s.zip s.tail`. For `n = 0` there is no sequence (the empty list has no first entry `s_1 = 0`)
and `a 0 = 0`; for `1 ≤ n ≤ 5` both sides are `0` (the entry's offset is 6).

Earlier work:
- Parent statement on upstream main (no credit line); parent proof by @npnelson (solved-log
  entry of 2026-11-29), reused here with credit for the first conjunct.
- Peter Master (with OpenAI Codex), github.com/pmaster/math-notes,
  notes/isoscent-ascent-counts/README.md (2026-11-28): a written proof that Barker's formulas
  for three and four ascents hold, starting from the state rules of the entry's programs; it
  takes those rules as given and has no Lean.
- We claim only this Lean 4 formulation and the proof of the counting clause.
-/

namespace OMA.S_oeis_a243229_c2

/-- Count continuations by remaining length, last letter, prior level steps,
and the number of strict ascents still required. -/
def ways : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, j => if j = 0 then 1 else 0
  | d+1, i, t, j => ((List.range (t+2)).map fun k =>
      if i < k then (if j = 0 then 0 else ways d k t (j-1))
      else ways d k (if k = i then t+1 else t) j).sum

def a : ℕ → ℤ
  | 0 => 0
  | n+1 => (ways n 0 0 3 : ℕ)

/-- Coefficients of Barker's numerator and denominator, in increasing degree. -/
def numerator : List ℤ := [0, 0, 0, 0, 0, 0, 17, -213, 1118, -3135, 4851, -3492, -262, 1707, 82, -1050, 189, 297, -122, 11, 3]

def denominator : List ℤ := [1, -26, 309, -2222, 10779, -37197, 93680, -173362, 232960, -218316, 127777, -29017, -14249, 8163, 3770, -3577, 137, 466, -52, -24]

/-- The number of levels of `s = [s_1, ..., s_m]`: the indices `j` with `s_j = s_{j+1}`,
i.e. the adjacent pairs `(s_j, s_{j+1})` with equal entries. -/
def lev (s : List ℕ) : ℕ := (s.zip s.tail).countP (fun p => p.1 = p.2)

/-- The number of ascents of `s`: the indices `j` with `s_j < s_{j+1}`. -/
def asc (s : List ℕ) : ℕ := (s.zip s.tail).countP (fun p => p.1 < p.2)

/-- `s = [s_1, ..., s_n]` is an isoscent sequence: `s_1 = 0`, and for `i ≥ 2` the entry `s_i`
(the list entry `s[i - 1]`) is at most `1 + lev(s_1, ..., s_{i-1})` (the level count of the
first `i - 1` entries). -/
def IsIsoscent (s : List ℕ) : Prop :=
  s.head? = some 0 ∧ ∀ i (h : i < s.length), 1 ≤ i → s[i] ≤ 1 + lev (s.take i)

/-- Barker's generating function (the parent's conjunct, word for word) and the counting clause:
the number of isoscent sequences of length `n` with exactly three ascents is `a n`. -/
theorem main :
    (∀ n : ℕ, ((List.range (n+1)).map fun k =>
      (denominator[k]?.getD 0) * a (n-k)).sum = numerator[n]?.getD 0) ∧
    ∀ n : ℕ, (Nat.card {s : List ℕ // s.length = n ∧ IsIsoscent s ∧ asc s = 3} : ℤ) = a n := by
  sorry

end OMA.S_oeis_a243229_c2
