-- corrects: oeis-a091849
import Mathlib

namespace OMA.S_oeis_a091849_c2

/-!
OEIS A091849 and A091848. We use cyclic gap coordinates for binary words
of weight four. Translation of a support rotates its list of positive gaps.
For a triple, two gaps determine the third since the sum is n. Thus the
least base-n pair over the three rotations identifies its translation orbit.
A triple with all gaps equal has a nonidentity stabilizer and cannot occur
in any word with out-of-phase autocorrelation at most two.
-/

def tripleBit (n x y z : ℕ) : ℕ :=
  if x == y && y == z then 0
  else 1 <<< min (x*n+y) (min (y*n+z) (z*n+x))

/-- Deleting one point merges its adjacent gaps. Two distinct deletions
in the same orbit give a nonzero shift matching three points. Conversely
any such match either relates two deletions or stabilizes one triple.
Return the set of triple orbits as a bit mask only for admissible words. -/
def wordMasks (n a b c d : ℕ) : List ℕ :=
  let p := tripleBit n (a+b) c d
  let q := tripleBit n a (b+c) d
  let r := tripleBit n a b (c+d)
  let s := tripleBit n (d+a) b c
  if p == 0 || q == 0 || r == 0 || s == 0 ||
     p == q || p == r || p == s || q == r || q == s || r == s then []
  else [p ||| q ||| r ||| s]

/-- All positive gap compositions of n. Words with identical masks
conflict and have identical compatibility with every other word. -/
def masks (n : ℕ) : List ℕ :=
  ((List.range (n-3)).flatMap fun i =>
    let a := i+1
    (List.range (n-a-2)).flatMap fun j =>
      let b := j+1
      (List.range (n-a-b-1)).flatMap fun k =>
        wordMasks n a b (k+1) (n-a-b-(k+1))).eraseDups

/-- Cross-correlation exceeds two at some shift exactly when two
supports contain translates of the same triple. -/
def sizes (n : ℕ) : Set ℕ :=
  {k | ∃ C : List ℕ, C.length = k ∧ (∀ w ∈ C, w ∈ masks n) ∧
    C.Pairwise (fun x y => x &&& y = 0)}

def johnson (n : ℕ) : ℕ := (n / 2 - 1) * (n - 1) / 12

theorem main : ∀ n : ℕ, 7 ≤ n →
    (sSup (sizes n) = johnson n ↔ n ≠ 9 ∧ n ≠ 13) := by sorry

end OMA.S_oeis_a091849_c2
