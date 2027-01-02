-- corrects: oeis-a093963
import Mathlib

/-!
# A093963: antidiagonal sums of A093966, counted on the words

Source: https://oeis.org/A093963
Credit: @pankajarm

The entry. A093963 (offset 1), named Antidiagonal sums of array in A093966, where A093966 is the array
of the number of words of length `L` over an alphabet of `m` letters that avoid the patterns 112
and 221 (no subsequence `x x y` with `x ≠ y`). Data 1, 3, 8, 20, 49, 123, 312, 824, 2221, ...
Conjecture (R. J. Mathar, Nov 10 2013): 2a(n) - 5a(n-1) - (n+2)a(n-2) + 2(n+6)a(n-3) + (n-13)a(n-4)
- 4(n-3)a(n-5) + 2(n-3)a(n-6) = 0.

Earlier edition. The parent oeis-a093963 (statement credited to @kristianstoyl; its
proof is on the upstream default branch) takes A093966 through the closed formula of its FORMULA section
(`A` below, word for word), not as a count of words, and proves Mathar's recurrence for the
antidiagonal sums `a` of that formula. The source clause it leaves out is the count itself: that
`A m L` is the number of words named in A093966. The first conjunct below supplies it, the second
turns it into the antidiagonal sums, and the third is the parent's statement word for word; only
the first two are new.

What is stated. A word of length `L` over `m` letters is a function `Fin L → Fin m`; it avoids 112
and 221 when no positions `i < j < l` carry letters `x, x, y` with `y ≠ x` (`Avoids`). `W m L` is
the number of such words. (1) For `m, L ≥ 1`, `W m L = A m L`. (2) For every `n`, the antidiagonal
sum `∑_{k=1..n} W k (n-k+1)` equals the parent's `a n`. (3) Mathar's recurrence for `a`, `n ≥ 7`.
Conventions: `m ≥ 1` and `L ≥ 1` as in the entry (the formula gives `A 0 L` and `A m 0` values
that are not word counts); patterns are subsequences, not factors, as in A093966.

Earlier work. No Lean count of these words was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (an avoiding word extends by every letter while
it has no repeated letter and by its last letter only afterwards).
-/

namespace OMA.S_oeis_a093963_c2

/-- The array of A093966 (argument order of the programs in A093963), by its closed formula. -/
def A (n k : ℕ) : ℕ :=
  if n = 1 then 1
  else if k = 1 then n
  else if 2 ≤ k ∧ k < n + 1 then
    k.factorial * n.choose k + ∑ j ∈ Finset.Icc 1 (k - 1), j * j.factorial * n.choose j
  else ∑ j ∈ Finset.Icc 1 n, j * j.factorial * n.choose j

/-- A093963, offset 1: the antidiagonal sums `Sum_{k=1..n} A[k, n-k+1]`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A k (n - k + 1)

/-- A word avoids 112 and 221: no positions `i < j < l` with `w i = w j ≠ w l`. -/
def Avoids {L m : ℕ} (w : Fin L → Fin m) : Prop :=
  ∀ i j l : Fin L, i < j → j < l → w i = w j → w l = w i

/-- The number of words of length `L` over `m` letters avoiding 112 and 221 (A093966). -/
noncomputable def W (m L : ℕ) : ℕ := Nat.card {w : Fin L → Fin m // Avoids w}

theorem main :
    (∀ m L : ℕ, 1 ≤ m → 1 ≤ L → W m L = A m L) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, W k (n - k + 1) = a n) ∧
    (∀ n : ℕ, 7 ≤ n →
      2 * (a n : ℤ) - 5 * (a (n - 1) : ℤ) - ((n : ℤ) + 2) * (a (n - 2) : ℤ)
        + 2 * ((n : ℤ) + 6) * (a (n - 3) : ℤ) + ((n : ℤ) - 13) * (a (n - 4) : ℤ)
        - 4 * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 2 * ((n : ℤ) - 3) * (a (n - 6) : ℤ) = 0) := by
  sorry

end OMA.S_oeis_a093963_c2
