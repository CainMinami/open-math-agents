-- corrects: oeis-a192826
import Mathlib

/-!
# OEIS A192826 — R. J. Mathar's conjecture (2020-02-21)
https://oeis.org/A192826

Represent each antipodal pair of n-bit words by its member beginning with
zero and store the remaining n-1 bits. XOR translations preserve adjacency,
so every vertex has the same row sum in the adjacency and distance matrices.
A path from the origin lifts to a cube path ending at either representative,
and both shortest cube paths project to walks. Thus the distance is the
smaller of the two Hamming weights. Distance one counts each neighbor once,
including in dimension two where the two coordinate flips coincide.
-/

namespace OMA.S_oeis_a192826_c2

/-- Sum over all binary words of length m by branching on each bit. -/
def wordSum : ℕ → (List Bool → ℕ) → ℕ
  | 0, f => f []
  | m + 1, f => wordSum m (fun w => f (false :: w)) +
                 wordSum m (fun w => f (true :: w))

/-- Folded cube distance from the all-zero vertex. -/
def distance (n : ℕ) (w : List Bool) : ℕ :=
  min (w.count true) (n - w.count true)

/-- Row of the simple adjacency matrix at the origin. -/
def adjacency (n : ℕ) (w : List Bool) : ℕ :=
  if distance n w = 1 then 1 else 0

/-- Molecular topological index, the sum of the entries of (A + D) deg.
Each of the 2^(n-1) rows contributes equally by translation symmetry. -/
def a (n : ℕ) : ℤ :=
  let degree := wordSum (n - 1) (adjacency n)
  ↑((2 : ℕ) ^ (n - 1) * wordSum (n - 1)
    (fun w => (adjacency n w + distance n w) * degree))

/-- The order-seven recurrence starting at the first index allowed by offset 2. -/
theorem main : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) - 1) * (3171347 * (n : ℤ) - 9561097) * a n +
      2 * (-22257061 * (n : ℤ) ^ 2 + 113080920 * (n : ℤ) - 124259984) * a (n - 1) +
      8 * (25480326 * (n : ℤ) ^ 2 - 186826067 * (n : ℤ) + 302663821) * a (n - 2) +
      16 * (-2142117 * (n : ℤ) ^ 2 + 189489004 * (n : ℤ) - 548366652) * a (n - 3) +
      64 * (-46156212 * (n : ℤ) ^ 2 + 185594099 * (n : ℤ) - 75953597) * a (n - 4) +
      1024 * (11001336 * (n : ℤ) ^ 2 - 74317052 * (n : ℤ) + 114909451) * a (n - 5) +
      1024 * (-17489828 * (n : ℤ) ^ 2 + 145166555 * (n : ℤ) - 279390145) * a (n - 6) +
      20480 * (530179 * (n : ℤ) - 1731202) * ((n : ℤ) - 6) * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a192826_c2
