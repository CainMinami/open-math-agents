-- corrects: oeis-a326397-c2
import Mathlib

/-!
# Preserved neighboring pairs up to reflection (OEIS A326397)

Original source: https://oeis.org/A326397

Let `n` people sit around a round table and then be seated around it a second time.
A pair is maintained if the two people are neighbors in both seatings. The triangle
`T(n, k)` counts the number of second seatings with exactly `k` maintained pairs,
where reflected seatings are counted as one and rotated seatings are counted as
different. The definitions `kept`, `entry`, and `mean` are reused from
`oeis-a326397-c2`.

This edition fixes two mathematical defects in `oeis-a326397-c2`:
1. `oeis-a326397-c2` retained the printed cubic `1/2 * n^3 + 3/4 * n^2 - 2` (moved to
   column `n - 2`), which is not an integer for odd `n` and is excluded from the
   question.
2. `oeis-a326397-c2` evaluated the quartic polynomial
   `Q(m) = 2/3 * m^4 + 3 * m^3 + 1/3 * m^2 - 7 * m + 3` at `n` instead of at the
   number `m = n - 3` of maintained pairs.

Here we state the exact pair of conjectured formulas:
1. For every `n ≥ 3`, the row mean equals `2 + 2 / (n - 1)`, and tends to `2` as
   `n → ∞`.
2. For every `n > 4`, `T(n, n - 3) = Q(n - 3)`.
-/

namespace OMA.S_oeis_a326397_c3
open Filter Topology

def kept {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => p (finRotate n i) = finRotate n (p i) ∨
    p i = finRotate n (p (finRotate n i)))).card

noncomputable def entry (n k : ℕ) : ℕ := by
  classical
  let seatings := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)
  exact (seatings.image (fun p => ({p, Fin.revPerm.trans p} : Finset (Equiv.Perm (Fin n))))).card

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (k : ℝ) * entry n k) /
    (∑ k ∈ Finset.range (n + 1), (entry n k : ℝ))

def Q (m : ℚ) : ℚ :=
  2 / 3 * m ^ 4 + 3 * m ^ 3 + 1 / 3 * m ^ 2 - 7 * m + 3

theorem main :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2 + 2 / ((n : ℝ) - 1)) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 4 < n → (entry n (n - 3) : ℚ) = Q ((n - 3 : ℕ) : ℚ)) := by
  sorry

end OMA.S_oeis_a326397_c3
