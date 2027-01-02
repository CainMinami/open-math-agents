-- corrects: oeis-a326390
import Mathlib

/-!
# Preserved neighboring pairs around a labeled table (OEIS A326390)

A permutation assigns `n` people to the seats of the original circle.
An edge is preserved if its occupants were neighbors in either order.
Rotations and reflections are distinct seatings in this entry. For `n ≥ 3`
the original circle has `n` distinct undirected edges.

The three formulas give:
1. The exact row average `2 / (n - 1) + 2` for `n ≥ 3` and its limit `2` as `n → ∞`.
2. The exact near-diagonal count `T(n, n - 2) = n^2 * (n - 3)` for `n > 3`.
3. The exact corrected formula `T(n, n - 3) = (4/3) n^4 - 10 n^3 + (56/3) n^2`
   (i.e. `(2/3) n^2 (n - 4)(2n - 7)`) for `n > 4`, fixing the garbled polynomial
   printed in OEIS A326390.

Source: https://oeis.org/A326390
-/

namespace OMA.S_oeis_a326390_c2

open Filter Topology

def kept {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => p (finRotate n i) = finRotate n (p i) ∨
    p i = finRotate n (p (finRotate n i)))).card

def entry (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)).card

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (k : ℝ) * entry n k) / (n.factorial : ℝ)

theorem main :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2 / ((n : ℝ) - 1) + 2) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 3 < n → entry n (n - 2) = n ^ 2 * (n - 3)) ∧
    (∀ n : ℕ, 4 < n → (entry n (n - 3) : ℚ) =
      4 / 3 * (n : ℚ) ^ 4 - 10 * (n : ℚ) ^ 3 + 56 / 3 * (n : ℚ) ^ 2) := by
  sorry

end OMA.S_oeis_a326390_c2
