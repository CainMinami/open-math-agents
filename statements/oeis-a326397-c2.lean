-- corrects: oeis-a326397
import Mathlib

/-!
# OEIS A326397 (https://oeis.org/A326397)

Rotations are distinguished and reversal identifies reflected seatings.
Following the review, we read the first duplicated n-3 index as n-2,
retaining both printed polynomials and the row mean conjecture.
-/

namespace OMA.S_oeis_a326397_c2
open Filter Topology

def kept {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => p (finRotate n i) = finRotate n (p i) ∨
    p i = finRotate n (p (finRotate n i)))).card

noncomputable def entry (n k : ℕ) : ℕ := by
  classical
  let seatings := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)
  exact (seatings.image (fun p => ({p, Fin.revPerm.trans p} : Finset (Equiv.Perm (Fin n))))).card

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (k:ℝ)*entry n k)/
    (∑ k ∈ Finset.range (n+1), (entry n k:ℝ))

theorem main :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2/((n:ℝ)-1)+2) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 3 ≤ n → (entry n (n-2):ℚ) = 1/2*(n:ℚ)^3 + 3/4*(n:ℚ)^2 - 2) ∧
    (∀ n : ℕ, 4 < n → (entry n (n-3):ℚ) =
      2/3*(n:ℚ)^4 + 3*(n:ℚ)^3 + 1/3*(n:ℚ)^2 - 7*(n:ℚ) + 3) := by
  sorry

end OMA.S_oeis_a326397_c2

