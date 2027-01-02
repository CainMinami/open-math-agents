import OMAStatements.S_oeis_a008676
import Mathlib

-- John W. Layman's formula, OEIS A008676.
-- Earlier proofs: @justusklocke-cloud (#9264) and @dreadloop (#258913).
-- The solutions of 3x + 5y = n are indexed by the integers k with
-- 3(n+3)/5 < k ≤ 2(n+3)/3, via x = 5k-3n-10 and y = 2n+6-3k.
open Finset OMA.S_oeis_a008676 in
theorem OMA.solution : type_of% @OMA.S_oeis_a008676.main := by
  intro n
  refine Eq.trans ?_ (Int.card_Ioc_of_le (3 * (n + 3 : ℤ) / 5) (2 * (n + 3 : ℤ) / 3) (by omega))
  rw [a]
  congr 1
  refine card_bij' (fun p _ => ((p.1 : ℤ) + 3*n) / 5 + 2)
    (fun k _ => ((5*k - 3*n - 10).toNat, (2*n + 6 - 3*k).toNat)) ?_ ?_ ?_ ?_ <;>
    simp [representations, Prod.ext_iff] <;> intros <;> omega
