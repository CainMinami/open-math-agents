import OMAReductions.R_oeis_a320574_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @SultanovIlnur
-- Source: https://oeis.org/A320574
-- See also the finite check for n = 4.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a320574.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

open OMA.S_oeis_a320574

namespace OMA.FiveRooks

/-- A placement fixed by transposition has at most five distinct distances. -/
theorem involution_bound : ∀ σ : Equiv.Perm (Fin 5), σ⁻¹ = σ → numD 5 σ ≤ 5 := by
  decide +kernel

/-- The permutation (0 1)(2 3 4) realizes eight distinct distances. -/
theorem eight_le_max : 8 ≤ maxD 5 := by
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4
  have ht : numD 5 τ = 8 := by unfold τ; decide +kernel
  exact ht.ge.trans (Finset.le_sup (f := numD 5) (Finset.mem_univ τ))

end OMA.FiveRooks

theorem OMA.solution : OMA.R_oeis_a320574_R1_H1_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  intro σ hs hfix
  have hopt := (Finset.mem_filter.mp hs).2
  have h := OMA.FiveRooks.involution_bound σ hfix
  have := OMA.FiveRooks.eight_le_max
  omega
