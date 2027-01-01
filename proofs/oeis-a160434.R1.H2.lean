import OMAReductions.R_oeis_a160434_R1

-- Credit: @charlesbreeze
-- Credit: @para1lel for the reduction and the Dirichlet argument in later_composite_offset.
-- Credit: Sudharsan Rajendiran for the OEIS A160434 statement.
-- Source: https://oeis.org/A160434
-- The modulus P+1 avoids the auxiliary prime in the reduction.

open OMA.S_oeis_a160434 OMA.R_oeis_a160434_R1

theorem OMA.solution : OMA.R_oeis_a160434_R1.H2 := by
  intro n
  have hpos := prim_pos n
  have hc : (prim n).Coprime (prim n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨r, hr, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2 * prim n + 1) (by omega : prim n + 1 ≠ 0) hc
  refine ⟨r - prim n, by omega, ?_, ?_⟩
  · rwa [Nat.add_sub_of_le (by omega : prim n ≤ r)]
  · intro h
    rcases h.eq_one_or_self_of_dvd (prim n + 1) hm.symm.dvd' with e | e <;> omega
