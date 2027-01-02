import OMAStatements.S_oeis_a077631_c2

open OMA.S_oeis_a077631_c2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in

private theorem value11 : a 11 = 1850 := by
  let S := {k : ℕ | 0 < k ∧ (scan 177146 k).1 = OMA.S_oeis_a077631_c2.first 177146}
  have h : 156 ∈ S := by
    change 0 < 156 ∧ (scan 177146 156).1 = OMA.S_oeis_a077631_c2.first 177146
    decide +kernel
  have earlier : ∀ k : Fin 156, 0 < k.val →
      (scan 177146 k.val).1 ≠ OMA.S_oeis_a077631_c2.first 177146 := by
    decide +kernel
  have hp : sInf S = 156 := by
    apply le_antisymm (Nat.sInf_le h)
    apply le_of_not_gt
    intro lt
    have hm := Nat.sInf_mem (show S.Nonempty from ⟨156, h⟩)
    exact earlier ⟨_, lt⟩ hm.1 hm.2
  change (scan 177146 (sInf S)).2 = 1850
  rw [hp]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077631_c2.main) := by
  intro h
  have hu := (h 5 (by decide)).2
  change (a 11 : ℝ) < Real.sqrt (((2 * 5 + 1 : ℝ) * 3 ^ 11)) at hu
  rw [value11] at hu
  norm_num at hu
  exact (not_lt_of_ge (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)) hu
