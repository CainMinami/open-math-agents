import OMAReductions.R_oeis_a339624_R1_H2_R1_H2_R1

-- Step oeis-a339624.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a339624.R1.H2.R1.H2.R1
-- Credit: @AaronChapman

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checked_band : ∀ i : Fin 15, ∀ j : Fin 20,
    ¬ OMA.S_oeis_a339624.Pal ((i.val + 26) ^ (j.val + 21)) := by
  unfold OMA.S_oeis_a339624.Pal
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H2_R1.H2 := by
  intro n k hn0 hn1 hk0 hk1
  simpa only [Nat.sub_add_cancel (by omega : 26 ≤ n),
    Nat.sub_add_cancel (by omega : 21 ≤ k)] using
    checked_band ⟨n - 26, by omega⟩ ⟨k - 21, by omega⟩
