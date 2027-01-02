import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1 := by
  intro δ hδ n hn S T' h
  have hT : T'.Nonempty := Finset.card_pos.1
    (by exact_mod_cast (mul_pos hδ (pow_pos (Nat.cast_pos.2 hn) 2)).trans_le h)
  exact ⟨hT, Finset.card_pos.2 ⟨_, hT.choose.1.2⟩⟩
