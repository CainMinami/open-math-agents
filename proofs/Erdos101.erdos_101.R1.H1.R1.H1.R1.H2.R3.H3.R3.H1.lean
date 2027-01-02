import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1 := by
  intro η hη W1 W2 W3 hW T hT hm
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by exact_mod_cast
    (mul_pos hη (pow_pos (Nat.cast_pos.2 hW) 2)).trans_le hT : 0 < T.card)
  exact ⟨Finset.card_pos.2 ⟨_, (hm e he).1⟩, Finset.card_pos.2 ⟨_, (hm e he).2.1⟩,
    Finset.card_pos.2 ⟨_, (hm e he).2.2⟩⟩
