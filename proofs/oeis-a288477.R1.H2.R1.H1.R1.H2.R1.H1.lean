import OMAReductions.R_oeis_a288477_R1_H2_R1_H1_R1_H2_R1

/-! Each integer in the interval has a prime among the first five tested shifts. -/

-- Credit: @charlesbreeze with GPT-6
set_option maxHeartbeats 4000000 in
private lemma finiteWitness : ∀ m : Fin 601, 300 < m.val → m.val % 4 = 2 →
    ∃ k : Fin 5, (m.val + 2 ^ (k.val+1) + 1).Prime ∨ (m.val + 2 ^ (k.val+1) - 1).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a288477_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hm _ hg
  obtain ⟨k, hk | hk⟩ := finiteWitness ⟨m, by omega⟩ hlo hm
  · exact (hg.2 (k.val+1) (by omega)).1.2 hk
  · exact (hg.2 (k.val+1) (by omega)).2.2 hk
