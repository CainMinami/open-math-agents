import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H2: split suppliers at c; small suppliers contribute at most one each by double counting

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro V c hV
  dsimp only
  have hS : ∑ p ∈ V, ((V.filter (¬ c < ·)).filter (· ∣ 1 + p)).card ≤ c + 1 :=
    calc _ = ∑ r ∈ V.filter (¬ c < ·), (V.filter (r ∣ 1 + ·)).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun p r => r ∣ 1 + p
      _ ≤ ∑ r ∈ V.filter (¬ c < ·), 1 :=
          Finset.sum_le_sum fun r hr => hV r (Finset.mem_filter.1 hr).1
      _ ≤ c + 1 := by
          rw [← Finset.card_eq_sum_ones, ← Finset.card_range (c + 1)]
          exact Finset.card_le_card fun r hr =>
            Finset.mem_range.2 (by have := (Finset.mem_filter.1 hr).2; omega)
  calc _ ≤ ∑ p ∈ V, ((((V.filter (c < ·)).filter (· ∣ 1 + p)).card - 1) +
          ((V.filter (¬ c < ·)).filter (· ∣ 1 + p)).card) :=
        Finset.sum_le_sum fun p _ => by
          have := Finset.card_filter_add_card_filter_not (s := V.filter (· ∣ 1 + p)) (c < ·)
          rw [Finset.filter_comm, Finset.filter_comm _ (fun r => ¬ c < r)] at this
          omega
    _ ≤ _ := by rw [Finset.sum_add_distrib]; omega
