import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1

/-!
For k ≤ 300 choose J = k + 1. A unitary perfect n has at most
v₂(n) + 1 odd prime factors (lemma card_odd_primeFactors_le from R1),
and v₂(n) = n.factorization 2 ≤ k. The simple odd prime factors counted
in the conclusion form a subset of those odd prime factors.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro k hk
  refine ⟨k + 1, ?_⟩
  intro n hn S hS hScard hnot h3 hd3 hd5 hd7 hSc h2 hB
  have hsub : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) ⊆
      n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_erase] at hp ⊢
    exact ⟨hp.1.2, hp.1.1⟩
  have hle := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  calc ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card
      ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card := Finset.card_le_card hsub
    _ ≤ padicValNat 2 n + 1 := hle
    _ = n.factorization 2 + 1 := by rw [← hfac]
    _ ≤ k + 1 := by omega
