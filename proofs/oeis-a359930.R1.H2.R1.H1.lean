import OMAReductions.R_oeis_a359930_R1_H2_R1

namespace OMA.S_oeis_a359930

lemma practical_one : Practical 1 := by
  have hd : (1 : ℕ).divisors = {1} := by decide
  refine ⟨by decide, ?_⟩
  intro k hk
  have hs : (∑ d ∈ (1 : ℕ).divisors, d) = 1 := by rw [hd]; decide
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp [hd], by simp⟩

lemma practical_two : Practical 2 := by
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  refine ⟨by decide, ?_⟩
  intro k hk
  have hs : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by rw [hd]; decide
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 2}, by simp [hd], by simp⟩

lemma practical_four : Practical 4 := by
  have hd : (4 : ℕ).divisors = {1, 2, 4} := by decide
  refine ⟨by decide, ?_⟩
  intro k hk
  have hs : (∑ d ∈ (4 : ℕ).divisors, d) = 7 := by rw [hd]; decide
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 2}, by rw [hd]; decide, by simp⟩
  · exact ⟨{4}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 4}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2, 4}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 2, 4}, by simp [hd], by simp⟩

lemma practical_six : Practical 6 := by
  have hd : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  refine ⟨by decide, ?_⟩
  intro k hk
  have hs : (∑ d ∈ (6 : ℕ).divisors, d) = 12 := by rw [hd]; decide
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2}, by rw [hd]; decide, by simp⟩
  · exact ⟨{3}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 3}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2, 3}, by rw [hd]; decide, by simp⟩
  · exact ⟨{6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2, 6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{3, 6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 3, 6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{2, 3, 6}, by rw [hd]; decide, by simp⟩
  · exact ⟨{1, 2, 3, 6}, by simp [hd], by simp⟩

lemma sum_ne_two_of_subset_one_three {s : Finset ℕ} (hs : s ⊆ {1, 3}) :
    (∑ x ∈ s, x) ≠ 2 := by
  have hc : s.card ≤ 2 := by simpa using Finset.card_le_card hs
  have hc' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc' with hc0 | hc1 | hc2
  · have : s = ∅ := Finset.card_eq_zero.mp hc0
    simp [this]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have hx' : x = 1 ∨ x = 3 := by simpa using hs (by simp)
    rcases hx' with rfl | rfl <;> simp
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
    have hx' : x = 1 ∨ x = 3 := by simpa using hs (by simp)
    have hy' : y = 1 ∨ y = 3 := by simpa using hs (by simp)
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

lemma sum_ne_two_of_subset_one_five {s : Finset ℕ} (hs : s ⊆ {1, 5}) :
    (∑ x ∈ s, x) ≠ 2 := by
  have hc : s.card ≤ 2 := by simpa using Finset.card_le_card hs
  have hc' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc' with hc0 | hc1 | hc2
  · have : s = ∅ := Finset.card_eq_zero.mp hc0
    simp [this]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have hx' : x = 1 ∨ x = 5 := by simpa using hs (by simp)
    rcases hx' with rfl | rfl <;> simp
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
    have hx' : x = 1 ∨ x = 5 := by simpa using hs (by simp)
    have hy' : y = 1 ∨ y = 5 := by simpa using hs (by simp)
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

lemma not_practical_three : ¬ Practical 3 := by
  rintro ⟨hm, h⟩
  have hd : (3 : ℕ).divisors = {1, 3} := by decide
  have hs : (∑ d ∈ (3 : ℕ).divisors, d) = 4 := by rw [hd]; decide
  obtain ⟨s, hs', hsum⟩ := h 2 (by omega)
  exact sum_ne_two_of_subset_one_three (by simpa [hd] using hs') hsum

lemma not_practical_five : ¬ Practical 5 := by
  rintro ⟨hm, h⟩
  have hd : (5 : ℕ).divisors = {1, 5} := by decide
  have hs : (∑ d ∈ (5 : ℕ).divisors, d) = 6 := by rw [hd]; decide
  obtain ⟨s, hs', hsum⟩ := h 2 (by omega)
  exact sum_ne_two_of_subset_one_five (by simpa [hd] using hs') hsum

lemma nth_practical_zero : Nat.nth Practical 0 = 1 := by
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le (by simpa using practical_one)
  · apply le_csInf
    · exact ⟨1, by simpa using practical_one⟩
    · intro x hx
      exact hx.1

lemma nth_practical_one : Nat.nth Practical 1 = 2 := by
  rw [Nat.nth_eq_sInf]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨practical_two, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    rw [nth_practical_zero]
    decide
  · apply le_csInf
    · refine ⟨2, practical_two, ?_⟩
      intro k hk
      have : k = 0 := by omega
      subst k
      rw [nth_practical_zero]
      decide
    · intro x hx
      have h0 := hx.2 0 (by decide)
      rw [nth_practical_zero] at h0
      have hxpos := hx.1.1
      omega

lemma nth_practical_two : Nat.nth Practical 2 = 4 := by
  rw [Nat.nth_eq_sInf]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨practical_four, ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [nth_practical_zero]; decide
    · rw [nth_practical_one]; decide
  · apply le_csInf
    · refine ⟨4, practical_four, ?_⟩
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · rw [nth_practical_zero]; decide
      · rw [nth_practical_one]; decide
    · intro x hx
      have h1 := hx.2 1 (by decide)
      rw [nth_practical_one] at h1
      by_contra hlt
      have hx3 : x = 3 := by omega
      subst x
      exact not_practical_three hx.1

lemma nth_practical_three : Nat.nth Practical 3 = 6 := by
  rw [Nat.nth_eq_sInf]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨practical_six, ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · rw [nth_practical_zero]; decide
    · rw [nth_practical_one]; decide
    · rw [nth_practical_two]; decide
  · apply le_csInf
    · refine ⟨6, practical_six, ?_⟩
      intro k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · rw [nth_practical_zero]; decide
      · rw [nth_practical_one]; decide
      · rw [nth_practical_two]; decide
    · intro x hx
      have h2 := hx.2 2 (by decide)
      rw [nth_practical_two] at h2
      by_contra hlt
      have hx5 : x = 5 := by omega
      subst x
      exact not_practical_five hx.1

lemma p_three : P 3 = 4 := by
  simp [P, nth_practical_two]

lemma p_four : P 4 = 6 := by
  simp [P, nth_practical_three]

end OMA.S_oeis_a359930

-- Credit: @bobcy2015

theorem OMA.solution : OMA.R_oeis_a359930_R1_H2_R1.H1 := by
  intro n hn h3
  subst n
  rw [OMA.S_oeis_a359930.p_four, OMA.S_oeis_a359930.p_three]
  decide
