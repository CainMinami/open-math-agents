import OMAReductions.R_oeis_a078720_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a078720.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a078720.R1.H2.R1.H1.R1.H2.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A078720
-- Each of the nine residues has exactly eight lifts in the selected window.
-- The eight witnesses in each lemma are in order of increasing quotient.

open OMA.S_oeis_a078720

private theorem hit27 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (27 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨94, by decide +kernel⟩
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨146, by decide +kernel⟩
  · exact ⟨172, by decide +kernel⟩
  · exact ⟨136, by decide +kernel⟩
  · exact ⟨92, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩

private theorem hit31 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (31 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨53, by decide +kernel⟩
  · exact ⟨172, by decide +kernel⟩
  · exact ⟨92, by decide +kernel⟩
  · exact ⟨136, by decide +kernel⟩
  · exact ⟨69, by decide +kernel⟩
  · exact ⟨113, by decide +kernel⟩

private theorem hit47 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (47 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨84, by decide +kernel⟩
  · exact ⟨79, by decide +kernel⟩
  · exact ⟨48, by decide +kernel⟩
  · exact ⟨136, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩

private theorem hit63 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (63 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨169, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨102, by decide +kernel⟩
  · exact ⟨128, by decide +kernel⟩
  · exact ⟨61, by decide +kernel⟩
  · exact ⟨180, by decide +kernel⟩
  · exact ⟨162, by decide +kernel⟩
  · exact ⟨175, by decide +kernel⟩

private theorem hit71 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (71 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨81, by decide +kernel⟩
  · exact ⟨164, by decide +kernel⟩
  · exact ⟨190, by decide +kernel⟩
  · exact ⟨128, by decide +kernel⟩
  · exact ⟨105, by decide +kernel⟩
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩

private theorem hit91 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (91 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨76, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨146, by decide +kernel⟩
  · exact ⟨141, by decide +kernel⟩
  · exact ⟨53, by decide +kernel⟩
  · exact ⟨149, by decide +kernel⟩
  · exact ⟨100, by decide +kernel⟩
  · exact ⟨82, by decide +kernel⟩

private theorem hit103 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (103 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨107, by decide +kernel⟩
  · exact ⟨71, by decide +kernel⟩
  · exact ⟨84, by decide +kernel⟩
  · exact ⟨216, by decide +kernel⟩
  · exact ⟨198, by decide +kernel⟩
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨43, by decide +kernel⟩
  · exact ⟨175, by decide +kernel⟩

private theorem hit111 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (111 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨125, by decide +kernel⟩
  · exact ⟨120, by decide +kernel⟩
  · exact ⟨45, by decide +kernel⟩
  · exact ⟨172, by decide +kernel⟩
  · exact ⟨61, by decide +kernel⟩
  · exact ⟨149, by decide +kernel⟩
  · exact ⟨206, by decide +kernel⟩
  · exact ⟨74, by decide +kernel⟩

private theorem hit127 (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 15) :
    ∃ t : ℕ, f^[t] (127 + 256 * q) = 1 := by
  interval_cases q
  · exact ⟨76, by decide +kernel⟩
  · exact ⟨164, by decide +kernel⟩
  · exact ⟨97, by decide +kernel⟩
  · exact ⟨172, by decide +kernel⟩
  · exact ⟨167, by decide +kernel⟩
  · exact ⟨56, by decide +kernel⟩
  · exact ⟨237, by decide +kernel⟩
  · exact ⟨51, by decide +kernel⟩

theorem OMA.solution : OMA.R_oeis_a078720_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hr
  simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hr
  have low : 8 ≤ n / 256 := by omega
  have high : n / 256 ≤ 15 := by omega
  have decomp := Nat.mod_add_div n 256
  generalize n % 256 = r at hr decomp
  rw [← decomp]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit27 _ low high
  · exact hit31 _ low high
  · exact hit47 _ low high
  · exact hit63 _ low high
  · exact hit71 _ low high
  · exact hit91 _ low high
  · exact hit103 _ low high
  · exact hit111 _ low high
  · exact hit127 _ low high
