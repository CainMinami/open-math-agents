import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd _ _
  obtain ⟨k, rfl⟩ := odd
  have lower : 40 ≤ k := by omega
  have upper : k ≤ 79 := by omega
  interval_cases k
  · exact ⟨83, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨89, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨89, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨89, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨113, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨101, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨97, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨97, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨101, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨101, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨103, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨113, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨107, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨109, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨113, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨113, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨127, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨127, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨127, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨127, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨137, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨137, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨127, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨137, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨131, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨151, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨137, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨137, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨139, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨151, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨149, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨149, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨149, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨149, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨151, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨163, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨157, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨157, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨167, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
  · exact ⟨167, by decide, by decide, Nat.odd_iff.mpr (by decide +kernel)⟩
