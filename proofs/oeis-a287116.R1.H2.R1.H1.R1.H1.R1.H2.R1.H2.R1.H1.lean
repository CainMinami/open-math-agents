import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
For n in (600,1200] with n % 32 = 1, write n = 32k+1 with 19 <= k <= 37.
The two squares are 961 and 1089, excluded by IsSquare. For the other 17
values we give explicit (a,b,M,d) witnesses for Rep.
-/

theorem OMA.solution :
    OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hnsq hne h1 h2
  obtain ⟨k, hk⟩ : ∃ k, n = 32 * k + 1 := by
    refine ⟨n / 32, ?_⟩
    have h := Nat.div_add_mod n 32
    rw [hmod] at h
    exact h.symm
  rw [hk] at hlo hhi hnsq ⊢
  have hklo : 19 ≤ k := by omega
  have hkhi : k ≤ 37 := by omega
  interval_cases k
  · exact ⟨1, 17, 153, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 6, 162, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨2, 5, 170, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨3, 12, 180, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 5, 185, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨37, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 14, 196, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 202, 202, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨29, by norm_num⟩⟩
  · exact ⟨1, 6, 210, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨35, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨4, 11, 220, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 5, 225, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨45, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 6, 234, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨39, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exfalso; exact hnsq ⟨31, by norm_num⟩
  · exact ⟨1, 14, 252, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 6, 258, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨43, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 5, 265, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨53, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · exfalso; exact hnsq ⟨33, by norm_num⟩
  · exact ⟨1, 6, 282, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨47, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 17, 289, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17, by norm_num⟩, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 11, 297, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩, ⟨4, by norm_num⟩⟩
