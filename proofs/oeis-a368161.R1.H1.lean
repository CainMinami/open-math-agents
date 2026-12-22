import OMAReductions.R_oeis_a368161_R1

open Classical
open OMA.S_oeis_a368161

private lemma ppow_iff_le16 {m : ℕ} (hm : m ≤ 16) :
    PPow m ↔ m ∈ ({1, 4, 8, 9, 16} : Finset ℕ) := by
  constructor
  · rintro ⟨b, e, hb1, he2, rfl⟩
    by_cases hb_eq1 : b = 1
    · subst hb_eq1; simp
    · have hb2 : 2 ≤ b := by omega
      have hb4 : b ≤ 4 := by
        by_contra hgt
        have h25 : 5 ^ 2 ≤ b ^ e :=
          calc 5 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he2
        omega
      have he4 : e ≤ 4 := by
        by_contra hgt
        have h32 : 2 ^ 5 ≤ b ^ e :=
          calc 2 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hb2 5
            _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hbc : b = 2 ∨ b = 3 ∨ b = 4 := by omega
      have hec : e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases hbc with rfl | rfl | rfl <;> rcases hec with rfl | rfl | rfl <;>
        (try omega) <;> decide
  · intro hmem
    have hc : m = 1 ∨ m = 4 ∨ m = 8 ∨ m = 9 ∨ m = 16 := by
      simpa using hmem
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, le_rfl, le_rfl, by norm_num⟩
    · exact ⟨2, 2, by omega, le_rfl, by norm_num⟩
    · exact ⟨2, 3, by omega, by omega, by norm_num⟩
    · exact ⟨3, 2, by omega, le_rfl, by norm_num⟩
    · exact ⟨4, 2, by omega, le_rfl, by norm_num⟩

private lemma count_ppow_le17 {n : ℕ} (hn : n ≤ 17) :
    Nat.count PPow n = ((Finset.range n).filter (fun m => m ∈ ({1, 4, 8, 9, 16} : Finset ℕ))).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  exact ppow_iff_le16 (by omega)

private lemma nth_ppow_vals :
    Nat.nth PPow 0 = 1 ∧ Nat.nth PPow 3 = 9 ∧ Nat.nth PPow 4 = 16 := by
  have c1 : Nat.count PPow 1 = 0 := by rw [count_ppow_le17 (by omega)]; decide
  have c9 : Nat.count PPow 9 = 3 := by rw [count_ppow_le17 (by omega)]; decide
  have c16 : Nat.count PPow 16 = 4 := by rw [count_ppow_le17 (by omega)]; decide
  have p1 : PPow 1 := ⟨1, 2, le_rfl, le_rfl, by norm_num⟩
  have p9 : PPow 9 := ⟨3, 2, by omega, le_rfl, by norm_num⟩
  have p16 : PPow 16 := ⟨4, 2, by omega, le_rfl, by norm_num⟩
  exact ⟨by rw [← c1]; exact Nat.nth_count p1,
    by rw [← c9]; exact Nat.nth_count p9,
    by rw [← c16]; exact Nat.nth_count p16⟩

theorem OMA.solution : OMA.R_oeis_a368161_R1.H1 := by
  obtain ⟨h0, h3, h4⟩ := nth_ppow_vals
  intro n hn1 hn2
  have hc : n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl
  · refine ⟨0, 1, 2, le_rfl, le_rfl, ?_⟩
    simp [h0]
  · refine ⟨3, 5, 2, by omega, le_rfl, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [add_zero, h3, h4]
    norm_num
