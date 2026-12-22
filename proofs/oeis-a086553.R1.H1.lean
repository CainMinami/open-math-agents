import OMAReductions.R_oeis_a086553_R1

open OMA.S_oeis_a086553

private lemma a_succ_eq {n m₀ : ℕ}
    (hyes : 1 ≤ m₀ ∧ (∀ i : Fin (n + 1), a i.val ≠ m₀) ∧ (m₀ + 1).Prime ∧ (m₀ * a n + 1).Prime)
    (hno : ∀ m : ℕ, m < m₀ →
      ¬ (1 ≤ m ∧ (∀ i : Fin (n + 1), a i.val ≠ m) ∧ (m + 1).Prime ∧ (m * a n + 1).Prime)) :
    a (n + 1) = m₀ := by
  rw [a]
  apply le_antisymm (Nat.sInf_le hyes)
  refine le_csInf ⟨m₀, hyes⟩ (fun m hm => ?_)
  by_contra hlt
  exact hno m (by omega) hm

private lemma a0_eq : a 0 = 1 := by rw [a]

private lemma a1_eq : a 1 = 2 := by
  refine a_succ_eq ⟨by omega, ?_, by norm_num, by rw [a0_eq]; norm_num⟩ (fun m hm => ?_)
  · intro i; fin_cases i; simp [a0_eq]
  · rintro ⟨hm1, hne, _, _⟩
    have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    exact hne ⟨0, by omega⟩ a0_eq

private lemma a2_eq : a 2 = 6 := by
  refine a_succ_eq ⟨by omega, ?_, by norm_num, by rw [a1_eq]; norm_num⟩ (fun m hm => ?_)
  · intro i; fin_cases i <;> simp [a0_eq, a1_eq]
  · rintro ⟨hm1, hne, hp1, hp2⟩
    rw [a1_eq] at hp2
    have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hne ⟨0, by omega⟩ a0_eq
    · exact hne ⟨1, by omega⟩ a1_eq
    · norm_num at hp1
    · norm_num at hp2
    · norm_num at hp1

private lemma a3_eq : a 3 = 10 := by
  refine a_succ_eq ⟨by omega, ?_, by norm_num, by rw [a2_eq]; norm_num⟩ (fun m hm => ?_)
  · intro i; fin_cases i <;> simp [a0_eq, a1_eq, a2_eq]
  · rintro ⟨hm1, hne, hp1, hp2⟩
    rw [a2_eq] at hp2
    have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne ⟨0, by omega⟩ a0_eq
    · exact hne ⟨1, by omega⟩ a1_eq
    · norm_num at hp1
    · norm_num at hp2
    · norm_num at hp1
    · exact hne ⟨2, by omega⟩ a2_eq
    · norm_num at hp1
    · norm_num at hp1
    · norm_num at hp1

private lemma a4_eq : a 4 = 4 := by
  refine a_succ_eq ⟨by omega, ?_, by norm_num, by rw [a3_eq]; norm_num⟩ (fun m hm => ?_)
  · intro i; fin_cases i <;> simp [a0_eq, a1_eq, a2_eq, a3_eq]
  · rintro ⟨hm1, hne, hp1, _⟩
    have hc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact hne ⟨0, by omega⟩ a0_eq
    · exact hne ⟨1, by omega⟩ a1_eq
    · norm_num at hp1

private lemma a5_eq : a 5 = 18 := by
  refine a_succ_eq ⟨by omega, ?_, by norm_num, by rw [a4_eq]; norm_num⟩ (fun m hm => ?_)
  · intro i; fin_cases i <;> simp [a0_eq, a1_eq, a2_eq, a3_eq, a4_eq]
  · rintro ⟨hm1, hne, hp1, hp2⟩
    rw [a4_eq] at hp2
    have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
        m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne ⟨0, by omega⟩ a0_eq
    · exact hne ⟨1, by omega⟩ a1_eq
    · norm_num at hp1
    · exact hne ⟨4, by omega⟩ a4_eq
    · norm_num at hp2
    · exact hne ⟨2, by omega⟩ a2_eq
    · norm_num at hp1
    · norm_num at hp1
    · norm_num at hp1
    · exact hne ⟨3, by omega⟩ a3_eq
    · norm_num at hp1
    · norm_num at hp2
    · norm_num at hp1
    · norm_num at hp1
    · norm_num at hp1
    · norm_num at hp2
    · norm_num at hp1

theorem OMA.solution : OMA.R_oeis_a086553_R1.H1 := by
  refine ⟨a0_eq, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, fun p hp hcase => ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 19 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, a0_eq⟩
  · exact ⟨1, a1_eq⟩
  · norm_num at hp
  · exact ⟨4, a4_eq⟩
  · norm_num at hp
  · exact ⟨2, a2_eq⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, a3_eq⟩
  · exact ⟨5, a5_eq⟩
