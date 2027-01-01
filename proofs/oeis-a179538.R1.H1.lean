import OMAReductions.R_oeis_a179538_R1

open OMA.S_oeis_a179538

private lemma a_eq_of_min {n m₀ : ℕ}
    (hyes : 0 < m₀ ∧ ((2 ^ m₀) % (2 * n + 1) = 1 % (2 * n + 1) ∨ (2 ^ m₀ + 1) % (2 * n + 1) = 0))
    (hno : ∀ m : ℕ, m < m₀ →
      ¬ (0 < m ∧ ((2 ^ m) % (2 * n + 1) = 1 % (2 * n + 1) ∨ (2 ^ m + 1) % (2 * n + 1) = 0))) :
    a n = m₀ := by
  unfold a
  apply le_antisymm (Nat.sInf_le hyes)
  refine le_csInf ⟨m₀, hyes⟩ (fun m hm => ?_)
  by_contra hlt
  exact hno m (by omega) hm

private lemma a1_eq : a 1 = 1 :=
  a_eq_of_min ⟨by omega, Or.inr (by norm_num)⟩ (fun m hm ⟨h0, _⟩ => by omega)

private lemma a2_eq : a 2 = 2 := by
  refine a_eq_of_min ⟨by omega, Or.inr (by norm_num)⟩ (fun m hm ⟨h0, hmod⟩ => ?_)
  have hm1 : m = 1 := by omega
  subst hm1; norm_num at hmod

private lemma a3_eq : a 3 = 3 := by
  refine a_eq_of_min ⟨by omega, Or.inl (by norm_num)⟩ (fun m hm ⟨h0, hmod⟩ => ?_)
  have hc : m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl <;> norm_num at hmod

private lemma a4_eq : a 4 = 3 := by
  refine a_eq_of_min ⟨by omega, Or.inr (by norm_num)⟩ (fun m hm ⟨h0, hmod⟩ => ?_)
  have hc : m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl <;> norm_num at hmod

private lemma not_term9 : ¬ IsTerm 9 := by
  rintro ⟨n, _, heq, hrec⟩
  have hn4 : n = 4 := by omega
  subst hn4
  have hlt := hrec 3 (by omega) (by omega)
  rw [a3_eq, a4_eq] at hlt
  omega

theorem OMA.solution : OMA.R_oeis_a179538_R1.H1 := by
  refine ⟨a1_eq, a2_eq, a3_eq, a4_eq, not_term9, fun k hle hk => ?_⟩
  rcases hk with ⟨n, hn1, rfl, hrec⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact absurd ⟨4, by omega, rfl, hrec⟩ not_term9
  · norm_num
  · norm_num
