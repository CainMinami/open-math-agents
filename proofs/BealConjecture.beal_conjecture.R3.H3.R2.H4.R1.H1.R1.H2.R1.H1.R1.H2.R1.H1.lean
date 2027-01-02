import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem beal_aux_check_7_5 : ∀ a, a < 92 → ∀ k, k < 10 →
    ((a + 151) ^ 7 + (92 - a) ^ 7) / 243 ≠ (42 * (k + 8) + 1) ^ 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v s t hlo hhi _ hv hvu huv h7uv h7s h7t hS hs3 ht337 ht14 ht2 hus hvs hst hq ht6 h30 hG h56 h42 hQ
  have hs : s = 3 := by
    by_contra hne
    have h4 : 4 ≤ s := by omega
    have hp := Nat.pow_le_pow_left h4 5
    norm_num at hp
    omega
  subst hs
  norm_num at hS ht6
  have h42' := h42 (dvd_refl 3)
  have key := beal_aux_check_7_5 (u - 151) (by omega) (t / 42 - 8) (by omega)
  have e1 : u - 151 + 151 = u := by omega
  have e2 : 92 - (u - 151) = v := by omega
  have e3 : 42 * (t / 42 - 8 + 8) + 1 = t := by omega
  rw [e1, e2, e3] at key
  rw [hS] at hQ
  exact key hQ
