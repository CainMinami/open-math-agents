import OMAReductions.R_mo_153777_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_153777_R1_H2_R1.H1 := by
  rintro n hn b ⟨l, u, hl, hbounds, hgap⟩ hfail
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog_lt : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
  have hcard_le : Nat.log 2 n + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq hcard_le
  have hgap' : u * (J.card : ℝ) < l * (n : ℝ) := by
    rwa [hJ]
  have hface := OMA.R_mo_153777_R1.spectral_face b J l u hl hbounds hgap'
  have hle : 2 ^ J.card ≤ n := hfail J hface
  rw [hJ] at hle
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  omega
