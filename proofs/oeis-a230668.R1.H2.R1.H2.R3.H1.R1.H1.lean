import OMAReductions.R_oeis_a230668_R1_H2_R1_H2_R3_H1_R1
import Mathlib

lemma residueEleven (j : ℕ) : (2:ℕ)^(5*j)%11 = 1 ∨ (2:ℕ)^(5*j)%11 = 10 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro s p hs ht h2 h3 h5 hp hlarge hf hd _ hg
  have choices : ∀ a : Fin 12, 1 < a.val → ¬ 2 ∣ a.val → ¬ 3 ∣ a.val → ¬ 5 ∣ a.val →
      a.val = 7 ∨ a.val = 11 := by decide
  have hr : s = 7 ∨ s = 11 := choices ⟨s, by omega⟩ hs h2 h3 h5
  rcases hr with rfl|rfl
  · rw [show (2:ℕ)^(5*7)-2 = 6 * (43691 * 131071) by decide,
      hp.dvd_mul, hp.dvd_mul] at hf
    rcases hf with h|h|h
    · have := Nat.le_of_dvd (by decide : 0 < 6) h
      omega
    · have he := (Nat.dvd_prime (by norm_num : Nat.Prime 43691)).mp h
      have heq : p = 43691 := by omega
      subst p
      have hh := hg 1 (by decide)
      change OMA.S_oeis_a230668.Good 1529181 at hh
      rcases hh with hpr|hh
      · have := (Nat.dvd_prime hpr).mp (by decide : 3 ∣ 1529181)
        omega
      · exact absurd hh.2 (by decide +kernel)
    · have he := (Nat.dvd_prime (by norm_num : Nat.Prime 131071)).mp h
      have heq : p = 131071 := by omega
      subst p
      exact absurd (hd 7 (by decide) (by decide)) (by decide +kernel)
  · have h := hd 11 (by decide) (by decide)
    rw [Nat.div_self (by decide : 0 < 11), mul_one] at h
    have hn : 2 ≤ (2:ℕ)^(5*p) :=
      Nat.le_self_pow (by omega) _
    have := residueEleven p
    omega

