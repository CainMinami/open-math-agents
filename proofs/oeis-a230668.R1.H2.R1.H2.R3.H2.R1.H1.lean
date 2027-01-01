import OMAReductions.R_oeis_a230668_R1_H2_R1_H2_R3_H2_R1
import Mathlib

lemma residueSeven (j : ℕ) : (2:ℕ)^(15*j)%7 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

lemma residueEleven (j : ℕ) : (2:ℕ)^(5*j)%11 = 1 ∨ (2:ℕ)^(5*j)%11 = 10 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro s p hs ht h2 h3 h5 _ hp _ hd _ _
  have choices : ∀ a : Fin 12, 1 < a.val → ¬ 2 ∣ a.val → ¬ 3 ∣ a.val → ¬ 5 ∣ a.val →
      a.val = 7 ∨ a.val = 11 := by decide
  have hr : s = 7 ∨ s = 11 := choices ⟨s, by omega⟩ hs h2 h3 h5
  rcases hr with rfl|rfl
  · have h := hd 7 (by decide) (by decide)
    rw [Nat.div_self (by decide : 0 < 7), mul_one] at h
    have hn : 2 ≤ (2:ℕ)^(15*p) :=
      Nat.le_self_pow (by omega) _
    have := residueSeven p
    omega
  · have h := hd 11 (by decide) (by decide)
    rw [Nat.div_self (by decide : 0 < 11), mul_one] at h
    have hn : 2 ≤ (2:ℕ)^(15*p) :=
      Nat.le_self_pow (by omega) _
    have hm := residueEleven (3*p)
    rw [← Nat.mul_assoc, show 5*3=15 by decide] at hm
    omega

