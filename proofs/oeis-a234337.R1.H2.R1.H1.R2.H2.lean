import OMAReductions.R_oeis_a234337_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a234337_R1_H2_R1_H1_R2.H2 := by
  intro b k t p hb hk ht hp
  have hn : 1 ≤ b^k + b^t := by
    have hx : 0 < b^k := pow_pos (by omega) _
    omega
  have he : p ∣ b^k + b^t - 1 ↔ b^k + b^t ≡ 1 [MOD p] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h
      have := h.add_right 1
      rw [Nat.sub_add_cancel hn] at this
      exact this
    · intro h
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hn]
      exact h
  rw [he]
  by_cases hd : p ∣ b
  · have hz : p ∣ b^k + b^t := dvd_add (dvd_pow hd hk.ne') (dvd_pow hd ht.ne')
    have hne : ¬ b^k + b^t ≡ 1 [MOD p] := fun h =>
      hp.ne_one (Nat.dvd_one.mp ((h.dvd_iff (dvd_refl _)).mp hz))
    simp [hne,hd]
  have hc : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  have hred (i : ℕ) : b^i ≡ b^(i % (p-1)) [MOD p] := by
    have hf := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hf
    have h := (hf.pow (i/(p-1))).mul_left (b^(i % (p-1)))
    rw [one_pow,mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
    exact h
  have h := (hred k).add (hred t)
  exact ⟨fun a => ⟨hd,h.symm.trans a⟩,fun a => h.trans a.2⟩
