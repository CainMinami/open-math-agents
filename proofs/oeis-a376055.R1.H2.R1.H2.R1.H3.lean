import OMAReductions.R_oeis_a376055_R1_H2_R1_H2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Removing the covered part of the odd prime power: if `a ≤ e`, the gap
`p ^ e - d % p ^ e` is `p ^ a` times a positive number at most
`p ^ (e - a)`, and `p` odd forces any `2 ^ k` dividing it to divide that
cofactor, so the logarithm bound gives `k ≤ 2 * b`; if `e < a` the gap
is `p ^ e` itself, prime to `2`.  Either way `2 ^ k ∣ d ^ 2`. -/
theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H3
  intro p e d a b hp hodd hpa h2b hlog k hk
  have hcop : Nat.Coprime (2 ^ k) (p ^ a) :=
    ((Nat.coprime_two_left.mpr hodd).pow_left k).pow_right a
  have hfinal : k ≤ 2 * b → 2 ^ k ∣ d ^ 2 := by
    intro hkb
    apply dvd_trans (pow_dvd_pow 2 hkb)
    have h1 : (2 ^ b) ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd h2b 2
    rwa [← pow_mul, mul_comm b 2] at h1
  by_cases hae : a ≤ e
  · obtain ⟨d', rfl⟩ := hpa
    have hpe : p ^ e = p ^ a * p ^ (e - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hae]
    have hgap : p ^ e - (p ^ a * d') % p ^ e
        = p ^ a * (p ^ (e - a) - d' % p ^ (e - a)) := by
      rw [hpe, Nat.mul_mod_mul_left, ← Nat.mul_sub]
    rw [hgap] at hk
    have hk2 : 2 ^ k ∣ p ^ (e - a) - d' % p ^ (e - a) :=
      hcop.dvd_of_dvd_mul_left hk
    have hm_pos : 0 < p ^ (e - a) - d' % p ^ (e - a) := by
      have h1 : d' % p ^ (e - a) < p ^ (e - a) :=
        Nat.mod_lt _ (pow_pos hp.pos _)
      omega
    have h_le : 2 ^ k ≤ p ^ (e - a) :=
      le_trans (Nat.le_of_dvd hm_pos hk2) (Nat.sub_le _ _)
    apply hfinal
    by_contra hkb
    have hkb' : 2 * b + 1 ≤ k := by omega
    have h2 : 2 ^ (2 * b + 1) ≤ p ^ (e - a) :=
      le_trans (pow_le_pow_right₀ (by norm_num) hkb') h_le
    have h3 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2
    omega
  · have hped : p ^ e ∣ d := dvd_trans (pow_dvd_pow p (by omega : e ≤ a)) hpa
    rw [Nat.mod_eq_zero_of_dvd hped, Nat.sub_zero] at hk
    have hcop2 : Nat.Coprime (2 ^ k) (p ^ e) :=
      ((Nat.coprime_two_left.mpr hodd).pow_left k).pow_right e
    have hk1 : 2 ^ k = 1 := hcop2.eq_one_of_dvd hk
    rw [hk1]
    exact one_dvd _
