import OMAReductions.R_oeis_a376055_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- The complementary factor `c / q` fits in the power of two: writing
`c = q * c'` and `D = q * D'`, the gap `c - D % c` is `q * (c' - D' % c')`
with `c' ≤ 2 ^ b`; since `q` is odd, any `2 ^ k` dividing the gap already
divides `c' - D' % c'`, so `k ≤ b` and `2 ^ k ∣ D ^ 2`. -/
theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H3
  intro c D q b hc hq hqc hqD hcle h2b k hk
  obtain ⟨c', rfl⟩ := hqc
  obtain ⟨D', rfl⟩ := hqD
  have hqpos : 0 < q := hq.pos
  have hc' : 0 < c' := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hc
  have hgap : q * c' - (q * D') % (q * c') = q * (c' - D' % c') := by
    rw [Nat.mul_mod_mul_left, ← Nat.mul_sub]
  rw [hgap] at hk
  have hcop : Nat.Coprime (2 ^ k) q :=
    (Nat.coprime_two_left.mpr hq).pow_left k
  have hk2 : 2 ^ k ∣ c' - D' % c' := hcop.dvd_of_dvd_mul_left hk
  have hm_pos : 0 < c' - D' % c' := by
    have := Nat.mod_lt D' hc'
    omega
  have h_le : 2 ^ k ≤ c' - D' % c' := Nat.le_of_dvd hm_pos hk2
  have hc'le : c' ≤ 2 ^ b := Nat.le_of_mul_le_mul_left hcle hqpos
  have hkb : k ≤ b := by
    apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    exact le_trans h_le (le_trans (Nat.sub_le c' (D' % c')) hc'le)
  exact dvd_trans (pow_dvd_pow 2 hkb) h2b
