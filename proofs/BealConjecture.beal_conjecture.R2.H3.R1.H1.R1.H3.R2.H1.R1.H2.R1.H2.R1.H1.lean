import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1

/-!
Step BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1
(u in (600, 1200]). If u ^ 2 + d ^ p = 2 ^ (p * t), then 2 ^ t = d + a ^ 2 >= d + 1 gives
2 ^ (p * t) = (d + a ^ 2) ^ p >= (d + 1) ^ p = (d + 1) * (d + 1) ^ (p - 1)
>= (d + 1) * d ^ (p - 1) = d ^ p + d ^ (p - 1), so u ^ 2 >= d ^ (p - 1) >= 7 ^ 36 > 1200 ^ 2,
contradicting u <= 1200.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro u d p t a hu1 hu2 huodd hd8 hd7 hcop hp hp37 ht3 hto a0 aodd acop heq hlt
    h3p h5p h11p h13p h19p h29p hqr h24 h16 h
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a a0
  have hpsum : 1 ≤ p := by omega
  have hpt : 2 ^ (p * t) = (d + a ^ 2) ^ p := by
    rw [Nat.mul_comm p t, pow_mul, ← heq]
  have hlow : d ^ p + d ^ (p - 1) ≤ 2 ^ (p * t) := by
    rw [hpt]
    calc d ^ p + d ^ (p - 1) = (d + 1) * d ^ (p - 1) := by
          rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hpsum]
      _ ≤ (d + 1) * (d + 1) ^ (p - 1) :=
          Nat.mul_le_mul_left _ (pow_le_pow_left' (by omega) (p - 1))
      _ = (d + 1) ^ p := by rw [← pow_succ', Nat.sub_add_cancel hpsum]
      _ ≤ (d + a ^ 2) ^ p := pow_le_pow_left' (by omega) p
  have h736 : (1200 : ℕ) ^ 2 < (7 : ℕ) ^ 36 := by norm_num
  have hd36 : (7 : ℕ) ^ 36 ≤ d ^ (p - 1) := by
    calc (7 : ℕ) ^ 36 ≤ d ^ 36 := pow_le_pow_left' hd7 36
      _ ≤ d ^ (p - 1) := pow_le_pow_right' (by omega) (by omega)
  have hu220 : u ^ 2 ≤ (1200 : ℕ) ^ 2 := pow_le_pow_left' hu2 2
  omega
