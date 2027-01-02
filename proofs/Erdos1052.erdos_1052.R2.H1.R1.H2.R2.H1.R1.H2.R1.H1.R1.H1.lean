import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1: an odd prime q dividing 1 + r ^ e has 2 ^ (v2(e) + 1) dividing q - 1 (order of r mod q)

-- q odd prime dividing 1 + r ^ e: the order d of r mod q divides 2 e but not e, so 2 ^ (v2(e) + 1) divides d, which divides q - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro q r e hq hq2 hd
  have := Fact.mk hq
  have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have he : 1 ≤ e := by
    by_contra h
    rw [show e = 0 by omega] at hd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd)
  refine ⟨he, fun h => hq.one_lt.ne'
    (Nat.dvd_one.1 ((Nat.dvd_add_left (dvd_pow h (by omega))).1 hd)), ?_⟩
  have hx : ((r : ZMod q) ^ (e / 2 ^ e.factorization 2)) ^ 2 ^ e.factorization 2 = -1 := by
    rw [← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd e 2)]
    exact eq_neg_of_add_eq_zero_right (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd)
  rw [← orderOf_eq_prime_pow (p := 2) (by rw [hx]; exact ZMod.neg_one_ne_one)
    (by rw [pow_succ, pow_mul, hx]; norm_num)]
  exact ZMod.orderOf_dvd_card_sub_one fun h => by simp [h] at hx
