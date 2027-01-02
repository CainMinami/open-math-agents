import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-
Step BealConjecture.beal_conjecture.R3.H3.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1: 300 < u <= 450 and
0 < v < u give u + v <= 899, while u + v = a^4 with a >= 5 gives a = 5 and u + v = 625.
Coprimality (u.Coprime v, a.Coprime b, u + v = 5^4) gives 5 does not divide u and 5 does not divide b.
Modulo 5 the Gauss identity reads 4 * b^4 = 7 * (u * v * (u - v))^2 (the term with a^4 vanishes);
with b^4 = 1, v = -u and u^4 = 1 this is 4 = 7 * 4 * u^2 = 3 * u^2, i.e. u^2 = 3 in ZMod 5,
where no square is 3.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u v a b h1 h2 h3 h4 h5 h6 haodd h8 hbodd hbmod hab hua hva ha7 hb7 hq hb6 ha24 hpar huv
    hgauss h3a
  intro hquot
  have huv_le : u + v ≤ 899 := by omega
  have h625 : 625 ≤ a ^ 4 := by
    have h : 5 ^ 4 ≤ a ^ 4 := pow_le_pow_left' h6 4
    norm_num at h
    omega
  have ha5 : a = 5 := by
    have hlt : a < 6 := by
      by_contra hcon
      have hc : 6 ≤ a := by omega
      have h : 6 ^ 4 ≤ a ^ 4 := pow_le_pow_left' hc 4
      norm_num at h
      omega
    omega
  have huv625 : u + v = 625 := by
    rw [huv, ha5]
    norm_num
  have hu5 : ¬ (5 : ℕ) ∣ u := by
    intro h5u
    have h5v : (5 : ℕ) ∣ v := by
      have hv : v = 625 - u := by omega
      rw [hv]
      exact Nat.dvd_sub (by norm_num) h5u
    have hg : (5 : ℕ) ∣ Nat.gcd u v := Nat.dvd_gcd h5u h5v
    have hgone : Nat.gcd u v = 1 := h5
    rw [hgone] at hg
    have := Nat.le_of_dvd (by norm_num) hg
    omega
  have hb5 : ¬ (5 : ℕ) ∣ b := by
    intro h5b
    have h5a : (5 : ℕ) ∣ a := by rw [ha5]
    have hg : (5 : ℕ) ∣ Nat.gcd a b := Nat.dvd_gcd h5a h5b
    have hgone : Nat.gcd a b = 1 := hab
    rw [hgone] at hg
    have := Nat.le_of_dvd (by norm_num) hg
    omega
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hbm : (b : ZMod 5) ≠ 0 := fun h => hb5 ((ZMod.natCast_eq_zero_iff b 5).1 h)
  have hum : (u : ZMod 5) ≠ 0 := fun h => hu5 ((ZMod.natCast_eq_zero_iff u 5).1 h)
  have hb4 : (b : ZMod 5) ^ 4 = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one hbm
    simpa using h
  have hu4 : (u : ZMod 5) ^ 4 = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one hum
    simpa using h
  have hid : (4 : ZMod 5) * (b : ZMod 5) ^ 4 =
      ((a : ZMod 5) ^ 4 * (2 * (u : ZMod 5) ^ 2 - 3 * (u : ZMod 5) * (v : ZMod 5) +
        2 * (v : ZMod 5) ^ 2)) ^ 2 +
      7 * ((u : ZMod 5) * (v : ZMod 5) * ((u : ZMod 5) - (v : ZMod 5))) ^ 2 := by
    have h := congrArg (fun x : ℤ => (x : ZMod 5)) hgauss
    push_cast at h
    exact h
  have ha0 : (a : ZMod 5) = 0 := by
    rw [ha5]
    exact (ZMod.natCast_eq_zero_iff 5 5).2 (Nat.dvd_refl 5)
  rw [ha0] at hid
  simp at hid
  have hvz : (v : ZMod 5) = - (u : ZMod 5) := by
    have h : ((u + v : ℕ) : ZMod 5) = 0 := by
      rw [huv625]
      exact (ZMod.natCast_eq_zero_iff 625 5).2 (by norm_num)
    push_cast at h
    linear_combination h
  have hprod : (u : ZMod 5) * (v : ZMod 5) * ((u : ZMod 5) - (v : ZMod 5)) =
      -2 * (u : ZMod 5) ^ 3 := by
    rw [hvz]
    ring
  rw [hprod] at hid
  have hsq : (-2 * (u : ZMod 5) ^ 3) ^ 2 = 4 * (u : ZMod 5) ^ 2 := by
    have h6 : (u : ZMod 5) ^ 6 = (u : ZMod 5) ^ 2 := by
      calc (u : ZMod 5) ^ 6 = (u : ZMod 5) ^ 4 * (u : ZMod 5) ^ 2 := by ring
        _ = 1 * (u : ZMod 5) ^ 2 := by rw [hu4]
        _ = (u : ZMod 5) ^ 2 := one_mul _
    calc (-2 * (u : ZMod 5) ^ 3) ^ 2 = 4 * (u : ZMod 5) ^ 6 := by ring
      _ = 4 * (u : ZMod 5) ^ 2 := by rw [h6]
  rw [hsq, hb4] at hid
  have e6 : (6 : ZMod 5) = 1 := (ZMod.natCast_eq_natCast_iff' 6 1 5).2 (by norm_num)
  have e8 : (8 : ZMod 5) = 3 := (ZMod.natCast_eq_natCast_iff' 8 3 5).2 (by norm_num)
  have e28 : (28 : ZMod 5) = 3 := (ZMod.natCast_eq_natCast_iff' 28 3 5).2 (by norm_num)
  have hsq3 : (u : ZMod 5) ^ 2 = 3 := by
    have h : (4 : ZMod 5) = 7 * (4 * (u : ZMod 5) ^ 2) := by rwa [mul_one] at hid
    have h2 : (4 : ZMod 5) = 28 * (u : ZMod 5) ^ 2 := by
      calc (4 : ZMod 5) = 7 * (4 * (u : ZMod 5) ^ 2) := h
        _ = 28 * (u : ZMod 5) ^ 2 := by ring
    rw [e28] at h2
    have h3 : 2 * (4 : ZMod 5) = 2 * (3 * (u : ZMod 5) ^ 2) := by rw [h2]
    have h4 : 2 * (4 : ZMod 5) = (3 : ZMod 5) := by
      calc 2 * (4 : ZMod 5) = (8 : ZMod 5) := by ring
        _ = 3 := e8
    have h5 : 2 * (3 * (u : ZMod 5) ^ 2) = (u : ZMod 5) ^ 2 := by
      calc 2 * (3 * (u : ZMod 5) ^ 2) = (6 : ZMod 5) * (u : ZMod 5) ^ 2 := by ring
        _ = 1 * (u : ZMod 5) ^ 2 := by rw [e6]
        _ = (u : ZMod 5) ^ 2 := one_mul _
    rw [h4, h5] at h3
    exact h3.symm
  have h91 : (9 : ZMod 5) = 1 := by
    calc (9 : ZMod 5) = (3 : ZMod 5) ^ 2 := by ring
      _ = ((u : ZMod 5) ^ 2) ^ 2 := by rw [hsq3]
      _ = (u : ZMod 5) ^ 4 := by ring
      _ = 1 := hu4
  have hcontra : (9 : ZMod 5) ≠ 1 := by
    intro hc
    have hv := congrArg ZMod.val hc
    have h9 : ZMod.val (9 : ZMod 5) = 4 := by
      rw [ZMod.val_ofNat]
    have h1 : ZMod.val (1 : ZMod 5) = 1 := ZMod.val_one'' (by norm_num : (5 : ℕ) ≠ 1)
    rw [h9, h1] at hv
    omega
  exact hcontra h91
