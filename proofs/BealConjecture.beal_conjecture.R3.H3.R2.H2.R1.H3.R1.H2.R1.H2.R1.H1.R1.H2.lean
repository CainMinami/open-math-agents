import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
`450 < u ≤ 600` with `v < u` gives `u + v = a ^ 4 < 1200`, so `a ≤ 5` (`6 ^ 4 = 1296`), and `a`
odd with `5 ≤ a` forces `a = 5`, hence `u + v = 625`.  Reducing the equation modulo 5: the first
square carries `a ^ 4 ≡ 0`, and `v ≡ -u (mod 5)` turns the second term into `7 * (2 u ^ 3) ^ 2 =
3 u ^ 6` with `u ≢ 0`, which is `2` or `3`; but `5 ∤ b` (`b % 14 = 1` and every prime factor of
`b` is `1` mod `14`) gives `4 b ^ 4 ≡ 4`.  A finite check in `ZMod 5` closes the contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v a b h450 h600 hv0 hvu hcop ha5 haodd hb5531 hbodd hb14 hbcop hucop hvca h7a h7b hbq
    hblt ha24 hpar hsum hEq h3a
  have ha : a = 5 := by
    by_contra hne
    have hmod2 : a % 2 = 1 := by
      obtain ⟨t, ht⟩ := haodd
      omega
    have ha6 : 6 ≤ a := by omega
    have h1 : (6 : ℕ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (Nat.zero_le 6) ha6 4
    norm_num at h1
    have h2 : a ^ 4 ≤ 1199 := by omega
    omega
  have huv : u + v = 625 := by
    rw [hsum, ha]
    norm_num
  have h5u : ¬ (5 : ℕ) ∣ u := by
    intro hd
    obtain ⟨t, ht⟩ := hd
    have h5v : (5 : ℕ) ∣ v := ⟨125 - t, by omega⟩
    have hg : (5 : ℕ) ∣ Nat.gcd u v := Nat.dvd_gcd ⟨t, ht⟩ h5v
    rw [hcop.gcd_eq_one] at hg
    omega
  have h5b : ¬ (5 : ℕ) ∣ b := by
    intro hd
    have h := hbq 5 Nat.prime_five hd
    norm_num at h
  have hu0 : (u : ZMod 5) ≠ 0 := fun h0 => h5u ((ZMod.natCast_eq_zero_iff u 5).mp h0)
  have hb0 : (b : ZMod 5) ≠ 0 := fun h0 => h5b ((ZMod.natCast_eq_zero_iff b 5).mp h0)
  have ha0 : (a : ZMod 5) = 0 := by rw [ha]; decide
  have huv5 : (u : ZMod 5) + (v : ZMod 5) = 0 := by
    have h : ((u + v : ℕ) : ZMod 5) = ((625 : ℕ) : ZMod 5) := by rw [huv]
    push_cast at h
    norm_num at h
    exact h
  have hv : (v : ZMod 5) = -(u : ZMod 5) := eq_neg_of_add_eq_zero_right huv5
  have hEq' : 4 * (b : ZMod 5) ^ 4 =
      ((a : ZMod 5) ^ 4 *
          (2 * (u : ZMod 5) ^ 2 - 3 * (u : ZMod 5) * (v : ZMod 5) + 2 * (v : ZMod 5) ^ 2)) ^ 2 +
        7 * ((u : ZMod 5) * (v : ZMod 5) * ((u : ZMod 5) - (v : ZMod 5))) ^ 2 := by
    have h := congrArg (fun x : ℤ => (x : ZMod 5)) hEq
    push_cast at h
    exact h
  rw [ha0, hv] at hEq'
  exact absurd hEq' ((by decide : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 →
    4 * y ^ 4 ≠ (0 ^ 4 * (2 * x ^ 2 - 3 * x * -x + 2 * (-x) ^ 2)) ^ 2 +
      7 * (x * -x * (x - -x)) ^ 2) (u : ZMod 5) (b : ZMod 5) hu0 hb0)
