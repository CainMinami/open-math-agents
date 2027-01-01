import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Assume `(a ^ k + b ^ k) / (a + b) = t ^ k`. Since `k` is odd, `a + b` divides `a ^ k + b ^ k`,
so `a ^ k + b ^ k = (a + b) * t ^ k = (s * t) ^ k = c ^ k` with `c = s * t`. Then `c ^ k > b ^ k`
forces `c > b`. On the other side `a ≤ 1200` and `a + b = s ^ k ≥ 2 * 2 ^ (k - 1)` give `b ≥ 2 * a`,
hence `b ^ (k - 1) ≥ 2 ^ (k - 1) * a ^ (k - 1) > a ^ k`. Therefore
`c ^ k = a ^ k + b ^ k < b ^ k + b ^ (k - 1) = b ^ (k - 1) * (b + 1) ≤ (b + 1) ^ k ≤ c ^ k`,
a contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b k s t h900 ha1200 ha0 hb0 hcop hk hk197 hkab hka hkb hp2 hp4 hp8 hp10 hp14 hp16
    hs2 ht395 htodd htmod has hbs hst hks hkt hq htlt hle hpar hsum hEq
  have hkodd : Odd k := hk.odd_of_ne_two (by omega)
  have hdvd : a + b ∣ a ^ k + b ^ k := hkodd.nat_add_dvd_pow_add_pow a b
  have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
    rw [← hEq]
    exact Nat.mul_div_cancel' hdvd
  have hEq2 : (s * t) ^ k = a ^ k + b ^ k := by
    calc (s * t) ^ k = s ^ k * t ^ k := mul_pow s t k
      _ = (a + b) * t ^ k := by rw [hsum]
      _ = a ^ k + b ^ k := hmul
  have hcgt : b < s * t := by
    by_contra hcon
    have hle' : s * t ≤ b := by omega
    have h1 : (s * t) ^ k ≤ b ^ k := pow_le_pow_left₀ (Nat.zero_le _) hle' k
    have ha1 : 0 < a ^ k := pow_pos ha0 k
    omega
  have hk1 : (k - 1) + 1 = k := by omega
  have hpow2 : 2048 ≤ 2 ^ (k - 1) := by
    have h : 2 ^ 11 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h
    exact h
  have hsk : 4096 ≤ s ^ k := by
    have h1 : 2 ^ (k - 1) * 2 ≤ s ^ (k - 1) * s :=
      Nat.mul_le_mul (pow_le_pow_left₀ (Nat.zero_le _) hs2 (k - 1)) hs2
    have h3 : s ^ k = s ^ (k - 1) * s := by
      have h := pow_succ s (k - 1)
      rw [hk1] at h
      exact h
    omega
  have hb2a : 2 * a ≤ b := by omega
  have ha_small : a < 2 ^ (k - 1) := by omega
  have hbpow : a ^ k < b ^ (k - 1) := by
    have h3 : 0 < a ^ (k - 1) := pow_pos ha0 (k - 1)
    have hsucc : a ^ k = a ^ (k - 1) * a := by
      have h := pow_succ a (k - 1)
      rw [hk1] at h
      exact h
    calc a ^ k = a ^ (k - 1) * a := hsucc
      _ < a ^ (k - 1) * 2 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ha_small h3
      _ = 2 ^ (k - 1) * a ^ (k - 1) := mul_comm _ _
      _ = (2 * a) ^ (k - 1) := (mul_pow 2 a (k - 1)).symm
      _ ≤ b ^ (k - 1) := pow_le_pow_left₀ (Nat.zero_le _) hb2a (k - 1)
  have hbig : (s * t) ^ k < (b + 1) ^ k := by
    rw [hEq2]
    have h1 : a ^ k + b ^ k < b ^ (k - 1) + b ^ k := by omega
    have h2 : b ^ (k - 1) + b ^ k ≤ (b + 1) ^ k := by
      have he : (b + 1) ^ k = (b + 1) ^ (k - 1) * (b + 1) := by
        have h := pow_succ (b + 1) (k - 1)
        rw [hk1] at h
        exact h
      have hp : b ^ (k - 1) ≤ (b + 1) ^ (k - 1) :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) (k - 1)
      have h3 : b ^ (k - 1) * (b + 1) ≤ (b + 1) ^ (k - 1) * (b + 1) :=
        Nat.mul_le_mul_right _ hp
      have h4 : b ^ (k - 1) * (b + 1) = b ^ (k - 1) * b + b ^ (k - 1) := by
        rw [mul_add, mul_one]
      have h5 : b ^ (k - 1) * b = b ^ k := by
        have h := pow_succ b (k - 1)
        rw [hk1] at h
        exact h.symm
      omega
    omega
  have hle' : (b + 1) ^ k ≤ (s * t) ^ k :=
    pow_le_pow_left₀ (Nat.zero_le _) (by omega) k
  omega
