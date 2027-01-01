import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Idea: assume (a^k+b^k)/(a+b) = t^k.  As k is an odd prime, a + b ∣ a^k + b^k,
so a^k + b^k = (a+b) * t^k = (s*t)^k.  Put C = s*t: then b^k < C^k gives b < C,
and with a+b = s^k we get s*m < a ≤ 375 for m = s^(k-1) - t > 0, hence 0 < m < k.
Fermat (k ∤ s) gives s^(k-1) ≡ 1 mod k, and t ≡ 1 mod 2k gives t ≡ 1 mod k, so
k ∣ m, a contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b k s t h300 h375 ha0 hb0 hcop hkprime hk197 hkab hka hkb
    h2k h4k h8k h10k h14k h16k hs2 ht21 htod htmod hacop hbcop hscop hks hkt hqf
    htlt hle hpar hsum
  intro hquot
  have hk2 : k ≠ 2 := by omega
  have hkodd : Odd k := hkprime.odd_of_ne_two hk2
  -- a + b divides a^k + b^k
  have hdiv : a + b ∣ a ^ k + b ^ k := hkodd.nat_add_dvd_pow_add_pow a b
  -- so a^k + b^k = (s*t)^k
  have hEq : a ^ k + b ^ k = (s * t) ^ k := by
    have h1 : (a + b) * ((a ^ k + b ^ k) / (a + b)) = a ^ k + b ^ k :=
      Nat.mul_div_cancel' hdiv
    rw [hquot] at h1
    calc a ^ k + b ^ k = (a + b) * t ^ k := h1.symm
      _ = s ^ k * t ^ k := by rw [hsum]
      _ = (s * t) ^ k := (mul_pow s t k).symm
  -- C = s*t exceeds b
  have hCb : b < s * t := by
    by_contra h
    have hle' : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left (Nat.le_of_not_lt h) k
    have hapos : 0 < a ^ k := Nat.pow_pos ha0
    have hgt : b ^ k < (s * t) ^ k := by rw [← hEq]; omega
    omega
  have hs0 : 0 < s := by omega
  -- m = s^(k-1) - t
  set m := s ^ (k - 1) - t with hmdef
  have hmpos : 0 < m := Nat.sub_pos_of_lt htlt
  have htle : t ≤ s ^ (k - 1) := le_of_lt htlt
  have hsm : s * m + s * t = s ^ k := by
    have h1 : m + t = s ^ (k - 1) := Nat.sub_add_cancel htle
    calc s * m + s * t = s * (m + t) := by ring
      _ = s * s ^ (k - 1) := by rw [h1]
      _ = s ^ k := by
        rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hsm_lt : s * m < a := by
    have h2 : s * m + s * t = a + b := by rw [hsm, hsum]
    omega
  have hmk : m < k := by
    have h2m : 2 * m ≤ s * m := Nat.mul_le_mul_right m hs2
    omega
  -- Fermat: s^(k-1) ≡ 1 mod k, and t ≡ 1 mod k
  have hcopk : s.Coprime k := (hkprime.coprime_iff_not_dvd.mpr hks).symm
  have hF : s ^ (k - 1) ≡ 1 [MOD k] := Nat.ModEq.pow_card_sub_one_eq_one hkprime hcopk
  have hFd : k ∣ s ^ (k - 1) - 1 := by
    have h1le : 1 ≤ s ^ (k - 1) := Nat.pow_pos hs0
    exact (Nat.modEq_iff_dvd' h1le).mp hF.symm
  have htM : t ≡ 1 [MOD 2 * k] := by
    rw [Nat.ModEq, htmod, Nat.mod_eq_of_lt (by omega)]
  have htM' : t ≡ 1 [MOD k] := Nat.ModEq.of_dvd (⟨2, by ring⟩ : k ∣ 2 * k) htM
  have htd : k ∣ t - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ t)).mp htM'.symm
  obtain ⟨x, hx⟩ := hFd
  obtain ⟨y, hy⟩ := htd
  have hsk1 : s ^ (k - 1) = k * x + 1 := by omega
  have ht1 : t = k * y + 1 := by omega
  have hyx : y ≤ x := by
    have hky : k * y ≤ k * x := by omega
    exact Nat.le_of_mul_le_mul_left hky (by omega)
  have hkm : k ∣ m := by
    refine ⟨x - y, ?_⟩
    have hmul : k * (x - y) = k * x - k * y := Nat.mul_sub_left_distrib k x y
    have hky : k * y ≤ k * x := Nat.mul_le_mul_left k hyx
    rw [hmul]
    omega
  have hkle : k ≤ m := Nat.le_of_dvd hmpos hkm
  omega
