import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# H1 of BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R2.H1.R1.H1.R1.H1.R1 (a ≤ 75)

Suppose `(a^k + b^k)/(a+b) = t^k` with `k ≥ 11` prime, `a ≤ 75`, `a + b = s^k`, `2 ≤ s`.
Since `k` is odd, `a + b` divides `a^k + b^k`, so `a^k + b^k = (a+b)·t^k = (s·t)^k`.
`a + b = s^k ≥ 2^11 = 2048` forces `b ≥ 1973`, hence `b ≥ 2a` and `2^(k-1) ≥ 1024 > a`,
so `a^k < b^(k-1)`. Also `(b+1)^k ≥ b^(k-1)·(b+1) = b^k + b^(k-1)`.
Now `(st)^k = a^k + b^k > b^k` gives `st ≥ b + 1`, so
`(st)^k ≥ (b+1)^k ≥ b^k + b^(k-1) > b^k + a^k = (st)^k`, a contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b k s t hle ha _ _ hkp hk11 _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ hab hquot
  -- k is an odd prime
  have hkodd : Odd k := by
    rcases hkp.eq_two_or_odd' with h2 | ho
    · omega
    · exact ho
  -- a^k + b^k = (a + b) * t^k = (s * t)^k
  have hdvd : a + b ∣ a ^ k + b ^ k := hkodd.nat_add_dvd_pow_add_pow a b
  have hflt : a ^ k + b ^ k = (s * t) ^ k := by
    calc a ^ k + b ^ k = (a + b) * ((a ^ k + b ^ k) / (a + b)) :=
          (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ k * t ^ k := by rw [hquot, hab]
      _ = (s * t) ^ k := (Nat.mul_pow s t k).symm
  -- b is large: a + b = s^k ≥ 2^11 = 2048 and a ≤ 75
  have hs2048 : 2048 ≤ s ^ k := by
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
      _ ≤ s ^ k := Nat.pow_le_pow_left hs k
  have hbbig : 1973 ≤ b := by omega
  -- s * t > b
  have hst : b < s * t := by
    have hpos : 0 < a ^ k := pow_pos ha k
    have hgt : b ^ k < (s * t) ^ k := by
      rw [← hflt]
      omega
    by_contra hcon
    push_neg at hcon
    have hle' := Nat.pow_le_pow_left hcon k
    omega
  -- a^k < b^(k-1)
  have hpow1 : b ^ k = b ^ (k - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hbp : a ^ k < b ^ (k - 1) := by
    have h2a : 2 * a ≤ b := by omega
    have ha_lt : a < 2 ^ (k - 1) := by
      have h1024 : 1024 ≤ 2 ^ (k - 1) := by
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc a ^ k = a ^ (k - 1) * a := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ < a ^ (k - 1) * 2 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ha_lt (pow_pos ha _)
      _ = (2 * a) ^ (k - 1) := by rw [Nat.mul_pow]; exact mul_comm _ _
      _ ≤ b ^ (k - 1) := Nat.pow_le_pow_left h2a _
  -- (b+1)^k ≥ b^k + b^(k-1)
  have hpow2 : (b + 1) ^ k = (b + 1) ^ (k - 1) * (b + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hb1 : b ^ k + b ^ (k - 1) ≤ (b + 1) ^ k := by
    have hle' : b ^ (k - 1) ≤ (b + 1) ^ (k - 1) :=
      Nat.pow_le_pow_left (Nat.le_succ b) _
    have hmul : b ^ (k - 1) * (b + 1) ≤ (b + 1) ^ (k - 1) * (b + 1) :=
      Nat.mul_le_mul_right (b + 1) hle'
    have heq1 : b ^ k + b ^ (k - 1) = b ^ (k - 1) * (b + 1) := by
      rw [hpow1]; ring
    rw [heq1, hpow2]
    exact hmul
  have h4 : (b + 1) ^ k ≤ (s * t) ^ k :=
    Nat.pow_le_pow_left (by omega : b + 1 ≤ s * t) k
  omega
