import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
For 75 < r0 ≤ 150 the equation s^10 + 16 r0^10 = v^5 is impossible by residue
arithmetic. Modulo 11, tenth powers are 0 or 1 and fifth powers are 0, 1 or 10, so
16 r0^10 ≡ 0, i.e. 11 ∣ r0. Modulo 31, tenth powers are 0, 1, 5, 25 and fifth powers
are 0, 1, 5, 6, 25, 26, 30; a finite case check shows the equation forces
r0^10 ≡ 0 again, so 31 ∣ r0. Hence 341 ∣ r0, impossible for r0 ≤ 150. The residue
tables over 0 ≤ a < 11 and 0 ≤ a < 31 are kernel checks on natural numbers.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro r0 s v hlo hle hr0 hs hv hso hvo hcs hcsv hcv heq
  have t10_11 : ∀ a < 11, a ^ 10 % 11 = 0 ∨ a ^ 10 % 11 = 1 := by
    intro a ha
    interval_cases a <;> decide
  have t5_11 : ∀ a < 11, a ^ 5 % 11 = 0 ∨ a ^ 5 % 11 = 1 ∨ a ^ 5 % 11 = 10 := by
    intro a ha
    interval_cases a <;> decide
  have t10_31 : ∀ a < 31,
      a ^ 10 % 31 = 0 ∨ a ^ 10 % 31 = 1 ∨ a ^ 10 % 31 = 5 ∨ a ^ 10 % 31 = 25 := by
    intro a ha
    interval_cases a <;> decide
  have t5_31 : ∀ a < 31,
      a ^ 5 % 31 = 0 ∨ a ^ 5 % 31 = 1 ∨ a ^ 5 % 31 = 5 ∨ a ^ 5 % 31 = 6 ∨
        a ^ 5 % 31 = 25 ∨ a ^ 5 % 31 = 26 ∨ a ^ 5 % 31 = 30 := by
    intro a ha
    interval_cases a <;> decide
  have g10_11 : ∀ n : ℕ, n ^ 10 % 11 = 0 ∨ n ^ 10 % 11 = 1 := by
    intro n
    have h : n ^ 10 % 11 = (n % 11) ^ 10 % 11 := ((Nat.mod_modEq n 11).pow 10).symm
    rw [h]
    exact t10_11 (n % 11) (Nat.mod_lt n (by decide))
  have g5_11 : ∀ n : ℕ, n ^ 5 % 11 = 0 ∨ n ^ 5 % 11 = 1 ∨ n ^ 5 % 11 = 10 := by
    intro n
    have h : n ^ 5 % 11 = (n % 11) ^ 5 % 11 := ((Nat.mod_modEq n 11).pow 5).symm
    rw [h]
    exact t5_11 (n % 11) (Nat.mod_lt n (by decide))
  have g10_31 : ∀ n : ℕ,
      n ^ 10 % 31 = 0 ∨ n ^ 10 % 31 = 1 ∨ n ^ 10 % 31 = 5 ∨ n ^ 10 % 31 = 25 := by
    intro n
    have h : n ^ 10 % 31 = (n % 31) ^ 10 % 31 := ((Nat.mod_modEq n 31).pow 10).symm
    rw [h]
    exact t10_31 (n % 31) (Nat.mod_lt n (by decide))
  have g5_31 : ∀ n : ℕ,
      n ^ 5 % 31 = 0 ∨ n ^ 5 % 31 = 1 ∨ n ^ 5 % 31 = 5 ∨ n ^ 5 % 31 = 6 ∨
        n ^ 5 % 31 = 25 ∨ n ^ 5 % 31 = 26 ∨ n ^ 5 % 31 = 30 := by
    intro n
    have h : n ^ 5 % 31 = (n % 31) ^ 5 % 31 := ((Nat.mod_modEq n 31).pow 5).symm
    rw [h]
    exact t5_31 (n % 31) (Nat.mod_lt n (by decide))
  have hpow : s ^ 10 + 16 * r0 ^ 10 = v ^ 5 := by
    rw [← heq, ← pow_mul, ← pow_mul]
  have hm11 : (s ^ 10 % 11 + 16 * (r0 ^ 10 % 11)) % 11 = v ^ 5 % 11 := by
    have h1 : s ^ 10 % 11 + 16 * (r0 ^ 10 % 11) ≡ s ^ 10 + 16 * r0 ^ 10 [MOD 11] :=
      (Nat.mod_modEq (s ^ 10) 11).add (Nat.ModEq.mul_left 16 (Nat.mod_modEq (r0 ^ 10) 11))
    have h2 : s ^ 10 + 16 * r0 ^ 10 ≡ v ^ 5 [MOD 11] := by rw [hpow]
    have h3 : s ^ 10 % 11 + 16 * (r0 ^ 10 % 11) ≡ v ^ 5 % 11 [MOD 11] :=
      h1.trans (h2.trans (Nat.mod_modEq (v ^ 5) 11).symm)
    have h4 : (s ^ 10 % 11 + 16 * (r0 ^ 10 % 11)) % 11 = (v ^ 5 % 11) % 11 := h3
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt (v ^ 5) (by decide))] at h4
  have hm31 : (s ^ 10 % 31 + 16 * (r0 ^ 10 % 31)) % 31 = v ^ 5 % 31 := by
    have h1 : s ^ 10 % 31 + 16 * (r0 ^ 10 % 31) ≡ s ^ 10 + 16 * r0 ^ 10 [MOD 31] :=
      (Nat.mod_modEq (s ^ 10) 31).add (Nat.ModEq.mul_left 16 (Nat.mod_modEq (r0 ^ 10) 31))
    have h2 : s ^ 10 + 16 * r0 ^ 10 ≡ v ^ 5 [MOD 31] := by rw [hpow]
    have h3 : s ^ 10 % 31 + 16 * (r0 ^ 10 % 31) ≡ v ^ 5 % 31 [MOD 31] :=
      h1.trans (h2.trans (Nat.mod_modEq (v ^ 5) 31).symm)
    have h4 : (s ^ 10 % 31 + 16 * (r0 ^ 10 % 31)) % 31 = (v ^ 5 % 31) % 31 := h3
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt (v ^ 5) (by decide))] at h4
  have key11 : r0 ^ 10 % 11 = 0 := by
    rcases g10_11 s with hA | hA <;> rcases g10_11 r0 with hB | hB <;>
      rcases g5_11 v with hC | hC | hC <;>
      rw [hA, hB, hC] at hm11
    all_goals try exact hB
    all_goals norm_num at hm11
  have key31 : r0 ^ 10 % 31 = 0 := by
    rcases g10_31 s with hA | hA | hA | hA <;>
      rcases g10_31 r0 with hB | hB | hB | hB <;>
      rcases g5_31 v with hC | hC | hC | hC | hC | hC | hC <;>
      rw [hA, hB, hC] at hm31
    all_goals try exact hB
    all_goals norm_num at hm31
  have h11dvd : (11 : ℕ) ∣ r0 :=
    (show Nat.Prime 11 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero key11)
  have h31dvd : (31 : ℕ) ∣ r0 :=
    (show Nat.Prime 31 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero key31)
  have h341 : (341 : ℕ) ∣ r0 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 11 31) h11dvd h31dvd
  have := Nat.le_of_dvd (by omega : 0 < r0) h341
  omega
