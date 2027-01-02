import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset

private lemma primes13to25 (p : ℕ) (hlo : 13 ≤ p) (hhi : p ≤ 25) (hp : p.Prime) :
    p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  have hfin : ∀ q : Fin 26, 13 ≤ q.val → q.val ≤ 25 → q.val.Prime →
      q.val = 13 ∨ q.val = 17 ∨ q.val = 19 ∨ q.val = 23 := by
    decide +kernel
  exact hfin ⟨p, by omega⟩ hlo hhi hp

private lemma primes7to12 (p : ℕ) (hlo : 7 ≤ p) (hhi : p ≤ 12) (hp : p.Prime) :
    p = 7 ∨ p = 11 := by
  have hfin : ∀ q : Fin 13, 7 ≤ q.val → q.val ≤ 12 → q.val.Prime → q.val = 7 ∨ q.val = 11 := by
    decide +kernel
  exact hfin ⟨p, by omega⟩ hlo hhi hp

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _heven _h3 _hpow h5 h6 _h7 hex
  obtain ⟨a, p, e, ha, hp, hp3, hn⟩ := hex
  have hp5 : 5 ≤ p := by
    have h4 : 4 ≤ p := by omega
    by_contra hlt
    have hle4 : p ≤ 4 := by omega
    have : p = 4 := by omega
    subst this
    exact absurd hp (by decide : ¬ Nat.Prime 4)
  have ha_le : a ≤ 7 := by
    by_contra hgt
    have ha8 : 8 ≤ a := by omega
    have hbase : (2 : ℕ) ^ 8 * 5 ≤ 2 ^ a * p ^ (e + 1) := by
      have h2 : (2 : ℕ) ^ 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha8
      have h5p : 5 ≤ p ^ (e + 1) := by
        have hone : 1 ≤ e + 1 := by omega
        calc
          5 = 5 ^ 1 := by decide
          _ ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) hone
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_left hp5 _
      exact Nat.mul_le_mul h2 h5p
    have hbig : 1280 ≤ n := by
      have : (2 : ℕ) ^ 8 * 5 = 1280 := by decide
      rw [← this, hn]
      exact hbase
    omega
  interval_cases a
  · have h32 : (2 : ℕ) ^ 5 = 32 := by decide
    rw [h32] at hn
    have hpow_le : p ^ (e + 1) ≤ 25 := by
      by_contra h
      have h26 : 26 ≤ p ^ (e + 1) := by omega
      have hmul : 832 ≤ 32 * p ^ (e + 1) := by
        have : (32 : ℕ) * 26 = 832 := by decide
        rw [← this]
        exact Nat.mul_le_mul_left 32 h26
      have : n ≤ 804 := hhi
      omega
    have hpow_ge : 13 ≤ p ^ (e + 1) := by
      by_contra h
      have h12 : p ^ (e + 1) ≤ 12 := by omega
      have hmul : 32 * p ^ (e + 1) ≤ 384 := by
        have : (32 : ℕ) * 12 = 384 := by decide
        rw [← this]
        exact Nat.mul_le_mul_left 32 h12
      omega
    by_cases he0 : e = 0
    · subst he0
      have hp_le : p ≤ 25 := by simpa using hpow_le
      have hp_ge : 13 ≤ p := by simpa using hpow_ge
      rcases primes13to25 p hp_ge hp_le hp with rfl | rfl | rfl | rfl
      · have hnval : n = 416 := by rw [hn]; decide
        exfalso
        have hbad := h5 13 (by decide) (by rw [hnval]; decide)
        rw [hnval] at hbad
        revert hbad
        decide
      · have hnval : n = 544 := by rw [hn]; decide
        exfalso
        have hbad := h5 17 (by decide) (by rw [hnval]; decide)
        rw [hnval] at hbad
        revert hbad
        decide
      · have hnval : n = 608 := by rw [hn]; decide
        exfalso
        have hbad := h5 19 (by decide) (by rw [hnval]; decide)
        rw [hnval] at hbad
        revert hbad
        decide
      · have hnval : n = 736 := by rw [hn]; decide
        exfalso
        have hbad := h5 23 (by decide) (by rw [hnval]; decide)
        rw [hnval] at hbad
        revert hbad
        decide
    · have he1 : 1 ≤ e := by omega
      have hsq : p ^ 2 ≤ p ^ (e + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ e + 1)
      have hp2 : p ^ 2 ≤ 25 := le_trans hsq hpow_le
      have hp_eq : p = 5 := by
        have hple : p ≤ 5 := by
          by_contra h
          have h6 : 6 ≤ p := by omega
          have h36 : 36 ≤ p ^ 2 := by
            have : (6 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h6 2
            simpa using this
          omega
        omega
      subst hp_eq
      have heq : e = 1 := by
        have hle2 : e + 1 ≤ 2 := by
          by_contra h
          have h3 : 3 ≤ e + 1 := by omega
          have h125 : 125 ≤ 5 ^ (e + 1) := by
            have : (5 : ℕ) ^ 3 ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) h3
            simpa using this
          omega
        have hge2 : 2 ≤ e + 1 := by omega
        omega
      subst heq
      have hnval : n = 800 := by rw [hn]; decide
      exfalso
      have hbad := h5 5 (by decide) (by rw [hnval]; decide)
      rw [hnval] at hbad
      revert hbad
      decide
  · have h64 : (2 : ℕ) ^ 6 = 64 := by decide
    rw [h64] at hn
    have hpow_le : p ^ (e + 1) ≤ 12 := by
      by_contra h
      have h13 : 13 ≤ p ^ (e + 1) := by omega
      have hmul : 832 ≤ 64 * p ^ (e + 1) := by
        have : (64 : ℕ) * 13 = 832 := by decide
        rw [← this]
        exact Nat.mul_le_mul_left 64 h13
      omega
    have hpow_ge : 7 ≤ p ^ (e + 1) := by
      by_contra h
      have h6 : p ^ (e + 1) ≤ 6 := by omega
      have hmul : 64 * p ^ (e + 1) ≤ 384 := by
        have : (64 : ℕ) * 6 = 384 := by decide
        rw [← this]
        exact Nat.mul_le_mul_left 64 h6
      omega
    have he0 : e = 0 := by
      by_contra h
      have he1 : 1 ≤ e := by omega
      have hsq : p ^ 2 ≤ p ^ (e + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ e + 1)
      have : 25 ≤ p ^ 2 := by
        have : (5 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
        simpa using this
      omega
    subst he0
    have hp_le : p ≤ 12 := by simpa using hpow_le
    have hp_ge : 7 ≤ p := by simpa using hpow_ge
    rcases primes7to12 p hp_ge hp_le hp with rfl | rfl
    · have hnval : n = 448 := by rw [hn]; decide
      exfalso
      have hbad := h5 2 (by decide) (by rw [hnval]; decide)
      rw [hnval] at hbad
      revert hbad
      decide
    · have hnval : n = 704 := by rw [hn]; decide
      exfalso
      have hbad := h5 11 (by decide) (by rw [hnval]; decide)
      rw [hnval] at hbad
      revert hbad
      decide
  · have h128 : (2 : ℕ) ^ 7 = 128 := by decide
    rw [h128] at hn
    have hpow_le : p ^ (e + 1) ≤ 6 := by
      by_contra h
      have h7 : 7 ≤ p ^ (e + 1) := by omega
      have hmul : 896 ≤ 128 * p ^ (e + 1) := by
        have : (128 : ℕ) * 7 = 896 := by decide
        rw [← this]
        exact Nat.mul_le_mul_left 128 h7
      omega
    have hpow_ge : 5 ≤ p ^ (e + 1) := by
      calc
        5 ≤ p := hp5
        _ = p ^ 1 := by simp
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ e + 1)
    have hp_eq : p = 5 := by
      have hle : p ≤ p ^ (e + 1) := by
        calc
          p = p ^ 1 := by simp
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : p ≤ 6 := le_trans hle hpow_le
      have hsplit : p = 5 ∨ p = 6 := by omega
      rcases hsplit with rfl | rfl
      · rfl
      · exact absurd hp (by decide : ¬ Nat.Prime 6)
    subst hp_eq
    have he0 : e = 0 := by
      have hpow : 5 ^ (e + 1) ≤ 6 := by simpa using hpow_le
      have : e + 1 = 1 := by
        have hle1 : e + 1 ≤ 1 := by
          by_contra h
          have h2 : 2 ≤ e + 1 := by omega
          have : 25 ≤ 5 ^ (e + 1) := by
            have : (5 : ℕ) ^ 2 ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) h2
            simpa using this
          omega
        have hge1 : 1 ≤ e + 1 := by omega
        omega
      omega
    subst he0
    have hnval : n = 640 := by rw [hn]; decide
    exfalso
    have hmod := h6 5 (by decide) (by decide) 0 128 (by rw [hnval]; decide)
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hlucas := Choose.lucas_theorem_nat (p := 5) (n := 384) (k := 128) (a := 4)
      (by decide : 384 < 5 ^ 4) (by decide : 128 < 5 ^ 4)
    simp only [Nat.ModEq] at hmod hlucas
    have h125 : (5 : ℕ) ^ 3 = 125 := by decide
    rw [h125] at hmod
    have hthree : Nat.choose 384 128 % 125 = 3 := by simpa using hmod
    have hmod5 : Nat.choose 384 128 % 5 = 3 := by
      rw [← Nat.mod_mod_of_dvd (Nat.choose 384 128) (by decide : 5 ∣ 125), hthree]
    rw [hlucas] at hmod5
    revert hmod5
    decide
