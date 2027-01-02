import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3
import Mathlib

/-
Proof of `FeitThompsonPrimeConjecture.feit_thompson_primes.R3.H1` (Biquadratic Reciprocity
Obstruction for `p = 3`, `q ≡ 11 (mod 24)`):
- For `A = q ^ 2 + q + 1` prime with `q ≡ 11 (mod 24)`, we have `A ≡ 5 (mod 8)`, so
  `(A - 1) / 4 = q * ((q + 1) / 4)` is odd, while `(2 * q + 1) ^ 2 = 4 * A - 3 ≡ -3 (mod A)`.
- Assuming `A ∣ (3 ^ q - 1) / 2` forces `3 ^ q = 1` in `ZMod A`, hence `3 ^ ((A - 1) / 4) = 1`.
- Raising `(2 * q + 1) ^ 2 = -3` to `(A - 1) / 4` yields `legendreSym A (2 * q + 1) = -1`.
- Conversely, quadratic reciprocity gives `jacobiSym (2 * q + 1) A = jacobiSym A (2 * q + 1) =
  jacobiSym (4 * A) (2 * q + 1) = jacobiSym 3 (2 * q + 1) = -jacobiSym (2 * q + 1) 3 = 1`,
  contradiction.
-/

open OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3.H1 := by
  intro q hq hq24 hA hdvd
  set A : ℕ := q ^ 2 + q + 1
  have hA_def : A = q ^ 2 + q + 1 := rfl
  have : Fact A.Prime := ⟨hA⟩
  have hA_gt2 : 2 < A := by have := hq.two_le; nlinarith
  have hA_mod8 : A % 8 = 5 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q = 8 * m + 3 := ⟨q / 8, by omega⟩
    rw [hA_def, hm]
    ring_nf
    omega
  have hA_mod4 : A % 4 = 1 := by omega
  have h3q_one : (3 : ZMod A) ^ q = 1 := by
    have hA_dvd : A ∣ 3 ^ q - 1 := by
      have h2 : 2 ∣ 3 ^ q - 1 := by
        have h3odd : (3 ^ q) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
        omega
      have hmul : 2 * ((3 ^ q - 1) / 2) = 3 ^ q - 1 := Nat.mul_div_cancel' h2
      rw [← hmul]
      exact dvd_mul_of_dvd_right hdvd 2
    have h1 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
    have hcast : ((3 ^ q - 1 : ℕ) : ZMod A) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hA_dvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  set k : ℕ := (q + 1) / 4
  have hk_eq : 4 * k = q + 1 := by omega
  have hk_odd : k % 2 = 1 := by omega
  have hA_sub : A - 1 = 4 * (q * k) := by
    have : A - 1 = q * (q + 1) := by
      change q ^ 2 + q + 1 - 1 = q * (q + 1)
      ring_nf
      omega
    rw [this, ← hk_eq]
    ring
  have hqk_odd : Odd (q * k) := by
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hk_odd' : Odd k := Nat.odd_iff.mpr hk_odd
    exact hq_odd.mul hk_odd'
  have h3_pow : (3 : ZMod A) ^ (q * k) = 1 := by
    rw [pow_mul, h3q_one, one_pow]
  have hsq_eq : ((2 * (q : ℤ) + 1 : ℤ) : ZMod A) ^ 2 = -(3 : ZMod A) := by
    have h4A : (2 * (q : ℤ) + 1) ^ 2 + 3 = 4 * (A : ℤ) := by
      change (2 * (q : ℤ) + 1) ^ 2 + 3 = 4 * ((q ^ 2 + q + 1 : ℕ) : ℤ)
      push_cast
      ring
    have hcast : (((2 * (q : ℤ) + 1) ^ 2 + 3 : ℤ) : ZMod A) = 0 := by
      rw [h4A]
      push_cast
      simp
    have hcast' : ((2 * (q : ℤ) + 1 : ℤ) : ZMod A) ^ 2 + 3 = 0 := by
      simpa using hcast
    exact eq_neg_of_add_eq_zero_left hcast'
  have hhalf : A / 2 = 2 * (q * k) := by omega
  have hpow_neg1 : ((2 * (q : ℤ) + 1 : ℤ) : ZMod A) ^ (A / 2) = -1 := by
    rw [hhalf, pow_mul, hsq_eq]
    have : (-(3 : ZMod A)) ^ (q * k) = (-1 : ZMod A) ^ (q * k) * (3 : ZMod A) ^ (q * k) := by
      rw [← mul_pow, neg_one_mul]
    rw [this, hqk_odd.neg_one_pow, h3_pow, mul_one]
  have hleg_cast : (legendreSym A (2 * (q : ℤ) + 1) : ZMod A) = -1 := by
    rw [legendreSym.eq_pow, hpow_neg1]
  have hjac_cast : (jacobiSym (2 * (q : ℤ) + 1) A : ZMod A) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact hleg_cast
  have hjac_neg1 : jacobiSym (2 * (q : ℤ) + 1) A = -1 := by
    rcases jacobiSym.trichotomy (2 * (q : ℤ) + 1) A with h0 | h1 | hm1
    · rw [h0] at hjac_cast
      exfalso
      have h01 : (1 : ZMod A) = 0 := by
        have := congrArg Neg.neg hjac_cast
        simpa using this.symm
      exact one_ne_zero h01
    · rw [h1] at hjac_cast
      exfalso
      have h20 : (2 : ZMod A) = 0 := by
        have : (1 : ZMod A) + 1 = 0 := by
          calc (1 : ZMod A) + 1 = (-1 : ZMod A) + 1 := by rw [← hjac_cast]; norm_num
            _ = 0 := neg_add_cancel 1
        simpa [one_add_one_eq_two] using this
      have hA2 : A ∣ 2 := (ZMod.natCast_eq_zero_iff 2 A).mp (by simpa using h20)
      have := Nat.le_of_dvd (by norm_num) hA2
      omega
    · exact hm1
  have hjac_pos1 : jacobiSym (2 * (q : ℤ) + 1) A = 1 := by
    have h2q1_odd : Odd (2 * q + 1) := ⟨q, rfl⟩
    have hqr1 : jacobiSym (2 * (q : ℤ) + 1) A = jacobiSym (A : ℤ) (2 * q + 1) := by
      have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := A) (b := 2 * q + 1) hA_mod4 h2q1_odd
      simpa using h.symm
    rw [hqr1]
    have h4_eq : jacobiSym (4 : ℤ) (2 * q + 1) = 1 := by
      have hcop : Nat.Coprime 2 (2 * q + 1) := Nat.coprime_two_left.mpr h2q1_odd
      rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left]
      have hne : jacobiSym (2 : ℤ) (2 * q + 1) ≠ 0 := by
        rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime]
        simp
      rcases jacobiSym.trichotomy (2 : ℤ) (2 * q + 1) with h0 | h1 | hm1
      · exact absurd h0 hne
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hmul4 : jacobiSym (A : ℤ) (2 * q + 1) = jacobiSym (4 * (A : ℤ)) (2 * q + 1) := by
      rw [jacobiSym.mul_left, h4_eq, one_mul]
    rw [hmul4]
    have hmod_4A : (4 * (A : ℤ)) % (2 * q + 1 : ℕ) = 3 := by
      have h4A_eq : 4 * (A : ℤ) = (2 * q + 1 : ℕ) * (2 * q + 1 : ℕ) + 3 := by
        change 4 * ((q ^ 2 + q + 1 : ℕ) : ℤ) = _
        push_cast
        ring
      rw [h4A_eq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    rw [jacobiSym.mod_left, hmod_4A]
    have h2q1_mod4 : (2 * q + 1) % 4 = 3 := by omega
    have hqr2 := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := 2 * q + 1) (by norm_num) h2q1_mod4
    push_cast at hqr2
    rw [hqr2, jacobiSym.mod_left]
    have h2q1_mod3 : (2 * (q : ℤ) + 1) % (3 : ℕ) = 2 := by omega
    rw [h2q1_mod3]
    have hj23 : jacobiSym (2 : ℤ) 3 = -1 := by
      rw [jacobiSym.at_two (by decide)]
      decide
    rw [hj23]
    norm_num
  omega
