import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1

/-!
# Sifting the residue 19381807105 with two extra powers of two

Credit: @thatoneguy006
Source: https://oeis.org/A217157
Source: https://github.com/lefttosolve2/open-math-agents/pull/219664
Credit: @mohui666 for the preceding tree and its digit transfer argument.
Credit: @loopstudioapp for the digit formula in the first reduction.
Credit: @damred for the desk observation that the first lift leaves two classes.

The first three classes modulo 256000000000 have respective exponents
7, 4 and 6. The last class splits in two. At exponent 10, a fifth power
and a square together gain a factor of ten in the modulus, exposing 99.
At exponent 12, two squarings gain a factor of four, exposing 33.
This eliminates that entire last class. Only the fourth class remains.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

/-- Squaring lifts congruences modulo an even integer. -/
def H1 : Prop :=
  ∀ x y m : ℕ, 2 ∣ m → x ≡ y [MOD m] → x^2 ≡ y^2 [MOD 2*m]

/-- Fifth powers lift congruences modulo a multiple of five. -/
def H2 : Prop :=
  ∀ x y m : ℕ, 5 ∣ m → x ≡ y [MOD m] → x^5 ≡ y^5 [MOD 5*m]

/-- One surviving lift out of five. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 256000000000 = 172981807105 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

-- The following digit calculation adapts the parent reduction's
-- digit_mod and checks_sound. Here the modulus may improve with k.
private theorem low (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = x % 10^d / 10^i % 10 := by
  have hd : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hd, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem hit {u r k i m : ℕ} (hr : r ≤ u)
    (hpow : u^k ≡ r^k [MOD m])
    (cert : 1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ 5^k*m ∧ 10^(i+1) ≤ (5*r)^k ∧
        (5*r)^k / 10^i % 10 = (5*r)^k / 10^(i+1) % 10) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 15 ∧ HasRepeatedDigit ((5*u)^e) := by
  obtain ⟨hk, hk', hd, hs, he⟩ := cert
  have eq : (5*u)^k ≡ (5*r)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact (hpow.mul_left' (5^k)).of_dvd hd
  have hl : i+1 < (Nat.digits 10 ((5*u)^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) _)
  refine ⟨k, hk, hk', i, hl, ?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl]
  change (5*u)^k % 10^(i+2) = (5*r)^k % 10^(i+2) at eq
  simpa only [low ((5*u)^k) i (i+2) (by omega),
    low ((5*u)^k) (i+1) (i+2) (by omega), eq,
    ← low ((5*r)^k) i (i+2) (by omega),
    ← low ((5*r)^k) (i+1) (i+2) (by omega)] using he

private theorem residue {u m r : ℕ} (hr : u % m = r) : u ≡ r [MOD m] :=
  (Nat.mod_modEq u m).symm.trans (by rw [hr])

private theorem modle {u m r : ℕ} (hr : u % m = r) : r ≤ u := hr ▸ Nat.mod_le _ _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro sq fifth residual n hn
  obtain ⟨u, rfl⟩ : ∃ u, n = 5*u := ⟨n/5, by omega⟩
  change (5*u) % (5*10240000000) = 5*3876361421 at hn
  rw [Nat.mul_mod_mul_left] at hn
  have base : u % 51200000000 % 10240000000 = 3876361421 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 10240000000 ∣ 51200000000)]
    omega
  have lifts : u % 51200000000 = 3876361421 ∨ u % 51200000000 = 14116361421 ∨
      u % 51200000000 = 24356361421 ∨ u % 51200000000 = 34596361421 ∨
      u % 51200000000 = 44836361421 := by omega
  rcases lifts with h | h | h | h | h
  · exact hit (i := 13) (modle h) ((residue h).pow 7) (by decide +kernel)
  · exact hit (i := 10) (modle h) ((residue h).pow 4) (by decide +kernel)
  · exact hit (i := 12) (modle h) ((residue h).pow 6) (by decide +kernel)
  · apply residual
    change (5*u) % (5*51200000000) = 5*34596361421
    rw [Nat.mul_mod_mul_left, h]
  have hh : u % 102400000000 % 51200000000 = 44836361421 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 51200000000 ∣ 102400000000), h]
  have more : u % 102400000000 = 44836361421 ∨ u % 102400000000 = 96036361421 := by
    omega
  rcases more with h' | h'
  · have hf := fifth _ _ _ (by decide) (residue h')
    have ht := sq _ _ _ (by decide) hf
    rw [← pow_mul, ← pow_mul] at ht
    exact hit (i := 17) (modle h') ht (by decide +kernel)
  · have hs := sq _ _ _ (by decide) ((residue h').pow 3)
    have ht := sq _ _ _ (by decide) hs
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at ht
    exact hit (i := 18) (modle h') ht (by decide +kernel)

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1_H2_R1
