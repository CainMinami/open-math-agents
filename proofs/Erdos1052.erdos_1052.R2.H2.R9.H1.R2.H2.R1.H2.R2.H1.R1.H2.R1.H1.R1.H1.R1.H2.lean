import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
# Erdos1052, bisection at c = 75: the half 75 < c <= 150

Odd c with 75 < c <= 150 and every prime exponent at least 2 is 81, 121 or 125:
each prime p | c has p^2 | c, two distinct prime divisors would give
225 <= (p*q)^2 <= c <= 150, and c = p^e with p in {3,5,7,11}, e >= 2.

For these c the hypothesis 65 | c * prod F forces F = {5,13} (c = 81, 121) or
F = {13} (c = 125).  Since b is odd, 2^6 = 64 = -1 mod 65 gives 65 | 1 + 2^(6b).
Multiplying the equation by 65 (both divisions are exact) leaves an integer
identity with no solution in T at all:
  c = 81:  (2^(6b)+1) * 82 * 84 * ST = 2^(6b+1) * 81 * 65 * PT,
           i.e. 3444 * (2^(6b)+1) * ST = 5265 * 2^(6b) * PT.
           7 | PT and 41 | PT, so 7, 41 are in T; then 7 | 1+41 | ST, and after
           cancelling the factor 7 the two sides differ modulo 7.
  c = 121: 5124 * (2^(6b)+1) * ST = 7865 * 2^(6b) * PT.
           3, 7 and 61 divide PT, so they lie in T; then
           1281 * ST >= 1984 * PT while 5124 * ST < 7865 * PT (7865/5124 < 1984/1281).
  c = 125: 882 * (2^(6b)+1) * ST = 1625 * 2^(6b) * PT.
           3 is in T, so 9 divides the left side; writing PT = 3 * Q with 3 not
           dividing Q, divisibility of the right side by 9 forces 3 | Q.
Hence no T satisfies the equation, so K = 0 works.
-/

namespace ErdosH2114

open Finset

private lemma prime_dvd_prod {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ} :
    ∀ (s : Finset ℕ), p ∣ ∏ x ∈ s, f x → ∃ x ∈ s, p ∣ f x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simp at h; have := hp.two_le; omega
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hd⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hd⟩

private lemma mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime) (h : p ∣ ∏ q ∈ T, q) : p ∈ T := by
  obtain ⟨x, hx, hd⟩ := prime_dvd_prod hp (f := fun q => q) T h
  have hx' : p = x := (Nat.prime_dvd_prime_iff_eq hp (hT x hx)).mp hd
  rw [← hx'] at hx
  exact hx

private lemma mem_of_dvd_mul_prod {p X m : ℕ} (hp : p.Prime) (hX : ¬ p ∣ X)
    (hm : ¬ p ∣ m) {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime)
    (h : p ∣ X * m * ∏ q ∈ T, q) : p ∈ T := by
  rcases hp.dvd_mul.mp h with h' | h'
  · rcases hp.dvd_mul.mp h' with h2 | h2
    · exact absurd h2 hX
    · exact absurd h2 hm
  · exact mem_of_prime_dvd_prod hp hT h'

private lemma pow_mod_one {a m : ℕ} (hm : 1 < m) (h : a % m = 1) :
    ∀ k : ℕ, a ^ k % m = 1 := by
  intro k
  induction k with
  | zero => simpa using Nat.mod_eq_of_lt hm
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h]; exact Nat.mod_eq_of_lt hm

private lemma two_pow_mod {m : ℕ} (hm : 1 < m) (h : (2:ℕ)^6 % m = 1) (b : ℕ) :
    2^(6*b) % m = 1 := by
  rw [pow_mul]
  exact pow_mod_one hm h b

private lemma prime_not_dvd_pow_two {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ 2^n := by
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

private lemma dvd_65_odd (b : ℕ) (hb : Odd b) : 65 ∣ 1 + 2^(6*b) := by
  have h : 2^(6*b) % 65 = 64 := by
    rw [pow_mul]
    rw [show (2:ℕ)^6 = 64 by norm_num]
    have h64 : ∀ k : ℕ, (64:ℕ)^(2*k) % 65 = 1 := by
      intro k
      rw [show (64:ℕ)^(2*k) = (64^2)^k by rw [pow_mul]]
      exact pow_mod_one (by norm_num) (by norm_num) k
    obtain ⟨k, hk⟩ := hb
    rw [hk, pow_succ, Nat.mul_mod, h64 k]
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h])

private lemma classify {c : ℕ} (h1 : 75 < c) (h2 : c ≤ 150) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    c = 81 ∨ c = 121 ∨ c = 125 := by
  interval_cases c
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (7:ℕ) ∈ (77:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (77:ℕ).factorization 7 := hpow 7 hm
    have hd : (7:ℕ)^2 ∣ (77:ℕ) :=
      ((by decide : Nat.Prime 7)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (77:ℕ) % 49 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (79:ℕ) ∈ (79:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (79:ℕ).factorization 79 := hpow 79 hm
    have hd : (79:ℕ)^2 ∣ (79:ℕ) :=
      ((by decide : Nat.Prime 79)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (79:ℕ) % 6241 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · left; rfl
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (83:ℕ) ∈ (83:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (83:ℕ).factorization 83 := hpow 83 hm
    have hd : (83:ℕ)^2 ∣ (83:ℕ) :=
      ((by decide : Nat.Prime 83)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (83:ℕ) % 6889 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (5:ℕ) ∈ (85:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (85:ℕ).factorization 5 := hpow 5 hm
    have hd : (5:ℕ)^2 ∣ (85:ℕ) :=
      ((by decide : Nat.Prime 5)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (85:ℕ) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (87:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (87:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (87:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (87:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (89:ℕ) ∈ (89:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (89:ℕ).factorization 89 := hpow 89 hm
    have hd : (89:ℕ)^2 ∣ (89:ℕ) :=
      ((by decide : Nat.Prime 89)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (89:ℕ) % 7921 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (7:ℕ) ∈ (91:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (91:ℕ).factorization 7 := hpow 7 hm
    have hd : (7:ℕ)^2 ∣ (91:ℕ) :=
      ((by decide : Nat.Prime 7)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (91:ℕ) % 49 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (93:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (93:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (93:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (93:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (5:ℕ) ∈ (95:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (95:ℕ).factorization 5 := hpow 5 hm
    have hd : (5:ℕ)^2 ∣ (95:ℕ) :=
      ((by decide : Nat.Prime 5)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (95:ℕ) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (97:ℕ) ∈ (97:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (97:ℕ).factorization 97 := hpow 97 hm
    have hd : (97:ℕ)^2 ∣ (97:ℕ) :=
      ((by decide : Nat.Prime 97)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (97:ℕ) % 9409 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (11:ℕ) ∈ (99:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (99:ℕ).factorization 11 := hpow 11 hm
    have hd : (11:ℕ)^2 ∣ (99:ℕ) :=
      ((by decide : Nat.Prime 11)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (99:ℕ) % 121 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (101:ℕ) ∈ (101:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (101:ℕ).factorization 101 := hpow 101 hm
    have hd : (101:ℕ)^2 ∣ (101:ℕ) :=
      ((by decide : Nat.Prime 101)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (101:ℕ) % 10201 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (103:ℕ) ∈ (103:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (103:ℕ).factorization 103 := hpow 103 hm
    have hd : (103:ℕ)^2 ∣ (103:ℕ) :=
      ((by decide : Nat.Prime 103)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (103:ℕ) % 10609 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (105:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (105:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (105:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (105:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (107:ℕ) ∈ (107:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (107:ℕ).factorization 107 := hpow 107 hm
    have hd : (107:ℕ)^2 ∣ (107:ℕ) :=
      ((by decide : Nat.Prime 107)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (107:ℕ) % 11449 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (109:ℕ) ∈ (109:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (109:ℕ).factorization 109 := hpow 109 hm
    have hd : (109:ℕ)^2 ∣ (109:ℕ) :=
      ((by decide : Nat.Prime 109)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (109:ℕ) % 11881 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (111:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (111:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (111:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (111:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (113:ℕ) ∈ (113:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (113:ℕ).factorization 113 := hpow 113 hm
    have hd : (113:ℕ)^2 ∣ (113:ℕ) :=
      ((by decide : Nat.Prime 113)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (113:ℕ) % 12769 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (5:ℕ) ∈ (115:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (115:ℕ).factorization 5 := hpow 5 hm
    have hd : (5:ℕ)^2 ∣ (115:ℕ) :=
      ((by decide : Nat.Prime 5)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (115:ℕ) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (13:ℕ) ∈ (117:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (117:ℕ).factorization 13 := hpow 13 hm
    have hd : (13:ℕ)^2 ∣ (117:ℕ) :=
      ((by decide : Nat.Prime 13)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (117:ℕ) % 169 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (7:ℕ) ∈ (119:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (119:ℕ).factorization 7 := hpow 7 hm
    have hd : (7:ℕ)^2 ∣ (119:ℕ) :=
      ((by decide : Nat.Prime 7)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (119:ℕ) % 49 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · right; left; rfl
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (123:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (123:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (123:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (123:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · right; right; rfl
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (127:ℕ) ∈ (127:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (127:ℕ).factorization 127 := hpow 127 hm
    have hd : (127:ℕ)^2 ∣ (127:ℕ) :=
      ((by decide : Nat.Prime 127)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (127:ℕ) % 16129 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (129:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (129:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (129:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (129:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (131:ℕ) ∈ (131:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (131:ℕ).factorization 131 := hpow 131 hm
    have hd : (131:ℕ)^2 ∣ (131:ℕ) :=
      ((by decide : Nat.Prime 131)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (131:ℕ) % 17161 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (7:ℕ) ∈ (133:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (133:ℕ).factorization 7 := hpow 7 hm
    have hd : (7:ℕ)^2 ∣ (133:ℕ) :=
      ((by decide : Nat.Prime 7)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (133:ℕ) % 49 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (5:ℕ) ∈ (135:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (135:ℕ).factorization 5 := hpow 5 hm
    have hd : (5:ℕ)^2 ∣ (135:ℕ) :=
      ((by decide : Nat.Prime 5)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (135:ℕ) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (137:ℕ) ∈ (137:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (137:ℕ).factorization 137 := hpow 137 hm
    have hd : (137:ℕ)^2 ∣ (137:ℕ) :=
      ((by decide : Nat.Prime 137)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (137:ℕ) % 18769 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (139:ℕ) ∈ (139:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (139:ℕ).factorization 139 := hpow 139 hm
    have hd : (139:ℕ)^2 ∣ (139:ℕ) :=
      ((by decide : Nat.Prime 139)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (139:ℕ) % 19321 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (141:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (141:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (141:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (141:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (11:ℕ) ∈ (143:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (143:ℕ).factorization 11 := hpow 11 hm
    have hd : (11:ℕ)^2 ∣ (143:ℕ) :=
      ((by decide : Nat.Prime 11)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (143:ℕ) % 121 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (5:ℕ) ∈ (145:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (145:ℕ).factorization 5 := hpow 5 hm
    have hd : (5:ℕ)^2 ∣ (145:ℕ) :=
      ((by decide : Nat.Prime 5)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (145:ℕ) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (3:ℕ) ∈ (147:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (147:ℕ).factorization 3 := hpow 3 hm
    have hd : (3:ℕ)^2 ∣ (147:ℕ) :=
      ((by decide : Nat.Prime 3)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (147:ℕ) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega
  · exfalso
    have hm : (149:ℕ) ∈ (149:ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by decide, by norm_num, by norm_num⟩
    have h2' : 2 ≤ (149:ℕ).factorization 149 := hpow 149 hm
    have hd : (149:ℕ)^2 ∣ (149:ℕ) :=
      ((by decide : Nat.Prime 149)).pow_dvd_iff_le_factorization (by norm_num) |>.mpr h2'
    have hmod : (149:ℕ) % 22201 = 0 := Nat.mod_eq_zero_of_dvd hd
    norm_num at hmod
  · exfalso; obtain ⟨k, hk⟩ := hodd; omega


end ErdosH2114

open ErdosH2114 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hlo hhi hodd hpow hne
  refine ⟨0, ?_⟩
  intro F hFsub hFnd hFdiv b hb T hcard hT heq
  have h65 : 65 ∣ 1 + 2^(6*b) := dvd_65_odd b hb
  have hTpr : ∀ q ∈ T, q.Prime := fun q hq => (hT q hq).1
  rcases classify hlo hhi hodd hpow with rfl | rfl | rfl
  · -- c = 81
    have hF : F = {5, 13} := by
      have h5F : (5:ℕ) ∈ F := by
        have hd : (5:ℕ) ∣ ∏ p ∈ F, p := by
          have h5d : (5:ℕ) ∣ 81 * ∏ p ∈ F, p := dvd_trans (by norm_num) hFdiv
          rcases (by decide : Nat.Prime 5).dvd_mul.mp h5d with h' | h'
          · norm_num at h'
          · exact h'
        obtain ⟨x, hx, hdx⟩ := prime_dvd_prod (by decide : Nat.Prime 5) (f := fun p => p) F hd
        have hxF : x ∈ ({5, 13} : Finset ℕ) := hFsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl
        · exact hx
        · norm_num at hdx
      have h13F : (13:ℕ) ∈ F := by
        have hd : (13:ℕ) ∣ ∏ p ∈ F, p := by
          have h13d : (13:ℕ) ∣ 81 * ∏ p ∈ F, p := dvd_trans (by norm_num) hFdiv
          rcases (by decide : Nat.Prime 13).dvd_mul.mp h13d with h' | h'
          · norm_num at h'
          · exact h'
        obtain ⟨x, hx, hdx⟩ := prime_dvd_prod (by decide : Nat.Prime 13) (f := fun p => p) F hd
        have hxF : x ∈ ({5, 13} : Finset ℕ) := hFsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl
        · norm_num at hdx
        · exact hx
      apply Finset.Subset.antisymm hFsub
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact h5F
      · exact h13F
    rw [hF] at hFdiv heq
    have hSc : (∏ q ∈ (81:ℕ).primeFactors, (1 + q ^ (81:ℕ).factorization q)) = 82 := by
      have hpf : (81:ℕ).primeFactors = {3} := by
        rw [show (81:ℕ) = 3^4 by norm_num]
        exact Nat.primeFactors_prime_pow (by norm_num) (by decide)
      have hfac : (81:ℕ).factorization 3 = 4 := by
        rw [show (81:ℕ) = 3^4 by norm_num]
        exact Nat.factorization_pow_self (by decide)
      rw [hpf, Finset.prod_singleton, hfac]
      norm_num
    have hSF : (∏ p ∈ ({5, 13} : Finset ℕ), (1 + p)) = 84 := by simp
    have hPF : (∏ p ∈ ({5, 13} : Finset ℕ), p) = 65 := by simp
    rw [hSc, hSF, hPF] at heq
    rw [show (81 * 65) / 65 = 81 by norm_num] at heq
    have hE : (1 + 2^(6*b)) * 82 * 84 * (∏ p ∈ T, (1 + p))
        = 2 * 2^(6*b) * (81 * 65) * (∏ p ∈ T, p) := by
      have h1 : ((1 + 2^(6*b))/65) * 65 = 1 + 2^(6*b) := Nat.div_mul_cancel h65
      calc (1 + 2^(6*b)) * 82 * 84 * (∏ p ∈ T, (1 + p))
          = (((1 + 2^(6*b))/65) * 65) * 82 * 84 * (∏ p ∈ T, (1 + p)) := by conv_lhs => rw [← h1]
        _ = (((1 + 2^(6*b))/65) * 82 * 84 * (∏ p ∈ T, (1 + p))) * 65 := by ring
        _ = ((2 * 2^(6*b)) * 81 * (∏ p ∈ T, p)) * 65 := by rw [heq]
        _ = 2 * 2^(6*b) * (81 * 65) * (∏ p ∈ T, p) := by ring
    have hE2 : (1 + 2^(6*b)) * 3444 * (∏ p ∈ T, (1 + p))
        = 5265 * 2^(6*b) * (∏ p ∈ T, p) := by
      have h2 : 2 * ((1 + 2^(6*b)) * 3444 * (∏ p ∈ T, (1 + p)))
          = 2 * (5265 * 2^(6*b) * (∏ p ∈ T, p)) := by
        calc 2 * ((1 + 2^(6*b)) * 3444 * (∏ p ∈ T, (1 + p)))
            = (1 + 2^(6*b)) * 82 * 84 * (∏ p ∈ T, (1 + p)) := by ring
          _ = 2 * 2^(6*b) * (81 * 65) * (∏ p ∈ T, p) := hE
          _ = 2 * (5265 * 2^(6*b) * (∏ p ∈ T, p)) := by ring
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2
    have hm7 : 2^(6*b) % 7 = 1 := two_pow_mod (by norm_num) (by norm_num) b
    have hn7 : ¬ (7:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have hn41 : ¬ (41:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have h7T : (7:ℕ) ∈ T := by
      have hd : (7:ℕ) ∣ 5265 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 492 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 7) (by norm_num) hn7 hTpr hd
    have h41T : (41:ℕ) ∈ T := by
      have hd : (41:ℕ) ∣ 5265 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 84 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 41) (by norm_num) hn41 hTpr hd
    have h7ST : (7:ℕ) ∣ ∏ p ∈ T, (1 + p) := by
      have h42 : (1 + 41 : ℕ) ∣ ∏ p ∈ T, (1 + p) :=
        Finset.dvd_prod_of_mem (fun p => 1 + p) h41T
      exact dvd_trans (by norm_num : (7:ℕ) ∣ 1 + 41) h42
    set Q : ℕ := ∏ p ∈ T.erase 7, p with hQ
    have hPTQ : 7 * Q = ∏ p ∈ T, p := by
      rw [hQ]
      exact Finset.mul_prod_erase T (fun p => p) h7T
    have hE3 : (1 + 2^(6*b)) * 492 * (∏ p ∈ T, (1 + p)) = 5265 * 2^(6*b) * Q := by
      have h2 : 7 * ((1 + 2^(6*b)) * 492 * (∏ p ∈ T, (1 + p)))
          = 7 * (5265 * 2^(6*b) * Q) := by
        calc 7 * ((1 + 2^(6*b)) * 492 * (∏ p ∈ T, (1 + p)))
            = (1 + 2^(6*b)) * 3444 * (∏ p ∈ T, (1 + p)) := by ring
          _ = 5265 * 2^(6*b) * (7 * Q) := by rw [hPTQ]; exact hE2
          _ = 7 * (5265 * 2^(6*b) * Q) := by ring
      exact Nat.mul_left_cancel (by norm_num : 0 < 7) h2
    have hQ7 : Q % 7 ≠ 0 := by
      intro h0
      have hd : (7:ℕ) ∣ Q := Nat.dvd_of_mod_eq_zero h0
      rw [hQ] at hd
      exact absurd (mem_of_prime_dvd_prod (by decide : Nat.Prime 7)
        (fun q hq => hTpr q (Finset.mem_of_mem_erase hq)) hd) (Finset.notMem_erase 7 T)
    have hL0 : ((1 + 2^(6*b)) * 492 * (∏ p ∈ T, (1 + p))) % 7 = 0 := by
      obtain ⟨u, hu⟩ := h7ST
      exact Nat.mod_eq_zero_of_dvd ⟨(1 + 2^(6*b)) * 492 * u, by rw [hu]; ring⟩
    have hR : (5265 * 2^(6*b) * Q) % 7 = Q % 7 := by
      have h1 : (5265 * 2^(6*b)) % 7 = 1 := by
        rw [Nat.mul_mod, show (5265:ℕ) % 7 = 1 by norm_num, hm7]
      rw [Nat.mul_mod, h1]
      simp
    rw [hE3, hR] at hL0
    exact absurd hL0 hQ7
  · -- c = 121
    have hF : F = {5, 13} := by
      have h5F : (5:ℕ) ∈ F := by
        have hd : (5:ℕ) ∣ ∏ p ∈ F, p := by
          have h5d : (5:ℕ) ∣ 121 * ∏ p ∈ F, p := dvd_trans (by norm_num) hFdiv
          rcases (by decide : Nat.Prime 5).dvd_mul.mp h5d with h' | h'
          · norm_num at h'
          · exact h'
        obtain ⟨x, hx, hdx⟩ := prime_dvd_prod (by decide : Nat.Prime 5) (f := fun p => p) F hd
        have hxF : x ∈ ({5, 13} : Finset ℕ) := hFsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl
        · exact hx
        · norm_num at hdx
      have h13F : (13:ℕ) ∈ F := by
        have hd : (13:ℕ) ∣ ∏ p ∈ F, p := by
          have h13d : (13:ℕ) ∣ 121 * ∏ p ∈ F, p := dvd_trans (by norm_num) hFdiv
          rcases (by decide : Nat.Prime 13).dvd_mul.mp h13d with h' | h'
          · norm_num at h'
          · exact h'
        obtain ⟨x, hx, hdx⟩ := prime_dvd_prod (by decide : Nat.Prime 13) (f := fun p => p) F hd
        have hxF : x ∈ ({5, 13} : Finset ℕ) := hFsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl
        · norm_num at hdx
        · exact hx
      apply Finset.Subset.antisymm hFsub
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact h5F
      · exact h13F
    rw [hF] at hFdiv heq
    have hSc : (∏ q ∈ (121:ℕ).primeFactors, (1 + q ^ (121:ℕ).factorization q)) = 122 := by
      have hpf : (121:ℕ).primeFactors = {11} := by
        rw [show (121:ℕ) = 11^2 by norm_num]
        exact Nat.primeFactors_prime_pow (by norm_num) (by decide)
      have hfac : (121:ℕ).factorization 11 = 2 := by
        rw [show (121:ℕ) = 11^2 by norm_num]
        exact Nat.factorization_pow_self (by decide)
      rw [hpf, Finset.prod_singleton, hfac]
      norm_num
    have hSF : (∏ p ∈ ({5, 13} : Finset ℕ), (1 + p)) = 84 := by simp
    have hPF : (∏ p ∈ ({5, 13} : Finset ℕ), p) = 65 := by simp
    rw [hSc, hSF, hPF] at heq
    rw [show (121 * 65) / 65 = 121 by norm_num] at heq
    have hE : (1 + 2^(6*b)) * 122 * 84 * (∏ p ∈ T, (1 + p))
        = 2 * 2^(6*b) * (121 * 65) * (∏ p ∈ T, p) := by
      have h1 : ((1 + 2^(6*b))/65) * 65 = 1 + 2^(6*b) := Nat.div_mul_cancel h65
      calc (1 + 2^(6*b)) * 122 * 84 * (∏ p ∈ T, (1 + p))
          = (((1 + 2^(6*b))/65) * 65) * 122 * 84 * (∏ p ∈ T, (1 + p)) := by conv_lhs => rw [← h1]
        _ = (((1 + 2^(6*b))/65) * 122 * 84 * (∏ p ∈ T, (1 + p))) * 65 := by ring
        _ = ((2 * 2^(6*b)) * 121 * (∏ p ∈ T, p)) * 65 := by rw [heq]
        _ = 2 * 2^(6*b) * (121 * 65) * (∏ p ∈ T, p) := by ring
    have hE2 : (1 + 2^(6*b)) * 5124 * (∏ p ∈ T, (1 + p))
        = 7865 * 2^(6*b) * (∏ p ∈ T, p) := by
      have h2 : 2 * ((1 + 2^(6*b)) * 5124 * (∏ p ∈ T, (1 + p)))
          = 2 * (7865 * 2^(6*b) * (∏ p ∈ T, p)) := by
        calc 2 * ((1 + 2^(6*b)) * 5124 * (∏ p ∈ T, (1 + p)))
            = (1 + 2^(6*b)) * 122 * 84 * (∏ p ∈ T, (1 + p)) := by ring
          _ = 2 * 2^(6*b) * (121 * 65) * (∏ p ∈ T, p) := hE
          _ = 2 * (7865 * 2^(6*b) * (∏ p ∈ T, p)) := by ring
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2
    have hm3 : 2^(6*b) % 3 = 1 := two_pow_mod (by norm_num) (by norm_num) b
    have hm7 : 2^(6*b) % 7 = 1 := two_pow_mod (by norm_num) (by norm_num) b
    have hn3 : ¬ (3:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have hn7 : ¬ (7:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have hn61 : ¬ (61:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have h3T : (3:ℕ) ∈ T := by
      have hd : (3:ℕ) ∣ 7865 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 1708 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 3) (by norm_num) hn3 hTpr hd
    have h7T : (7:ℕ) ∈ T := by
      have hd : (7:ℕ) ∣ 7865 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 732 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 7) (by norm_num) hn7 hTpr hd
    have h61T : (61:ℕ) ∈ T := by
      have hd : (61:ℕ) ∣ 7865 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 84 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 61) (by norm_num) hn61 hTpr hd
    have hSsub : ({(3:ℕ), 7, 61} : Finset ℕ) ⊆ T := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact h3T
      · exact h7T
      · exact h61T
    have h1984 : (∏ p ∈ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p)) = 1984 := by simp
    have h1281 : (∏ p ∈ ({(3:ℕ), 7, 61} : Finset ℕ), p) = 1281 := by simp
    have hsplit1 : (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p))
        * (∏ p ∈ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p)) = ∏ p ∈ T, (1 + p) :=
      Finset.prod_sdiff hSsub
    have hsplit2 : (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), p)
        * (∏ p ∈ ({(3:ℕ), 7, 61} : Finset ℕ), p) = ∏ p ∈ T, p :=
      Finset.prod_sdiff hSsub
    have hle : (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), p)
        ≤ (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p)) := by
      apply Finset.prod_le_prod'
      intro x hx
      omega
    have hbound : 1984 * (∏ p ∈ T, p) ≤ 1281 * (∏ p ∈ T, (1 + p)) := by
      have hA : (∏ p ∈ T, p) = (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), p) * 1281 := by
        rw [← hsplit2, h1281]
      have hB : (∏ p ∈ T, (1 + p))
          = (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p)) * 1984 := by
        rw [← hsplit1, h1984]
      rw [hA, hB]
      calc 1984 * ((∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), p) * 1281)
          = 1281 * (1984 * (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), p)) := by ring
        _ ≤ 1281 * (1984 * (∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p))) :=
            Nat.mul_le_mul_left 1281 (Nat.mul_le_mul_left 1984 hle)
        _ = 1281 * ((∏ p ∈ T \ ({(3:ℕ), 7, 61} : Finset ℕ), (1 + p)) * 1984) := by ring
    have hposP : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTpr p hp).pos)
    have hlt : 5124 * (∏ p ∈ T, (1 + p)) < 7865 * (∏ p ∈ T, p) := by
      have hkey : (5124 * (∏ p ∈ T, (1 + p))) * (1 + 2^(6*b))
          = (7865 * (∏ p ∈ T, p)) * 2^(6*b) := by
        calc (5124 * (∏ p ∈ T, (1 + p))) * (1 + 2^(6*b))
            = (1 + 2^(6*b)) * 5124 * (∏ p ∈ T, (1 + p)) := by ring
          _ = 7865 * 2^(6*b) * (∏ p ∈ T, p) := hE2
          _ = (7865 * (∏ p ∈ T, p)) * 2^(6*b) := by ring
      have hlt0 : (5124 * (∏ p ∈ T, (1 + p))) * (1 + 2^(6*b))
          < (7865 * (∏ p ∈ T, p)) * (1 + 2^(6*b)) := by
        rw [hkey]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) hposP)
      exact lt_of_mul_lt_mul_right hlt0 (Nat.zero_le _)
    have h1 : 7936 * (∏ p ∈ T, p) ≤ 5124 * (∏ p ∈ T, (1 + p)) := by
      calc 7936 * (∏ p ∈ T, p) = 4 * (1984 * (∏ p ∈ T, p)) := by ring
        _ ≤ 4 * (1281 * (∏ p ∈ T, (1 + p))) := Nat.mul_le_mul_left 4 hbound
        _ = 5124 * (∏ p ∈ T, (1 + p)) := by ring
    have h2 : 7936 * (∏ p ∈ T, p) < 7865 * (∏ p ∈ T, p) := lt_of_le_of_lt h1 hlt
    have h4 : 7865 * (∏ p ∈ T, p) < 7936 * (∏ p ∈ T, p) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) hposP
    exact absurd h2 (not_lt.mpr (Nat.le_of_lt h4))
  · -- c = 125
    have hF : F = {13} := by
      have h13F : (13:ℕ) ∈ F := by
        have hd : (13:ℕ) ∣ ∏ p ∈ F, p := by
          have h13d : (13:ℕ) ∣ 125 * ∏ p ∈ F, p := dvd_trans (by norm_num) hFdiv
          rcases (by decide : Nat.Prime 13).dvd_mul.mp h13d with h' | h'
          · norm_num at h'
          · exact h'
        obtain ⟨x, hx, hdx⟩ := prime_dvd_prod (by decide : Nat.Prime 13) (f := fun p => p) F hd
        have hxF : x ∈ ({5, 13} : Finset ℕ) := hFsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl
        · norm_num at hdx
        · exact hx
      have hno5 : (5:ℕ) ∉ F := fun h => hFnd 5 h (by norm_num)
      apply Finset.Subset.antisymm
      · intro p hp
        have hp' := hFsub hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
        rcases hp' with rfl | rfl
        · exact absurd hp hno5
        · rfl
      · intro p hp
        simp only [Finset.mem_singleton] at hp
        rw [hp]
        exact h13F
    rw [hF] at hFdiv heq
    have hSc : (∏ q ∈ (125:ℕ).primeFactors, (1 + q ^ (125:ℕ).factorization q)) = 126 := by
      have hpf : (125:ℕ).primeFactors = {5} := by
        rw [show (125:ℕ) = 5^3 by norm_num]
        exact Nat.primeFactors_prime_pow (by norm_num) (by decide)
      have hfac : (125:ℕ).factorization 5 = 3 := by
        rw [show (125:ℕ) = 5^3 by norm_num]
        exact Nat.factorization_pow_self (by decide)
      rw [hpf, Finset.prod_singleton, hfac]
      norm_num
    have hSF : (∏ p ∈ ({13} : Finset ℕ), (1 + p)) = 14 := by simp
    have hPF : (∏ p ∈ ({13} : Finset ℕ), p) = 13 := by simp
    rw [hSc, hSF, hPF] at heq
    rw [show (125 * 13) / 65 = 25 by norm_num] at heq
    have hE : (1 + 2^(6*b)) * 126 * 14 * (∏ p ∈ T, (1 + p))
        = 2 * 2^(6*b) * (125 * 13) * (∏ p ∈ T, p) := by
      have h1 : ((1 + 2^(6*b))/65) * 65 = 1 + 2^(6*b) := Nat.div_mul_cancel h65
      calc (1 + 2^(6*b)) * 126 * 14 * (∏ p ∈ T, (1 + p))
          = (((1 + 2^(6*b))/65) * 65) * 126 * 14 * (∏ p ∈ T, (1 + p)) := by conv_lhs => rw [← h1]
        _ = (((1 + 2^(6*b))/65) * 126 * 14 * (∏ p ∈ T, (1 + p))) * 65 := by ring
        _ = ((2 * 2^(6*b)) * 25 * (∏ p ∈ T, p)) * 65 := by rw [heq]
        _ = 2 * 2^(6*b) * (125 * 13) * (∏ p ∈ T, p) := by ring
    have hE2 : (1 + 2^(6*b)) * 882 * (∏ p ∈ T, (1 + p))
        = 1625 * 2^(6*b) * (∏ p ∈ T, p) := by
      have h2 : 2 * ((1 + 2^(6*b)) * 882 * (∏ p ∈ T, (1 + p)))
          = 2 * (1625 * 2^(6*b) * (∏ p ∈ T, p)) := by
        calc 2 * ((1 + 2^(6*b)) * 882 * (∏ p ∈ T, (1 + p)))
            = (1 + 2^(6*b)) * 126 * 14 * (∏ p ∈ T, (1 + p)) := by ring
          _ = 2 * 2^(6*b) * (125 * 13) * (∏ p ∈ T, p) := hE
          _ = 2 * (1625 * 2^(6*b) * (∏ p ∈ T, p)) := by ring
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2
    have hn3 : ¬ (3:ℕ) ∣ 2^(6*b) := prime_not_dvd_pow_two (by decide) (by norm_num)
    have h3T : (3:ℕ) ∈ T := by
      have hd : (3:ℕ) ∣ 1625 * 2^(6*b) * (∏ p ∈ T, p) := by
        rw [← hE2]
        exact ⟨(1 + 2^(6*b)) * 294 * (∏ p ∈ T, (1 + p)), by ring⟩
      exact mem_of_dvd_mul_prod (by decide : Nat.Prime 3) (by norm_num) hn3 hTpr hd
    set Q : ℕ := ∏ p ∈ T.erase 3, p with hQ
    have hPTQ : 3 * Q = ∏ p ∈ T, p := by
      rw [hQ]
      exact Finset.mul_prod_erase T (fun p => p) h3T
    have hdiv9 : (9:ℕ) ∣ 1625 * 2^(6*b) * (3 * Q) := by
      rw [hPTQ, ← hE2]
      exact ⟨(1 + 2^(6*b)) * 98 * (∏ p ∈ T, (1 + p)), by ring⟩
    have h3Q : (3:ℕ) ∣ Q := by
      have heq9 : (9:ℕ) ∣ (1625 * 2^(6*b) * Q) * 3 := by
        have h' : 1625 * 2^(6*b) * (3 * Q) = (1625 * 2^(6*b) * Q) * 3 := by ring
        rwa [h'] at hdiv9
      obtain ⟨u, hu⟩ := heq9
      have hX : 1625 * 2^(6*b) * Q = 3 * u := by omega
      have h3X : (3:ℕ) ∣ 1625 * 2^(6*b) * Q := by
        rw [hX]
        exact dvd_mul_right 3 u
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h3X with h' | h'
      · rcases (by decide : Nat.Prime 3).dvd_mul.mp h' with h'' | h''
        · norm_num at h''
        · exact absurd h'' hn3
      · exact h'
    have hQ3 : Q % 3 ≠ 0 := by
      intro h0
      have hd : (3:ℕ) ∣ Q := Nat.dvd_of_mod_eq_zero h0
      rw [hQ] at hd
      exact absurd (mem_of_prime_dvd_prod (by decide : Nat.Prime 3)
        (fun q hq => hTpr q (Finset.mem_of_mem_erase hq)) hd) (Finset.notMem_erase 3 T)
    exact absurd h3Q (fun h => hQ3 (Nat.mod_eq_zero_of_dvd h))
