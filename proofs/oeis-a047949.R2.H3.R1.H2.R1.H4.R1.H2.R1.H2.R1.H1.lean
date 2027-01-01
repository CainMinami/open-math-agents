import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! A bit-parallel sieve and simultaneous Goldbach cover. The bit at i
represents i itself. First exclude multiples of every divisor from 2 to 513.
For each displacement m take the intersection of two opposite shifts of
the surviving positions. Their union covers the entire requested interval,
even without the parity condition. No table of primes or witnesses is needed. -/
-- Credit: @sashaMSU. Statement by @Dugongue.

namespace SymmetricPrimes

private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let w := multiples d k
    if d * 2^k < 262144 then w ||| (w <<< (d * 2^k)) else w

private def unionBits (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i
  | k+1, i => unionBits f k i ||| unionBits f k (i + 2^k)

private def bad := unionBits (fun d => multiples d 18) 9 2
private def good := bad ^^^ (2^262144-1)
private def cover := unionBits (fun m => (good <<< m) &&& (good >>> m)) 11 0

private theorem certificate : (cover >>> 104301) % 2^104300 = 2^104300-1 := by
  decide +kernel

private lemma marked (d k j : ℕ) (hj : j < 2^k) (hu : d*j < 262144) :
    (multiples d k).testBit (d*j) = true := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [multiples, show j = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hj
    rw [multiples]
    by_cases h : j < 2^k
    · have he := ih j h hu
      split <;> simp [he]
    · have he : d * 2^k ≤ d*j := Nat.mul_le_mul_left d (by omega)
      rw [if_pos (he.trans_lt hu), Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,decide_eq_true he,Bool.true_and,← Nat.mul_sub]
      exact ih _ (by omega) (by rw [Nat.mul_sub]; omega)

private lemma union_iff (f : ℕ → ℕ) (k i n : ℕ) :
    (unionBits f k i).testBit n = true ↔
      ∃ j, i ≤ j ∧ j < i + 2^k ∧ (f j).testBit n = true := by
  induction k generalizing i with
  | zero =>
    simp only [unionBits,pow_zero]
    exact ⟨fun h => ⟨i,le_rfl,by omega,h⟩,fun ⟨j,h₁,h₂,h⟩ => (show j = i by omega) ▸ h⟩
  | succ k ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨j,h₁,h₂,h⟩|⟨j,h₁,h₂,h⟩) <;> exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,h₁,h₂,h⟩
      by_cases hl : j < i + 2^k
      · exact .inl ⟨j,h₁,hl,h⟩
      · exact .inr ⟨j,by omega,by omega,h⟩

private lemma cleared (b r n : ℕ) (hu : n < r) (hx : b.testBit n = true)
    (h : (b ^^^ (2^r-1)).testBit n = true) : False := by
  rw [Nat.testBit_xor, hx, Nat.testBit_two_pow_sub_one, decide_eq_true hu] at h
  contradiction

private lemma prime (n : ℕ) (hl : 2 ≤ n) (hu : n < 262144)
    (h : good.testBit n = true) : n.Prime := by
  by_contra hp
  have he := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hd := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hx : bad.testBit n = true := by
    refine (union_iff _ 9 2 n).mpr ⟨n.minFac,hd,by norm_num; nlinarith,?_⟩
    have hh := Nat.div_le_self n n.minFac
    have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hm := marked n.minFac 18 (n/n.minFac) (by norm_num; omega) (by rwa [eq])
    rwa [eq] at hm
  exact cleared bad _ n hu hx h

private lemma unpack (w r i n : ℕ) (hl : i ≤ n) (hu : n < i+r)
    (he : (w >>> i) % 2^r = 2^r-1) : w.testBit n = true := by
  have h := congrArg (fun x : ℕ => x.testBit (n-i)) he
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),
    Bool.true_and,Nat.testBit_shiftRight,show i + (n-i) = n by omega] at h
  exact h

theorem verify (n : ℕ) (hl : 104300 < n) (hu : n ≤ 208600) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n-m) ∧ Nat.Prime (n+m) := by
  have h := unpack cover 104300 104301 n hl (by omega) certificate
  obtain ⟨m,_,hm,hp⟩ := (union_iff _ 11 0 n).mp h
  norm_num at hm
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    decide_eq_true (by omega), Bool.true_and, Nat.add_comm m n] at hp
  exact ⟨m,by omega,prime _ (by omega) (by omega) hp.1,prime _ (by omega) (by omega) hp.2⟩

end SymmetricPrimes

theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  fun n hl hu _ _ => SymmetricPrimes.verify n hl hu
