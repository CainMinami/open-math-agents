import OMAReductions.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For two (2m+1)-digit prime palindromes the natural comparison length is
10^m. Below it the high blocks of length m+1 must differ by exactly one.
Tracking the carry through the reversed block forces the gap to be
11 times a power of ten and determines the larger endpoint from a short
prefix b. The remaining prefix and exponent can be screened modulo
93093 = 3 * 7 * 11 * 13 * 31 using only exponents modulo 30.
This extends the fixed-gap analysis of @i-qedaudit in R2.
-/

namespace OMA.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a069803 OMA.R_oeis_a069803_R2

def H1 : Prop :=
  ∀ m p q : ℕ, IsPalindrome p → IsPalindrome q →
    (Nat.digits 10 p).length = 2*m+1 → (Nat.digits 10 q).length = 2*m+1 →
    p+1000 ≤ q → q < p+10^m →
    ∃ t b : ℕ, 2 ≤ t ∧ t+2 ≤ m ∧ b%10 ≠ 0 ∧ 10^t ≤ b ∧ b < 10^(t+1) ∧
      q = b * 10^(2*m-t) + Nat.ofDigits 10 (Nat.digits 10 b).reverse ∧ q = p+11*10^t

def H2 : Prop :=
  ∀ p q t b m w : ℕ, p.Prime → q.Prime → 100000 ≤ p →
    q = b * 10^(2*m-t) + w → q = p+11*10^t →
    let Q := b * 10^((2*m-t)%30) + w
    Q.Coprime 93093 ∧ (Q+93093-(11*10^(t%30))%93093).Coprime 93093

def H3 : Prop :=
  ∀ t b m : ℕ, 2 ≤ t → t+2 ≤ m → b%10 ≠ 0 → 10^t ≤ b → b < 10^(t+1) →
    let w : ℕ := Nat.ofDigits 10 (Nat.digits 10 b).reverse
    let Q := b * 10^((2*m-t)%30) + w
    let q := b * 10^(2*m-t) + w
    Q.Coprime 93093 → (Q+93093-(11*10^(t%30))%93093).Coprime 93093 →
    q.Prime → (q-11*10^t).Prime → ∃ r : ℕ, r.Prime ∧ q-11*10^t < r ∧ r < q

def H4 : Prop :=
  ∀ p m : ℕ, 100000 ≤ p → p.Prime → IsPalindrome p →
    (Nat.digits 10 p).length = 2*m+1 → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p+10^m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro form test close far p q _ hl hgap h2 hp hq hpal hqal
  obtain ⟨m,hm⟩ := odd_len hp (by omega) hpal
  by_cases h : q < p + 10^m
  · obtain ⟨j,hj⟩ := odd_len hq (by omega) hqal
    have he : (Nat.digits 10 q).length = 2*m+1 := by
      have hle := Nat.le_length_digits_le 10 p q (by omega)
      have hb := Nat.lt_base_pow_length_digits (m:=p) (by decide : 1 < 10)
      have hu : q < 10^((Nat.digits 10 p).length+1) := by rw [pow_succ]; omega
      have := (Nat.digits_length_le_iff (by decide : 1 < 10) q).mpr hu
      omega
    obtain ⟨t,b,ht,hs,hn,hlo,hhi,eq,hg⟩ := form m p q hpal hqal hm he hgap h
    obtain ⟨hQ,hP⟩ := test p q t b m _ hp hq hl eq hg
    have h' := close t b m ht hs hn hlo hhi hQ hP
    rw [← eq,show q-11*10^t=p by omega] at h'
    exact h' hq hp
  · obtain ⟨r,hr,hrp,hrq⟩ := far p m hl hp hpal hm
    exact ⟨r,hr,hrp,by omega⟩

end OMA.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

