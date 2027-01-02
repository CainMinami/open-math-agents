import OMAReductions.R_oeis_a278919_R1_H2_R1

/-!
# The pure powers of two and the two-adic valuation of the divisor sum plus one

Euler's theorem modulo the Mersenne number forces the exponent
of any admissible power of two to be a power of two. The divisor
641 excludes all exponents divisible by 64. For the remaining
integers, each distinct odd prime in the preceding integer
contributes at least one factor of two to the totient.
-/

namespace OMA.R_oeis_a278919_R1_H2_R1_H2_R1
open OMA.S_oeis_a278919

def H1 : Prop := ∀ e : ℕ, 0 < e →
  (2^e-1).totient ∣ sigma (2^e)+1 → ∃ j ≤ 5, e = 2^j

def H2 : Prop := ∀ m : ℕ, 0 < m → 2^m.primeFactors.card ∣ 2*m.totient

def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → (∀ e : ℕ, n ≠ 2^e) →
  (n-1).totient ∣ sigma n+1 → ¬ 2^(B+1) ∣ sigma n+1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a278919_R1_H2_R1.H2 := by
  rintro h₁ h₂ ⟨B,hB⟩
  let C := (Finset.range 33).sup (fun e : ℕ => (2^e-1).primeFactors.card)
  refine ⟨max C (B+1),?_⟩
  rintro k ⟨hk,hd⟩
  rw [show k-2=k-1-1 by omega] at hd ⊢
  by_cases h : ∃ e : ℕ, k-1=2^e
  · obtain ⟨e,he⟩ := h
    have he0 : 0 < e := by
      by_contra! h
      rw [show e=0 by omega,pow_zero] at he
      omega
    rw [he] at hd ⊢
    obtain ⟨j,hj,hpow⟩ := h₁ e he0 hd
    have hle : e < 33 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      omega
    exact le_max_of_le_left (Finset.le_sup (f := fun i : ℕ => (2^i-1).primeFactors.card)
      (Finset.mem_range.mpr hle))
  · push Not at h
    apply le_max_of_le_right
    by_contra! hgt
    apply hB (k-1) (by omega) h hd
    have hh := dvd_trans (h₂ (k-1-1) (by omega)) (Nat.mul_dvd_mul_left 2 hd)
    have ht := dvd_trans (pow_dvd_pow 2 (show B+1+1 ≤ (k-1-1).primeFactors.card by omega)) hh
    rw [pow_succ' 2 (B+1)] at ht
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ht

end OMA.R_oeis_a278919_R1_H2_R1_H2_R1
