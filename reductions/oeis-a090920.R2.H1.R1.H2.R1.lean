import OMAReductions.R_oeis_a090920_R2_H1_R1
import Mathlib

/-!
Use fixed precision 16 and replace the unknown weights by a count of
pairs (j,i) with 1 ≤ i ≤ 32. Each j survives precisely when the least
prime divisor of n * (D + j) + 1 exceeds 3n, where D is the next power
of ten above n*j+1. The i-th test ignores j except for D, hence within
each decimal block its value is constant. Recover a certificate by
counting the tests that pass on each row.
-/

namespace OMA.R_oeis_a090920_R2_H1_R1_H2_R1
open OMA.S_oeis_a090920 Finset

def H1 : Prop := ∀ (n C B : ℕ) (s : Finset ℕ) (f : ℕ → ℕ),
  1 < n → 0 < C → (∀ j ∈ s, C ≤ f j) →
    ∃ b : ℕ → ℕ, (∀ j ∈ s, C * n^(b j) ≤ f j) ∧
      ((s ×ˢ Icc 1 B).filter fun w => C * n^w.2 ≤ f w.1).card = ∑ j ∈ s, b j

def H2 : Prop := ∀ n : ℕ, 400 ≤ n → ¬ (10*n+1).Prime →
  let D (j : ℕ) := 10^(Nat.log 10 (n*j+1)+1)
  let S := (range n).filter fun j => 3*n < (n*(D j+j)+1).minFac
  let T := (S ×ˢ Icc 1 32).filter fun w => 3^16 * n^w.2 ≤ (D w.1)^16
  76800 * n^2 ≤ 276 * n.totient * Nat.log 2 ((3*n)^16) * T.card

theorem main : H1 → H2 → OMA.R_oeis_a090920_R2_H1_R1.H2 := by
  intro rows count n hn hc
  let D (j : ℕ) := 10^(Nat.log 10 (n*j+1)+1)
  let S := (range n).filter fun j => 3*n < (n*(D j+j)+1).minFac
  have hD (j : ℕ) : 3 ≤ D j := by
    unfold D
    rw [pow_succ]
    have : 0 < 10^(Nat.log 10 (n*j+1)) := by positivity
    omega
  have hv (j : ℕ) : concat n (n*j+1) = n*(D j+j)+1 := by
    unfold concat D
    rw [Nat.length_digits _ _ (by decide) (by omega)]
    ring
  have hS : ((range n).filter fun j => (concat n (n*j+1)).Coprime (3*n).factorial) = S := by
    ext j
    have hne : n*(D j+j)+1 ≠ 1 := by
      have := hD j
      have : 0 < n*(D j+j) := by positivity
      omega
    simp only [S,mem_filter,hv,Nat.coprime_factorial_iff hne]
  obtain ⟨b,hb,he⟩ := rows n (3^16) 32 S (fun j => (D j)^16)
    (by omega) (by decide) (fun j _ => Nat.pow_le_pow_left (hD j) 16)
  dsimp only
  rw [hS]
  refine ⟨16,Nat.log 2 ((3*n)^16),b,by decide,Nat.pow_log_le_self _ (by positivity),?_,?_⟩
  · intro j hj
    rw [hv,mul_pow,mul_comm (3^16),mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ (hb j hj)) ?_
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    rw [mul_add]
    omega
  · rw [← he]
    exact count n hn hc

end OMA.R_oeis_a090920_R2_H1_R1_H2_R1

