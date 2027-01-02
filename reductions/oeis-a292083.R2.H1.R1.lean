import OMAReductions.R_oeis_a292083_R2
import Mathlib

/-!
Simultaneous sifting of q and the quotient floor(kq/2).
The first sieve uses primes through the square root of 2k and the second
uses primes through k. Restricting kq to 11 mod 12 enforces parity and
removes local obstructions at 2 and 3 before the signed count.
-/
namespace OMA.R_oeis_a292083_R2_H1_R1
open Finset
open scoped ArithmeticFunction.Moebius

/-- The double inclusion-exclusion formula for the two coprimality tests. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ) (A B : ℕ), A ≠ 0 → B ≠ 0 →
    (∑ d ∈ A.divisors, ∑ e ∈ B.divisors, μ d * μ e *
      ((s.filter (fun q => d ∣ q ∧ e ∣ f q)).card : ℤ)) =
      ((s.filter (fun q => A.Coprime q ∧ B.Coprime (f q))).card : ℤ)

/-- Sifting to the square root forces primality. -/
def H2 : Prop :=
  ∀ n b : ℕ, 1 < n → n < (b+1)*(b+1) → (Nat.factorial b).Coprime n → n.Prime

/-- Lower bound involving only counts in congruence classes. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 313 < k → k.Prime →
    let s := (Ico 3 (2*k)).filter (fun q => k*q % 12 = 11)
    1 < ∑ d ∈ (Nat.factorial (Nat.sqrt (2*k))).divisors,
      ∑ e ∈ (Nat.factorial k).divisors, μ d * μ e *
        ((s.filter (fun q => d ∣ q ∧ e ∣ (k*q/2))).card : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a292083_R2.H1 := by
  intro h1 h2 h3 k ho hk hp
  let s := (Ico 3 (2*k)).filter (fun q => k*q % 12 = 11)
  let T := s.filter (fun q => (Nat.factorial (Nat.sqrt (2*k))).Coprime q ∧
    (Nat.factorial k).Coprime (k*q/2))
  have hcount : (1:ℤ) < T.card := by
    have he := h1 s (fun q => k*q/2) (Nat.factorial (Nat.sqrt (2*k))) (Nat.factorial k)
      (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne'
    exact lt_of_lt_of_eq (h3 k ho hk hp) he
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < T.card by exact_mod_cast hcount)
  have good (q : ℕ) (hq : q ∈ T) :
      (k*q/2).Prime ∧ q.Prime ∧ q < 2*k ∧ k*q = 2*(k*q/2)+1 := by
    obtain ⟨hs,hqa,hqb⟩ := mem_filter.mp hq
    obtain ⟨hI,hmod⟩ := mem_filter.mp hs
    obtain ⟨hq3,hqk⟩ := mem_Ico.mp hI
    have low := Nat.mul_le_mul_left k hq3
    have high := Nat.mul_lt_mul_of_pos_left hqk (show 0 < k by omega)
    exact ⟨h2 _ _ (by omega) (by nlinarith [Nat.div_mul_le_self (k*q) 2]) hqb,
      h2 _ _ (by omega) (lt_trans hqk (Nat.lt_succ_sqrt _)) hqa, hqk, by omega⟩
  rintro ⟨t,_,ht⟩
  have he := (ht (k*a/2,a) (good a ha)).trans (ht (k*b/2,b) (good b hb)).symm
  exact hab (congrArg Prod.snd he)

end OMA.R_oeis_a292083_R2_H1_R1
