import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1

/-!
# Forced prime support and valuations for odd almost-perfect squares coprime to three

Bounding each local divisor ratio by its infinite geometric series gives
an integer inequality after clearing denominators. It forces both 5 and 7
in the support. The quadratic residue restriction in the parent now
excludes most of the small valuations at these primes.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- Integral rounding of the Euler product for a deficiency of one. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 0 → n.primeFactors.Nonempty → 1 + σ 1 n = 2*n →
  2 ≤ ∏ p ∈ n.primeFactors, (p : ℚ) / ((p-1 : ℕ) : ℚ)

/-- With nine slots, omitting either of the two smallest allowed primes
drops the product below two. Six slots never suffice. -/
def H2 : Prop := ∀ S : Finset ℕ, S.card ≤ 9 → (∀ p ∈ S, p.Prime ∧ 5 ≤ p) →
  2 ≤ (∏ p ∈ S, (p : ℚ) / ((p-1 : ℕ) : ℚ)) → 7 ≤ S.card ∧ 5 ∈ S ∧ 7 ∈ S

/-- Sieve both compulsory local exponents using divisors of the geometric sums. -/
def H3 : Prop := ∀ n : ℕ, n ≠ 0 → IsSquare n → 1 + σ 1 n = 2*n →
  5 ∣ n → 7 ∣ n →
  (n.factorization 5 = 2 ∨ 10 ≤ n.factorization 5) ∧
  (n.factorization 7 = 4 ∨ 12 ≤ n.factorization 7)

/-- Only the three largest prime counts and restricted powers of 5 and 7 remain. -/
def H4 : Prop :=
  ∀ k n : ℕ, 7 ≤ k → k ≤ 9 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → ¬3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    (n.factorization 5 = 2 ∨ 10 ≤ n.factorization 5) →
    (n.factorization 7 = 4 ∨ 12 ≤ n.factorization 7) →
    1 + σ 1 n ≠ 2*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro lower sieve exps rest k n hlo hhi hb ho hs hc h3 hl he
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have nonempty : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have ok (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨prime,?_⟩
    have odd := Nat.odd_iff.mp (ho.of_dvd_nat dvd)
    have ne : p ≠ 3 := by rintro rfl; contradiction
    have := prime.two_le
    omega
  obtain ⟨count,five,seven⟩ := sieve _ (by omega) ok (lower n hn nonempty he)
  obtain ⟨e5,e7⟩ := exps n hn hs he (Nat.mem_primeFactors.mp five).2.1
    (Nat.mem_primeFactors.mp seven).2.1
  exact rest k n (by omega) hhi hb ho hs hc h3 hl e5 e7 he

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2
