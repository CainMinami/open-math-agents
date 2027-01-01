import OMAReductions.R_oeis_a114887_R1
import Mathlib

/-!
# Odd multiperfect numbers with bounded even-exponent support

Source https://oeis.org/A114887. The finiteness step is in the spirit
of Dickson's theorem and Pollack's compactness argument, see
https://www.pollack-math.net/dickson-fixed.pdf.

First fix the total number of distinct prime factors. Along an
ultrafilter, a growing prime contributes a limiting abundance ratio
of 1 from above, and a fixed prime p with growing exponent contributes
p/(p−1). The latter introduces an even denominator which is impossible
by divisibility of the numerator into an odd multiple of sigma.

Then only primes with positive even exponent need to be counted.
If r primes divide n and j of the exponents are odd, multiplicity k
satisfies 4^j ≤ k² ≤ 2r+1. Hence r ≤ 3(r−j). The two residual bounds
concern exact squares and higher even exponents respectively.
-/

namespace OMA.R_oeis_a114887_R1_H1_R1
open OMA.S_oeis_a114887 Finset

/-- Uniform finiteness with only the even-exponent primes controlled. -/
def H1 : Prop :=
  ∀ R : ℕ, {n : ℕ | Odd n ∧ IsMultiperfect n ∧
    (n.primeFactors.filter fun p => n.factorization p % 2 = 0).card ≤ R}.Finite

/-- Prime squares that occur exactly. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Odd n → ¬ Squarefree n → IsTerm n →
    (n.primeFactors.filter fun p => n.factorization p = 2).card ≤ A

/-- Primes dividing to even order at least four. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Odd n → ¬ Squarefree n → IsTerm n →
    (n.primeFactors.filter fun p => 4 ≤ n.factorization p ∧ n.factorization p % 2 = 0).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a114887_R1.H1 := by
  rintro compact ⟨A,ha⟩ ⟨B,hb⟩
  apply (compact (A+B)).subset
  rintro n ⟨od,ns,term⟩
  refine ⟨od,term.2.1,?_⟩
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (ha n od ns term) (hb n od ns term)))
  intro p hp
  obtain ⟨mem,even⟩ := mem_filter.mp hp
  have pos := ((Nat.prime_of_mem_primeFactors mem).dvd_iff_one_le_factorization term.1.ne').mp
    (Nat.dvd_of_mem_primeFactors mem)
  simp only [mem_union,mem_filter,mem,true_and]
  omega

end OMA.R_oeis_a114887_R1_H1_R1
