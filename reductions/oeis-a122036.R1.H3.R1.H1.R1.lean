import OMAReductions.R_oeis_a122036_R1_H3_R1
import Mathlib

/-!
# Reconstructing the missing prime from a deficient cofactor

Remove the full power of the least prime p. Write m for the remaining
cofactor, s for its divisor sum, and d for 2m − s. The excess δ satisfies

    p^a (2m − pd) = s + (p−1)δ.

The inequalities 0 < δ < p force d ≥ p and p−1 ≤ s/d < p+1.
Thus there is only one possible odd p, determined by m. Moreover δ is
the residue of s, and stripping factors of p from the right side must
give exactly 2m − pd. The remaining test uses only the cofactor, with
no search over exponents, primes, or target excesses.

Source: https://oeis.org/A122036 and the parent reduction by @dotneet.
-/

namespace OMA.R_oeis_a122036_R1_H3_R1_H1_R1
open Finset ArithmeticFunction

/-- Projection of a small excess to a deficient cofactor. -/
def H1 : Prop :=
  ∀ m p a δ : ℕ, p.Prime → 3 ≤ p → 0 < a → 0 < m → ¬ p ∣ m →
    (m ≠ 1 → p ≤ m.minFac) → 2 ≤ δ → δ < p →
    sigma 1 (p^a) * sigma 1 m = 2 * (p^a * m) + δ →
    let s := sigma 1 m
    let d := 2*m - s
    p^2 ≤ m ∧ p < m.minFac ∧ p ≤ d ∧ p*d < 2*m ∧
      p = 2*(s/d/2)+1 ∧ s % p = δ ∧ ordCompl[p] (s+(p-1)*δ) = 2*m-p*d

/-- Exclusion test on a single deficient integer. -/
def H2 : Prop :=
  ∀ m : ℕ, let s := sigma 1 m
           let d := 2*m - s
           let p := 2*(s/d/2)+1
           let r := s % p
           p.Prime → 3 ≤ p → p^2 ≤ m → p < m.minFac → p ≤ d →
             p*d < 2*m → 2 ≤ r → ordCompl[p] (s+(p-1)*r) ≠ 2*m-p*d

theorem main : H1 → H2 → OMA.R_oeis_a122036_R1_H3_R1.H1 := by
  intro project test n ho
  dsimp only
  intro bad
  let δ := (∑ d ∈ n.properDivisors, d) - n
  obtain ⟨hδ,hlt⟩ : 2 ≤ δ ∧ δ < n.minFac := bad
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have hn1 : n ≠ 1 := by
    intro h
    rw [h] at hlt
    simp at hlt
    omega
  let p := n.minFac
  let m := ordCompl[p] n
  let a := n.factorization p
  have hp : p.Prime := Nat.minFac_prime hn1
  have hp3 : 3 ≤ p := by change δ < p at hlt; omega
  have ha : 0 < a := hp.factorization_pos_of_dvd hn n.minFac_dvd
  have hfac : p^a*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have least : m ≠ 1 → p ≤ m.minFac := fun hm =>
    Nat.minFac_le_of_dvd (Nat.minFac_prime hm).two_le
      (m.minFac_dvd.trans (Nat.ordCompl_dvd n p))
  have sum : sigma 1 (p^a) * sigma 1 m = 2 * (p^a * m) + δ := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl hp hn).pow_left a), hfac,
      sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    dsimp [δ] at hδ ⊢
    omega
  obtain ⟨sq,small,hd,lt,recp,res,core⟩ :=
    project m p a δ hp hp3 ha (Nat.ordCompl_pos p hn)
      (Nat.not_dvd_ordCompl hp hn) least hδ hlt sum
  have T := test m
  dsimp only at T
  rw [← recp,res] at T
  exact T hp hp3 sq small hd lt hδ core

end OMA.R_oeis_a122036_R1_H3_R1_H1_R1
