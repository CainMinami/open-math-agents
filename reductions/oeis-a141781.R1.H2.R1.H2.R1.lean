import OMAReductions.R_oeis_a141781_R1_H2_R1
import Mathlib

/-!
A sieve by the primes through 29 puts every prime up to 6a among
the first a. In the other direction Chebyshev's lcm inequality
bounds the sum defining the obstruction. Use the last dyadic
block too short for a chosen prime 2qt-1. Only one existence
assertion per modulus q remains, with no indexed prime sums.
-/

namespace OMA.R_oeis_a141781_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ a : ℕ, 60001 ≤ a → (6*a).primeCounting ≤ a

def H2 : Prop :=
  ∀ k q t : ℕ,
    let a := 60001*2^k
    q^3 ≤ (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1 →
    (q*t ≤ 180003 ∨
      let j := Nat.log 2 ((q*t-1)/180003)
      let b := 60001*2^j
      2*b*(2*b*(22+2*j)+1) < q^3) → q*t ≤ 3*a

def H3 : Prop :=
  ∀ q : ℕ, q.Prime → ∃ t : ℕ, 1 ≤ t ∧ (2*q*t-1).Prime ∧
    (q*t ≤ 180003 ∨
      let j := Nat.log 2 ((q*t-1)/180003)
      let b := 60001*2^j
      2*b*(2*b*(22+2*j)+1) < q^3)



theorem main : H1 → H2 → H3 → OMA.R_oeis_a141781_R1_H2_R1.H2 := by
  intro count cutoff progression k q pq a N low _hi
  obtain ⟨t,tp,pr,h⟩ := progression q pq
  have bound : q*t ≤ 3*a := cutoff k q t low h
  have large : 60001 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  have top := count a large
  let p := 2*q*t-1
  have pos := Nat.mul_pos pq.pos tp
  have hp : p < 6*a := by unfold p; rw [mul_assoc]; omega
  have pi : (6*a+1).primeCounting' ≤ a := top
  have e : p.primeCounting'+1 ≤ a := by
    have step : (p+1).primeCounting' = p.primeCounting'+1 := by
      change Nat.count Nat.Prime (p+1) = Nat.count Nat.Prime p+1
      rw [Nat.count_succ,if_pos (show p.Prime from pr)]
    rw [← step]
    exact (Nat.monotone_primeCounting' (show p+1 ≤ 6*a+1 by omega)).trans pi
  refine ⟨Nat.count Nat.Prime p,e,?_⟩
  rw [Nat.nth_count (show p.Prime from pr),show 1+p=2*q*t by unfold p; rw [mul_assoc]; omega]
  exact dvd_mul_of_dvd_left (dvd_mul_left q 2) t

end OMA.R_oeis_a141781_R1_H2_R1_H2_R1
