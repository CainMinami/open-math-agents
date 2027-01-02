import OMAReductions.R_oeis_a141781_R1_H2_R1
import Mathlib

/-!
Chebyshev's lcm bound places the first 2a primes below an explicit
linear multiple of a. This removes the sum of indexed primes from
the estimate. The case q=2 follows from oddness alone. For each odd
prime it suffices to count prime values of 2qt-1 up to a-1.
-/

namespace OMA.R_oeis_a141781_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ,
    let a := 60001*2^k
    (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1 < 2*a*(2*a*(22+2*k)+1) ∧
    2*a*(2*a*(22+2*k)+1) < 2^(39+3*k)

def H2 : Prop :=
  ∀ k : ℕ,
    let a := 60001*2^k
    39+3*k ≤ 3+((range a).filter fun i => 2 ∣ 1 + Nat.nth Nat.Prime i).card

def H3 : Prop :=
  ∀ a q : ℕ, 0 < q →
    ((Icc 1 (a/(2*q))).filter fun t => (2*q*t-1).Prime).card ≤
    ((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i).card

def H4 : Prop :=
  ∀ k q : ℕ, q.Prime → 3 ≤ q →
    let a := 60001*2^k
    let U := 2*a*(2*a*(22+2*k)+1)
    q^4 ≤ U → Nat.log q U ≤ 2+((Icc 1 (a/(2*q))).filter fun t => (2*q*t-1).Prime).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a141781_R1_H2_R1.H1 := by
  intro estimate even embed density k q pq a N low
  obtain ⟨cap,size⟩ := estimate k
  by_cases two : q=2
  · subst q
    exact lt_of_lt_of_le (cap.trans size) (Nat.pow_le_pow_right (by decide) (even k))
  have large : 3 ≤ q := by have := pq.two_le; omega
  let U := 2*a*(2*a*(22+2*k)+1)
  have small : q^4 ≤ U := low.trans cap.le
  have num := density k q pq large small
  have step := embed a q pq.pos
  have lim : Nat.log q U + 1 ≤ 3+((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i).card := by
    change Nat.log q U ≤ 2+((Icc 1 (a/(2*q))).filter fun t => (2*q*t-1).Prime).card at num
    omega
  exact cap.trans ((Nat.lt_pow_succ_log_self pq.one_lt U).trans_le
    (Nat.pow_le_pow_right pq.pos lim))

end OMA.R_oeis_a141781_R1_H2_R1_H1_R1
