import OMAReductions.R_oeis_a237203_R1_H2_R2_H1_R1
import Mathlib

/-!
# Odd half-inputs next to a power of two
Source: https://oeis.org/A237203 (Zhi-Wei Sun).
For odd m, the twisted cover needs phi(j) and phi(m-j) in square classes
d and 2d. If m = 2^a + k with k small, then phi(m-k) = 2^(a-1), so the
pair (k, 2^a) is a twisted witness with d = 1 as soon as phi(k) is a square
and a is even, or phi(k) is twice a square and a is odd. This holds for
infinitely many odd m, e.g. m = 4^t + 1, m = 4^t + 5, m = 2*4^t + 3 and
m = 2*4^t + 15. H1 covers this family; H2 keeps every other odd m.
-/

namespace OMA.R_oeis_a237203_R1_H2_R2_H1_R1_H3_R1
open Filter Finset OMA.S_oeis_a237203
open scoped Topology

def H1 : Prop :=
  ∀ m a k w : ℕ, 1500 < m → Odd m → 2 ≤ a → m = 2^a + k → 0 < k →
    9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 →
    ((k.totient = w^2 ∧ Even a) ∨ (k.totient = 2*w^2 ∧ Odd a)) →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      ((j.totient = d*u^2 ∧ (m-j).totient = 2*d*v^2) ∨
       (j.totient = 2*d*u^2 ∧ (m-j).totient = d*v^2))

def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → Odd m →
    (¬ ∃ a k w : ℕ, 2 ≤ a ∧ m = 2^a + k ∧ 0 < k ∧
      9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 ∧
      ((k.totient = w^2 ∧ Even a) ∨ (k.totient = 2*w^2 ∧ Odd a))) →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      ((j.totient = d*u^2 ∧ (m-j).totient = 2*d*v^2) ∨
       (j.totient = 2*d*u^2 ∧ (m-j).totient = d*v^2))

theorem main : H1 → H2 → OMA.R_oeis_a237203_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 m hm om
  by_cases h : ∃ a k w : ℕ, 2 ≤ a ∧ m = 2^a + k ∧ 0 < k ∧
      9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 ∧
      ((k.totient = w^2 ∧ Even a) ∨ (k.totient = 2*w^2 ∧ Odd a))
  · obtain ⟨a, k, w, ha, he, hk, hb, hc⟩ := h
    exact h1 m a k w hm om ha he hk hb hc
  · exact h2 m hm om h

end OMA.R_oeis_a237203_R1_H2_R2_H1_R1_H3_R1
