import OMAReductions.R_oeis_a237203_R1_H2_R2_H1_R1
import Mathlib

/-!
# Even half-inputs next to a power of two
Source: https://oeis.org/A237203 (Zhi-Wei Sun).
For even m, the untwisted cover needs phi(j) and phi(m-j) in the same
square class d. If m = 2^a + k with k small, then phi(m-k) = 2^(a-1), so
the pair (k, 2^a) is a witness as soon as phi(k) is a square and a is odd
(d = 1), or phi(k) is twice a square and a is even (d = 2). This holds for
infinitely many even m, e.g. m = 2*4^t + 2, m = 4^t + 4, m = 4^t + 6 and
m = 2*4^t + 8. H1 covers this family; H2 keeps every other even m.
-/

namespace OMA.R_oeis_a237203_R1_H2_R2_H1_R1_H2_R1
open Filter Finset OMA.S_oeis_a237203
open scoped Topology

def H1 : Prop :=
  ∀ m a k w : ℕ, 1500 < m → Even m → 1 ≤ a → m = 2^a + k → 0 < k →
    9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 →
    ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a)) →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      j.totient = d*u^2 ∧ (m-j).totient = d*v^2

def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → Even m →
    (¬ ∃ a k w : ℕ, 1 ≤ a ∧ m = 2^a + k ∧ 0 < k ∧
      9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 ∧
      ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a))) →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      j.totient = d*u^2 ∧ (m-j).totient = d*v^2

theorem main : H1 → H2 → OMA.R_oeis_a237203_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 m hm em
  by_cases h : ∃ a k w : ℕ, 1 ≤ a ∧ m = 2^a + k ∧ 0 < k ∧
      9*k^2 ≤ 2*m*(Nat.log 2 (4*m))^2 ∧
      ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a))
  · obtain ⟨a, k, w, ha, he, hk, hb, hc⟩ := h
    exact h1 m a k w hm em ha he hk hb hc
  · exact h2 m hm em h

end OMA.R_oeis_a237203_R1_H2_R2_H1_R1_H2_R1
