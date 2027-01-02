import OMAReductions.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# A343387. Sieve for the two possible remainders

The remaining quartic problem only needs to avoid divisibility by primes
in two residue classes up to the square root of the odd part. Its residue
modulo eight rules out a lone larger obstruction. Quadratic reciprocity
handles a prime modulus, and the lifting and product arguments also cover
repeated prime factors and twice an odd number.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 500450 < m → ∃ z N : ℕ, 0 < z ∧ z^4/16 ≤ m ∧
    (N%8 = 1 ∨ N%8 = 3) ∧
    (m-z^4/16 = N ∨ m-z^4/16 = 2*N ∨ 4*(m-z^4/16)+1 = N) ∧
    ∀ p : ℕ, p.Prime → p^2 ≤ N → (p%8 = 5 ∨ p%8 = 7) → ¬p ∣ N

def H2 : Prop :=
  ∀ N : ℕ, (N%8 = 1 ∨ N%8 = 3) →
    (∀ p : ℕ, p.Prime → p^2 ≤ N → (p%8 = 5 ∨ p%8 = 7) → ¬p ∣ N) →
    ∀ p : ℕ, p.Prime → p ∣ N → p%8 = 1 ∨ p%8 = 3

def H3 : Prop :=
  ∀ N : ℕ, 0 < N → (∀ p : ℕ, p.Prime → p ∣ N → p%8 = 1 ∨ p%8 = 3) →
    (∃ t : ZMod N, t^2 = -2) ∧ (∃ t : ZMod (2*N), t^2 = -2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro sieve cutoff roots m hm
  obtain ⟨z,N,hz,le,hN,eq,avoid⟩ := sieve m hm
  have pos : 0 < N := by omega
  obtain ⟨u,v⟩ := roots N pos (cutoff N hN avoid)
  refine ⟨z,hz,le,?_⟩
  dsimp
  rcases eq with h|h|h
  · left
    rw [h]
    exact ⟨pos,u⟩
  · left
    rw [h]
    exact ⟨by omega,v⟩
  · right
    rw [h]
    exact u

end OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
