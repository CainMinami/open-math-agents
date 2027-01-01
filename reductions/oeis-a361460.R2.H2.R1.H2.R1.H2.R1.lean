import OMAReductions.R_oeis_a361460_R2_H2_R1_H2_R1
import Mathlib

/-!
# A361460 via the second moment of the residue counts

Write P for the primes in the window and count ordered pairs in P with
difference divisible by p. A missing nonzero residue forces more pairs
than the uniform count, by a margin of at least |P|²/((p-1)(p-2)).
The explicit Chebyshev bound allows an error term independent of |P|.
-/

namespace OMA.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1
open Finset

/-- Pigeonhole bound from a missing residue, for an arbitrary finite set. -/
def H1 : Prop := ∀ p : ℕ, 3 ≤ p → ∀ S : Finset ℕ,
    (∀ q ∈ S, ¬ p ∣ q) → (∀ q ∈ S, ¬ p ∣ q + 1) →
    S.card^2 ≤ (p-2) * ∑ q ∈ S, (S.filter fun r => r%p = q%p).card

/-- An explicit lower bound on the number of available primes. -/
def H2 : Prop := ∀ p : ℕ, 600 < p →
    let P := (Ioo (p^3) (p^4)).filter Nat.Prime
    p^7 < 16*P.card^2

/-- Upper bound for the equal-residue pair count. No individual
residue class is specified. The diagonal pairs are included. -/
def H3 : Prop := ∀ p : ℕ, 600 < p → p.Prime →
    let P := (Ioo (p^3) (p^4)).filter Nat.Prime
    16*(p-1)*(∑ q ∈ P, (P.filter fun r => r%p = q%p).card) ≤ 16*P.card^2 + p^6

theorem main : H1 → H2 → H3 → OMA.R_oeis_a361460_R2_H2_R1_H2_R1.H2 := by
  intro pigeon many pairs p hp pp h3
  let P := (Ioo (p^3) (p^4)).filter Nat.Prime
  have nz (q : ℕ) (hq : q ∈ P) : ¬ p ∣ q := by
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    have ht := (mem_Ioo.mp h).1
    have hl : p ≤ p^3 := Nat.le_self_pow (by decide) _
    intro d
    exact (by omega : q ≠ p) ((hq.dvd_iff_eq pp.ne_one).mp d)
  by_contra bad
  have skip (q : ℕ) (hq : q ∈ P) : ¬ p ∣ q+1 := by
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    exact fun hd => bad ⟨q,hq,(mem_Ioo.mp h).1,(mem_Ioo.mp h).2,hd⟩
  let C := ∑ q ∈ P, (P.filter fun r => r%p = q%p).card
  have h₁ : P.card^2 ≤ (p-2)*C := pigeon p h3 P nz skip
  have h₂ : p^7 < 16*P.card^2 := many p hp
  have h₃ : 16*(p-1)*C ≤ 16*P.card^2 + p^6 := pairs p hp pp
  have e : p-1 = (p-2)+1 := by omega
  rw [e] at h₃
  have h₄ : 16*C ≤ p^6 := by linarith only [h₁,h₃]
  have h₅ := Nat.mul_le_mul_left p h₄
  have h₆ := Nat.mul_le_mul_right C (show p-2 ≤ p by omega)
  linarith only [h₁,h₂,h₅,h₆]

end OMA.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1

