import OMAReductions.R_oeis_a007497_R1_H3_R2_H2_R1
import Mathlib

/-!
The identity x²+3y² = (x-y)²+(x-y)(2y)+(2y)² converts the form
to one for which all primes q congruent to 2 modulo 3, including 2,
have even valuation. H2 computes the valuations of the next term by
adding those of geometric sums in the current term. H3 asks only for
a second odd valuation when the first has the indicated residue.
-/

namespace OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1

open OMA.S_oeis_a007497 ArithmeticFunction

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 = 2 → ∀ m : ℕ, ∀ x y : ℤ,
    (m : ℤ) = x^2 + x*y + y^2 → Even (m.factorization q)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a (n+1) ∧ ∀ q : ℕ, (a (n+1)).factorization q =
    ∑ r ∈ (a n).primeFactors,
      (∑ j ∈ Finset.range ((a n).factorization r + 1), r^j).factorization q

def H3 : Prop :=
  ∀ n : ℕ, 557 ≤ n → 9 ∣ a (n+1) →
    let v := fun q : ℕ => ∑ r ∈ (a n).primeFactors,
      (∑ j ∈ Finset.range ((a n).factorization r + 1), r^j).factorization q
    ∀ p : ℕ, p.Prime → (p % 9 = 2 ∨ p % 9 = 5) → Odd (v p) →
      ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ≠ p ∧ Odd (v q)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007497_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 i hi p hp hr x y he
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  obtain ⟨hpos, hv⟩ := h2 n (by omega)
  let m := (x^2 + 3*y^2).toNat
  have hm : (m : ℤ) = x^2 + 3*y^2 := Int.toNat_of_nonneg (by positivity)
  have hn : (m : ℤ) = (x-y)^2 + (x-y)*(2*y) + (2*y)^2 := by rw [hm]; ring
  have ha : a (n+1) = 9*p*m := by rw [← hm] at he; exact_mod_cast he
  have hm0 : m ≠ 0 := by intro h; simp [ha, h] at hpos
  have hf (q : ℕ) (hq : q.Prime) (hqr : q % 3 = 2) :
      (a (n+1)).factorization q = p.factorization q + m.factorization q := by
    have hq9 : ¬ q ∣ 9 := by
      intro hd
      have hq3 := hq.dvd_of_dvd_pow (show q ∣ 3^2 from hd)
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      omega
    rw [ha, Nat.factorization_mul (by have := hp.pos; positivity) hm0,
      Nat.factorization_mul (by decide : (9 : ℕ) ≠ 0) hp.ne_zero, Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq9, zero_add]
  have hr3 : p % 3 = 2 := by omega
  have h9 : 9 ∣ a (n+1) := by rw [ha, mul_assoc]; exact dvd_mul_right _ _
  have hodd : Odd ((a (n+1)).factorization p) := by
    obtain ⟨k, hk⟩ := h1 p hp hr3 m _ _ hn
    rw [hf p hp hr3, hp.factorization_self]
    exact ⟨k, by omega⟩
  rw [hv] at hodd
  obtain ⟨q, hq, hqr, hne, ho⟩ := h3 n (by omega) h9 p hp hr hodd
  have hnp : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have ho' : Odd ((a (n+1)).factorization q) := by rw [hv]; exact ho
  rw [hf q hq hqr, Nat.factorization_eq_zero_of_not_dvd hnp, zero_add] at ho'
  exact (Nat.not_even_iff_odd.mpr ho') (h1 q hq hqr m _ _ hn)

end OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1
