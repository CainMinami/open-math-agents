import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1
import Mathlib

/-!
Each prime congruent to one modulo three in the square block gives
exactly one factor of three. Cancel them all. The original hypotheses
allow three in t, so both counts one and three must be retained.
Divisor pairing also restricts the allowed core exponents.
-/

namespace OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ t : ℕ, Squarefree t →
    let c := (t.primeFactors.filter fun q => q%3=1).card
    let W := (∏ q ∈ t.primeFactors, (q^2+q+1)/(if q%3=1 then 3 else 1))
    sigma 1 (t^2) = 3^c*W ∧ ¬3 ∣ W

def H2 : Prop :=
  ∀ A B h t c : ℕ, ¬3 ∣ A → ¬3 ∣ B → h%6=1 → Squarefree t →
    A*(3^c*B) = 6*h*t^2 →
    (c=1 ∧ ¬3 ∣ t ∧ A*B=2*h*t^2) ∨
    (c=3 ∧ 3 ∣ t ∧ A*B=2*h*(t/3)^2)

def H3 : Prop :=
  ∀ h : ℕ, 0 < h → h%6=1 → (∀ p ∈ h.primeFactors, h.factorization p ≠ 2) →
    ¬3 ∣ sigma 1 h → ∀ p ∈ h.primeFactors,
    (p%3=1 ∧ h.factorization p%3 ≠ 2) ∨
    (p%3=2 ∧ Even (h.factorization p) ∧ 4 ≤ h.factorization p)

def H4 : Prop :=
  ∀ k : ℕ, 2696 ≤ k → ∀ h : ℕ, 0 < h → h%6=1 →
    h ≤ (6*k+1)^(2^(2*k)) →
    (∀ p ∈ h.primeFactors,
    (p%3=1 ∧ h.factorization p%3 ≠ 2) ∨
    (p%3=2 ∧ Even (h.factorization p) ∧ 4 ≤ h.factorization p)) →
    let f := fun x : ℕ => ∏ p ∈ ((sigma 1 h*sigma 1 (x^2)) /
      Nat.gcd (sigma 1 h*sigma 1 (x^2)) (6*h)).primeFactors, p
    let t := f (f 1)
    let W := (∏ q ∈ t.primeFactors, (q^2+q+1)/(if q%3=1 then 3 else 1))
    let c := (t.primeFactors.filter fun q => q%3=1).card
    Squarefree t → h.Coprime t → (h*t^2).primeFactors.card = k →
    (c=1 → ¬3 ∣ t → sigma 1 h*W ≠ 2*h*t^2) ∧
    (c=3 → 3 ∣ t → sigma 1 h*W ≠ 2*h*(t/3)^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a351458_R1_H2_R1_H1_R1.H2 := by
  intro blocks count restrict test k hk h hh hr size core no f t ht hc _div rank eq
  obtain ⟨prod,nd⟩ := blocks t ht
  rw [prod] at eq
  have localP := restrict h hh hr core no
  obtain ⟨one,three⟩ := test k hk h hh hr size localP ht hc rank
  rcases count _ _ _ t _ no nd hr ht eq with ⟨c,nt,e⟩ | ⟨c,dt,e⟩
  · exact one c nt e
  · exact three c dt e

end OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1
