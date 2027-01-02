import OMAReductions.R_oeis_a377142_R1_H2_R1
import Mathlib

/-!
Count separated pairs only at square indices. For each first entry
at most 2m+1 entries lie in the discarded band. A bound m to the
fourth on the ordered pairs with gap greater than m gives a leading
constant at most sqrt two. The strict slack below 3/2 permits
interpolation to all indices by monotonicity.
-/

namespace OMA.R_oeis_a377142_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ),
    S.card^2 = 2*(∑ p ∈ S, (S.filter fun q => p+m < q).card) +
      (∑ p ∈ S, (S.filter fun q => p ≤ q+m ∧ q ≤ p+m).card)

def H2 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ),
    (∑ p ∈ S, (S.filter fun q => p ≤ q+m ∧ q ≤ p+m).card) ≤ S.card*(2*m+1)

def H3 : Prop :=
  ∀ f : ℕ → ℕ, Monotone f →
    (∃ M : ℕ, ∀ m ≥ M, f (m^2)^2 ≤ 2*m^4+f (m^2)*(2*m+1)) →
    ∃ N : ℕ, ∀ n ≥ N, 2*f n ≤ 3*n

def H4 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    let S := (Icc 3 (2^(m^2))).filter fun p : ℕ => p.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v))
    (∑ p ∈ S, (S.filter fun q => p+m < q).card) ≤ m^4

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a377142_R1_H2_R1.H2 := by
  rintro count short interpolate ⟨M,bound⟩
  let P := fun p : ℕ => p.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ u < v ∧
        (2*p*u+1).Prime ∧ (2*p*v+1).Prime ∧
        ((4 ∣ u ∧ Odd v) ∨ (Odd u ∧ 4 ∣ v)) ∧
        2^p ≤ (2*p*u+1)^3 ∧
        2^(p-1) = 1+p*(u+v+2*p*u*v))
  let f := fun n : ℕ => ((Icc 3 (2^n)).filter P).card
  have inc : Monotone f := by
    intro i j h
    exact card_le_card (filter_subset_filter P
      (Icc_subset_Icc_right (Nat.pow_le_pow_right (by decide) h)))
  apply interpolate f inc
  refine ⟨M,?_⟩
  intro m hm
  let S := (Icc 3 (2^(m^2))).filter P
  change S.card^2 ≤ 2*m^4+S.card*(2*m+1)
  rw [count S m]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (bound m hm)) (short S m)

end OMA.R_oeis_a377142_R1_H2_R1_H2_R1
