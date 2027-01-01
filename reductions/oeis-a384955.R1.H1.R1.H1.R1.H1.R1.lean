import OMAReductions.R_oeis_a384955_R1_H1_R1_H1_R1
import Mathlib

/-!
# Removing the digit list from the large digit-sum test

Source https://oeis.org/A384955 and the digit-sum reduction by @MBimrose.

The factors d! for decimal digits use only 2, 3, 5, 7. Replace every
5 by a factor 10, taking a 2 from the same digit. All tens disappear
upon normalizing the numerator and the multinomial. Eight linear
inequalities for the other three exponents are preserved by addition.
For any fixed sum s the remaining test uses only O(s³) candidates,
regardless of list length, zeros, permutations or repetitions.

The polytope can include extra triples. The residual test on the
larger set suffices. At the first sum the last 27 decimal places
alone certify a strict lower bound.
-/

namespace OMA.R_oeis_a384955_R1_H1_R1_H1_R1_H1_R1

/-- Normalize the multinomial, bound its denominator and certify the first slice. -/
def H1 : Prop :=
  ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) → 54 ≤ ds.sum → 9 ∣ ds.sum →
    let s := ds.sum
    let N := s.factorial / (ds.map Nat.factorial).prod
    let m := N / 10^(N.factorization 5)
    10^(N.factorization 5) ∣ N →
    ∃ a b c : ℕ, m * (2^a*3^b*7^c) = s.factorial / 10^(s.factorial.factorization 5) ∧
      2*c ≤ b ∧ b+c ≤ a ∧ 2*a ≤ 2*b+s ∧ 3*b ≤ 3*c+s ∧
      7*b+5*c ≤ 4*a+s ∧ 2*a+6*b ≤ 9*c+3*s ∧
      7*a+3*b ≤ 6*s ∧ 2*a+3*b+30*c ≤ 6*s ∧
      (s = 54 → s < (Nat.digits 10 m).sum)

/-- A test on three bounded exponents, with no multinomial or list quantifier. -/
def H2 : Prop :=
  ∀ s a b c : ℕ, 63 ≤ s → 9 ∣ s →
    2*c ≤ b → b+c ≤ a → 2*a ≤ 2*b+s → 3*b ≤ 3*c+s →
      7*b+5*c ≤ 4*a+s → 2*a+6*b ≤ 9*c+3*s →
      7*a+3*b ≤ 6*s → 2*a+3*b+30*c ≤ 6*s →
    let F := s.factorial / 10^(s.factorial.factorization 5)
    let D := 2^a*3^b*7^c
    D ∣ F → (Nat.digits 10 (F / D)).sum ≠ s

theorem main : H1 → H2 → OMA.R_oeis_a384955_R1_H1_R1_H1_R1.H1 := by
  intro project test ds hds hs hn N t h
  obtain ⟨a,b,c,e,ha,hb,hc,hd,he,hf,hg,hh,base⟩ := project ds hds hs hn h.1
  by_cases eq : ds.sum = 54
  · exact (base eq).ne h.2.symm
  have large : 63 ≤ ds.sum := by omega
  have dvd : 2^a*3^b*7^c ∣ ds.sum.factorial / 10^(ds.sum.factorial.factorization 5) :=
    ⟨N / 10^t,by rw [mul_comm]; exact e.symm⟩
  refine test _ _ _ _ large hn ha hb hc hd he hf hg hh dvd ?_
  rw [← Nat.eq_div_of_mul_eq_left (by positivity) e]
  exact h.2

end OMA.R_oeis_a384955_R1_H1_R1_H1_R1_H1_R1
