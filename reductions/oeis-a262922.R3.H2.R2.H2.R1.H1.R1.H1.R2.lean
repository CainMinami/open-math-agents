import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Returns to coprimality at distance four

H1 obtains arbitrarily late changes from a division to an addition
four steps later, without using the periodicity assumption. Indeed,
if there were no more such changes, additions in either even class
would have bounded output and would eventually stop. Once all even
steps divide, a sufficiently late division in an odd class forces a
coprime step farther along that class at a prime modulus.

H2 asks for growth on some of these returns. This is a sufficient
local pattern criterion. It involves neither periodicity of the
comparison word nor the split into odd and even indices.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1_H1_R2

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u N : ℕ, 0 < u →
    (∀ k ≥ N, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 ∨
      sequence R u (2*k+5) ≤ sequence R u (2*k+1)) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2*k+1)).gcd (2*k+3)) →
    ∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+4)).gcd (n+6) = 1

def H2 : Prop :=
  ∀ R u : ℕ, 4 ≤ R → 0 < u →
    (∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+4)).gcd (n+6) = 1) →
    ∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+4)).gcd (n+6) = 1 ∧ sequence R u (n+5) < sequence R u (n+9)

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro returns growth R u N hR hu hper heven hodd
  obtain ⟨n,hn,hd,ha,hlt⟩ := growth R u hR hu (returns R u N hu heven hodd) N
  have hb := (hper n hn).mpr (Or.inl hd)
  exact hlt.not_ge (hb.resolve_left (not_not.mpr ha))

end OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1_H1_R2

