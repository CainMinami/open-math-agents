import OMAReductions.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

/-!
A218585, finite band 3000 < n ≤ 10^6, split at n = 500000 only because a
single certificate file for the whole band would exceed the proof size cap.
Both halves are proved in the same bundle by a kernel gcd certificate: for
each n a witness x < 512 is stored, the product of all x^2+x(n-x)+(n-x)^2
in a block of 100000 values of n is shown coprime to 6 times the product of
all numbers 6k+1 and 6k+5 up to 10^6, so each factor has no prime divisor
at most 10^6 and, being at most 10^12, is prime.
-/

namespace OMA.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1_H1_R1

/-- Lower half of the band. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 500000 → 0 < OeisA218585.a n

/-- Upper half of the band. -/
def H2 : Prop := ∀ n : ℕ, 500000 < n → n ≤ 1000000 → 0 < OeisA218585.a n

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 500000
  · exact h1 n hlo h
  · exact h2 n (by omega) hhi

end OMA.R_OeisA218585_conjecture_1_R1_H2_R1_H2_R1_H1_R1
