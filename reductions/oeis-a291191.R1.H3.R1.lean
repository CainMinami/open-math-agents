import OMAReductions.R_oeis_a291191_R1
import Mathlib

/-!
# A two-square test for the exponents

For a pair of nonnegative integers with sum a and absolute difference u,
twice the sum of their squares is a²+u². Hence chosen exponents a and b
leave the residual r = 2n − a² − b². H1 uses the sum of two squares
theorem to represent r and uses parity to orient its two components.
The endpoint tests ensure neither component exceeds its prescribed sum.
H2 reconstructs nonnegative coordinates by halving.

H3 is a sufficient test involving just the choice of exponents. It
requires every oriented representation of the residual to fit. The
endpoint tests for a given c are empty whenever r is below (c+2)²
after restricting to the parity of c.
-/

namespace OMA.R_oeis_a291191_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ a b r : ℕ, Odd (a+b) → Odd r →
    (∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)) →
    (∀ c ∈ ({a,b} : Finset ℕ), ∀ j ∈ Ioc c r.sqrt, j%2=c%2 → ¬ IsSquare (r-j^2)) →
    ∃ u v : ℕ, r = u^2+v^2 ∧ u ≤ a ∧ v ≤ b ∧ u%2=a%2 ∧ v%2=b%2

def H2 : Prop :=
  ∀ n a b r u v : ℕ, 2*n = a^2+b^2+r → r=u^2+v^2 →
    u ≤ a → v ≤ b → u%2=a%2 → v%2=b%2 →
    ∃ x y z w : ℕ, n=x^2+y^2+z^2+w^2 ∧ x+y=a ∧ z+w=b

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ∃ a b r : ℕ, 2*n = a^2+b^2+r ∧ (2^a+3^b).Prime ∧ Odd (a+b) ∧ Odd r ∧
      (∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)) ∧
      ∀ c ∈ ({a,b} : Finset ℕ), ∀ j ∈ Ioc c r.sqrt, j%2=c%2 → ¬ IsSquare (r-j^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a291191_R1.H3 := by
  intro fit realize choose n hn ho
  obtain ⟨a,b,r,he,hp,hab,hr,hf,hj⟩ := choose n hn ho
  obtain ⟨u,v,hq,hu,hv,ha,hb⟩ := fit a b r hab hr hf hj
  obtain ⟨x,y,z,w,hxy,h1,h2⟩ := realize n a b r u v he hq hu hv ha hb
  exact ⟨x,y,z,w,hxy,by rwa [h1,h2]⟩

end OMA.R_oeis_a291191_R1_H3_R1

