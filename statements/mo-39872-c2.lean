-- corrects: mo-39872
import Mathlib

/-!
Is Dependent Choice equivalent to the statement that every PID is factorial?,
https://mathoverflow.net/questions/39872
Credit: @pankajarm
Background result: the algebraic steps of Eren Zihnekul's answer (https://mathoverflow.net/a/518471)
showing that Prime Ideal Separation implies "every PID is factorial". With S the set of products of
a unit and finitely many primes: (1) in any domain S is closed under divisors; (2) in a PID every
prime ideal disjoint from S is zero; (3) for a ∉ S the ideal (a) is disjoint from S. So a prime
ideal of a PID containing (a) and missing S forces a = 0. The set-theoretic content (ZF without choice,
DC, DC-fin, PIS, and whether the statement is equivalent to DC) cannot be expressed in Lean's
classical logic and is not covered.
-/

namespace OMA.S_mo_39872_c2

/-- Products of a unit and finitely many prime elements. -/
def S (R : Type) [CommRing R] : Set R :=
  {x | ∃ (u : Rˣ) (l : List R), (∀ p ∈ l, Prime p) ∧ x = u * l.prod}

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R],
      (∀ x y : R, x * y ∈ S R → x ∈ S R) ∧
      (∀ a : R, a ∉ S R → ∀ s ∈ S R, s ∉ Ideal.span {a}) ∧
      ([IsPrincipalIdealRing R] → ∀ P : Ideal R, P.IsPrime → (∀ s ∈ S R, s ∉ P) → P = ⊥) := by
  sorry

end OMA.S_mo_39872_c2
