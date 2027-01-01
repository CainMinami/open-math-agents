-- corrects: mo-152585
import Mathlib

/-!
For https://mathoverflow.net/questions/152585, enumerate positive indices as
compact names for the polynomials. The search budget counts factorization
queries in terms of the requested degree (the dense output scale).
It is not a bit complexity bound in the binary length of the degree.
-/

namespace OMA.S_mo_152585_c2

def candidates (d : ℕ) : List ℕ :=
  List.range' 1 (d * (Nat.log 2 (2 * d) + 1))

def degreeFromFactors (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)

def indices (d : ℕ) : List ℕ :=
  (candidates d).filter fun n => degreeFromFactors n == d

noncomputable def polynomials (d : ℕ) : List (Polynomial ℤ) :=
  (indices d).map fun n => Polynomial.cyclotomic n ℤ

theorem main : ∀ d : ℕ,
    (candidates d).length = d * (Nat.log 2 (2 * d) + 1) ∧
    (indices d).Nodup ∧
    (∀ n : ℕ, n ∈ indices d ↔ 0 < n ∧ (Polynomial.cyclotomic n ℤ).natDegree = d) ∧
    (∀ P : Polynomial ℤ, P ∈ polynomials d ↔
      P.natDegree = d ∧ ∃ n : ℕ, 0 < n ∧ P = Polynomial.cyclotomic n ℤ) := by
  sorry

end OMA.S_mo_152585_c2
