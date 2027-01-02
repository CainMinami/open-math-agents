-- corrects: mo-312380
import Mathlib

/-!
Is the finite projective plane stable as an extremal set system?, https://mathoverflow.net/questions/312380
Credit: @pankajarm
S is a family of n subsets of Fin n, each of size k, any two different ones meeting in at most one element. The bound is
k (k - 1) ≤ n - 1; write d = n - 1 - k (k - 1) for the defect. Proved: the number of ordered pairs of different
points lying in no common member of S is exactly n d, and the number of ordered pairs of different members of S with
empty intersection is at most n d. So a small defect forces S to satisfy both axioms of a projective plane up to
few exceptional pairs, and for d = 0 any two points lie in exactly one member and any two members meet in exactly one
point. Method: double counting and Cauchy-Schwarz.
This is a partial answer: it is stability of the incidence axioms near the exact maximum. That S can be mapped
into an actual projective plane, and the range k ≥ ε k* for a fixed ε, are not covered.
-/

namespace OMA.S_mo_312380_c2

/-- The set systems of the question. -/
def IsSystem (n k : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  S.card = n ∧ (∀ A ∈ S, A.card = k) ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1

/-- Ordered pairs of different points in no common member. -/
def uncovered {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ∀ A ∈ S, ¬ (p.1 ∈ A ∧ p.2 ∈ A)

/-- Ordered pairs of different members without a common point. -/
def parallel {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ p.1 ∩ p.2 = ∅

theorem main : ∀ (n k : ℕ) (S : Finset (Finset (Fin n))), 0 < n → IsSystem n k S →
    k * (k - 1) ≤ n - 1 ∧
    (uncovered S).card = n * (n - 1 - k * (k - 1)) ∧
    (parallel S).card ≤ n * (n - 1 - k * (k - 1)) ∧
    (k * (k - 1) = n - 1 →
      (∀ x y : Fin n, x ≠ y → ∃! A, A ∈ S ∧ x ∈ A ∧ y ∈ A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃! x, x ∈ A ∧ x ∈ B) := by sorry

end OMA.S_mo_312380_c2
