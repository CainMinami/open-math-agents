-- corrects: mo-439675
import Mathlib

/-!
For MathOverflow 439675, use the hypergraph of prime supports realized in [1,n].
Take any family equal to its blocker restricted to realizable supports
(the inclusion-minimal realizable sets meeting every edge).
Generate integers by containment of an edge in their prime support.
-/
namespace OMA.S_mo_439675_c2

def CoprimeFree (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd i j ≠ 1

abbrev Family := Finset (Finset ℕ)

def minima (F : Family) : Family :=
  F.filter fun a => ∀ b ∈ F, b ⊆ a → a ⊆ b

def hits (A : Family) (s : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∃ p ∈ a, p ∈ s

noncomputable def transversals (n : ℕ) (A : Family) : Family := by
  classical
  exact ((Finset.Icc 1 n).image Nat.primeFactors).filter (hits A)

def generated (n : ℕ) (A : Family) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x => ∃ a ∈ A, a ⊆ x.primeFactors

theorem main : ∀ (n : ℕ) (S : Finset ℕ),
    (S ⊆ Finset.Icc 1 n ∧ CoprimeFree S ∧
      ∀ x ∈ Finset.Icc 1 n, x ∉ S → ¬ CoprimeFree (insert x S)) ↔
    (n = 0 ∧ S = ∅) ∨ (1 ≤ n ∧ S = {1}) ∨
      ∃ A : Family, A = minima (transversals n A) ∧ S = generated n A := by
  sorry

end OMA.S_mo_439675_c2
