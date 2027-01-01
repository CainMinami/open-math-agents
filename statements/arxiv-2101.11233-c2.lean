-- corrects: arxiv-2101.11233
import Mathlib

namespace OMA.S_arxiv_2101_11233_c2

/-!
Conjecture 3 with the edge parity obstruction removed.
Number vertices in parent-before-child order in each rooted component.
An edge lists the parent first. Distinct children ensure acyclicity since
the largest vertex of a cycle would have two parents. Every forest admits
such a numbering, and permutations give all copies, including isolates.
The symmetric labelling is summed over the strict upper triangle.
Quantifying over degree bounds D includes the exact maximum degree.
-/
def degree {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (E.filter fun e => e.1 == v || e.2 == v).length

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (c : Fin n → Fin n → ℤ),
      (∀ i j, c i j = c j i) →
      (∀ i j, i ≠ j → c i j = 1 ∨ c i j = -1) →
      (∑ i, ∑ j, if i < j then c i j else 0) = 0 →
    ∀ (E : List (Fin n × Fin n)),
      E ≠ [] → Even E.length →
      (∀ e ∈ E, e.1 < e.2) →
      (E.map Prod.snd).Nodup →
    ∀ (D : ℕ), (∀ v, degree E v ≤ D) →
      ∃ p : Equiv.Perm (Fin n),
        2 * |(E.map fun e => c (p e.1) (p e.2)).sum| ≤ (D : ℤ) - 1 := by
  sorry

end OMA.S_arxiv_2101_11233_c2
