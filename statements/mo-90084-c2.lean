-- corrects: mo-90084
import Mathlib

/-!
# A paired-row Hall criterion for MathOverflow 90084

Choose any involution p on the rows, for example Fin.rev (at most one
singleton). In each column partition its symbols into unordered pairs,
one per two-row orbit, and singletons for fixed rows. B is indexed twice
on a two-row orbit, with the same block at both indices.

Each required symbol must occur in the orbit's blocks, twice in distinct
columns if both rows need it. For each row, every set of columns must
jointly offer at least as many distinct symbols from that row's set.
These tests suffice without specifying any orientation of any pair.
For a fixed partition the latter tests are bipartite matching tests,
independent across orbits. The search over partitions can be exponential.
-/

namespace OMA.S_mo_90084_c2

open Finset

variable {A : Type} [DecidableEq A] {n : ℕ}

def PairedHall (R C : Fin n → Finset A) (p : Fin n → Fin n) : Prop :=
  ∃ B : Fin n → Fin n → Finset A,
    (∀ i j, B (p i) j = B i j) ∧
    (∀ i j, B i j ⊆ C j) ∧
    (∀ i j, (B i j).card = if p i = i then 1 else 2) ∧
    (∀ i k j, k ≠ i → k ≠ p i → Disjoint (B i j) (B k j)) ∧
    (∀ i, ∀ x ∈ R i, ∃ j, x ∈ B i j ∧
      (p i ≠ i → x ∈ R (p i) → ∃ k, k ≠ j ∧ x ∈ B i k)) ∧
    (∀ i (S : Finset (Fin n)), S.card ≤ (S.biUnion fun j => B i j ∩ R i).card)

theorem main : ∀ (A : Type) [DecidableEq A] (n : ℕ) (R C : Fin n → Finset A),
    (∀ i, (R i).card = n) → (∀ j, (C j).card = n) →
    ∀ p : Fin n → Fin n, Function.Involutive p →
    ((∃ M : Fin n → Fin n → A,
      (∀ i, univ.image (M i) = R i) ∧
      (∀ j, (univ.image fun i => M i j) = C j)) ↔ PairedHall R C p) := by
  sorry

end OMA.S_mo_90084_c2
