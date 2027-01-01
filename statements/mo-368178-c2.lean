-- corrects: mo-368178
import Mathlib

/-!
# Degree sequences after vertex removals

https://mathoverflow.net/questions/368178

The post asks for references and describes a search for a maximum profile.
We test the proposed strategy under arbitrary tie breaking, retaining the
parent's weaker guarantee of maximality. A strictly dominated greedy outcome
also fails to be a maximum.
-/

namespace OMA.S_mo_368178_c2

/-- Immediately before deletion at step i, every candidate is evaluated
in the same induced graph, including the vertex about to be removed. -/
def remainingDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => i ≤ k ∧ G.Adj (order j) (order k))).card

def greedy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    remainingDegree G order i j ≤ remainingDegree G order i i

def profile {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  remainingDegree G order i i

/-- Compare sums of the k largest entries for every k. The totals agree
for profiles of the same graph since each edge is counted exactly once. -/
def majorizes {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∀ s : Finset (Fin n), ∃ t : Finset (Fin n),
    t.card = s.card ∧ (∑ i ∈ s, b i) ≤ ∑ i ∈ t, a i

/-- Must every maximum-degree-first ordering yield a maximal profile? -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (order : Equiv.Perm (Fin n)), greedy G order →
      ∀ other : Equiv.Perm (Fin n),
        majorizes (profile G other) (profile G order) →
        majorizes (profile G order) (profile G other) := by
  sorry

end OMA.S_mo_368178_c2
