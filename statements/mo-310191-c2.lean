-- corrects: mo-310191
import Mathlib

/-!
MathOverflow 310191, GA316. We take the counting interpretation suggested by
Gordon Royle's comments. Can the counts of independent partitions for every k,
even supplemented by the numbers of independent sets of each size, determine
the Tutte polynomial? The full labelled family would already reveal every edge.

The graph is given by a list of distinct increasing edges on Fin n.
Surjective proper colourings count ordered partitions into nonempty independent
sets, as in the binomial expansion in the question. Dividing by k! gives the
equivalent unordered data.
-/

namespace OMA.S_mo_310191_c2

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

def valid {n : ℕ} (E : Edges n) : Prop :=
  E.Nodup ∧ (∀ e ∈ E, e.1 < e.2) ∧
    (SimpleGraph.fromRel fun a b => (a,b) ∈ E).Connected

noncomputable def partitions {n : ℕ} (E : Edges n) (k : ℕ) : ℕ :=
  Nat.card {c : Fin n → Fin k // Function.Surjective c ∧ ∀ e ∈ E, c e.1 ≠ c e.2}

/-- Enumerate all assignments, once each, by prepending a colour. -/
def assignments (q : ℕ) : (n : ℕ) → List (Fin n → Fin q)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange q).flatMap fun a =>
      (assignments q n).map fun c => Fin.cons a c

/-- Count independent sets of size k by their characteristic functions. -/
def independentCount {n : ℕ} (E : Edges n) (k : Fin (n+1)) : ℕ :=
  ((assignments 2 n).filter fun c =>
    ((List.finRange n).countP (fun i => c i == 1) == k.val) &&
    E.all (fun e => !(c e.1 == 1 && c e.2 == 1))).length

/-- Potts form of the bivariate Tutte polynomial. For a connected graph
Z(q,v) = q v^(n-1) T(1+q/v,1+v). Values on the positive integer grid
determine the polynomial. Here q and v range over all naturals. -/
def tutteZ {n : ℕ} (E : Edges n) (q v : ℕ) : ℕ :=
  ((assignments q n).map fun c =>
    (1+v) ^ (E.countP fun e => c e.1 == c e.2)).sum

theorem main : ∀ (n : ℕ) (G H : Edges n), valid G → valid H →
    (∀ k, partitions G k = partitions H k) →
    (∀ k, independentCount G k = independentCount H k) →
    ∀ q v, tutteZ G q v = tutteZ H q v := by sorry

end OMA.S_mo_310191_c2
