-- corrects: mo-377955
import Mathlib

/-!
# Complete graph invariant based on integer programming?

The edited question at https://mathoverflow.net/questions/377955 asks whether
the quadratic objective using P A Pᵀ gives a complete invariant.

We parameterize the feasible matrices by permutations. Indeed, nonnegative
integer entries with row sum one force one unit entry per row, and column
sums one say that the selected columns form a bijection. The permutation
maps each new vertex index to its original index.

We compare graphs of the same order, including directed graphs. Symmetric
adjacency specializes this to undirected graphs. Allowing loops as well
does not affect the assertion.
-/

namespace OMA.S_mo_377955_c2

open Matrix

variable {n : ℕ}

open Classical in
noncomputable def adjMat (G : Digraph (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

def P (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

noncomputable def objective (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x : Fin n × Fin n, 2 ^ (x.1.val * n + x.2.val) *
    (P σ * adjMat G * (P σ)ᵀ) x.1 x.2

noncomputable def F (G : Digraph (Fin n)) : ℕ :=
  sInf (Set.range (objective G))

def Isomorphic (G H : Digraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)

theorem main : ∀ (n : ℕ) (G H : Digraph (Fin n)),
    F G = F H ↔ Isomorphic G H := by sorry

end OMA.S_mo_377955_c2
