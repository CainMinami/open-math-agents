-- corrects: mo-466308
import Mathlib

/-!
MathOverflow 466308. We include loops and test every entry, with reversal
on zero-based indices. The result covers even orders for antisymmetry
and also determines what happens at other orders.

Use the signed subgraph counts of the complete directed graph with arcs
of A weighted -1 and all other pairs weighted +1. Each count is the
number of placements meeting A in evenly many edges minus the number
meeting it in oddly many. The criterion is a linear inequality in these
invariants. Test patterns consist of a set of cells and its reflection,
with repeated edges cancelling in the sign product.

There are also local consequences. Signed degrees are n minus twice
the usual degrees. Row reflection forces every signed indegree to vanish
in the negative case, and column reflection does the same for outdegrees.
Simultaneous reflection pairs the two degrees jointly, and the two
diagonal reflections interchange them.
-/
namespace OMA.S_mo_466308_c2
noncomputable section
variable {n : ℕ}
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Fin n → Fin n → Prop

inductive Mode where
  | transpose | rows | columns | both | antiDiagonal

def reflect (m : Mode) (x : Cell n) : Cell n :=
  match m with
  | .transpose => (x.2, x.1)
  | .rows => (x.1.rev, x.2)
  | .columns => (x.1, x.2.rev)
  | .both => (x.1.rev, x.2.rev)
  | .antiDiagonal => (x.2.rev, x.1.rev)

def relabel (A : Graph n) (e : Equiv.Perm (Fin n)) : Graph n :=
  fun i j => A (e i) (e j)

def identityHolds (A : Graph n) (m : Mode) (b : Bool) : Prop :=
  ∀ x : Cell n, A x.1 x.2 ↔
    if b then ¬ A (reflect m x).1 (reflect m x).2
    else A (reflect m x).1 (reflect m x).2

def sign (b : Bool) : ℤ := if b then -1 else 1
open Classical in
def weight (A : Graph n) (i j : Fin n) : ℤ := if A i j then -1 else 1

def correlation (A : Graph n) (S : Finset (Cell n)) (f : Cell n → Cell n) : ℤ :=
  ∑ e : Equiv.Perm (Fin n), ∏ x ∈ S,
    weight A (e x.1) (e x.2) * weight A (e (f x).1) (e (f x).2)

def score (A : Graph n) (m : Mode) (b : Bool) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Cell n)).powerset,
    sign b ^ S.card * correlation A S (reflect m)

def outD (A : Graph n) (i : Fin n) : ℤ := ∑ j, weight A i j
def inD (A : Graph n) (i : Fin n) : ℤ := ∑ j, weight A j i

def degreeLaw (A : Graph n) (m : Mode) (b : Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin n), Function.Involutive p ∧ ∀ i,
    match m with
    | .rows => outD A i = sign b * outD A (p i) ∧ inD A i = sign b * inD A i
    | .columns => outD A i = sign b * outD A i ∧ inD A i = sign b * inD A (p i)
    | .both => outD A i = sign b * outD A (p i) ∧ inD A i = sign b * inD A (p i)
    | .transpose | .antiDiagonal =>
      outD A i = sign b * inD A (p i) ∧ inD A i = sign b * outD A (p i)

theorem main : ∀ (n : ℕ) (A : Graph n) (m : Mode) (b : Bool),
    (∀ e : Equiv.Perm (Fin n), score (relabel A e) m b = score A m b) ∧
    ((∃ e : Equiv.Perm (Fin n), identityHolds (relabel A e) m b) ↔
      0 < score A m b) ∧
    (0 < score A m b → degreeLaw A m b ∧
      (b = true → ∀ x : Cell n, reflect m x ≠ x)) := by sorry

end
end OMA.S_mo_466308_c2
