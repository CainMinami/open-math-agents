-- corrects: mo-208882
import Mathlib

/-!
https://mathoverflow.net/questions/208882 asks, in particular, for other
evaluations admitting efficient determinant formulas. We give the entire
hyperbola (x-1)(y-1)=1 and the isolated point (0,-1).
An undirected multigraph is given by the two endpoints of each labelled
edge. Their order is immaterial over the binary field. The binary incidence
rank is the graphic matroid rank. Both matrices have at most 2|E|+|V|
rows and use only incidence rank, vertex parities and scalar parameters.
-/
namespace OMA.S_mo_208882_c2
noncomputable section
open Matrix Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def connected (a b : E → V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen
    (fun i j => ∃ e, (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)) u v

def col (a b : E → V) (e : E) : V → ZMod 2 :=
  Pi.single (a e) 1 + Pi.single (b e) 1

def rk (a b : E → V) (s : Finset E) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (col a b '' (s : Set E)))

def tutte {R : Type} [CommRing R] (a b : E → V) (x y : R) : R :=
  ∑ s : Finset E, (x - 1) ^ (rk a b univ - rk a b s) *
    (y - 1) ^ (s.card - rk a b s)

def pencil {R : Type} [CommRing R] (a b : E → V) (x y : R) :
    Matrix (Fin (rk a b univ) ⊕ E) (Fin (rk a b univ) ⊕ E) R :=
  diagonal (Sum.elim (fun _ => x - 1) (fun _ => y))

def parityMatrix (a b : E → V) :
    Matrix ((Fin (rk a b univ) ⊕ E) ⊕ V) ((Fin (rk a b univ) ⊕ E) ⊕ V) ℤ :=
  diagonal (Sum.elim (fun _ => -1)
    (fun v => if (∑ e, col a b e) v = 0 then 1 else 0))

theorem main : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (a b : E → V), connected a b →
    (∀ {R : Type} [CommRing R] (x y : R), (x - 1) * (y - 1) = 1 →
      (pencil a b x y).det = tutte a b x y) ∧
    (parityMatrix a b).det = tutte a b (0 : ℤ) (-1) := by
  sorry
end
end OMA.S_mo_208882_c2
