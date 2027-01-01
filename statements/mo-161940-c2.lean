-- corrects: mo-161940
import Mathlib

/-!
# Isometric Cayley embeddings
https://mathoverflow.net/questions/161940#comment413469_161940

For the author's clarified question, take one free abelian basis vector per
vertex and use oriented edge differences as generators. The ambient Cayley
graph permits arbitrary intermediate group elements. For a connected graph,
translation by a base vertex puts the entire image in the subgroup generated
by these differences. For disconnected graphs we allow a non-generating
connection set in the ambient group, retaining infinite distances.
-/

namespace OMA.S_mo_161940_c2

open FreeAbelianGroup

variable {V : Type} (G : SimpleGraph V)

def steps : Set (FreeAbelianGroup V) :=
  {s | ∃ x y, G.Adj x y ∧ of y - of x = s}

def cayley : SimpleGraph (FreeAbelianGroup V) where
  Adj a b := b - a ∈ steps G
  symm := by
    constructor
    rintro a b ⟨x, y, h, e⟩
    exact ⟨y, x, h.symm, by simpa using congrArg Neg.neg e⟩
  loopless := by
    constructor
    rintro a ⟨x, y, h, e⟩
    rw [sub_self] at e
    exact h.ne (of_injective (sub_eq_zero.mp e)).symm

theorem main : ∀ {W : Type} (H : SimpleGraph W),
    Function.Injective (of : W → FreeAbelianGroup W) ∧
    (∀ u v, (cayley H).Adj (of u) (of v) ↔ H.Adj u v) ∧
    (∀ u v, (cayley H).edist (of u) (of v) = H.edist u v) ∧
    (H.Connected → ∀ u v : W, of v - of u ∈ AddSubgroup.closure (steps H)) := by
  sorry

end OMA.S_mo_161940_c2
