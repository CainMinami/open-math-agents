-- corrects: arxiv-2605.16542
import Mathlib

/-!
Folkman number F_e(3,3;H) for H the complement of P_2 ∪ P_3, https://arxiv.org/abs/2605.16542
Credit: @pankajarm
This is a partial answer: no H-free graph on at most 6 vertices satisfies G → (3,3)^e, so if
F_e(3,3;H) exists it is at least 7. Whether any H-free graph arrows (3,3)^e is not covered.
H is the 5-vertex graph with edges ac, ad, ae, bc, bd, be, ce (a..e = 0..4); H-free means no
injective map of its vertices carrying H-edges to G-edges (subgraph copies, the usual Folkman
convention). Edge 2-colourings are maps Sym2 V → Bool. The argument is the classical one behind
R(3,3) = 6 (Greenwood and Gleason): K_5 and K_6 minus one edge have 2-colourings with no
monochromatic triangle, and a graph on 6 vertices with no missing edge contains H.
-/

namespace OMA.S_arxiv_2605_16542_c2

/-- The graph H: complement of the disjoint union of an edge 01 and a path 234. -/
def H : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j =>
    (i, j) ∈ [((0 : Fin 5), (2 : Fin 5)), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4)]

/-- `G` contains no (not necessarily induced) copy of `H`. -/
def HFree {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i j, H.Adj i j → G.Adj (f i) (f j)

/-- Every 2-colouring of the edges of `G` has a monochromatic triangle: G → (3,3)^e. -/
def Arrows33 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ c : Sym2 V → Bool, ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)

theorem main :
    (∀ n : ℕ, n ≤ 5 → ∀ G : SimpleGraph (Fin n), ¬ Arrows33 G) ∧
    (∀ G : SimpleGraph (Fin 6), HFree G → ¬ Arrows33 G) := by
  sorry

end OMA.S_arxiv_2605_16542_c2
