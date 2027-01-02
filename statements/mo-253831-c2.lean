-- corrects: mo-253831
import Mathlib

/-!
Does there exist a linear-time algorithm to find a basis of the null space of the adjacency matrix
of a tree?, https://mathoverflow.net/questions/253831
Credit: @pankajarm
Over `ℚ`: (1) in any finite simple graph, two vertices `u, w` with the same neighbours give the
kernel vector `e_u - e_w` of support 2. (2) For the star with centre `none` and leaves
`some 0, …, some m`, the kernel is `{x | x none = 0 ∧ ∑ leaves x = 0}`, and the `m` vectors
`e_{some (i+1)} - e_{some 0}` are a basis of it (in kernel, independent, spanning), of total
support `2m`. This answers the output-size worry in the comments (aelguindy, Poloni) for stars.
Partial answer: a linear-time algorithm for general trees is not covered.
-/

namespace OMA.S_mo_253831_c2

open scoped Matrix

/-- The sparse twin vector `e_u - e_w`. -/
def twinVec {V : Type} [DecidableEq V] (u w : V) : V → ℚ :=
  Pi.single u 1 - Pi.single w 1

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V),
      (∀ v, G.Adj v u ↔ G.Adj v w) → G.adjMatrix ℚ *ᵥ twinVec u w = 0) ∧
    ∀ m : ℕ,
      let G := SimpleGraph.starGraph (none : Option (Fin (m + 1)))
      let e : Fin m → Option (Fin (m + 1)) → ℚ := fun i => twinVec (some i.succ) (some 0)
      (∀ x : Option (Fin (m + 1)) → ℚ,
        G.adjMatrix ℚ *ᵥ x = 0 ↔ x none = 0 ∧ ∑ j, x (some j) = 0) ∧
      (∀ i, G.adjMatrix ℚ *ᵥ e i = 0) ∧
      LinearIndependent ℚ e ∧
      (∀ x : Option (Fin (m + 1)) → ℚ, G.adjMatrix ℚ *ᵥ x = 0 → x = ∑ i, x (some i.succ) • e i) := by
  sorry

end OMA.S_mo_253831_c2
