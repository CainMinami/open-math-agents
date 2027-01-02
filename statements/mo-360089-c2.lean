-- corrects: mo-360089
import Mathlib

/-!
Cutting up the Bring surface into six pairs of pants, https://mathoverflow.net/questions/360089
Credit: @pankajarm

Partial answer, on the combinatorial side only. A pants decomposition of a genus 4 surface has 6 pairs of pants and 9 cuffs, and its
sewing graph (pants = vertices, cuffs = edges) is 3-regular. `main` proves: (1) a finite group whose order divides 240 (the
Bring sextic has 120 automorphisms, 240 isometries with the orientation-reversing ones) never acts transitively on 9 cuffs;
(2) a 3-regular simple graph on 6 vertices is isomorphic to exactly one of K₃,₃ and the triangular prism, the two graphs
found in the decompositions of Lyle Ramshaw's question and answer. Sewing graphs with loops or double edges, and the
cuff lengths and twists, are not treated, and it is not decided which decomposition is the most symmetric.
-/

namespace OMA.S_mo_360089_c2

/-- The edge graph of a triangular prism: the box product of a triangle and an edge. -/
abbrev prism : SimpleGraph (Fin 3 × Bool) := (⊤ : SimpleGraph (Fin 3)).boxProd (⊤ : SimpleGraph Bool)

/-- The complete bipartite graph `K₃,₃`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

theorem main :
    (∀ (G : Type) [Group G] [Finite G] (C : Type) [MulAction G C],
      Nat.card G ∣ 240 → Nat.card C = 9 → ¬ MulAction.IsPretransitive G C) ∧
    (∀ (V : Type) [Fintype V] (S : SimpleGraph V) [DecidableRel S.Adj],
      Fintype.card V = 6 → S.IsRegularOfDegree 3 →
        (Nonempty (S ≃g K33) ∨ Nonempty (S ≃g prism)) ∧
        ¬ (Nonempty (S ≃g K33) ∧ Nonempty (S ≃g prism))) := by sorry

end OMA.S_mo_360089_c2
