-- corrects: mo-304561
import Mathlib

/-! Source: https://mathoverflow.net/questions/304561 -/

open Finset

namespace OMA.S_mo_304561_c2

/-- Counts the negative, zero, and positive eigenvalues of the adjacency matrix. -/
noncomputable def inertia {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fin 3 → ℕ := by
  classical
  let e := (G.isHermitian_adjMatrix ℝ).eigenvalues
  exact fun k => (univ.filter fun j =>
    if k = 0 then e j < 0 else if k = 1 then e j = 0 else 0 < e j).card

/-- Subgraphs carry their own vertex sets, including isolated vertices. -/
noncomputable def subInertia {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) : Fin 3 → ℕ := by
  letI := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq _
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  exact inertia H.coe


variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def total (F : Finset G.Subgraph) (k : Fin 3) : ℕ :=
  ∑ H ∈ F, subInertia H k

open Classical in
/-- Process candidates once, branching on omission or inclusion. Inclusion
requires fresh vertices and enough remaining budget in all three coordinates. -/
noncomputable def pack (b : Fin 3 → ℕ) :
    List G.Subgraph → Finset (Finset G.Subgraph)
  | [] => {∅}
  | H :: L =>
    let P := pack b L
    P ∪ (P.filter fun F =>
      (∀ K ∈ F, Disjoint H.verts K.verts) ∧
      ∀ k, subInertia H k + total F k ≤ b k).image (insert H)

open Classical in
noncomputable def solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : List G.Subgraph) : Finset (Finset G.Subgraph) :=
  (pack (inertia G) L).filter fun F => ∀ k, total F k = inertia G k

/-- A complete candidate list exists, and any ordering gives exactly all
inertial decompositions. The search uses exact spectral counts as input. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∃ L : List G.Subgraph, L.Nodup ∧ ∀ H, H ∈ L ↔ H ≠ ⊤) ∧
      ∀ L : List G.Subgraph, L.Nodup → (∀ H, H ∈ L ↔ H ≠ ⊤) →
      ∀ F : Finset G.Subgraph, F ∈ solve G L ↔
        (F : Set G.Subgraph).PairwiseDisjoint (fun H => H.verts) ∧
        (∀ H ∈ F, H ≠ ⊤) ∧ (∀ k, inertia G k = ∑ H ∈ F, subInertia H k) := by sorry

end OMA.S_mo_304561_c2
