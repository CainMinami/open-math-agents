import OMAReductions.R_oeis_a358312_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

open SimpleGraph

/-- An induced copy of a connected graph which is closed under adjacency
is an entire component: walk induction from the image of a base vertex
shows every vertex of that component lies in the image, giving the
graph isomorphism. -/
theorem OMA.solution : OMA.R_oeis_a358312_R1.H2 := by
  intro V G n H hconn f hf hiff hclosed
  obtain ⟨i0⟩ := hconn.nonempty
  -- every vertex reachable from the image is in the image
  have hreach_image : ∀ {u v : V}, G.Walk u v → (∃ i, f i = u) → ∃ j, f j = v := by
    intro u v w
    induction w with
    | nil => intro h; exact h
    | cons hadj w ih =>
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hclosed i _ (hi ▸ hadj)
      exact ih ⟨j, hj⟩
  have hmem : ∀ i, f i ∈ (G.connectedComponentMk (f i0)).supp := by
    intro i
    have hreach : G.Reachable (f i0) (f i) := by
      obtain ⟨w⟩ := hconn.preconnected i0 i
      exact ⟨w.map ⟨f, fun {a b} hab => (hiff a b).mp hab⟩⟩
    show G.connectedComponentMk (f i) = G.connectedComponentMk (f i0)
    exact ConnectedComponent.sound hreach.symm
  have hex : ∀ x : (G.connectedComponentMk (f i0)).supp, ∃ j, f j = x.val := by
    intro x
    have hreach : G.Reachable (f i0) x.val :=
      ConnectedComponent.reachable_of_mem_supp _ ConnectedComponent.connectedComponentMk_mem x.2
    obtain ⟨w⟩ := hreach
    exact hreach_image w ⟨i0, rfl⟩
  refine ⟨f i0, ⟨{
    toEquiv := {
      toFun := fun i => ⟨f i, hmem i⟩
      invFun := fun x => Classical.choose (hex x)
      left_inv := fun i => hf (Classical.choose_spec (hex ⟨f i, hmem i⟩))
      right_inv := fun x => Subtype.ext (Classical.choose_spec (hex x))
    }
    map_rel_iff' := fun {i j} => by
      change (G.connectedComponentMk (f i0)).toSimpleGraph.Adj ⟨f i, hmem i⟩ ⟨f j, hmem j⟩ ↔ H.Adj i j
      rw [ConnectedComponent.toSimpleGraph_adj]
      exact (hiff i j).symm
  }⟩⟩
