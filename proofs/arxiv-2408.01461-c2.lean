import OMAStatements.S_arxiv_2408_01461_c2
import Mathlib

namespace W04b

open Filter Topology

/-- Each coordinate of `e` is eventually constant along a clopen-CIP ultrafilter. -/
lemma coord_const {X J : Type} [TopologicalSpace X] (e : X → (J → ℕ)) (he : Continuous e)
    (u : Ultrafilter X)
    (hcip : ∀ C : ℕ → Set X, (∀ n, IsClopen (C n) ∧ C n ∈ u) → (⋂ n, C n).Nonempty)
    (j : J) : ∃ n : ℕ, {x | e x j = n} ∈ u := by
  by_contra hno
  push_neg at hno
  have hcl : ∀ n : ℕ, IsClopen {x | e x j ≠ n} := by
    intro n
    have hc : Continuous fun x => e x j := (continuous_apply j).comp he
    exact (isClopen_discrete ({n}ᶜ : Set ℕ)).preimage hc
  have hmem : ∀ n : ℕ, {x | e x j ≠ n} ∈ u := by
    intro n
    have := Ultrafilter.compl_mem_iff_notMem.mpr (hno n)
    simpa [Set.compl_setOf] using this
  obtain ⟨x, hx⟩ := hcip (fun n => {x | e x j ≠ n}) (fun n => ⟨hcl n, hmem n⟩)
  have := Set.mem_iInter.mp hx (e x j)
  exact this rfl

end W04b

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461_c2.main := by
  intro X J _ e he u hcip
  have hc := he.continuous
  choose y hy using W04b.coord_const e hc u hcip
  -- the image ultrafilter converges to y
  have ht : Filter.Tendsto e (u : Filter X) (nhds y) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [nhds_discrete, Filter.tendsto_pure]
    exact hy j
  -- y lies in the closed range of e
  have hyr : y ∈ Set.range e :=
    he.isClosed_range.mem_of_tendsto ht (Filter.Eventually.of_forall fun x => ⟨x, rfl⟩)
  obtain ⟨x, rfl⟩ := hyr
  -- so u converges to x, since e is an embedding
  have hux : (u : Filter X) ≤ nhds x := by
    have := (he.isInducing.tendsto_nhds_iff (f := id)).mpr (by simpa using ht)
    exact this
  refine ⟨x, fun C hC hCu => ?_⟩
  by_contra hxC
  have hopen : Cᶜ ∈ nhds x := hC.isClosed.isOpen_compl.mem_nhds hxC
  have h1 : Cᶜ ∈ u := hux hopen
  exact (Ultrafilter.compl_mem_iff_notMem.mp h1) hCu
