import OMAStatements.S_arxiv_2407_02179_c2
import Mathlib

/-
Route: at a vertex `v` of color `c`, the neighbours get pairwise distinct differences `|f u - c|`
(the edge coloring is proper at `v`), and these lie in the set of differences between `c` and the
other colors in `{1, ..., 4}`, which has 3 elements for `c ∈ {1, 4}` and 2 for `c ∈ {2, 3}`.
-/

namespace K2_arxiv_2407_02179

open OMA.S_arxiv_2407_02179_c2

/-- Possible differences from color `c`. -/
def diffs (c : ℕ) : Finset ℤ := (Finset.Icc 1 4 \ {c}).image (fun x : ℕ => |(x : ℤ) - c|)

lemma diffs_card (c : ℕ) (h1 : 1 ≤ c) (h4 : c ≤ 4) :
    (diffs c).card ≤ 3 ∧ (c = 2 ∨ c = 3 → (diffs c).card ≤ 2) := by
  interval_cases c <;> decide

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma injOn_f {f : V → ℕ} (hf : IsGracefulColoring G 4 f) (v : V) :
    Set.InjOn f (G.neighborFinset v : Set V) := by
  intro u hu w hw h
  by_contra hne
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_coe] at hu hw
  exact hf.2.2 u v w hu.symm hw hne (by rw [h])

lemma deg_le {f : V → ℕ} (hf : IsGracefulColoring G 4 f) (v : V) :
    G.degree v ≤ (diffs (f v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (fun u => |(f u : ℤ) - f v|)
  · intro u hu
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
    simp only [diffs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨f u, ⟨hf.1 u, hf.2.1 u v hu.symm⟩, rfl⟩
  · intro u hu w hw h
    by_contra hne
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu hw
    exact hf.2.2 u v w hu.symm hw hne h

lemma local_part {f : V → ℕ} (hf : IsGracefulColoring G 4 f) (v : V) :
    G.degree v ≤ 3 ∧
        (G.degree v = 3 → (f v = 1 ∨ f v = 4) ∧
          (G.neighborFinset v).image f = Finset.Icc 1 4 \ {f v}) := by
  have hd := deg_le hf v
  have hc := diffs_card (f v) (hf.1 v).1 (hf.1 v).2
  refine ⟨hd.trans hc.1, fun h3 => ⟨?_, ?_⟩⟩
  · have h1 := (hf.1 v).1; have h4 := (hf.1 v).2
    by_contra hne
    have := hc.2 (by omega)
    omega
  · have hsub : (G.neighborFinset v).image f ⊆ Finset.Icc 1 4 \ {f v} := by
      intro x hx
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨hf.1 u, hf.2.1 u v hu.symm⟩
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn (injOn_f hf v), SimpleGraph.card_neighborFinset_eq_degree, h3,
      Finset.card_sdiff_of_subset (by simpa using (hf.1 v))]
    simp

end K2_arxiv_2407_02179

open OMA.S_arxiv_2407_02179_c2 K2_arxiv_2407_02179 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02179_c2.main := by
  refine ⟨fun V _ _ G _ f hf v => local_part hf v, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top]
      decide +revert
    have h0 := ((local_part hf 0).2 (hdeg 0)).1
    have h1 := ((local_part hf 1).2 (hdeg 1)).1
    have h2 := ((local_part hf 2).2 (hdeg 2)).1
    have a01 := hf.2.1 0 1 (by decide)
    have a02 := hf.2.1 0 2 (by decide)
    have a12 := hf.2.1 1 2 (by decide)
    omega
  · refine ⟨by decide, by decide, by decide⟩
