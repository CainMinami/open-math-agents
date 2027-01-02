import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy

open Submodule

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  intro D _ _ _ B _ _ _ hfin hinj
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := D) (M := B)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn D g
  choose c hc0 hcs using fun i => show ∃ c : D, c ≠ 0 ∧ c • g i ∈ span D (g '' s) from
    if hi : i ∈ s then ⟨1, one_ne_zero, by simpa using subset_span (Set.mem_image_of_mem g hi)⟩
    else hmax i hi
  let d := ∏ i, c i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i
  have hdB : ⊤ ≤ (span D (g '' s)).comap (LinearMap.lsmul D B d) := by
    rw [← hg, span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    show d • g i ∈ span D (g '' s)
    rw [show d = e * c i by rw [mul_comm]; exact he, mul_smul]
    exact smul_mem _ _ (hcs i)
  let e := (Fintype.equivFin s).symm
  have hrange : Set.range (fun j => g (e j)) = g '' s := by
    rw [Set.image_eq_range]
    exact e.surjective.range_comp (fun x : s => g x)
  refine ⟨_, Fintype.linearCombination D fun j => g (e j), d, Fintype.card_pos_iff.mpr ?_,
    (hs.linearIndependent.comp e e.injective).fintypeLinearCombination_injective, hd, fun b => ?_⟩
  · refine Set.Nonempty.to_subtype (Set.nonempty_iff_ne_empty.mpr fun h => hd (hinj ?_))
    have h1 := hdB (mem_top (x := 1))
    simpa [h, Algebra.smul_def] using h1
  · rw [Fintype.range_linearCombination, hrange]
    exact hdB mem_top
