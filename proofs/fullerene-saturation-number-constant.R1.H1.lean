import OMAReductions.R_fullerene_saturation_number_constant_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_fullerene_saturation_number_constant_R1.H1 := by
  refine ⟨10000, fun n G _ _ _ _ _ h => ?_⟩
  classical
  obtain ⟨M, hM⟩ := (G.edgeFinset.powerset.filter fun M : Finset (Sym2 (Fin n)) =>
    ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v, v ∈ e → v ∉ e').exists_maximal ⟨∅, by simp⟩
  obtain ⟨hs, hm⟩ := mem_filter.1 hM.prop
  rw [mem_powerset] at hs
  refine ⟨M, ⟨fun e he => by simpa using hs he, hm, fun e he => ?_⟩, ?_⟩
  · by_contra! hn
    have hM' : e ∉ M := fun h => hn e h _ e.out_fst_mem e.out_fst_mem
    refine hM' (hM.le_of_ge (mem_filter.2 ⟨mem_powerset.2 (insert_subset (by simpa using he) hs), ?_⟩)
      (subset_insert e M) (mem_insert_self e M))
    simp only [mem_insert]
    rintro a (rfl | ha) b (rfl | hb) hab v va vb
    exacts [hab rfl, hn b hb v va vb, hn a ha v vb va, hm a ha b hb hab v va vb]
  · have c : M.card ≤ 1830 := M.card_le_univ.trans (by
      rw [Sym2.card, Fintype.card_fin]
      exact Nat.choose_le_choose 2 (by omega : n + 1 ≤ 61))
    have : (M.card : ℝ) ≤ 1830 := by exact_mod_cast c
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
