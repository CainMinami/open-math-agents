import OMAStatements.S_mo_253431_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_253431_c2

/-- The realization of a negation is the face spanned by the vertices outside `A`. -/
theorem realization_neg {n : ℕ} (A : Sieve n) :
    realization (neg A) = {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧
      ∀ i, A.mem ⟨{i}, Finset.singleton_nonempty i⟩ → x i = 0} := by
  ext x
  constructor
  · rintro ⟨hx, s, hs, h⟩
    refine ⟨hx, fun i hi => h i fun his => ?_⟩
    exact hs ⟨{i}, Finset.singleton_nonempty i⟩ (Finset.singleton_subset_iff.mpr his) hi
  · rintro ⟨hx, h⟩
    have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      have h0 : ∑ i, x i = 0 :=
        Finset.sum_eq_zero fun i hi => not_not.mp (hc hi)
      have h1 : ∑ i, x i = 1 := hx.2
      rw [h0] at h1
      exact zero_ne_one h1
    refine ⟨hx, ⟨_, hne⟩, ?_, ?_⟩
    · intro t ht hA
      obtain ⟨i, hi⟩ := t.2
      have h2 := h i (A.down (Finset.singleton_subset_iff.mpr hi) hA)
      exact (Finset.mem_filter.mp (ht hi)).2 h2
    · intro i hi
      by_contra hc
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)

theorem convex_realization_neg {n : ℕ} (A : Sieve n) :
    Convex ℝ (realization (neg A)) := by
  rw [realization_neg]
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  simp [hx.2 i hi, hy.2 i hi]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_253431_c2.main := by
  intro n A
  exact ⟨OMA_Helpers.convex_realization_neg A,
    fun h => (OMA_Helpers.convex_realization_neg A).contractibleSpace h⟩
