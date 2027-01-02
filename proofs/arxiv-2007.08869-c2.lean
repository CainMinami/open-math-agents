import OMAStatements.S_arxiv_2007_08869_c2
import Mathlib

namespace EdgeCoverWork

open MvPolynomial

lemma X_mul_X_mem {V K : Type} [Field K] (C : Set V) (i j : V)
    (h : (X i * X j : MvPolynomial V K) ∈ Ideal.span (X '' C)) : i ∈ C ∨ j ∈ C := by
  classical
  rw [mem_ideal_span_X_image] at h
  have hXX : (X i * X j : MvPolynomial V K) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    simp [X, monomial_mul]
  have hm : (Finsupp.single i 1 + Finsupp.single j 1) ∈ (X i * X j : MvPolynomial V K).support := by
    rw [hXX, mem_support_iff, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  obtain ⟨c, hc, hne⟩ := h _ hm
  by_cases hci : i = c
  · exact Or.inl (hci ▸ hc)
  · by_cases hcj : j = c
    · exact Or.inr (hcj ▸ hc)
    · exfalso
      apply hne
      simp [hci, hcj]

lemma X_mem {V K : Type} [Field K] (D : Set V) (c : V)
    (h : (X c : MvPolynomial V K) ∈ Ideal.span (X '' D)) : c ∈ D := by
  classical
  rw [mem_ideal_span_X_image] at h
  have hm : Finsupp.single c 1 ∈ (X c : MvPolynomial V K).support := by
    rw [X, mem_support_iff, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  obtain ⟨d, hd, hne⟩ := h _ hm
  by_cases hcd : c = d
  · exact hcd ▸ hd
  · exfalso
    apply hne
    simp [hcd]

end EdgeCoverWork

open OMA.S_arxiv_2007_08869_c2 EdgeCoverWork MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869_c2.main := by
  intro V K _ G C D
  refine ⟨⟨fun h i j hij => ?_, fun h => ?_⟩, ⟨fun h c hc => ?_, fun h => ?_⟩⟩
  · apply X_mul_X_mem (K := K) C i j
    apply h
    exact Ideal.subset_span ⟨i, j, hij, rfl⟩
  · unfold edgeIdeal
    rw [Ideal.span_le]
    rintro p ⟨i, j, hij, rfl⟩
    rcases h i j hij with hi | hj
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  · apply X_mem (K := K) D c
    apply h
    exact Ideal.subset_span ⟨c, hc, rfl⟩
  · exact Ideal.span_mono (Set.image_mono h)
