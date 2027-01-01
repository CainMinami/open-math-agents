import OMAStatements.S_mo_393556_c2
import Mathlib

open OMA.S_mo_393556_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_393556_c2.main := by
  constructor
  · have hset : Complex.exp ⁻¹' D = H := by
      ext z
      simp only [Set.mem_preimage, D, H, Set.mem_ofPred_eq, Complex.norm_exp]
      exact ⟨fun h => Real.exp_le_one_iff.1 h.2, fun h => ⟨Complex.exp_ne_zero _, Real.exp_le_one_iff.2 h⟩⟩
    have h1 : IsCoveringMapOn (D.restrictPreimage Complex.exp) (Subtype.val ⁻¹' ({0}ᶜ : Set ℂ)) :=
      Complex.isCoveringMapOn_exp.restrictPreimage D
    have huniv : (Subtype.val ⁻¹' ({0}ᶜ : Set ℂ) : Set D) = Set.univ := by
      ext w; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact w.2.1
    rw [huniv, ← isCoveringMap_iff_isCoveringMapOn_univ] at h1
    have h2 := h1.comp_homeomorph (Homeomorph.setCongr hset.symm)
    convert h2 using 1
    funext z
    rfl
  · have : ContractibleSpace H := (convex_halfSpace_re_le 0).contractibleSpace ⟨0, by simp⟩
    infer_instance
