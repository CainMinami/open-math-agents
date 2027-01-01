import OMAStatements.S_arxiv_2610_20146_c2
import Mathlib

namespace OMA.P_arxiv_2610_20146_c2

open OMA.S_arxiv_2610_20146_c2 Equiv

/-- The linear relation between the Gaudin Hamiltonians, and their equivariance. -/
theorem gaudin_relations : ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
    (∑ i, gaudin z i = 0) ∧
    (∀ (σ : Perm (Fin n)) (i : Fin n),
      MonoidAlgebra.single σ (1 : ℂ) * gaudin z i * MonoidAlgebra.single σ⁻¹ (1 : ℂ)
        = gaudin (z ∘ (⇑σ⁻¹)) (σ i)) := by
  intro n z hz
  constructor
  · have hanti : ∀ i j : Fin n,
        (z j - z i)⁻¹ • MonoidAlgebra.single (Equiv.swap j i) (1 : ℂ)
          = - ((z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ)) := by
      intro i j
      rw [Equiv.swap_comm j i, show z j - z i = -(z i - z j) by ring, inv_neg, neg_smul]
    have hcomm : (∑ i, ∑ j ∈ Finset.univ.erase i,
          (z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ))
        = ∑ j, ∑ i ∈ Finset.univ.erase j,
          (z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ) := by
      refine Finset.sum_comm' ?_
      intro x y
      simp only [Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => Ne.symm h, fun h => Ne.symm h⟩
    have key : (∑ i, gaudin z i) = - ∑ i, gaudin z i := by
      calc (∑ i, gaudin z i)
          = ∑ i, ∑ j ∈ Finset.univ.erase i,
              (z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ) := rfl
        _ = ∑ j, ∑ i ∈ Finset.univ.erase j,
              (z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ) := hcomm
        _ = ∑ i, ∑ j ∈ Finset.univ.erase i,
              (z j - z i)⁻¹ • MonoidAlgebra.single (Equiv.swap j i) (1 : ℂ) := rfl
        _ = ∑ i, ∑ j ∈ Finset.univ.erase i,
              -((z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
        _ = - ∑ i, ∑ j ∈ Finset.univ.erase i,
              (z i - z j)⁻¹ • MonoidAlgebra.single (Equiv.swap i j) (1 : ℂ) := by
            simp only [Finset.sum_neg_distrib]
        _ = - ∑ i, gaudin z i := rfl
    have h2 : (2 : ℂ) • (∑ i, gaudin z i) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [key]
      simp
    simpa using h2
  · intro σ i
    have himg : Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hk
        refine ⟨σ⁻¹ k, ?_, by simp⟩
        intro hc
        apply hk
        rw [← hc]
        simp
      · rintro ⟨j, hj, rfl⟩
        intro hc
        exact hj (σ.injective hc)
    rw [gaudin, gaudin, himg, Finset.sum_map, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_smul_comm, smul_mul_assoc, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, ← Equiv.swap_apply_apply]
    simp

end OMA.P_arxiv_2610_20146_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146_c2.main :=
  OMA.P_arxiv_2610_20146_c2.gaudin_relations
