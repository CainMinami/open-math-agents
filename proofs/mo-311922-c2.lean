import OMAStatements.S_mo_311922_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311922_c2.main := by
  intro S T _ _ π ε hπ hker n hn heven
  have hdet : ∀ A : Matrix (Fin n) (Fin n) ℂ, (-A).det = A.det := by
    intro A; rw [Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul]
  refine ⟨fun A _ => hdet A, ?_, ?_⟩
  · intro t u hu
    obtain ⟨s, hs⟩ := hπ t
    set d : Fin n → ℂ := fun i => if (i : ℕ) = 0 then u else 1
    refine ⟨s, Matrix.diagonal d, ?_, hs, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      simp only [d, Pi.star_apply]
      split_ifs
      · rw [Complex.star_def, Complex.mul_conj', hu]; simp
      · simp
    · rw [Matrix.det_diagonal]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      have h1 : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), d i = 1 := by
        intro i hi
        have : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi
        have : (i : ℕ) ≠ 0 := fun h => this (Fin.ext h)
        simp [d, this]
      rw [Finset.prod_eq_one h1, one_mul]
      simp [d]
  · intro s A hA hs hA1
    rcases (hker s).mp hs with h | h
    · exact ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hA, hA1⟩, Or.inl ⟨h, rfl⟩⟩
    · refine ⟨-A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, by rw [hdet, hA1]⟩, Or.inr ⟨h, by simp⟩⟩
      rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
      rw [star_neg, neg_mul_neg, hA]
