import OMAStatements.S_arxiv_1806_00457_c2
import Mathlib

namespace OMA.P_arxiv_1806_00457_c2

open OMA.S_arxiv_1806_00457_c2

lemma symm_ideal (n a b : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) :
    inIdeal a b (e ∘ σ) ↔ inIdeal a b e := by
  constructor
  · rintro (⟨i, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨σ i, h⟩
    · exact Or.inr ⟨σ i, σ j, σ.injective.ne hij, hi, hj⟩
  · rintro (⟨i, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨σ.symm i, by simpa using h⟩
    · exact Or.inr ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using hi,
        by simpa using hj⟩

lemma witness (n a b : ℕ) (hb : 1 ≤ b) (hab : b < a) :
    (a - 1) + n * (b - 1) ∈ standardDegrees (n + 1) a b := by
  refine ⟨fun i => if i = 0 then a - 1 else b - 1, ?_, ?_⟩
  · rintro (⟨i, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp only at h
      split_ifs at h <;> omega
    · simp only at hi hj
      by_cases h0 : i = 0
      · have hj0 : j ≠ 0 := fun h => hij (h0.trans h.symm)
        simp only [hj0, if_false] at hj
        omega
      · simp only [h0, if_false] at hi
        omega
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]

lemma upper (n a b : ℕ) (hb : 1 ≤ b) (hab : b < a) (e : Fin (n + 1) → ℕ)
    (he : ¬ inIdeal a b e) : ∑ i, e i ≤ (a - 1) + n * (b - 1) := by
  simp only [inIdeal, not_or, not_exists, not_and, not_le] at he
  obtain ⟨h1, h2⟩ := he
  by_cases h : ∃ i, b ≤ e i
  · obtain ⟨i, hi⟩ := h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi1 : e i ≤ a - 1 := by have := h1 i; omega
    have hrest : ∑ j ∈ Finset.univ.erase i, e j ≤ ∑ j ∈ Finset.univ.erase i, (b - 1) :=
      Finset.sum_le_sum (fun j hj => by
        have := h2 i j (Finset.ne_of_mem_erase hj).symm hi
        omega)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hrest
    have : n + 1 - 1 = n := by omega
    rw [this] at hrest
    omega
  · push_neg at h
    have hs : ∑ j, e j ≤ ∑ _j : Fin (n + 1), (b - 1) :=
      Finset.sum_le_sum (fun j _ => by have := h j; omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have : (n + 1) * (b - 1) = n * (b - 1) + (b - 1) := by ring
    omega

end OMA.P_arxiv_1806_00457_c2

open OMA.S_arxiv_1806_00457_c2 OMA.P_arxiv_1806_00457_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457_c2.main := by
  intro n a b hb hab
  refine ⟨fun σ e => symm_ideal n a b σ e, witness n a b hb hab, ?_⟩
  rintro d ⟨e, he, rfl⟩
  exact upper n a b hb hab e he
