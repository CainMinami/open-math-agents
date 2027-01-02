import OMAStatements.S_arxiv_1810_03699_c2
import Mathlib

namespace W1810c

open Finset OMA.S_arxiv_1810_03699_c2

theorem mem_part {k : ℕ} {p : Finset ℕ × Finset ℕ} :
    p ∈ partitions k ↔ (p.1 ⊆ range k ∧ p.2 ⊆ range (k - 1)) ∧
      ∀ i ∈ p.2, i ∈ p.1 ∧ i + 1 ∈ p.1 := by
  simp [partitions, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]

theorem img_sub (W B : Finset ℕ) (hB : ∀ i ∈ B, i ∈ W ∧ i + 1 ∈ W) (h : W.Nonempty) :
    B.image (· + 1) ⊆ W.erase (W.min' h) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have := W.min'_le i (hB i hi).1
  exact Finset.mem_erase.mpr ⟨by omega, (hB i hi).2⟩

theorem card_img (B : Finset ℕ) : (B.image (· + 1)).card = B.card :=
  Finset.card_image_of_injective _ (fun a b h => by simpa using h)

theorem down (W : Finset ℕ) (m : ℕ) (hstep : ∀ w ∈ W, w ≠ m → w - 1 ∈ W) :
    ∀ d w, w ∈ W → m + d ≤ w → w - d ∈ W := by
  intro d
  induction d with
  | zero => intro w hw _; simpa using hw
  | succ d ih =>
    intro w hw hle
    have h1 := ih w hw (by omega)
    have h2 := hstep _ h1 (by omega)
    rwa [show w - d - 1 = w - (d + 1) by omega] at h2

end W1810c

open W1810c Finset OMA.S_arxiv_1810_03699_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03699_c2.main := by
  refine ⟨?_, ?_⟩
  · intro k p hp hne
    have hB := (mem_part.mp hp).2
    have h1 := Finset.card_le_card (img_sub p.1 p.2 hB hne)
    rw [card_img, Finset.card_erase_of_mem (Finset.min'_mem _ _)] at h1
    have := hne.card_pos
    omega
  · intro k n hn hnk
    have key : (partitions k).filter (fun p => p.1.card = n ∧ p.2.card = n - 1) =
        (range (k + 1 - n)).image (fun s => (Ico s (s + n), Ico s (s + n - 1))) := by
      ext ⟨W, B⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_part, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hW, hBk⟩, hB⟩, hWc, hBc⟩
        have hne : W.Nonempty := by
          rw [← Finset.card_pos]; omega
        set m := W.min' hne with hm
        set M := W.max' hne with hM
        have hsub := img_sub W B hB hne
        have heq : B.image (· + 1) = W.erase m := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [card_img, Finset.card_erase_of_mem (Finset.min'_mem _ _)]
          omega
        have hstep : ∀ w ∈ W, w ≠ m → w - 1 ∈ W := by
          intro w hw hwm
          have : w ∈ B.image (· + 1) := by rw [heq]; exact Finset.mem_erase.mpr ⟨hwm, hw⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
          simpa using (hB i hi).1
        have hIcc : W = Icc m M := by
          apply Finset.Subset.antisymm
          · intro w hw
            exact Finset.mem_Icc.mpr ⟨W.min'_le w hw, W.le_max' w hw⟩
          · intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
            have hmM : M ∈ W := W.max'_mem hne
            have := down W m hstep (M - j) M hmM (by omega)
            rwa [show M - (M - j) = j by omega] at this
        have hcard : M + 1 - m = n := by rw [← hWc, hIcc, Nat.card_Icc]
        have hmM : m ≤ M := W.min'_le M (W.max'_mem hne)
        have hMk : M < k := Finset.mem_range.mp (hW (W.max'_mem hne))
        refine ⟨m, by omega, ?_, ?_⟩
        · rw [hIcc]; ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        · ext i
          simp only [Finset.mem_Ico]
          constructor
          · intro h
            have h' : i + 1 ∈ W.erase m := by
              refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
              rw [hIcc, Finset.mem_Icc]; omega
            rw [← heq] at h'
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h'
            have : j = i := by omega
            rwa [← this]
          · intro h
            have h' : i + 1 ∈ W.erase m := by
              rw [← heq]; exact Finset.mem_image.mpr ⟨i, h, rfl⟩
            obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h'
            rw [hIcc, Finset.mem_Icc] at h2
            omega
      · rintro ⟨s, hs, rfl, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · simp
        · simp; omega
    rw [key, Finset.card_image_of_injective, Finset.card_range]
    intro s t h
    simp only [Prod.mk.injEq] at h
    have hs : s ∈ Ico t (t + n) := by rw [← h.1]; simp; omega
    have ht : t ∈ Ico s (s + n) := by rw [h.1]; simp; omega
    simp only [Finset.mem_Ico] at hs ht
    omega
