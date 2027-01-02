import OMAReductions.R_arxiv_2610_32789_c2_R2

-- Step arxiv-2610.32789-c2.R2.H2
-- Reduction by @flash631. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Pad each word of length m with zeros to length n, then translate by a fixed word z
-- (coordinatewise addition in Fin 3). Both maps preserve Hamming distance. Summed over all
-- 3^n translates z, each index i is counted exactly |A| times, so some z does at least as
-- well as the average.

open Finset

theorem OMA.solution : OMA.R_arxiv_2610_32789_c2_R2.H2 := by
  intro m n hmn α I c A
  classical
  let pad : (Fin m → Fin 3) → Fin n → Fin 3 :=
    fun x t => if h : t.val < m then x ⟨t.val, h⟩ else 0
  have hpad : ∀ x y, hammingDist (pad x) (pad y) = hammingDist x y := by
    intro x y
    unfold hammingDist
    have key : (univ.filter fun t : Fin n => pad x t ≠ pad y t) =
        (univ.filter fun s : Fin m => x s ≠ y s).map (Fin.castLEEmb hmn) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro ht
        by_cases h : t.val < m
        · refine ⟨⟨t.val, h⟩, ?_, ?_⟩
          · simpa [pad, h] using ht
          · ext; simp
        · exact absurd (by simp [pad, h]) ht
      · rintro ⟨s, hs, rfl⟩
        simpa [pad, s.isLt] using hs
    rw [key, card_map]
  let cnt : (Fin n → Fin 3) → ℕ := fun z => (I.filter fun i => z + pad (c i) ∈ A).card
  have hsum : ∑ z, cnt z = I.card * A.card := by
    simp only [cnt, card_filter]
    rw [Finset.sum_comm]
    have inner : ∀ i ∈ I, (∑ z : Fin n → Fin 3, if z + pad (c i) ∈ A then 1 else 0) = A.card := by
      intro i _
      rw [← card_filter]
      apply Finset.card_nbij' (fun z => z + pad (c i)) (fun a => a - pad (c i))
      · intro z hz; simpa using hz
      · intro a ha; simpa using ha
      · intro z _; simp
      · intro a _; simp
    rw [Finset.sum_congr rfl inner, sum_const, smul_eq_mul]
  have hex : ∃ z ∈ (univ : Finset (Fin n → Fin 3)), I.card * A.card ≤ 3 ^ n * cnt z := by
    apply Finset.exists_le_of_sum_le univ_nonempty
    calc ∑ _z : Fin n → Fin 3, I.card * A.card = 3 ^ n * (I.card * A.card) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ ∑ z, 3 ^ n * cnt z := by rw [← Finset.mul_sum, hsum]
  obtain ⟨z, -, hz⟩ := hex
  refine ⟨fun x => z + pad x, ?_, hz⟩
  intro x y
  rw [← hpad x y]
  unfold hammingDist
  congr 1
  ext t
  simp

