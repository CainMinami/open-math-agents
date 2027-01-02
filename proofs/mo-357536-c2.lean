import OMAStatements.S_mo_357536_c2

open OMA.S_mo_357536_c2

variable {m n : ℕ}

private theorem generates (A B : BinaryMatrix m n) :
    (∀ i, A i ∈ words B) ↔ rowSpace A ≤ rowSpace B := by
  unfold rowSpace
  rw [Submodule.span_le, Set.range_subset_iff]
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and,
    SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]

private theorem feasible (A B : BinaryMatrix m n) :
    B ∈ insert A (candidates A) ↔ rowSpace B = rowSpace A := by
  simp only [Finset.mem_insert, candidates, Finset.mem_filter, Fintype.mem_piFinset,
    generates, le_antisymm_iff.symm]
  exact or_iff_right_of_imp (fun h => congrArg rowSpace h)

private theorem optimal (A : BinaryMatrix m n) :
    (sparsify A).Nonempty ∧ ∀ B ∈ sparsify A, rowSpace B = rowSpace A ∧
      ∀ C : BinaryMatrix m n, rowSpace C = rowSpace A → cost B ≤ cost C := by
  unfold sparsify
  dsimp only
  constructor
  · obtain ⟨B, hB, he⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((insert A (candidates A)).image cost)
        ⟨cost A, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩)
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, he⟩⟩
  · intro B hB
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hB
    refine ⟨(feasible A B).mp hb, fun C hc => ?_⟩
    rw [he]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((feasible A C).mpr hc))

private def start : BinaryMatrix 3 4 := ![![1,1,0,0], ![1,0,1,0], ![0,1,1,1]]
private def improved : BinaryMatrix 3 4 := ![![1,1,0,0], ![1,0,1,0], ![0,0,0,1]]

private theorem same : rowSpace improved = rowSpace start := by
  apply le_antisymm
  · apply (generates improved start).mp
    decide
  · apply (generates start improved).mp
    decide

theorem OMA.solution : type_of% @OMA.S_mo_357536_c2.main := by
  refine ⟨fun _ _ A => optimal A, start, ?_, ?_⟩
  · decide
  · intro B hb
    exact lt_of_le_of_lt (((optimal start).2 B hb).2 improved same)
      (show cost improved < cost start by decide)
