import OMAStatements.S_mo_291273

open OMA.S_mo_291273 Matrix Finset Real in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro _ _ _ P w hP hr hw _ hs K
  have c k f : energy w (P ^ k *ᵥ f) ≤ energy w f := by
    induction k
    · simp
    · rename_i k ih
      rw [pow_succ', ← mulVec_mulVec]
      have d i := even_two.convexOn_pow.map_sum_le (λ j _ ↦ hP i j) (hr i) (λ j _ ↦ Set.mem_univ ((P ^ k *ᵥ f) j))
      refine (sum_le_sum λ i _ ↦ mul_le_mul_of_nonneg_left (d i) (hw i).le).trans ?_
      simp only [smul_eq_mul, mul_sum]
      rw [sum_comm]
      simpa [energy, ← mul_assoc, ← sum_mul, hs] using ih
  have b (k : ℕ) : gapRatio P w k ∈ Set.Icc 0 (1/((k:ℝ)+1)) := by
    let s := rayleighValues P w (k + 1)
    have : sSup s ≤ 1 := Real.sSup_le (by
      rintro _ (rfl | ⟨f, -, h, rfl⟩)
      · simp
      · exact h ▸ c _ f) zero_le_one
    have := sSup_nonneg' (s := s) ⟨0, .inl rfl, le_rfl⟩
    dsimp [gapRatio, s] at *
    constructor <;> bound
  have r : BddAbove (Set.range (gapRatio P w)) :=
    ⟨1, λ _ ⟨k,e⟩ ↦ e ▸ (b k).2.trans (by bound)⟩
  have : 0 ≤ truncatedGap P w K := sSup_nonneg' ⟨0, .inl rfl, le_rfl⟩
  have l := (b 0).1.trans (le_ciSup r 0)
  refine ⟨Real.sSup_le ?_ l, ciSup_le λ k ↦ ?_⟩
  · rintro _ (rfl | ⟨k, -, rfl⟩)
    · exact l
    · exact le_ciSup r k
  · obtain h|h := lt_or_ge k K
    · exact le_add_of_le_of_nonneg (le_csSup ((r.insert 0).mono (by grind)) (.inr ⟨k,h,rfl⟩)) (by bound)
    · linarith [(b k).2, Nat.one_div_le_one_div (α := ℝ) h]
