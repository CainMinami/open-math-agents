import OMAReductions.R_arxiv_1804_02776_R2_H1_R1

-- Step arxiv-1804.02776.R2.H1.R1.H1: hypothesis H1 of reduction arxiv-1804.02776.R2.H1.R1
-- Credit: @CainMinami
-- H1 := ∀ k n : ℕ, 4 ≤ k → k + 2 ≤ n →     (∃ f : Permutation n → ℝ, (∑ g, f g ^ 2) = 1 ∧       (∑ g, f g) = 0 ∧ (∑ g, permutationSign g * f g) = 0) ∧     (∃ u : OrderedTuple k n → ℝ, (∑ v, u v ^ 2) = 1 ∧ (∑ v, u v) = 0)

theorem OMA.solution : OMA.R_arxiv_1804_02776_R2_H1_R1.H1 := by
  classical
  intro k n hk hn
  have hpair : ∀ {α : Type} [Fintype α] [DecidableEq α] (a b : α), a ≠ b →
      ∀ (w : α → ℝ), w a = w b →
      ∃ f : α → ℝ, (∑ x, f x ^ 2) = 1 ∧ (∑ x, f x) = 0 ∧ (∑ x, w x * f x) = 0 := by
    intro α _ _ a b hab w hw
    let c : ℝ := (Real.sqrt 2)⁻¹
    refine ⟨fun x => (if x = a then c else 0) - (if x = b then c else 0), ?_, ?_, ?_⟩
    · have hsq : ∀ x : α, ((if x = a then c else 0) - (if x = b then c else 0)) ^ 2 =
          (if x = a then c ^ 2 else 0) + (if x = b then c ^ 2 else 0) := by
        intro x
        by_cases ha : x = a
        · subst ha
          simp [hab]
        · by_cases hb : x = b
          · subst hb
            simp [hab.symm]
          · simp [ha, hb]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [c, inv_pow, h2]
      norm_num
    · simp [Finset.sum_sub_distrib]
    · have hmul : ∀ x : α, w x * ((if x = a then c else 0) - (if x = b then c else 0)) =
          (if x = a then w a * c else 0) - (if x = b then w b * c else 0) := by
        intro x
        by_cases ha : x = a
        · subst ha
          simp [hab]
        · by_cases hb : x = b
          · subst hb
            simp [hab.symm]
          · simp [ha, hb]
      simp_rw [hmul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
      ring
  constructor
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    let g1 : OMA.S_arxiv_1804_02776.Permutation n := 1
    let g2 : OMA.S_arxiv_1804_02776.Permutation n := Equiv.swap i0 i1 * Equiv.swap i1 i2
    have hg : g1 ≠ g2 := by
      intro h
      have hval := congrArg (fun σ : Equiv.Perm (Fin n) => σ i0) h
      simp only [g1, g2, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hval
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left] at hval
      exact h01 hval
    have hsign : OMA.S_arxiv_1804_02776.permutationSign g1 =
        OMA.S_arxiv_1804_02776.permutationSign g2 := by
      simp [OMA.S_arxiv_1804_02776.permutationSign, g1, g2, Equiv.Perm.sign_swap h01,
        Equiv.Perm.sign_swap h12]
    exact hpair g1 g2 hg OMA.S_arxiv_1804_02776.permutationSign hsign
  · let v1 : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
      ⟨fun i => ⟨i.1, by have := i.2; omega⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let v2 : OMA.S_arxiv_1804_02776.OrderedTuple k n :=
      ⟨fun i => ⟨i.1 + 1, by have := i.2; omega⟩, fun i j h => Fin.ext (by
        have h' := congrArg Fin.val h
        dsimp at h'
        omega)⟩
    have hv : v1 ≠ v2 := by
      intro h
      have hval := congrArg (fun v : OMA.S_arxiv_1804_02776.OrderedTuple k n =>
        (v ⟨0, by omega⟩).1) h
      simp [v1, v2] at hval
    obtain ⟨u, hu1, hu2, _⟩ := hpair v1 v2 hv (fun _ => 0) rfl
    exact ⟨u, hu1, hu2⟩
