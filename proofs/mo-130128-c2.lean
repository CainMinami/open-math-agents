import OMAStatements.S_mo_130128_c2

open Matrix Unitary
open scoped MatrixOrder

private theorem positiveGram {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.PosDef) :
    ∃ B : Matrix ι ι ℝ, IsUnit B ∧ A = B * Bᵀ := by
  obtain ⟨B, hu, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    h.isStrictlyPositive
  refine ⟨Bᵀ, (isUnit_transpose B).mpr hu, ?_⟩
  simpa [star_eq_conjTranspose] using he

private theorem shiftPD {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.PosDef) :
    ∃ t : ℝ, 0 < t ∧ (A - t • (1 : Matrix ι ι ℝ)).PosDef := by
  obtain ⟨t, ht, hl⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i, t < h.1.eigenvalues i := by
    cases isEmpty_or_nonempty ι with
    | inl he => exact ⟨1, one_pos, isEmptyElim⟩
    | inr hn =>
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ h.1.eigenvalues
        Finset.univ_nonempty
      exact ⟨_, half_pos (h.eigenvalues_pos i), fun j =>
        (half_lt_self (h.eigenvalues_pos i)).trans_le (hi j (Finset.mem_univ j))⟩
  refine ⟨t, ht, ?_⟩
  let U := h.1.eigenvectorUnitary
  have eq : A - t • (1 : Matrix ι ι ℝ) =
      conjStarAlgAut ℝ _ U (diagonal (fun i => h.1.eigenvalues i - t)) := by
    have hd : diagonal (fun i => h.1.eigenvalues i - t) =
        diagonal (RCLike.ofReal ∘ h.1.eigenvalues : ι → ℝ) - t • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases e : i = j <;> simp [one_apply, e]
    rw [hd, map_sub, map_smul, map_one]
    exact congrArg (fun X : Matrix ι ι ℝ => X - t • (1 : Matrix ι ι ℝ)) h.1.spectral_theorem
  rw [eq, conjStarAlgAut_apply, star_eq_conjTranspose]
  exact (PosDef.diagonal (fun i => sub_pos.mpr (hl i))).mul_mul_conjTranspose_same
    (vecMul_injective_iff_isUnit.mpr (Unitary.toUnits U).isUnit)

theorem OMA.solution : type_of% @OMA.S_mo_130128_c2.main := by
  classical
  intro n d A h
  let I := Σ i, Fin (d i)
  obtain ⟨t, ht, hp⟩ := shiftPD h
  obtain ⟨B, hu, hb⟩ := positiveGram hp
  let s : Finset I := Finset.univ.filter fun k =>
    ∃ i j, i ≠ j ∧ ∃ (x : Fin (d i)) (y : Fin (d j)),
      B ⟨i,x⟩ k ≠ 0 ∧ B ⟨j,y⟩ k ≠ 0
  let M : Matrix I ↥s ℝ := B.submatrix id Subtype.val
  let P (i : Fin n) : Matrix (Fin (d i)) {k : I // k ∉ s} ℝ :=
    B.submatrix (fun x => ⟨i,x⟩) Subtype.val
  have priv (i : Fin n) : ∃ N : Matrix (Fin (d i)) (Fin (d i)) ℝ,
      IsUnit N ∧ diagonal (fun _ => t) + P i * (P i)ᵀ = N * Nᵀ := by
    apply positiveGram
    apply (PosDef.diagonal (fun _ => ht)).add_posSemidef
    simpa using posSemidef_self_mul_conjTranspose (P i)
  choose N hN he using priv
  have splitB (a b : I) : A a b - t * (1 : Matrix I I ℝ) a b =
      (M * Mᵀ) a b + ∑ k : {k : I // k ∉ s}, B a k.val * B b k.val := by
    change (A - t • (1 : Matrix I I ℝ)) a b = _
    rw [hb, mul_apply]
    rw [Matrix.mul_apply]
    convert (Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ s)
      (fun k => B a k * B b k)).symm using 3 <;> first | rfl | (ext k; simp)
  refine ⟨s, M, N, (linearIndependent_cols_iff_isUnit.mpr hu).comp
    Subtype.val Subtype.val_injective, fun k => (Finset.mem_filter.mp k.property).2,
    hN, ?_, ?_⟩
  · intro i x y
    rw [← he, Matrix.add_apply]
    have hs := splitB ⟨i,x⟩ ⟨i,y⟩
    change A _ _ - _ = _ + (P i * (P i)ᵀ) x y at hs
    by_cases e : x = y <;> simp [one_apply, e] at hs ⊢ <;> linarith
  · intro i j hij x y
    have hs := splitB ⟨i,x⟩ ⟨j,y⟩
    rw [Finset.sum_eq_zero] at hs
    · simpa [one_apply, hij] using hs
    · intro k _
      by_contra hn
      exact k.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, x, y,
        left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩)
