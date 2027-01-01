import OMAStatements.S_mo_184984_c2
open Matrix Finset Unitary
private theorem shifted {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : A.IsHermitian) (x : ℝ) :
    (A - x • (1 : Matrix V V ℝ)).rank =
      (univ.filter fun i => h.eigenvalues i ≠ x).card := by
  have he : A - x • (1 : Matrix V V ℝ) =
      conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal (fun i => h.eigenvalues i - x)) := by
    conv_lhs => lhs; rw [h.spectral_theorem]
    have hx : diagonal (fun _ : V => x) = x • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [← diagonal_sub h.eigenvalues (fun _ => x), hx, map_sub, map_smul, map_one]
    rfl
  rw [he, conjStarAlgAut_apply, ← coe_star]
  simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal, sub_ne_zero, Fintype.card_subtype]

theorem OMA.solution : type_of% @OMA.S_mo_184984_c2.main := by
  intro V _ _ G _ S d hd e k
  classical
  let B := G.lapMatrix ℝ - (d : ℝ) • (1 : Matrix V V ℝ)
  let f := fun T : Finset V => fun j : V => if j ∈ T then (-1 : ℝ) else 0
  let R := Sᶜ.image B.row ∪ (S.image (fun v => G.neighborFinset v)).image f
  have hr : Set.range B.row ⊆ (R : Set (V → ℝ)) := by
    rintro _ ⟨i, rfl⟩
    apply mem_union.mpr
    by_cases hi : i ∈ S
    · right
      refine mem_image.mpr ⟨G.neighborFinset i, mem_image_of_mem _ hi, ?_⟩
      funext j
      change f _ _ = B i j
      by_cases hij : i = j
      · subst j
        simp [f, B, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hd i hi]
      · simp [f, B, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
          neg_ite, hij]
    · exact Or.inl (mem_image_of_mem _ (mem_compl.mpr hi))
  have hb : B.rank ≤ Fintype.card V - S.card + (S.image (fun v => G.neighborFinset v)).card := by
    rw [rank_eq_finrank_span_row]
    apply (Submodule.finrank_mono (Submodule.span_mono hr)).trans
    apply (finrank_span_finset_le_card (R := ℝ) R).trans
    apply (card_union_le _ _).trans
    rw [← card_compl S]
    exact Nat.add_le_add card_image_le card_image_le
  have hn : (univ.filter fun i => e i ≠ (d : ℝ)).card ≤
      Fintype.card V - S.card + (S.image (fun v => G.neighborFinset v)).card := by
    exact (shifted (G.isHermitian_lapMatrix ℝ) d).symm.le.trans hb
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => e i = (d : ℝ))
  rw [card_univ] at hc
  have hs := card_le_univ S
  have hm : k ≤ (univ.filter fun i => e i = (d : ℝ)).card := by
    unfold k
    change (univ.filter fun i => ¬ e i = (d : ℝ)).card ≤ _ at hn
    omega
  refine ⟨hm, fun hk m => ⟨fun h => ?_, ?_⟩⟩
  · rcases lt_trichotomy m (d : ℝ) with hl | he | hg
    · have hle : (univ.filter fun i => e i = (d : ℝ)).card ≤
          (univ.filter fun i => m < e i).card :=
        card_le_card (monotone_filter_right univ fun i _ hi => hl.trans_eq hi.symm)
      omega
    · exact he
    · have hle : (univ.filter fun i => e i = (d : ℝ)).card ≤
          (univ.filter fun i => e i < m).card :=
        card_le_card (monotone_filter_right univ fun i _ hi => hi.trans_lt hg)
      omega
  · rintro rfl
    have ht : 2 * (univ.filter fun i => ¬ e i = (d : ℝ)).card ≤ Fintype.card V := by omega
    constructor
    · exact le_trans (Nat.mul_le_mul_left 2 (card_le_card (monotone_filter_right univ fun i _ hi => ne_of_lt hi))) ht
    · exact le_trans (Nat.mul_le_mul_left 2 (card_le_card (monotone_filter_right univ fun i _ hi => ne_of_gt hi))) ht
