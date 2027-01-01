import OMAStatements.S_mo_328600_c2

open OMA.S_mo_328600_c2 MvPolynomial

private theorem locus {s m n : ℕ} (A : Fin m → Fin n → Fin s → ℂ) :
    variety A = zeroLocus ℂ (equations A) := by
  unfold equations
  rw [zeroLocus_span]
  ext z
  simp [variety, forms]

private theorem testProjection {ι : Type} [Finite ι] (I : Ideal (MvPolynomial ι ℂ)) (S : Finset ι) :
    denseProjection (zeroLocus ℂ I) S ↔ elimination I S = ⊥ := by
  have key (p : MvPolynomial (↥S) ℂ) :
      (∀ z ∈ zeroLocus ℂ I, eval (z ∘ Subtype.val) p = 0) ↔
        rename (Subtype.val : ↥S → ι) p ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, mem_vanishingIdeal_iff]
    simp only [aeval_rename, aeval_eq_eval]
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro p hp
    exact Ideal.mem_bot.mpr (h p ((key p).mpr (Ideal.le_radical hp)))
  · intro h p hp
    obtain ⟨k, hk⟩ := (key p).mp hp
    have he : p ^ k ∈ elimination I S := by
      change rename (Subtype.val : ↥S → ι) (p ^ k) ∈ I
      rwa [map_pow]
    rw [h, Ideal.mem_bot] at he
    exact eq_zero_of_pow_eq_zero he

private theorem freeFiber {s m n : ℕ} (A : Fin m → Fin n → Fin s → ℂ) :
    ∃ S : Finset (Coord s n), S.card = n ∧ denseProjection (variety A) S := by
  classical
  let S : Finset (Coord s n) := Finset.univ.image Sum.inr
  refine ⟨S, ?_, ?_⟩
  · simp [S, Finset.card_image_of_injective _ Sum.inr_injective]
  intro p hp
  apply MvPolynomial.funext
  intro w
  let z : Coord s n → ℂ := fun i => if h : i ∈ S then w ⟨i, h⟩ else 0
  have hz : z ∈ variety A := by
    have hx (k : Fin s) : z (.inl k) = 0 := by simp [z, S]
    simp [variety, hx]
  have hw : z ∘ (Subtype.val : ↥S → Coord s n) = w := by
    funext i
    simp [z, i.property]
  rw [map_zero, ← hw]
  exact hp z hz

theorem OMA.solution : type_of% @OMA.S_mo_328600_c2.main := by
  classical
  intro s m n A _hm _hr
  have test (S : Finset (Coord s n)) :
      denseProjection (variety A) S ↔ elimination (equations A) S = ⊥ := by
    rw [locus]
    exact testProjection _ _
  unfold codim
  rw [show Fintype.card (Coord s n) = s + n by simp [Coord]]
  apply congrArg (fun d : ℕ => s + n - d)
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro S hS
    by_cases h : n < S.card
    · apply le_max_of_le_right
      exact Finset.le_sup (f := Finset.card) (b := S)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (test S).mp (Finset.mem_filter.mp hS).2⟩)
    · exact le_max_of_le_left (le_of_not_gt h)
  · apply max_le
    · obtain ⟨S, hc, hd⟩ := freeFiber A
      exact Finset.le_sup_of_le (b := S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩) hc.ge
    · apply Finset.sup_le_iff.mpr
      intro S hS
      exact Finset.le_sup (f := Finset.card) (b := S)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (test S).mpr (Finset.mem_filter.mp hS).2.2⟩)
