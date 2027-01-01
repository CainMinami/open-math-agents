import OMAStatements.S_mo_360441_c2

open OMA.S_mo_360441_c2 MvPolynomial

set_option maxHeartbeats 600000 in
private theorem expansion_rank {n d : ℕ} {ι : Type} [Fintype ι]
    (words : ι → Fin d → PairIdx n) :
    (expansion words).rank = Module.finrank ℂ
      (Submodule.span ℂ (Set.range (fun j => wordPoly (words j)))) := by
  let L : Poly n →ₗ[ℂ] ((Vars n →₀ ℕ) → ℂ) :=
    LinearMap.pi fun a => lcoeff ℂ a
  have hi : Function.Injective L := fun p q h =>
    MvPolynomial.ext p q fun a => congrFun h a
  let f := fun j => wordPoly (words j)
  have hc : (expansion words).col = L ∘ f := rfl
  rw [Matrix.rank_eq_finrank_span_cols, hc, Set.range_comp, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective L hi (Submodule.span ℂ (Set.range f))).symm.finrank_eq

theorem OMA.solution : type_of% @OMA.S_mo_360441_c2.main := by
  intro n _ S
  unfold sectionSeries
  congr 1
  funext d
  rw [expansion_rank, expansion_rank]
  let V := grassPiece n d
  let W := cutPiece S d
  have h : W ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨w, rfl⟩
    exact ⟨w.val, rfl⟩
  have : Module.Finite ℂ V :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hr : W ≤ LinearMap.range V.subtype := by
    rw [Submodule.range_subtype]
    exact h
  have he := Submodule.finrank_map_subtype_eq V (W.comap V.subtype)
  rw [Submodule.map_comap_eq_of_le hr] at he
  change Module.finrank ℂ (↥V ⧸ W.comap V.subtype) =
    Module.finrank ℂ V - Module.finrank ℂ W
  rw [he, ← (W.comap V.subtype).finrank_quotient_add_finrank, Nat.add_sub_cancel]
