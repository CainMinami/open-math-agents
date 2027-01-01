import OMAStatements.S_mo_152726_c2

open OMA.S_mo_152726_c2 Module Representation

noncomputable section
variable (p n m : ℕ) [Fact p.Prime]

private theorem transitive (x y : Frame p n m) :
    ∃ g : GroupGL p n, g • x = y := by
  let b := Basis.span x.property
  let c := Basis.span y.property
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (b.equiv c (Equiv.refl _))
  refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
  change g (x.val i) = y.val i
  have he := hg (b i)
  rw [Basis.equiv_apply] at he
  simpa [b, c] using he.symm

private def fixedEquiv (g : GroupGL p n) :
    {x : Frame p n m // g • x = x} ≃
      {v : Fin m → fixedSpace p n g // LinearIndependent (ZMod p) v} where
  toFun x := by
    let v : Fin m → fixedSpace p n g := fun i => ⟨x.val.val i, by
      change g (x.val.val i) - x.val.val i = 0
      exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val x.property) i)⟩
    exact ⟨v, LinearIndependent.of_comp (fixedSpace p n g).subtype x.val.property⟩
  invFun v := by
    let S := fixedSpace p n g
    refine ⟨⟨S.subtype ∘ v.val, v.property.map' _ S.ker_subtype⟩, Subtype.ext (funext fun i => ?_)⟩
    exact sub_eq_zero.mp (show g (v.val i) - (v.val i : Space p n) = 0 from (v.val i).property)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fixedCount (g : GroupGL p n) :
    Nat.card {x : Frame p n m // g • x = x} = weight p n m g := by
  rw [Nat.card_congr (fixedEquiv p n m g)]
  unfold weight
  dsimp only
  split
  next h => rw [card_linearIndependent h, ZMod.card]
  next h =>
    have : IsEmpty {v : Fin m → fixedSpace p n g // LinearIndependent (ZMod p) v} :=
      ⟨fun v => h (by simpa using v.property.fintype_card_le_finrank)⟩
    simp

private theorem permTrace {G X : Type} [Group G] [MulAction G X] [Finite X]
    [FiniteDimensional ℂ (MonoidAlgebra ℂ X)] (g : G) :
    (ofMulAction ℂ G X).character g = (Nat.card {x : X // g • x = x} : ℂ) := by
  classical
  let := Fintype.ofFinite X
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis X ℂ),
    Matrix.trace, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    ofMulAction_single]
  change Finsupp.single (g • x) (1 : ℂ) x = _
  simp [Finsupp.single_apply, eq_comm]

theorem OMA.solution : type_of% @OMA.S_mo_152726_c2.main := by
  intro p n m hp _ h
  refine ⟨transitive p n m (standard p n m h), ?_, ?_⟩
  · intro g
    rw [Subtype.ext_iff, funext_iff]
    change (∀ i, g ((standard p n m h).val i) = (standard p n m h).val i) ↔ _
    simp [standard, Pi.basisFun_apply]
  · intro W _ _ _ ρ _
    let : FiniteDimensional ℂ (MonoidAlgebra ℂ (Frame p n m)) :=
      Module.Finite.of_basis (MonoidAlgebra.basis _ _)
    let : Invertible (Nat.card (GroupGL p n) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank]
    simp only [V, permTrace, fixedCount]

end
