import OMAStatements.S_mo_132154_c2

open Module OMA.S_mo_132154_c2

section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {ι κ : Type} [Fintype ι] [Fintype κ]
  (b : Basis ι K V) (c : Basis κ K W)

private theorem pure_apply (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    pureForm K V W v w φ ψ = φ v * ψ w := rfl

/- 把两个协向量分别按对偶基展开，逐项比较取值。 -/
private theorem reconstruct (T : Forms K V W) :
    T = ∑ i, ∑ j, T (b.coord i) (c.coord j) • pureForm K V W (b i) (c j) := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro ψ
  conv_lhs => rw [← b.sum_dual_apply_smul_coord φ, map_sum, LinearMap.sum_apply,
    ← c.sum_dual_apply_smul_coord ψ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pure_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem extend_pure {U : Type} [AddCommGroup U] [Module K U]
    (f : V →ₗ[K] W →ₗ[K] U) (v : V) (w : W) :
    extendByValues b c f (pureForm K V W v w) = f v w := by
  conv_rhs => rw [← b.sum_repr v, map_sum, LinearMap.sum_apply, ← c.sum_repr w]
  simp only [extendByValues, LinearMap.coe_mk, AddHom.coe_mk, pure_apply, Basis.coord_apply,
    map_sum, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

private theorem finite_source [FiniteDimensional K W] (q : V →ₗ[K] W)
    (hq : Function.Surjective q) [FiniteDimensional K (LinearMap.ker q)] :
    FiniteDimensional K V := by
  have he : Function.Exact (LinearMap.ker q).subtype q := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  exact Module.Finite.of_exact he hq

end

theorem OMA.solution : type_of% @OMA.S_mo_132154_c2.main := by
  intro K V W _ _ _ _ _ _ _
  have hsurj : Function.Surjective (fromPairs K V W) := by
    intro T
    let b := Module.finBasis K V
    let c := Module.finBasis K W
    refine ⟨∑ i, ∑ j, Finsupp.single (b i, c j) (T (b.coord i) (c.coord j)), ?_⟩
    simp only [fromPairs, map_sum, Finsupp.linearCombination_single]
    exact (reconstruct b c T).symm
  have hfree : FiniteDimensional K ((V × W) →₀ K) ↔ Finite (V × W) := by
    constructor
    · intro h
      exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := V × W))
    · intro h
      infer_instance
  refine ⟨by unfold Forms; infer_instance, ?_, hsurj, hfree, ?_⟩
  · intro ι κ _ _ b c U _ _ f
    refine ⟨extend_pure b c f, ?_⟩
    intro L hL
    apply LinearMap.ext
    intro T
    conv_lhs => rw [reconstruct b c T]
    simp only [map_sum, map_smul, hL]
    rfl
  · constructor
    · intro h
      apply hfree.mp
      exact finite_source (K := K) (V := (V × W) →₀ K) (W := Forms K V W)
        (q := fromPairs K V W) hsurj
    · intro h
      infer_instance
