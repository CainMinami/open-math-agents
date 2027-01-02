import OMAStatements.S_mo_265382_c2

namespace IndexCriterion

variable {K : Type} [Field K] [CharZero K]

private theorem necessity (S : Subalgebra ℤ K) {n : ℕ} (b : Module.Basis (Fin n) ℤ S)
    (x : K) (h : S = Algebra.adjoin ℤ {x}) :
    ∃ y : S, IsUnit (b.det (fun j => y ^ (j : ℕ))) := by
  subst S
  let A := Algebra.adjoin ℤ ({x} : Set K)
  let y : A := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let : Module.Finite ℤ A := Module.Finite.of_basis b
  have hx : IsIntegral ℤ x := (IsIntegral.of_finite ℤ y).map A.val
  let p := Algebra.adjoin.powerBasis' hx
  have hd : p.dim = n := by
    rw [← p.finrank, Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨y, ?_⟩
  have he : (fun j : Fin n => y ^ (j : ℕ)) = ⇑(p.basis.reindex (finCongr hd)) := by
    funext j
    rw [Module.Basis.reindex_apply, p.basis_eq_pow]
    have hg : p.gen = y := Algebra.adjoin.powerBasis'_gen hx
    rw [hg]
    rfl
  rw [he]
  exact b.isUnit_det _

omit [CharZero K] in
private theorem sufficiency (S : Subalgebra ℤ K) {n : ℕ} (b : Module.Basis (Fin n) ℤ S)
    (y : S) (h : IsUnit (b.det (fun j => y ^ (j : ℕ)))) :
    S = Algebra.adjoin ℤ {(y : K)} := by
  let T := Algebra.adjoin ℤ ({(y : K)} : Set K)
  have hs := ((b.is_basis_iff_det).mpr h).2
  have ht : (⊤ : Submodule ℤ S) ≤ T.toSubmodule.comap S.val.toLinearMap := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (y : K) ^ (j : ℕ) ∈ T
    exact T.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
  exact le_antisymm (fun z hz => ht (by trivial :
    (⟨z, hz⟩ : S) ∈ (⊤ : Submodule ℤ S))) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr y.property))

end IndexCriterion

open IndexCriterion in
theorem OMA.solution : type_of% @OMA.S_mo_265382_c2.main := by
  intro K _ _ _ _ α β _ _
  dsimp only
  intro n b
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := necessity _ b x hx
    refine ⟨fun i => b.repr y i, ?_⟩
    simpa only [b.sum_repr] using hy
  · rintro ⟨c, hc⟩
    exact ⟨_, sufficiency _ b (∑ i, c i • b i) hc⟩
