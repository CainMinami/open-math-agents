import OMAStatements.S_mo_452110_c2

open Matrix OMA.S_mo_452110_c2

namespace OMA.S_mo_452110_c2

variable {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)

private theorem spark_det :
    FullSpark A ↔ ∀ c : Fin m ↪ Fin n, (A.submatrix id c).det ≠ 0 := by
  unfold FullSpark
  apply forall_congr'
  intro c
  change LinearIndependent K (A.submatrix id c).col ↔ _
  rw [linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private theorem det_zeros :
    (∀ c : Fin m ↪ Fin n, (A.submatrix id c).det ≠ 0) ↔ FewZeros A := by
  classical
  constructor
  · intro h x hx
    by_contra! he
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card {j // (x ᵥ* A) j = 0} by
        rw [Fintype.card_fin]
        exact he)
    let c := e.trans (Function.Embedding.subtype _)
    apply h c
    apply exists_vecMul_eq_zero_iff.mp
    refine ⟨x, hx, ?_⟩
    funext j
    exact (e j).property
  · intro h c hc
    obtain ⟨x, hx, he⟩ := exists_vecMul_eq_zero_iff.mpr hc
    let e : Fin m ↪ {j // (x ᵥ* A) j = 0} :=
      ⟨fun j => ⟨c j, congrFun he j⟩, fun _ _ hij => c.injective (congrArg Subtype.val hij)⟩
    apply (not_le_of_gt (h x hx))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

end OMA.S_mo_452110_c2

theorem OMA.solution : type_of% @OMA.S_mo_452110_c2.main := by
  intro K inst m n _ A
  refine ⟨spark_det A, (spark_det A).trans (det_zeros A), ?_, ?_, ?_⟩
  · unfold TotallyNonsingular
    apply forall_congr'
    intro k
    apply forall_congr'
    intro r
    exact det_zeros (A.submatrix r id)
  · intro h
    exact (spark_det A).mpr (h m (Function.Embedding.refl _))
  · intro B t hB ht hA
    subst A
    apply (spark_det _).mpr
    intro c
    change (B * (vandermonde (t ∘ c))ᵀ).det ≠ 0
    rw [det_mul, det_transpose]
    exact mul_ne_zero hB (det_vandermonde_ne_zero_iff.mpr (ht.comp c.injective))
