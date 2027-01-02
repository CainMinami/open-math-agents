import OMAStatements.S_mo_432854_c2
import Mathlib

namespace X5_432854
open Module

variable {n : ℕ}

lemma openRank {ι : Type} [Fintype ι] (k : ℕ) :
    IsOpen {f : ι → (Fin n → ℂ) | k ≤ finrank ℂ ↥(Submodule.span ℂ (Set.range f))} := by
  let Φ : (ι → (Fin n → ℂ)) → ((ι → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    fun f => LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ f)
  have hΦ : Continuous Φ := by
    refine continuous_clm_apply.2 fun y => ?_
    change Continuous fun f : ι → (Fin n → ℂ) => ∑ i, y i • f i
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (y i)
  have e : {f : ι → (Fin n → ℂ) | k ≤ finrank ℂ ↥(Submodule.span ℂ (Set.range f))} =
      Φ ⁻¹' {g | (k : Cardinal) ≤ (g : (ι → ℂ) →ₗ[ℂ] (Fin n → ℂ)).rank} := by
    ext f
    change _ ↔ (k : Cardinal) ≤ Module.rank ℂ ↥(LinearMap.range (Fintype.linearCombination ℂ f))
    rw [Fintype.range_linearCombination, ← Module.finrank_eq_rank, Nat.cast_le]
    rfl
  rw [e]
  exact (isOpen_setOfPred_nat_le_rank k).preimage hΦ

lemma key (m s : ℕ) (Y : Submodule ℂ (Fin n → ℂ)) :
    IsOpen {v : Fin m → (Fin n → ℂ) | LinearIndependent ℂ v ∧
      finrank ℂ ↥(Submodule.span ℂ (Set.range v) ⊓ Y) < s} := by
  let b := Module.finBasis ℂ Y
  let d := finrank ℂ Y
  let bY : Fin d → (Fin n → ℂ) := fun i => (b i : Fin n → ℂ)
  have hY : Submodule.span ℂ (Set.range bY) = Y :=
    (Submodule.span_range_subtype_eq_top_iff Y (fun i => (b i).2)).1 b.span_eq
  let g : (Fin m → (Fin n → ℂ)) → (Fin m ⊕ Fin d → (Fin n → ℂ)) := fun v => Sum.elim v bY
  have hg : Continuous g := continuous_pi fun i => match i with
    | .inl j => continuous_apply j
    | .inr _ => continuous_const
  have e : {v : Fin m → (Fin n → ℂ) | LinearIndependent ℂ v ∧
      finrank ℂ ↥(Submodule.span ℂ (Set.range v) ⊓ Y) < s} =
      {v | LinearIndependent ℂ v} ∩
        g ⁻¹' {f | m + finrank ℂ Y + 1 - s ≤ finrank ℂ ↥(Submodule.span ℂ (Set.range f))} := by
    ext v
    have hs : Submodule.span ℂ (Set.range (Sum.elim v bY)) = Submodule.span ℂ (Set.range v) ⊔ Y := by
      rw [← hY, ← Submodule.span_union]
      congr 1
      ext x; simp
    change _ ∧ _ ↔ _ ∧ m + finrank ℂ Y + 1 - s ≤ finrank ℂ ↥(Submodule.span ℂ (Set.range (Sum.elim v bY)))
    rw [hs]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (Set.range v)) Y
      rw [finrank_span_eq_card hv, Fintype.card_fin] at this
      omega
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (Set.range v)) Y
      rw [finrank_span_eq_card hv, Fintype.card_fin] at this
      omega
  rw [e]
  exact isOpen_setOfPred_linearIndependent.inter ((openRank _).preimage hg)

end X5_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854_c2.main :=
  fun _ m s Y => X5_432854.key m s Y
