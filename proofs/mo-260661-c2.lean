import OMAStatements.S_mo_260661_c2
import Mathlib

namespace W2_260661

/-- Descent for units of a Galois extension, in either direction. -/
lemma fixed_iff_from_base (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (u : Lˣ) : (∀ σ : L ≃ₐ[K] L, σ (u : L) = (u : L)) ↔
      ∃ v : Kˣ, Units.map (algebraMap K L).toMonoidHom v = u := by
  constructor
  · intro hfix
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (u : L)).mpr hfix
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, map_zero] at hy
      exact u.ne_zero hy.symm
    refine ⟨Units.mk0 y hy0, ?_⟩
    ext
    simpa using hy
  · rintro ⟨v, rfl⟩ σ
    simpa using σ.commutes (v : K)

/-- The unit group of the base embeds in the unit group of the extension. -/
lemma units_map_injective (K L : Type) [Field K] [Field L] [Algebra K L] :
    Function.Injective (Units.map (algebraMap K L).toMonoidHom) := by
  intro a b hab
  have : (algebraMap K L) (a : K) = (algebraMap K L) (b : K) := by
    simpa using congrArg (fun w : Lˣ => (w : L)) hab
  exact Units.ext ((algebraMap K L).injective this)

/-- A purely inseparable extension has no nontrivial automorphisms. -/
lemma purely_inseparable_aut (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] (σ : L ≃ₐ[K] L) : σ = AlgEquiv.refl := by
  have hcomp : ((σ : L →+* L).comp (algebraMap K L)) = ((RingHom.id L).comp (algebraMap K L)) := by
    ext x
    simpa using σ.commutes x
  have hring : (σ : L →+* L) = RingHom.id L :=
    IsPurelyInseparable.injective_comp_algebraMap K L L hcomp
  ext x
  have := RingHom.congr_fun hring x
  simpa using this

end W2_260661

open W2_260661 in
theorem OMA.solution : type_of% @OMA.S_mo_260661_c2.main := by
  refine ⟨fun K L _ _ _ _ u => fixed_iff_from_base K L u, fun K L _ _ _ => ?_, ?_⟩
  · exact units_map_injective K L
  · intro K L _ _ _ _ σ
    exact purely_inseparable_aut K L σ
