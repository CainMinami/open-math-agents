import OMAStatements.S_mo_468958_c2
import Mathlib

/-!
Both parts use `AlgebraicIndependent.option_iff_transcendental`. If `g + c₁ h` and `g + c₂ h` were both
algebraic over `A = F[f]` with `c₁ ≠ c₂`, their difference `(c₁ - c₂) h` would be algebraic over `A`, hence
so would `h`, against the independence of `f ∪ {h}`.
-/

namespace LineOfSums

open OMA.S_mo_468958_c2

private lemma base {ι σ F : Type} [Field F] {f : ι → MvPolynomial σ F} {g : MvPolynomial σ F}
    (hg : AlgebraicIndependent F (fun o : Option ι => o.elim g f)) : AlgebraicIndependent F f :=
  (AlgebraicIndependent.option_iff.1 hg).1

end LineOfSums

open OMA.S_mo_468958_c2 LineOfSums in
theorem OMA.solution : type_of% @OMA.S_mo_468958_c2.main := by
  intro σ ι F _ f g h hg hh
  have hf := base hg
  refine ⟨hf.option_iff_transcendental _, ?_⟩
  intro c₁ h₁ c₂ h₂
  simp only [Set.mem_ofPred_eq, hf.option_iff_transcendental, Transcendental, not_not] at h₁ h₂
  have ht := (hf.option_iff_transcendental h).1 hh
  by_contra hne
  apply ht
  set A := Algebra.adjoin F (Set.range f)
  have hd : IsAlgebraic A ((g + c₁ • h) - (g + c₂ • h)) := h₁.sub h₂
  have e : h = algebraMap A (MvPolynomial σ F) (algebraMap F A (c₁ - c₂)⁻¹) *
      ((g + c₁ • h) - (g + c₂ • h)) := by
    rw [← IsScalarTower.algebraMap_apply, add_sub_add_left_eq_sub, ← sub_smul, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
  rw [e]
  exact (isAlgebraic_algebraMap _).mul hd
