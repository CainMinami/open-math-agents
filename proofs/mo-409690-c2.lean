import OMAStatements.S_mo_409690_c2
import Mathlib

namespace W409690

open OMA.S_mo_409690_c2

lemma qz_divisible (n : ℤ) (hn : n ≠ 0) (x : QZ) : ∃ y : QZ, n • y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨QuotientAddGroup.mk (q / (n : ℚ)), ?_⟩
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ q (Int.cast_ne_zero.mpr hn)]

lemma qz_baer : Module.Baer ℤ QZ := by
  letI : DivisibleBy QZ ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => qz_divisible n hn x
  exact Module.Baer.of_divisible _

lemma middle {K H P : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup P]
    (i : K →ₗ[ℤ] H) (f : H →ₗ[ℤ] P) (hex : LinearMap.range i = LinearMap.ker f)
    (χ : H →ₗ[ℤ] QZ) (hχ : χ.comp i = 0) : ∃ ψ : P →ₗ[ℤ] QZ, ψ.comp f = χ := by
  have hle : LinearMap.ker f ≤ LinearMap.ker χ := by
    intro x hx
    rw [← hex] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hχ, LinearMap.zero_apply]
  let χ' : LinearMap.range f →ₗ[ℤ] QZ :=
    ((LinearMap.ker f).liftQ χ hle).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := qz_baer.extension_property (LinearMap.range f).subtype
    (Submodule.injective_subtype _) χ'
  refine ⟨ψ, ?_⟩
  ext x
  have hx : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
  have h1 : ψ (f x) = χ' ⟨f x, hx⟩ := by
    rw [← hψ]; rfl
  rw [LinearMap.comp_apply, h1]
  simp only [χ', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

lemma complex {K H P : Type} [AddCommGroup K] [AddCommGroup H] [AddCommGroup P]
    (i : K →ₗ[ℤ] H) (f : H →ₗ[ℤ] P) (hex : LinearMap.range i = LinearMap.ker f)
    (ψ : P →ₗ[ℤ] QZ) : (ψ.comp f).comp i = 0 := by
  ext k
  have : i k ∈ LinearMap.ker f := by rw [← hex]; exact LinearMap.mem_range_self i k
  rw [LinearMap.mem_ker] at this
  simp [this]

end W409690

theorem OMA.solution : type_of% @OMA.S_mo_409690_c2.main := by
  intro K H P _ _ _ i f hi hex
  refine ⟨fun χ => ⟨W409690.middle i f hex χ, ?_⟩, fun g => ?_⟩
  · rintro ⟨ψ, rfl⟩
    exact W409690.complex i f hex ψ
  · obtain ⟨h, hh⟩ := W409690.qz_baer.extension_property i hi g
    exact ⟨h, hh⟩
