import OMAStatements.S_mo_182953_c2
import Mathlib

namespace MO182953Proof

open MeasureTheory
open scoped Matrix.Norms.Elementwise

theorem irred (W : Submodule ℂ (Fin 1 → ℂ)) : W = ⊥ ∨ W = ⊤ := by
  have h : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  have := is_simple_module_of_finrank_eq_one (K := ℂ) (A := ℂ) h
  exact IsSimpleOrder.eq_bot_or_eq_top W

theorem unit_of_haar (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (hμ : μ.IsHaarMeasure) :
    IsUnit (μ.real Set.univ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hpos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hr : μ.real Set.univ ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hpos.ne', hfin⟩
  have hc : ((μ.real Set.univ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  have e : μ.real Set.univ • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      = ((μ.real Set.univ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply]
  rw [e]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    pow_one]
  exact isUnit_iff_ne_zero.mpr hc

end MO182953Proof

open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_182953_c2.main := by
  intro G _ _ _ _ _ _ _ _ μ hμ
  refine ⟨continuous_const, fun g => one_mem _, fun W _ => MO182953Proof.irred W,
    ContinuousMap.const _ 1, fun x => ?_⟩
  simp only [MonoidHom.one_apply, ContinuousMap.const_apply, mul_one]
  rw [MeasureTheory.integral_const]
  exact MO182953Proof.unit_of_haar G μ hμ
