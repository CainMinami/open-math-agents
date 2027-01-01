import OMAStatements.S_mo_24440_c2
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_24440_c2.main := by
  intro n T hT S E
  set f : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ)) with hf
  have hE : E = cfc f T := by
    rw [hT.cfc_eq f]
    simp [E, IsHermitian.cfc, Function.comp_def, f]
  have hsa : IsSelfAdjoint T := hT
  have hff : f * f = f := by
    funext x
    simp only [Pi.mul_apply, hf, Set.indicator]
    split_ifs <;> simp
  have hc : ContinuousOn f (spectrum ℝ T) := by
    apply Set.Finite.continuousOn
    rw [hT.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  refine ⟨?_, ?_, hE, ?_⟩
  · rw [hE, ← cfc_mul f f T hc hc]
    congr 1
  · rw [hE]
    exact (cfc_predicate f T : IsSelfAdjoint (cfc f T)).star_eq
  · classical
    let s : Finset ℝ := Finset.univ.image hT.eigenvalues
    refine ⟨Lagrange.interpolate s id f, ?_⟩
    rw [hE, ← cfc_polynomial (Lagrange.interpolate s id f) T]
    refine cfc_congr ?_
    intro x hx
    rw [hT.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi : hT.eigenvalues i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hi).symm
