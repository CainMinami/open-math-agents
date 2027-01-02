import OMAStatements.S_mo_306782_c2
import Mathlib

open Filter Topology

namespace W6Spec

lemma exp_iff (lam : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => Real.exp (-(t * lam n))) atTop (𝓝 0) ↔ Tendsto lam atTop atTop := by
  rw [Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff, tendsto_const_mul_atTop_of_pos ht]

lemma res_iff (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) :
    (∀ α : ℝ, 0 < α → Tendsto (fun n => (α + lam n)⁻¹) atTop (𝓝 0)) ↔ Tendsto lam atTop atTop := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    have h2 : Tendsto (fun n => (1 + lam n)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => by
        simp only [Set.mem_Ioi]; have := h0 n; positivity⟩
    have h3 := tendsto_inv_nhdsGT_zero.comp h2
    have h4 : Tendsto (fun n => 1 + lam n) atTop atTop := by
      refine h3.congr fun n => ?_
      simp
    have := tendsto_atTop_add_const_left atTop (-1) h4
    simpa using this
  · intro h α _
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop α h)

end W6Spec

theorem OMA.solution : type_of% @OMA.S_mo_306782_c2.main := by
  intro lam h0
  refine ⟨W6Spec.res_iff lam h0, ⟨fun h => (W6Spec.exp_iff lam one_pos).1 (h 1 one_pos),
    fun h t ht => (W6Spec.exp_iff lam ht).2 h⟩, ⟨fun ⟨t, ht, h⟩ => (W6Spec.exp_iff lam ht).1 h,
    fun h => ⟨1, one_pos, (W6Spec.exp_iff lam one_pos).2 h⟩⟩⟩
