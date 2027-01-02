import OMAStatements.S_mo_459643_c2
import Mathlib

namespace W2M459643

/-- For `q ≠ 0`, `{x | Liouville (exp (q x))}` is residual: a dense Gδ set. -/
lemma exp_residual (q : ℚ) (hq : q ≠ 0) :
    ∀ᶠ x in residual ℝ, Liouville (Real.exp (q * x)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  let f : ℝ → ℝ := fun x => Real.exp (q * x)
  have hc : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have ho : IsOpenMap f :=
    Real.isOpenEmbedding_exp.isOpenMap.comp (Homeomorph.mulLeft₀ (q : ℝ) hq').isOpenMap
  have hG : IsGδ (f ⁻¹' {y : ℝ | Liouville y}) := IsGδ.setOfPred_liouville.preimage hc
  have hD : Dense (f ⁻¹' {y : ℝ | Liouville y}) := dense_liouville.preimage ho
  exact residual_of_dense_Gδ hG hD

lemma all_q : ∀ᶠ x in residual ℝ, ∀ q : ℚ, q ≠ 0 → Liouville (Real.exp (q * x)) := by
  rw [eventually_countable_forall]
  intro q
  by_cases hq : q = 0
  · exact Filter.Eventually.of_forall fun _ h => absurd hq h
  · exact (exp_residual q hq).mono fun _ h _ => h

end W2M459643

theorem OMA.solution : type_of% @OMA.S_mo_459643_c2.main := by
  have h : ∀ᶠ x in residual ℝ, Liouville x ∧ ∀ q : ℚ, q ≠ 0 → Liouville (Real.exp (q * x)) :=
    eventually_residual_liouville.and W2M459643.all_q
  refine ⟨h, ?_⟩
  have h1 : ∀ᶠ x in residual ℝ, Liouville x ∧ Liouville (Real.exp x) :=
    h.mono fun x hx => ⟨hx.1, by simpa using hx.2 1 one_ne_zero⟩
  exact dense_of_mem_residual h1
