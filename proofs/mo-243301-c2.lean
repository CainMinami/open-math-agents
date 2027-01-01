import OMAStatements.S_mo_243301_c2
import Mathlib

namespace Stone243301

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_const (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : ℝ → H)
    (hu : ∀ t, HasDerivAt u (Complex.I • A (u t)) t) (t : ℝ) : ‖u t‖ = ‖u 0‖ := by
  have hsymm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y) := fun x y => hA.isSymmetric x y
  have hd : ∀ s, HasDerivAt (fun s => inner ℂ (u s) (u s)) 0 s := by
    intro s
    refine ((hu s).inner ℂ (hu s)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, hsymm, Complex.conj_I]
    ring
  have hconst : (fun s => inner ℂ (u s) (u s)) t = (fun s => inner ℂ (u s) (u s)) 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [inner_self_eq_norm_sq_to_K] at hconst
  have h2 : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by exact_mod_cast hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

end Stone243301

theorem OMA.solution : type_of% @OMA.S_mo_243301_c2.main := by
  intro H _ _ _ A hA u₀
  refine ⟨?_, fun u hu t => Stone243301.norm_const A hA u hu t, ?_⟩
  · set B : H →L[ℂ] H := Complex.I • A with hB
    refine ⟨fun t => (NormedSpace.exp ((t : ℂ) • B)) u₀, by simp, fun t => ?_⟩
    have h1 : HasDerivAt (fun s : ℂ => NormedSpace.exp (s • B)) (B * NormedSpace.exp ((t : ℂ) • B))
        (t : ℂ) := hasDerivAt_exp_smul_const' B (t : ℂ)
    have h1' : HasDerivAt (fun s : ℂ => (NormedSpace.exp (s • B)) u₀)
        ((B * NormedSpace.exp ((t : ℂ) • B)) u₀) (t : ℂ) :=
      (ContinuousLinearMap.apply ℂ H u₀).hasFDerivAt.comp_hasDerivAt (t : ℂ) h1
    have h2 := (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    refine h2.congr_deriv ?_
    simp [hB]
  · intro u v hu0 hv0 hu hv
    have hw : ∀ t, HasDerivAt (fun s => u s - v s) (Complex.I • A ((fun s => u s - v s) t)) t := by
      intro t
      refine ((hu t).sub (hv t)).congr_deriv ?_
      simp only [map_sub, smul_sub]
    funext t
    have := Stone243301.norm_const A hA (fun s => u s - v s) hw t
    simp only [hu0, hv0, sub_self, norm_zero, norm_eq_zero] at this
    exact sub_eq_zero.mp this
