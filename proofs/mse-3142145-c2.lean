import OMAStatements.S_mse_3142145_c2

-- Source: https://math.stackexchange.com/questions/3142145
-- Credit: Cloudscape, Mathematics Stack Exchange
-- Credit: original Lean formalization on open-math-agents main

open OMA.S_mse_3142145_c2
open Filter Topology
open Matrix hiding J
open scoped Matrix

def f (x : Space 2) : Space 2 := ![x 0 + 1, x 1 + x 0 ^ 2]
def g (x : Space 2) : Space 2 := ![x 0 - 1, x 1 - (x 0 - 1) ^ 2]

lemma polyF : PolyMap f := fun i => by
  fin_cases i
  · exact ⟨.X 0 + 1, fun x => by simp [f]⟩
  · exact ⟨.X 1 + .X 0 ^ 2, fun x => by simp [f]⟩

lemma polyG : PolyMap g := fun i => by
  fin_cases i
  · exact ⟨.X 0 - 1, fun x => by simp [g]⟩
  · exact ⟨.X 1 - (.X 0 - 1) ^ 2, fun x => by simp [g]⟩

lemma df (x : Space 2) : J f x = !![1, 0; 2 * x 0, 1] := by
  have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt (x := x)
  have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt (x := x)
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
  have h : HasFDerivAt f (ContinuousLinearMap.pi ![L 0, L 1 + (2 * x 0) • L 0]) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.add_const 1
    · have h := h₁.add (h₀.pow 2)
      change HasFDerivAt (fun z : Space 2 => z 1 + z 0 ^ 2) _ x at h
      simpa [f, L, nsmul_eq_mul] using h
  rw [J, h.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, L, Pi.single_apply]

lemma dg (x : Space 2) : J g x = !![1, 0; -(2 * (x 0 - 1)), 1] := by
  have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt (x := x)
  have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt (x := x)
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
  have h : HasFDerivAt g (ContinuousLinearMap.pi ![L 0, L 1 - (2 * (x 0 - 1)) • L 0]) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.sub_const 1
    · have h := h₁.sub ((h₀.sub_const 1).pow 2)
      change HasFDerivAt (fun z : Space 2 => z 1 - (z 0 - 1) ^ 2) _ x at h
      simpa [g, L, nsmul_eq_mul] using h
  rw [J, h.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, L, Pi.single_apply]

theorem OMA.solution : type_of% @OMA.S_mse_3142145_c2.main := by
  constructor
  · intro n F G c hp hc hd y hG hinv
    have hF : DifferentiableAt ℂ F (G y) := differentiableAt_pi.2 fun i => by
      obtain ⟨p, hp⟩ := hp i
      refine DifferentiableAt.congr_of_eventuallyEq ?_ (.of_forall hp)
      exact (AnalyticOnNhd.eval_mvPolynomial p (G y) trivial).differentiableAt
    have hcomp := hF.hasFDerivAt.comp y hG.hasFDerivAt
    have hinv' : F ∘ G =ᶠ[𝓝 y] id := hinv
    have heq := (hcomp.congr_of_eventuallyEq hinv'.symm).fderiv
    have hm : J F (G y) * J G y = 1 := by
      rw [J, J, ← LinearMap.toMatrix'_comp]
      change LinearMap.toMatrix' ((fderiv ℂ F (G y)).comp (fderiv ℂ G y)).toLinearMap = 1
      rw [← heq, fderiv_id]; simp
    rw [← Matrix.inv_eq_right_inv hm, Matrix.inv_def, hd, Ring.inverse_eq_inv]
  · refine ⟨f, g, polyF, polyG, ?_, ?_, ?_, ?_⟩
    · intro x; ext i; fin_cases i <;> simp [f, g]
    · intro x; ext i; fin_cases i <;> simp [f, g]
    · intro x; rw [df, det_fin_two]; simp
    · intro y hy
      have := congrFun (congrFun hy 1) 0
      simp [dg, df, adjugate_fin_two] at this
