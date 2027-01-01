import OMAStatements.S_mo_409283_c2
open OMA.S_mo_409283_c2

namespace LoopCalculation
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem dx {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun r => f (r,t)) (fderiv ℝ f (s,t) (1,0)) s :=
  (hf (s,t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

private theorem dy {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun r => f (s,r)) (fderiv ℝ f (s,t) (0,1)) t :=
  (hf (s,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

private theorem exchange {f : ℝ × ℝ → F} (hf : ContDiff ℝ 2 f)
    {a : F} (h : HasDerivAt (fun t => deriv (fun s => f (s,t)) 0) a 0) :
    HasDerivAt (fun s => deriv (fun t => f (s,t)) 0) a 0 := by
  have df := hf.differentiable (by decide)
  have ddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)
  have hx := (dx ddf 0 0).clm_apply (hasDerivAt_const (0 : ℝ) ((0,1) : ℝ × ℝ))
  have hy := (dy ddf 0 0).clm_apply (hasDerivAt_const (0 : ℝ) ((1,0) : ℝ × ℝ))
  simp only [map_zero, add_zero] at hx hy
  simp only [(dx df 0 _).deriv] at h
  rw [h.unique hy, (hf.contDiffAt (x := (0,0))).isSymmSndFDerivAt (by simp) (0,1) (1,0)]
  simp only [(dy df _ 0).deriv]
  exact hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ChartData E} {u v : E} (T : Rectangle C u v)

private theorem first (s : ℝ) :
    deriv (defect T s) 0 = T.back (s,0) *
      (deriv (fun t => T.P (s,t)) 0 + T.P (s,0) * (-C.Γ 0 v) -
        (-C.Γ (point u v s 0) v) * T.P (s,0)) := by
  have hp := (dy (T.regP.differentiable (by decide)) s 0).differentiableAt.hasDerivAt
  have hb := dy (T.regBack.differentiable (by decide)) s 0
  have hq := T.vertical 0 0
  have hqs := T.vertical s 0
  simp only [point, zero_smul, add_zero, T.startQ, mul_one] at hq
  simp only [T.startQ, mul_one] at hqs
  have h := (hb.fun_mul ((hp.fun_mul hq).sub (hqs.mul_const (T.P (s,0))))).deriv
  have he : defect T s = fun t => T.back (s,t) *
      (T.P (s,t) * T.Q (0,t) - T.Q (s,t) * T.P (s,0)) := by
    funext t
    rw [mul_sub, T.inversePath]
    rfl
  rw [he]
  simpa only [Pi.sub_apply, T.startQ, mul_one, one_mul, sub_self, mul_zero, zero_add] using h

private theorem recover : infinitesimal T = riemann C u v := by
  let A := fun t : ℝ => C.Γ (point u v 0 t) u
  let B := fun s : ℝ => C.Γ (point u v s 0) v
  have dg := C.smoothConnection.differentiable (by simp)
  have da : Differentiable ℝ A := by unfold A point; fun_prop
  have db : Differentiable ℝ B := by unfold B point; fun_prop
  have hP : (fun t => deriv (fun s => T.P (s,t)) 0) = fun t => -A t := by
    funext t
    rw [(T.horizontal 0 t).deriv, T.startP, mul_one]
  have hm : HasDerivAt (fun s => deriv (fun t => T.P (s,t)) 0) (-deriv A 0) 0 := by
    apply exchange T.regP
    rw [hP]
    exact (da 0).hasDerivAt.neg
  have hp := T.horizontal 0 0
  simp only [T.startP, mul_one, point, zero_smul, add_zero] at hp
  have h := (dx (T.regBack.differentiable (by decide)) 0 0).fun_mul
    ((hm.add (hp.mul_const (-C.Γ 0 v))).sub (((db 0).hasDerivAt.neg).fun_mul hp))
  have hb := T.inversePath 0 0
  simp only [T.startP, T.startQ, mul_one] at hb
  unfold infinitesimal
  simp only [first T]
  refine h.deriv.trans ?_
  have b0 : B 0 = C.Γ 0 v := by simp [B, point]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, deriv_const, hb, T.startP, b0,
    mul_one, one_mul, zero_add, sub_self, mul_zero, neg_mul, mul_neg, neg_neg]
  unfold riemann A B
  abel
end LoopCalculation

theorem OMA.solution : type_of% @OMA.S_mo_409283_c2.main := by
  intro E _ _ _ C u v T
  have h := LoopCalculation.recover T
  exact ⟨h, fun _ _ _ => by rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
