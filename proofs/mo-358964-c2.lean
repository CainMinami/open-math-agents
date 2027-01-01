import OMAStatements.S_mo_358964_c2
import Mathlib

namespace W358964
open Polynomial Filter Topology

private lemma jdiff (M : ℝ[X][X]) : Differentiable ℝ (fun z : ℝ × ℝ => evalEval z.1 z.2 M) := by
  induction M using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add]; exact hp.add hq
  | monomial n a =>
    have : (fun z : ℝ × ℝ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z; simp [evalEval, eval_monomial]
    rw [this]
    exact (a.differentiable.comp differentiable_fst).mul (differentiable_snd.pow n)

private lemma chain (M : ℝ[X][X]) (x y : ℝ → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) (t : ℝ) :
    HasDerivAt (fun t => evalEval (x t) (y t) M)
      (deriv (fun s => evalEval s (y t) M) (x t) * deriv x t +
        deriv (fun s => evalEval (x t) s M) (y t) * deriv y t) t := by
  have h := (jdiff M (x t, y t)).hasFDerivAt
  set L := fderiv ℝ (fun z : ℝ × ℝ => evalEval z.1 z.2 M) (x t, y t) with hL
  have h1 : HasDerivAt (fun s => evalEval s (y t) M) (L (1, 0)) (x t) :=
    HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => evalEval z.1 z.2 M) (x t) h ((hasDerivAt_id (x t)).prodMk (hasDerivAt_const (x t) (y t)))
  have h2 : HasDerivAt (fun s => evalEval (x t) s M) (L (0, 1)) (y t) :=
    HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => evalEval z.1 z.2 M) (y t) h ((hasDerivAt_const (y t) (x t)).prodMk (hasDerivAt_id (y t)))
  have h3 : HasDerivAt (fun t => evalEval (x t) (y t) M) (L (deriv x t, deriv y t)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => evalEval z.1 z.2 M) t h ((hx t).hasDerivAt.prodMk (hy t).hasDerivAt)
  rw [h1.deriv, h2.deriv]
  convert h3 using 1
  have : ((deriv x t, deriv y t) : ℝ × ℝ) = deriv x t • (1, 0) + deriv y t • (0, 1) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma lim (c : ℝ) (Q : ℝ[X][X]) :
    Tendsto (fun s => evalEval (-s) (c * Real.exp (-s)) Q * Real.exp (-s)) atTop (𝓝 0) := by
  have he : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add, add_mul] using hp.add hq
  | monomial n a =>
    have h1 := (Polynomial.tendsto_div_exp_atTop (a.comp (-X))).mul ((he.const_mul c).pow n)
    rw [zero_mul] at h1
    refine h1.congr fun s => ?_
    simp [evalEval, eval_monomial, Real.exp_neg, div_eq_mul_inv]
    ring

private lemma trans (c : ℝ) (hc : c ≠ 0) : ∀ (n : ℕ) (P : ℝ[X][X]), P.natDegree ≤ n →
    (∀ t, evalEval t (c * Real.exp t) P = 0) → P = 0 := by
  have key : ∀ P : ℝ[X][X], (∀ t, evalEval t (c * Real.exp t) P = 0) → P.coeff 0 = 0 := by
    intro P h
    have h1 : ∀ s, ((P.coeff 0).comp (-X)).eval s =
        -c * (evalEval (-s) (c * Real.exp (-s)) P.divX * Real.exp (-s)) := fun s => by
      have h2 := h (-s)
      rw [← Polynomial.divX_mul_X_add P] at h2
      rw [evalEval_add, evalEval_mul, evalEval_X, evalEval_C] at h2
      simp only [eval_comp, eval_neg, eval_X]
      linarith
    have h3 : Tendsto (fun s => ((P.coeff 0).comp (-X)).eval s) atTop (𝓝 0) := by
      have := (lim c P.divX).const_mul (-c)
      rw [mul_zero] at this
      exact this.congr fun s => (h1 s).symm
    have h4 := ((Polynomial.tendsto_nhds_iff _).1 h3).1
    rw [leadingCoeff_eq_zero] at h4
    have h5 := congrArg (fun q : ℝ[X] => q.comp (-X)) h4
    simpa [comp_assoc] using h5
  intro n
  induction n with
  | zero =>
    intro P hP h
    rw [eq_C_of_natDegree_le_zero hP, key P h, C_0]
  | succ n ih =>
    intro P hP h
    have h0 := key P h
    have hd : P.divX = 0 := by
      refine ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) fun t => ?_
      have h2 := h t
      rw [← Polynomial.divX_mul_X_add P, h0, C_0, add_zero, evalEval_mul, evalEval_X] at h2
      exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hc (Real.exp_pos t).ne')
    rw [← Polynomial.divX_mul_X_add P, h0, hd]; simp

private lemma an (c : ℝ) (P : ℝ[X][X]) :
    AnalyticOnNhd ℝ (fun t => evalEval t (c * Real.exp t) P) Set.univ := by
  intro t _
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add]; exact hp.add hq
  | monomial n a =>
    have : (fun t => evalEval t (c * Real.exp t) (monomial n a)) = fun t => a.eval t * (c * Real.exp t) ^ n := by
      funext z; simp [evalEval, eval_monomial]
    rw [this]
    have h1 : AnalyticAt ℝ (fun t => a.eval t) t := by
      simpa using (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (A := ℝ) a) t (Set.mem_univ t)
    exact h1.mul ((analyticAt_const.mul (analyticAt_rexp)).pow n)

end W358964

open Polynomial W358964 in
theorem OMA.solution : type_of% @OMA.S_mo_358964_c2.main := by
  refine ⟨fun p q g M h1 h2 x y hx hy => ⟨fun h => ?_, ?_⟩, fun x y hx hy => ⟨fun h => ?_, ?_⟩, ?_⟩
  · refine ⟨evalEval (x 0) (y 0) M, fun t => ?_⟩
    refine is_const_of_deriv_eq_zero (fun t => (chain M x y hx hy t).differentiableAt) (fun t => ?_) t 0
    rw [(chain M x y hx hy t).deriv, h1, h2]
    linear_combination (evalEval (x t) (y t) g) * h t
  · rintro ⟨a, ha⟩ hg t
    have h3 := (chain M x y hx hy t).deriv
    rw [show (fun t => evalEval (x t) (y t) M) = fun _ => a from funext ha, deriv_const, h1, h2] at h3
    exact (mul_eq_zero.1 (show evalEval (x t) (y t) g * _ = 0 by linear_combination -h3)).resolve_left (hg t)
  · have hd : ∀ t, HasDerivAt (fun t => y t * Real.exp (-x t)) 0 t := fun t => by
      refine ((hy t).hasDerivAt.mul (hx t).hasDerivAt.neg.exp).congr_deriv ?_
      rw [h t]; ring
    refine ⟨y 0 * Real.exp (-x 0), fun t => ?_⟩
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    rw [← this, mul_assoc, ← Real.exp_add]; simp
  · rintro ⟨c, hc⟩ t
    have : y = fun t => c * Real.exp (x t) := funext hc
    rw [this, ((hx t).hasDerivAt.exp.const_mul c).deriv]; ring
  · intro P hP c u v hc huv
    by_contra hcon
    push Not at hcon
    refine hP (trans c hc _ P le_rfl fun t => ?_)
    have h0 : (fun t => evalEval t (c * Real.exp t) P) =ᶠ[nhds ((u + v) / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show u < (u + v) / 2 by linarith) (show (u + v) / 2 < v by linarith)] with s hs
      exact hcon s hs.1 hs.2
    exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (an c P) (fun _ _ => analyticAt_const) h0) t
