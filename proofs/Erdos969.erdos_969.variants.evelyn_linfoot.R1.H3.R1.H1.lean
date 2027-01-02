import OMAReductions.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1_H3_R1
import Mathlib

/-!
Analytic continuation of a discrete Abel transform.

New proof: Hanan Beer (@hananzlt).
Reduction and target formulation: Erik Byrwa (@ebyrwa), open-math-agents PR 2735.
The power-difference estimate is reused from Hanan Beer's proof of the sibling step
Erdos969.erdos_969.variants.evelyn_linfoot.R1.H3.R1.H2.

The identity-theorem setup and the upper/lower half-plane argument in
`OMA.solution` adapt the corresponding argument by Sky (@ChironTheCentaur),
HardyOmegaFC/Continuation.lean, commit 80d65168002a5c5903c5808f619f23f21a21f632:
https://github.com/ChironTheCentaur/rh-lab-divisor-problem/blob/80d65168002a5c5903c5808f619f23f21a21f632/HardyOmegaFC/Continuation.lean
The source was consulted through its preserved port in
open-math-agents/proofs/DirichletDivisorProblem.divisor_error_hardy.lean.

NOTICE: HardyDivisorOmega (standalone package), Copyright 2026 Sky
(GitHub: ChironTheCentaur). The original work in HardyOmegaFC/ is licensed under
the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0),
distributed on an AS IS basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
The adapted argument in this file is a modified version.

The coefficient bound gives a locally summable majorant on Re(s) > 1/4.
Absolute convergence identifies the Abel transform with the given L-series on
Re(s) > 2. The identity theorem extends that equality to each nonreal half-plane.
-/

theorem OMA.solution : OMA.R_Erdos969_erdos_969_variants_evelyn_linfoot_R1_H3_R1.H1 := by
  intro A c hbound hseries s hs him
  obtain ⟨C, hC, hbd⟩ := Asymptotics.bound_of_isBigO_nat_atTop hbound
  let u (n : ℕ) : ℂ := (((A n : ℝ) - c * n : ℝ) : ℂ)
  have hu (n : ℕ) : ‖u (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by positivity
    simpa only [u, Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_of_pos hp] using hbd hp.ne'
  let f (n : ℕ) (z : ℂ) : ℂ := u (n + 1) *
    (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  have hr (b : ℝ) (hb : b < -1) : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ b) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hb)
  have key (t : ℂ) (ht : 1 / 4 < t.re) :
      DifferentiableAt ℂ (fun z => ∑' n, f n z) t ∧ Summable (f · t) := by
    obtain ⟨a, ha, hat⟩ := exists_between ht
    let V : Set ℂ := {z | a < z.re ∧ ‖z‖ < ‖t‖ + 1}
    have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have htV : t ∈ V := ⟨hat, lt_add_one _⟩
    have hsum := (hr (1 / 4 - a - 1) (by linarith)).mul_left (C * (‖t‖ + 1))
    have hm (n : ℕ) (z : ℂ) (hz : z ∈ V) :
        ‖f n z‖ ≤ C * (‖t‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 - a - 1) := by
      have hx : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
      have hz0 : -z ≠ 0 := neg_ne_zero.2 fun h => by
        have := hz.1
        simp [h] at this
        linarith
      have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := ((n + 1 : ℕ) : ℝ)) (b := (n + 1 : ℕ) + 1)
        (C := (‖t‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-a - 1))
        (fun y hy => (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hz0).hasDerivWithinAt)
        (fun y hy => by
          have : 0 < y := by linarith [hy.1]
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos this]
          exact mul_le_mul hz.2.le
            ((Real.rpow_le_rpow_of_exponent_le (hx.trans hy.1) (by simp; linarith [hz.1])).trans
              (Real.rpow_le_rpow_of_nonpos (by positivity) hy.1 (by linarith)))
            (by positivity) (by positivity))
        _ (Set.right_mem_Icc.2 (by linarith))
      rw [norm_mul, show (1 / 4 : ℝ) - a - 1 = 1 / 4 + (-a - 1) by ring,
        Real.rpow_add (by positivity), mul_mul_mul_comm]
      exact mul_le_mul (hu n) (by norm_num [norm_sub_rev, add_assoc, one_add_one_eq_two] at h ⊢; exact h)
        (norm_nonneg _) (by positivity)
    exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun n => by apply Differentiable.differentiableOn; dsimp only [f]; fun_prop) hV hm).differentiableAt
      (hV.mem_nhds htV), hsum.of_norm_bounded fun n => hm n t htV⟩
  let U : Set ℂ := {z | 1 / 4 < z.re} ∩ {z | 0 < s.im * z.im}
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (by fun_prop))
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter
    (convex_halfSpace_gt (s.im • Complex.imLm).isLinear _)
  have hi (z : ℂ) (hz : z ∈ U) : z.im ≠ 0 := right_ne_zero_of_mul hz.2.ne'
  have h1 (z : ℂ) (hz : z ∈ U) : z ≠ 1 := fun h => hi z hz (by simp [h])
  have hF : DifferentiableOn ℂ
      (fun z => (c * riemannZeta z - A 0 + ∑' n, f n z) * riemannZeta (2 * z)) U := fun z hz => by
    have h2 : 2 * z ≠ 1 := fun h => hi z hz (by simpa using congrArg Complex.im h)
    exact ((((differentiableAt_riemannZeta (h1 z hz)).const_mul _).sub_const _ |>.add (key z hz.1).1).mul
      ((differentiableAt_riemannZeta h2).comp z (by fun_prop))).differentiableWithinAt
  have hG : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (h1 z hz)).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hUo)
    (hG.analyticOnNhd hUo) hUc.isPreconnected (z₀ := 3 + s.im * Complex.I)
    ⟨by norm_num, by simpa using mul_self_pos.2 him⟩ ?_ ⟨hs, mul_self_pos.2 him⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℝ) < (3 + s.im * Complex.I).re by norm_num)] with z (hz : 2 < z.re)
  have ha : Summable (fun n : ℕ => u (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-z)) :=
    ((hr (1 / 4 - z.re) (by linarith)).mul_left C).of_norm_bounded fun n => by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos n.succ_pos, sub_eq_add_neg,
        Real.rpow_add (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hu n) (by positivity)
  have hb := HasSum.zero_add (f := fun n : ℕ => u n * ((n + 1 : ℕ) : ℂ) ^ (-z))
    ((ha.hasSum.sub (key z (by linarith)).2.hasSum).congr_fun fun n => by dsimp only [f]; ring)
  have H := HasSum.zero_add (f := fun n : ℕ => ((A n : ℂ) - A (n - 1)) * (n : ℂ) ^ (-z))
    (((((hasSum_nat_add_iff' 1).2 (LSeriesHasSum_one (by linarith : 1 < z.re))).mul_left (c : ℂ)).add
      (ha.hasSum.sub hb)).congr_fun fun n => by
        simp [u, LSeries.term, Complex.cpow_neg]; ring)
  refine Eq.trans ?_ (hseries z (by linarith))
  congr 1
  rw [LSeries, tsum_congr (LSeries.term_def₀ (by simp) z), H.tsum_eq]
  simp [u]; ring
