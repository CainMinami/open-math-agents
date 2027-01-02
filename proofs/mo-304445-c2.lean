import OMAStatements.S_mo_304445_c2
import Mathlib

namespace MO304445K
open OMA.S_mo_304445_c2 Complex

lemma term (L : ℝ) (hL : 0 < L) (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    ((((2 * Real.pi * n / L) ^ 2 : ℝ)) : ℂ) ^ (-s)
      = ((L / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * s) * (1 / (n : ℂ) ^ (2 * s)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx : (0:ℝ) < 2 * Real.pi * n / L := by positivity
  have hy : (0:ℝ) < L / (2 * Real.pi) := by positivity
  have h1 : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [h1, cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0:ℝ) < _).ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hn'.ne'), one_div, ← Complex.exp_neg, ← Complex.exp_add,
    ← ofReal_log (by positivity), ← ofReal_log hy.le, ← ofReal_log hn'.le]
  congr 1
  have : Real.log ((2 * Real.pi * n / L) ^ 2)
      = -2 * Real.log (L / (2 * Real.pi)) + 2 * Real.log n := by
    rw [Real.log_pow, show 2 * Real.pi * n / L = n / (L / (2 * Real.pi)) by field_simp,
      Real.log_div hn'.ne' hy.ne']
    push_cast; ring
  rw [this]; push_cast; ring

lemma series (L : ℝ) (hL : 0 < L) (s : ℂ) (hs : 1 / 2 < s.re) :
    HasSum (fun k => ((circleEigenvalue L k : ℝ) : ℂ) ^ (-s)) (circleZeta L s) := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  have h0 : (2 * s) ≠ 0 := by intro h; rw [h] at h2; simp at h2; linarith
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (2 * s)) := by
    rwa [Complex.summable_one_div_nat_cpow]
  have hz : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ (2 * s)) (riemannZeta (2 * s)) := by
    have := ((summable_nat_add_iff 1).2 hsum).hasSum
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2]
    simpa using this
  have hz' := hz.mul_left (((L / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * s))
  let g : ℤ → ℂ := fun k => if k = 0 then 0 else (((2 * Real.pi * k / L) ^ 2 : ℝ) : ℂ) ^ (-s)
  have hg : HasSum g (circleZeta L s) := by
    have h1 : HasSum (fun n : ℕ => g (n + 1))
        (((L / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * s) * riemannZeta (2 * s)) := by
      refine hz'.congr_fun fun n => ?_
      have : ((n : ℤ) + 1) ≠ 0 := by omega
      simp only [g, this, if_false]
      rw [← term L hL s (n + 1) (by omega)]
      push_cast; rfl
    have h3 : HasSum (fun n : ℕ => g (-(n + 1)))
        (((L / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * s) * riemannZeta (2 * s)) := by
      refine h1.congr_fun fun n => ?_
      have a : ((n : ℤ) + 1) ≠ 0 := by omega
      have b : -((n : ℤ) + 1) ≠ 0 := by omega
      simp only [g, a, b, if_false]
      congr 2
      push_cast; ring
    have := HasSum.of_add_one_of_neg_add_one h1 h3
    convert this using 1
    simp [g, circleZeta]; ring
  have hinj : Function.Injective (Subtype.val : {k : ℤ // k ≠ 0} → ℤ) := Subtype.val_injective
  have := (hinj.hasSum_iff (f := g) (a := circleZeta L s) (by
    intro x hx
    have : x = 0 := by
      by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩
    simp [g, this])).2 hg
  convert this using 2 with k
  simp [g, k.2, circleEigenvalue]

lemma hasDeriv (L : ℝ) (hL : 0 < L) :
    HasDerivAt (circleZeta L) (-(2 * Real.log L : ℝ)) 0 := by
  have hy : (0:ℝ) < L / (2 * Real.pi) := by positivity
  have h1 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul 2
  have h2 : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (deriv riemannZeta 0 * 2) 0 := by
    have : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * 0) := by
      rw [mul_zero]; exact (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    exact this.comp (0:ℂ) h1
  have h3 := h1.const_cpow (c := ((L / (2 * Real.pi) : ℝ) : ℂ))
    (Or.inl (by exact_mod_cast hy.ne'))
  have h4 := (h3.const_mul 2).mul h2
  refine HasDerivAt.congr_deriv (f := circleZeta L) h4 ?_
  · simp only [mul_zero, cpow_zero, riemannZeta_zero, deriv_riemannZeta_zero]
    rw [← ofReal_log hy.le, Real.log_div hL.ne' (by positivity)]
    rw [show (2 * (Real.pi:ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log (by positivity)]
    push_cast; ring

lemma expDeriv (L : ℝ) (hL : 0 < L) : Complex.exp (-deriv (circleZeta L) 0) = (L : ℂ) ^ 2 := by
  rw [(hasDeriv L hL).deriv, neg_neg, ← ofReal_exp, two_mul, Real.exp_add, Real.exp_log hL]
  push_cast; ring

lemma fin_det (m : ℕ) (ev : Fin m → ℝ) (h : ∀ i, 0 < ev i) :
    Complex.exp (-deriv (finiteZeta ev) 0) = ((∏ i, ev i : ℝ) : ℂ) := by
  have h1 : HasDerivAt (finiteZeta ev) (∑ i, -(Real.log (ev i) : ℂ)) 0 := by
    have : finiteZeta ev = fun s => ∑ i, ((ev i : ℝ) : ℂ) ^ (-s) := rfl
    rw [this]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := ((hasDerivAt_id (0:ℂ)).neg).const_cpow (c := ((ev i : ℝ) : ℂ))
      (Or.inl (by exact_mod_cast (h i).ne'))
    refine this.congr_deriv ?_
    simp [ofReal_log (h i).le]
  rw [h1.deriv, Finset.sum_neg_distrib, neg_neg, Complex.exp_sum, ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ofReal_exp, Real.exp_log (h i)]

lemma cyc_norm (m : ℕ) (k : Fin m) : cycleEigenvalue m k =
    ‖1 - Complex.exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ^ ((k : ℕ) + 1)‖ ^ 2 := by
  have : Complex.exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ^ ((k : ℕ) + 1)
      = Complex.exp (((2 * Real.pi * ((k : ℕ) + 1) / (m + 1) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    cycleEigenvalue]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * ((k : ℕ) + 1) / (m + 1))
  nlinarith

lemma cyc (m : ℕ) : (∀ k, 0 < cycleEigenvalue m k) ∧ ∏ k, cycleEigenvalue m k = ((m : ℝ) + 1) ^ 2 := by
  have hp := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  constructor
  · intro k
    rw [cyc_norm]
    have : 1 - Complex.exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ^ ((k : ℕ) + 1) ≠ 0 := by
      rw [sub_ne_zero]
      exact (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    positivity
  · have h := hp.prod_one_sub_pow_eq_order
    simp_rw [cyc_norm]
    rw [Finset.prod_pow, ← norm_prod, Fin.prod_univ_eq_prod_range
      (fun k => 1 - Complex.exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ^ (k + 1)) m, h]
    congr 1
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

end MO304445K

open MO304445K OMA.S_mo_304445_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_304445_c2.main := by
  refine ⟨fun L hL => ⟨series L hL, ?_, expDeriv L hL, ?_⟩, fin_det, fun m => ⟨(cyc m).1, ?_⟩⟩
  · intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 2 * s) s := by fun_prop
    have hy : ((L / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      have : (0:ℝ) < L / (2 * Real.pi) := by positivity
      exact_mod_cast this.ne'
    have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s)) s :=
      (differentiableAt_riemannZeta (by
        intro h; apply hs; rw [eq_div_iff two_ne_zero, mul_comm]; exact h)).comp s h1
    exact ((h1.const_cpow (Or.inl hy)).const_mul 2).mul h2
  · rw [expDeriv L hL]
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  · rw [fin_det m _ (cyc m).1, (cyc m).2]
    have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast; field_simp
