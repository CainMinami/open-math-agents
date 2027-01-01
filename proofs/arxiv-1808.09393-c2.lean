import OMAStatements.S_arxiv_1808_09393_c2
import Mathlib

namespace WB03E
open OMA.S_arxiv_1808_09393_c2

lemma cube (c : ℝ) (ψ : ℝ → ℝ) : (fun y => (c * ψ y) ^ 3) = fun y => c ^ 3 * ψ y ^ 3 := by
  funext y; ring

lemma A_deriv (lam a t : ℝ) (hl : 0 < lam) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (A lam a) (-(lam * A lam a t ^ 5)) t := by
  have hu : 0 < a⁻¹ ^ 4 + 4 * lam * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => a⁻¹ ^ 4 + 4 * lam * s) (4 * lam) t := by
    have := ((hasDerivAt_id t).const_mul (4 * lam)).const_add (a⁻¹ ^ 4)
    simpa using this
  have h2 := h1.rpow_const (p := -(1 : ℝ) / 4) (Or.inl hu.ne')
  unfold A
  convert h2 using 1
  have e : (a⁻¹ ^ 4 + 4 * lam * t) ^ (-(1 : ℝ) / 4 - 1) =
      ((a⁻¹ ^ 4 + 4 * lam * t) ^ (-(1 : ℝ) / 4)) ^ 5 := by
    rw [← Real.rpow_natCast ((a⁻¹ ^ 4 + 4 * lam * t) ^ (-(1 : ℝ) / 4)) 5, ← Real.rpow_mul hu.le]
    norm_num
  rw [e]
  ring

end WB03E

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_09393_c2.main := by
  intro lam a Ω ψ hl ha heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_arxiv_1808_09393_c2.A
    have : a⁻¹ ^ 4 + 4 * lam * 0 = (a ^ 4)⁻¹ := by rw [inv_pow]; ring
    rw [this, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  · intro x hx t ht
    have hd := (WB03E.A_deriv lam a t hl ha ht).mul_const (ψ x)
    refine hd.congr_deriv ?_
    rw [WB03E.cube, iteratedDeriv_const_mul_field]
    have := heq x hx
    have e : (OMA.S_arxiv_1808_09393_c2.A lam a t * ψ x) ^ 2 *
        (OMA.S_arxiv_1808_09393_c2.A lam a t ^ 3 * iteratedDeriv 4 (fun y => ψ y ^ 3) x) =
        OMA.S_arxiv_1808_09393_c2.A lam a t ^ 5 * ψ x *
          (ψ x * iteratedDeriv 4 (fun y => ψ y ^ 3) x) := by ring
    rw [e, this]
    ring
  · intro x t h0
    rw [h0, mul_zero]
  · intro x t h0
    rw [WB03E.cube, iteratedDeriv_const_mul_field, h0, mul_zero]
