import OMAStatements.S_arxiv_2112_04275_c2
import Mathlib

namespace AltNExp

open OMA.S_arxiv_2112_04275_c2

/-- The derivative of the branch map. -/
noncomputable def dBranch (N d : ℕ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prodMap ((-(N : ℝ) / p.1 ^ 2) • ContinuousLinearMap.id ℝ ℝ)
    ((-(N : ℝ) / ((d : ℝ) + p.2) ^ 2) • ContinuousLinearMap.id ℝ ℝ)

lemma hasFDeriv (N d : ℕ) (p : ℝ × ℝ) (h1 : p.1 ≠ 0) (h2 : (d : ℝ) + p.2 ≠ 0) :
    HasFDerivAt (branch N d) (dBranch N d p) p := by
  have e1 : HasDerivAt (fun x : ℝ => (N : ℝ) / x - d) (-(N : ℝ) / p.1 ^ 2) p.1 := by
    have := ((hasDerivAt_inv h1).const_mul (N : ℝ)).sub_const (d : ℝ)
    have hf : (fun x : ℝ => (N : ℝ) / x - d) = fun x => (N : ℝ) * x⁻¹ - d := by
      funext x; rw [div_eq_mul_inv]
    rw [hf]; exact this.congr_deriv (by ring)
  have e2 : HasDerivAt (fun y : ℝ => (N : ℝ) / (d + y)) (-(N : ℝ) / ((d : ℝ) + p.2) ^ 2) p.2 := by
    have h := ((hasDerivAt_inv h2).comp p.2 ((hasDerivAt_id p.2).const_add (d : ℝ))).const_mul
      (N : ℝ)
    have hf : (fun y : ℝ => (N : ℝ) / (d + y)) =
        fun y => (N : ℝ) * ((fun y : ℝ => y⁻¹) ∘ HAdd.hAdd (d : ℝ)) y := by
      funext y; simp only [Function.comp]; rw [div_eq_mul_inv]
    rw [hf]; exact h.congr_deriv (by ring)
  have := (e1.hasFDerivAt.comp p hasFDerivAt_fst).prodMk (e2.hasFDerivAt.comp p hasFDerivAt_snd)
  refine HasFDerivAt.congr_fderiv (f := branch N d) this ?_
  ext <;> simp [dBranch, mul_comm]

lemma det_dBranch (N d : ℕ) (p : ℝ × ℝ) :
    (dBranch N d p).det = (-(N : ℝ) / p.1 ^ 2) * (-(N : ℝ) / ((d : ℝ) + p.2) ^ 2) := by
  unfold dBranch ContinuousLinearMap.det
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp

lemma injOn (N d : ℕ) (hN : 0 < N) (A : Set (ℝ × ℝ))
    (hA : A ⊆ {p | 0 < p.1 ∧ 0 < (d : ℝ) + p.2}) : Set.InjOn (branch N d) A := by
  intro p hp q hq h
  have hp' := hA hp
  have hq' := hA hq
  simp only [Set.mem_ofPred_eq] at hp' hq'
  simp only [branch, Prod.mk.injEq] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := h
  have a1 : (N : ℝ) / p.1 = N / q.1 := by linarith
  have a1' : p.1 = q.1 := by
    rw [div_eq_div_iff hp'.1.ne' hq'.1.ne'] at a1
    have := mul_left_cancel₀ hN'.ne' a1
    linarith
  rw [div_eq_div_iff hp'.2.ne' hq'.2.ne'] at h2
  have := mul_left_cancel₀ hN'.ne' h2
  exact Prod.ext a1' (by linarith)

end AltNExp

open AltNExp OMA.S_arxiv_2112_04275_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04275_c2.main := by
  intro N d hN A hAm hA
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hAm
    (fun p hp => (hasFDeriv N d p (hA hp).1.ne' (hA hp).2.ne').hasFDerivWithinAt)
    (injOn N d hN A hA)]
  refine setIntegral_congr_fun hAm fun p hp => ?_
  obtain ⟨h1, h2⟩ := hA hp
  rw [det_dBranch, smul_eq_mul]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_pos (by
    have : 0 < (N : ℝ) / p.1 ^ 2 * ((N : ℝ) / ((d : ℝ) + p.2) ^ 2) := by positivity
    linarith [show (-(N : ℝ) / p.1 ^ 2) * (-(N : ℝ) / ((d : ℝ) + p.2) ^ 2) =
      (N : ℝ) / p.1 ^ 2 * ((N : ℝ) / ((d : ℝ) + p.2) ^ 2) by ring])]
  simp only [density, branch]
  have e : (N : ℝ) + ((N : ℝ) / p.1 - d) * ((N : ℝ) / (d + p.2)) =
      (N : ℝ) * ((N : ℝ) + p.1 * p.2) / (p.1 * ((d : ℝ) + p.2)) := by
    field_simp
    ring
  rw [e]
  by_cases h0 : (N : ℝ) + p.1 * p.2 = 0
  · rw [h0]; simp
  · field_simp
