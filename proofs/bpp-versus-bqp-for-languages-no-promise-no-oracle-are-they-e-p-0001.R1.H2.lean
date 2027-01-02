import OMAReductions.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1
import Mathlib

/-! Uniform superpositions and classical output statistics. -/

open OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001

lemma fold_linear (k m : ℕ) (a : ℂ) (R : List Gate)
    (v : (Fin k → Bool) → (Fin m → Bool) → ℂ) :
    R.foldl (fun ψ g => (g.matrix m).mulVec ψ) (a • ∑ r, v r) =
      a • ∑ r, R.foldl (fun ψ g => (g.matrix m).mulVec ψ) (v r) := by
  induction R generalizing v with
  | nil => rfl
  | cons g R ih =>
    simp only [List.foldl_cons, Matrix.mulVec_smul, Matrix.mulVec_sum]
    exact ih (fun r => (g.matrix m).mulVec (v r))

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1.H2 := by
  intro m k R v u f hu hf hv
  dsimp only
  rw [fold_linear]
  simp_rw [hv]
  let a := ((Real.sqrt 2 : ℂ)⁻¹) ^ k
  have ha : ‖a‖ ^ 2 = 1 / (2:ℝ)^k := by
    unfold a
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, Nat.mul_comm, pow_mul,
      inv_pow, Real.sq_sqrt (by norm_num), inv_pow, one_div]
  let ψ : (Fin m → Bool) → ℂ := a • ∑ r, Pi.single (u r) 1
  let F : (Fin m → Bool) → ℝ := fun b => if wire b 0 then ‖ψ b‖^2 else 0
  have out (r : Fin k → Bool) : ψ (u r) = a := by
    simp [ψ, Finset.sum_apply, Pi.single_apply, hu.eq_iff]
  have off (b : Fin m → Bool) (hb : b ∉ Finset.univ.image u) : F b = 0 := by
    have ne (r) : b ≠ u r := fun h => hb (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,h.symm⟩)
    simp [F, ψ, Finset.sum_apply, Pi.single_apply, ne]
  change ∑ b, F b = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image u)) (fun b _ => off b),
    Finset.sum_image hu.injOn]
  have hval (r) : F (u r) = if f r = true then 1 / (2:ℝ)^k else 0 := by
    unfold F
    rw [out, hf, ha]
  simp_rw [hval]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring
