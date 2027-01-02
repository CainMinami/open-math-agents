import OMAReductions.R_wp_selberg_s_1_4_conjecture_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Coprime.Lemmas

open MeasureTheory Complex Filter Topology Set
open scoped Real ContDiff MatrixGroups UpperHalfPlane Pointwise

noncomputable section
namespace OMA.SelbergPeriod

-- Conformal change of coordinates, adapted from the parent reduction.
private def mobiusC (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
    (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))

private lemma mobiusC_eq_smul (g : SL(2, ℤ)) (z : ℍ) :
    mobiusC g (z : ℂ) = ((g • z : ℍ) : ℂ) := by
  simp [mobiusC, UpperHalfPlane.specialLinearGroup_apply]

private lemma mobiusC_denom_ne_zero (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  let τ : ℍ := ⟨z, hz⟩
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ

private lemma mobiusC_im_eq (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (mobiusC g z).im = z.im / Complex.normSq (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
  let τ : ℍ := ⟨z, hz⟩
  have h1 : mobiusC g (τ : ℂ) = ((g • τ : ℍ) : ℂ) := mobiusC_eq_smul g τ
  have h2 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val = 1 := by simp
  have hsm : (g • τ : ℍ) = (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ := rfl
  rw [h1, hsm]
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, hdet, τ] using h2

private lemma mobiusC_im_pos (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobiusC g z).im := by
  rw [mobiusC_im_eq g hz]
  exact div_pos hz (Complex.normSq_pos.mpr (mobiusC_denom_ne_zero g hz))

private lemma T_pow_entries (n : ℕ) :
    (ModularGroup.T ^ n : SL(2, ℤ)) 0 0 = 1 ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 0 1 = (n : ℤ) ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    have hT00 : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 := by simp [ModularGroup.T]
    have hT01 : (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 := by simp [ModularGroup.T]
    have hT10 : (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 := by simp [ModularGroup.T]
    have hT11 : (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by simp [ModularGroup.T]
    have hmul : ∀ i j : Fin 2, (ModularGroup.T ^ (n + 1) : SL(2, ℤ)) i j =
        (ModularGroup.T ^ n : SL(2, ℤ)) i 0 * (ModularGroup.T : SL(2, ℤ)) 0 j +
        (ModularGroup.T ^ n : SL(2, ℤ)) i 1 * (ModularGroup.T : SL(2, ℤ)) 1 j := fun i j => by
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul 0 0, h00, h01, hT00, hT10]; ring
    · rw [hmul 0 1, h00, h01, hT01, hT11]; push_cast; ring
    · rw [hmul 1 0, h10, h11, hT00, hT10]; ring
    · rw [hmul 1 1, h10, h11, hT01, hT11]; ring

private lemma mobiusC_T_pow (k : ℕ) (z : ℂ) :
    mobiusC (ModularGroup.T ^ k) z = z + (k : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := T_pow_entries k
  simp [mobiusC, h00, h01, h10, h11]

private lemma hasDerivAt_mobiusC (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (mobiusC g) ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ z := by
  have hd : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := mobiusC_denom_ne_zero g hz
  have hnum : HasDerivAt (fun w : ℂ => ((g 0 0 : ℤ) : ℂ) * w + ((g 0 1 : ℤ) : ℂ))
      ((g 0 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 0 0 : ℤ) : ℂ)).add_const ((g 0 1 : ℤ) : ℂ)
  have hden : HasDerivAt (fun w : ℂ => ((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ))
      ((g 1 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 1 0 : ℤ) : ℂ)).add_const ((g 1 1 : ℤ) : ℂ)
  have hq := hnum.div hden hd
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hdetC : ((g 0 0 : ℤ) : ℂ) * ((g 1 1 : ℤ) : ℂ) -
      ((g 0 1 : ℤ) : ℂ) * ((g 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast hdetZ
  have hsimp : (((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
      (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ)) /
      (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2 =
      ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    have hnum_eq : ((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
        (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ) = 1 := by
      linear_combination hdetC
    rw [hnum_eq, one_div]
  rw [hsimp] at hq
  exact hq

private lemma contDiffOn_mobiusC (g : SL(2, ℤ)) :
    ContDiffOn ℂ ∞ (mobiusC g) {z : ℂ | 0 < z.im} := by
  have h1 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  have h2 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact h1.div h2 fun _ hz => mobiusC_denom_ne_zero g hz

private lemma contDiffOn_comp_mobiusC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => f (mobiusC g z)) {z : ℂ | 0 < z.im} :=
  hf.comp ((contDiffOn_mobiusC g).restrict_scalars ℝ) fun _ hz => mobiusC_im_pos g hz

private lemma T_pow_mem_gamma (N : ℕ) : ModularGroup.T ^ N ∈ CongruenceSubgroup.Gamma N := by
  obtain ⟨h00, h01, h10, h11⟩ := T_pow_entries N
  rw [CongruenceSubgroup.Gamma_mem]
  simp [h00, h01, h10, h11]

private lemma gamma_inv_comp_mobiusC {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) :
    ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (mobiusC g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)) = f (mobiusC g (z : ℂ)) := by
  intro γ z
  have hconj : g * (γ : SL(2, ℤ)) * g⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem (γ : SL(2, ℤ)) γ.2 g
  have h1 := hinv ⟨g * (γ : SL(2, ℤ)) * g⁻¹, hconj⟩ (g • z)
  have hact : (g * (γ : SL(2, ℤ)) * g⁻¹) • (g • z) = g • ((γ : SL(2, ℤ)) • z) := by
    rw [← mul_smul, ← mul_smul]; simp [mul_assoc]
  rw [hact] at h1
  rw [mobiusC_eq_smul g ((γ : SL(2, ℤ)) • z), mobiusC_eq_smul g z]
  exact h1

private lemma periodic_of_gamma_inv {N : ℕ} {f : ℂ → ℂ}
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => f (mobiusC g ((x : ℂ) + (y : ℂ) * I))) (N : ℝ) := by
  intro x
  have him : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
  let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, him⟩
  have h1 := gamma_inv_comp_mobiusC hf_inv g ⟨ModularGroup.T ^ N, T_pow_mem_gamma N⟩ τ
  have h2 : (((ModularGroup.T ^ N : SL(2, ℤ)) • τ : ℍ) : ℂ) =
      (((x + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← mobiusC_eq_smul, mobiusC_T_pow]
    simp only [τ, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [h2] at h1
  exact h1

private lemma iteratedFDeriv_two_apply_eq_deriv2 {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![v, v] = deriv (deriv (fun t : ℝ => f (z + (t : ℝ) • v))) 0 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ => z + (t : ℝ) • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd1 : (deriv (fun s : ℝ => f (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v) := by
    have hcont : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 := hline.continuous.continuousAt
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (z + (t : ℝ) • v) := by
      have hf1 : ContDiffAt ℝ 1 f z := hf.of_le (by norm_num)
      have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 f y := hf1.eventually (by norm_num)
      have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
      exact (hcont.eventually (h0.symm ▸ hopen)).mono fun t ht => ht.differentiableAt (by norm_num)
    exact hnhds.mono fun t ht => by
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact (ht.hasFDerivAt.comp_hasDerivAt t hlt).deriv
  rw [hd1.deriv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v)
      ((fderiv ℝ (fderiv ℝ f) z v) v) 0 := by
    have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + ((0 : ℝ) : ℝ) • v) := by
      simpa using hf'.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0
      (hf'0.comp_hasDerivAt 0 hlt0)
  rw [hcomp.deriv, iteratedFDeriv_two_apply]
  rfl

private lemma laplacian_comp_holomorphic {f h : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (h z)) (hh : ContDiffAt ℂ 2 h z) :
    Laplacian.laplacian (f ∘ h) z = ‖deriv h z‖ ^ 2 • Laplacian.laplacian f (h z) := by
  have hhR : ContDiffAt ℝ 2 h z := hh.restrict_scalars ℝ
  have hfh : ContDiffAt ℝ 2 (f ∘ h) z := hf.comp z hhR
  have h1 : ∀ v : ℂ, iteratedFDeriv ℝ 2 (f ∘ h) z ![v, v] =
      iteratedFDeriv ℝ 2 f (h z) ![fderiv ℝ h z v, fderiv ℝ h z v] +
      fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![v, v]) := by
    intro v
    have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
    have hcont_l : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hfh_line : (deriv (fun s : ℝ => f (h (z + (s : ℝ) • v)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v))
          (deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)) := by
      have hh_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (z + (t : ℝ) • v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      have hf_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (h (z + (t : ℝ) • v)) := by
        have hopen : ∀ᶠ y in 𝓝 (h z), ContDiffAt ℝ 1 f y :=
          (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        have hcomp_c : ContinuousAt (fun t : ℝ => h (z + (t : ℝ) • v)) 0 :=
          ContinuousAt.comp (g := h) (f := fun t : ℝ => z + (t : ℝ) • v)
            (by simpa [h0] using hhR.continuousAt) hcont_l
        have h0h : h (z + ((0 : ℝ) : ℝ) • v) = h z := by simp
        exact (hcomp_c.eventually (h0h.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      filter_upwards [hh_ev, hf_ev] with t hht hft
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      have hhl : HasDerivAt (fun s : ℝ => h (z + (s : ℝ) • v)) (fderiv ℝ h (z + (t : ℝ) • v) v) t :=
        hht.hasFDerivAt.comp_hasDerivAt t hlt
      rw [hhl.deriv]
      exact (hft.hasFDerivAt.comp_hasDerivAt t hhl).deriv
    rw [iteratedFDeriv_two_apply_eq_deriv2 hfh v, iteratedFDeriv_two_apply_eq_deriv2 hhR v]
    change deriv (deriv (fun t : ℝ => f (h (z + (t : ℝ) • v)))) 0 = _
    rw [hfh_line.deriv_eq]
    have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hhl0 : HasDerivAt (fun t : ℝ => h (z + (t : ℝ) • v)) (fderiv ℝ h z v) 0 := by
      have hh0 : HasFDerivAt h (fderiv ℝ h z) (z + ((0 : ℝ) : ℝ) • v) := by
        simpa [h0] using (hhR.differentiableAt (by norm_num)).hasFDerivAt
      exact hh0.comp_hasDerivAt 0 hlt0
    have hF1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v)))
        (fderiv ℝ (fderiv ℝ f) (h z) (fderiv ℝ h z v)) 0 := by
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) (h z) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (h z))
          (h (z + ((0 : ℝ) : ℝ) • v)) := by
        simpa [h0] using hf'.hasFDerivAt
      exact hf'0.comp_hasDerivAt 0 hhl0
    have hF2 : HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)
        (deriv (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) 0) 0 := by
      have hh' : DifferentiableAt ℝ (fderiv ℝ h) z :=
        (hhR.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht => by
          have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
            simpa using ((hasDerivAt_id t).smul_const v).const_add z
          exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlt).deriv
      have hdiff_rhs : HasDerivAt (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v)
          ((fderiv ℝ (fderiv ℝ h) z v) v) 0 := by
        have hh'0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z)
            (z + ((0 : ℝ) : ℝ) • v) := by
          simpa [h0] using hh'.hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0
          (hh'0.comp_hasDerivAt 0 hlt0)
      have hdiff_lhs := hdiff_rhs.congr_of_eventuallyEq hev
      exact hdiff_lhs.deriv ▸ hdiff_lhs
    have hprod := hF1.clm_apply hF2
    rw [hprod.deriv, hhl0.deriv, iteratedFDeriv_two_apply]
    simp
  have hharm : iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I] = 0 := by
    have hC1 : ∀ v w : ℂ, iteratedFDeriv ℝ 2 h z ![v, w] =
        iteratedFDeriv ℂ 2 h z ![v, w] := by
      intro v w
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hh' : DifferentiableAt ℂ (fderiv ℂ h) z :=
        (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (fderiv ℝ h) =ᶠ[𝓝 z] (fun u => (fderiv ℂ h u).restrictScalars ℝ) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ 1 h y :=
          (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact hopen.mono fun u hu =>
          ((hu.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hev.fderiv_eq]
      let L : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun T => T.restrictScalars ℝ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 fun T => by
            rw [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => T.le_opNorm x
      have hcomp : HasFDerivAt (fun u => (fderiv ℂ h u).restrictScalars ℝ)
          (L.comp ((fderiv ℂ (fderiv ℂ h) z).restrictScalars ℝ)) z :=
        L.hasFDerivAt.comp z (hh'.hasFDerivAt.restrictScalars ℝ)
      rw [hcomp.fderiv]
      rfl
    rw [hC1 1 1, hC1 I I]
    have hI2 : iteratedFDeriv ℂ 2 h z ![I, I] = (I * I) • iteratedFDeriv ℂ 2 h z ![1, 1] := by
      have hmap : ![I, I] = fun k : Fin 2 => I • (![1, 1] : Fin 2 → ℂ) k := by
        ext k; fin_cases k <;> simp
      rw [hmap, (iteratedFDeriv ℂ 2 h z).map_smul_univ]; simp
    rw [hI2, I_mul_I]; simp
  have hfd : ∀ v : ℂ, fderiv ℝ h z v = deriv h z * v := by
    intro v
    have hR := ((hh.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hR]; simp [mul_comm]
  let w : ℂ := deriv h z
  have hB : iteratedFDeriv ℝ 2 f (h z) ![w, w] +
      iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] =
      ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ f) (h z)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply]
    change B w w + B (w * I) (w * I) = ‖w‖ ^ 2 • (B 1 1 + B I I)
    let a : ℝ := w.re
    let b : ℝ := w.im
    have hw_eq : w = a • (1 : ℂ) + b • I := by apply Complex.ext <;> simp [a, b]
    have hwI_eq : w * I = (-b) • (1 : ℂ) + a • I := by apply Complex.ext <;> simp [a, b]
    have hnorm : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [a, b]; ring
    rw [hnorm, hwI_eq, hw_eq]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_add, add_smul, smul_smul]
    module
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h1 1, h1 I, hfd 1, hfd I, mul_one]
  calc (iteratedFDeriv ℝ 2 f (h z) ![w, w] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1])) +
      (iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![I, I]))
      = (iteratedFDeriv ℝ 2 f (h z) ![w, w] + iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I]) +
        fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I]) := by
        rw [map_add]; abel
    _ = ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
        rw [hB, hharm, map_zero, add_zero]

private lemma hypLaplacian_comp_mobiusC {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) (z : ℍ) :
    (-(z.im ^ 2)) • Laplacian.laplacian (fun w => f (mobiusC g w)) (z : ℂ) =
      (-((g • z : ℍ).im ^ 2)) • Laplacian.laplacian f ((g • z : ℍ) : ℂ) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hle2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfz : ContDiffAt ℝ 2 f (mobiusC g (z : ℂ)) :=
    (hf.contDiffAt (hopen.mem_nhds (mobiusC_im_pos g z.im_pos))).of_le hle2
  have hgz : ContDiffAt ℂ 2 (mobiusC g) (z : ℂ) :=
    ((contDiffOn_mobiusC g).contDiffAt (hopen.mem_nhds z.im_pos)).of_le hle2
  have hcomp := laplacian_comp_holomorphic hfz hgz
  have hderiv : deriv (mobiusC g) (z : ℂ) =
      ((((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ :=
    (hasDerivAt_mobiusC g z.im_pos).deriv
  have him : (g • z : ℍ).im = z.im * ‖deriv (mobiusC g) (z : ℂ)‖ := by
    have h1 := mobiusC_im_eq g z.im_pos
    rw [mobiusC_eq_smul g z] at h1
    change ((g • z : ℍ) : ℂ).im = ((z : ℂ).im) * ‖deriv (mobiusC g) (z : ℂ)‖
    rw [h1, hderiv, norm_inv, norm_pow, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  change (-(z.im ^ 2)) • Laplacian.laplacian (f ∘ mobiusC g) (z : ℂ) = _
  rw [hcomp, smul_smul, mobiusC_eq_smul g z, him]
  congr 1
  ring

private abbrev line (x y : ℝ) := (x : ℂ) + (y : ℂ) * I
private abbrev Smooth (u : ℂ → ℝ) := ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im}
private def D (v : ℂ) (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z v
private def avg (n : ℝ) (u : ℂ → ℝ) (y : ℝ) := ∫ x in (0 : ℝ)..n, u (line x y)

private lemma upperOpen : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma smoothD {u : ℂ → ℝ} (h : Smooth u) (v : ℂ) : Smooth (D v u) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
    fun z hz => (((h.contDiffAt (upperOpen.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt)
  exact (ContinuousLinearMap.apply ℝ ℝ v : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd

private lemma horiz {u : ℂ → ℝ} (h : Smooth u) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => u (line x y)) :=
  h.continuousOn.comp_continuous
    (by unfold line; fun_prop : Continuous fun x => line x y) fun _ => by simp [line, hy]

private lemma dx {u : ℂ → ℝ} (h : Smooth u) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun t => u (line t y)) (D 1 u (line x y)) x := by
  have hz : 0 < (line x y).im := by simp [line, hy]
  have hl : HasDerivAt (fun t => line t y) 1 x := by
    simpa [line] using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  exact ((h.contDiffAt (upperOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt x hl

private lemma dyAvg {u : ℂ → ℝ} (h : Smooth u) {n : ℝ} (hn : 0 ≤ n)
    {Y : ℝ} (hY : 0 < Y) : HasDerivAt (avg n u) (avg n (D I u) Y) Y := by
  let s := Ioo (Y / 2) (2 * Y)
  have hs : s ∈ 𝓝 Y := Ioo_mem_nhds (by linarith) (by linarith)
  have hp : ∀ y ∈ s, 0 < y := fun y hy => lt_trans (by positivity) hy.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => D I u (line p.1 p.2))
      (Icc 0 n ×ˢ Icc (Y / 2) (2 * Y)) :=
    (smoothD h I).continuousOn.comp
      (by unfold line; fun_prop : Continuous fun p : ℝ × ℝ => line p.1 p.2).continuousOn
      fun p hp' => by simp [line]; linarith [hp'.2.1]
  obtain ⟨B, hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℝ) (μ := volume) (a := 0) (b := n) (x₀ := Y)
    (F := fun y x => u (line x y)) (F' := fun y x => D I u (line x y))
    (bound := fun _ => B) hs ?_ ((horiz h hY).intervalIntegrable _ _)
    (horiz (smoothD h I) hY).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with y hy using (horiz h (hp y hy)).aestronglyMeasurable
  · filter_upwards with x hx y hy
    rw [uIoc_of_le hn] at hx
    exact hb (x, y) ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩
  · filter_upwards with x _ y hy
    have hz : 0 < (line x y).im := by simp [line, hp y hy]
    have hl : HasDerivAt (fun t => line x t) I y := by
      simpa [line] using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    exact ((h.contDiffAt (upperOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt y hl

private lemma meanPDE {u : ℂ → ℝ} (h : Smooth u) {n l : ℝ}
    (hper : ∀ y, 0 < y → Function.Periodic (fun x => u (line x y)) n)
    (he : ∀ z : ℂ, 0 < z.im → -(z.im ^ 2) * (D 1 (D 1 u) z + D I (D I u) z) = l * u z)
    {y : ℝ} (hy : 0 < y) :
    -(y ^ 2) * avg n (D I (D I u)) y = l * avg n u y := by
  have hd := (dx h hy (0 + n)).comp 0 ((hasDerivAt_id' (0 : ℝ)).add_const n)
  have hfun : (fun t => u (line t y)) ∘ (fun t : ℝ => t + n) =
      fun t => u (line t y) := funext (hper y hy)
  rw [hfun, mul_one, zero_add] at hd
  have hzero : avg n (D 1 (D 1 u)) y = 0 := by
    unfold avg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => dx (smoothD h 1) hy x)
      ((horiz (smoothD (smoothD h 1) 1) hy).intervalIntegrable _ _),
      hd.unique (dx h hy 0), sub_self]
  rw [← zero_add (avg n (D I (D I u)) y), ← hzero]
  unfold avg
  rw [← intervalIntegral.integral_add
    ((horiz (smoothD (smoothD h 1) 1) hy).intervalIntegrable _ _)
    ((horiz (smoothD (smoothD h I) I) hy).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => by
    simpa only [line, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
      mul_one, zero_mul, add_zero, zero_add] using he (line x y) (by simp [line, hy])

-- Each indicial root supplies a first integral.
private lemma firstIntegral {A B C : ℝ → ℝ} {p q : ℝ}
    (hs : p + q = 1) (ha : ∀ y, 0 < y → HasDerivAt A (B y) y)
    (hb : ∀ y, 0 < y → HasDerivAt B (C y) y)
    (he : ∀ y, 0 < y → -(y ^ 2) * C y = p * q * A y) :
    ∀ y : ℝ, 0 < y → y * B y - q * A y = (B 1 - q * A 1) * y ^ p := by
  let F := fun y : ℝ => (y * B y - q * A y) * y ^ (-p)
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt F 0 y := by
    intro y hy
    refine ((((hasDerivAt_id' y).mul (hb y hy)).sub ((ha y hy).const_mul q)).mul
      (Real.hasDerivAt_rpow_const (p := -p) (.inl hy.ne'))).congr_deriv ?_
    rw [Real.rpow_sub hy, Real.rpow_one]
    have hzero : (1 * B y + y * C y - q * B y) * y -
        (y * B y - q * A y) * p = 0 := by
      linear_combination -(he y hy) - y * B y * hs
    calc
      _ = ((1 * B y + y * C y - q * B y) * y -
          (y * B y - q * A y) * p) * y ^ (-p) / y := by
        simp only [Pi.sub_apply, Pi.mul_apply]
        field_simp
        ring
      _ = 0 := by rw [hzero, zero_mul, zero_div]
  intro y hy
  have hc : F y = F 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hy (Set.mem_Ioi.mpr (show (0 : ℝ) < 1 from one_pos))
  simp only [F, Real.rpow_neg hy.le, Real.one_rpow, one_mul, mul_one] at hc
  exact (div_eq_iff (Real.rpow_pos_of_pos hy p).ne').mp (by rwa [div_eq_mul_inv])

private lemma meanPowers {u : ℂ → ℝ} (hu : Smooth u) {n a b : ℝ} (hn : 0 ≤ n)
    (hs : a + b = 1) (hab : a < b)
    (hp : ∀ y, 0 < y → Function.Periodic (fun x => u (line x y)) n)
    (he : ∀ z : ℂ, 0 < z.im →
      -(z.im ^ 2) * (D 1 (D 1 u) z + D I (D I u) z) = a * b * u z) :
    ∃ U V : ℝ, ∀ y : ℝ, 0 < y → avg n u y = U * y ^ a + V * y ^ b := by
  have ha := fun y hy => dyAvg hu hn (Y := y) hy
  have hb := fun y hy => dyAvg (smoothD hu I) hn (Y := y) hy
  have hc := fun y hy => meanPDE hu hp he (y := y) hy
  have h₁ := firstIntegral hs ha hb hc
  have h₂ := firstIntegral (p := b) (q := a) (by linarith) ha hb
    (fun y hy => by rw [mul_comm b a]; exact hc y hy)
  refine ⟨(avg n (D I u) 1 - b * avg n u 1) / (a - b),
    (avg n (D I u) 1 - a * avg n u 1) / (b - a), fun y hy => ?_⟩
  rw [show a - b = -(b - a) by ring, div_neg, neg_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← h₁ y hy, ← h₂ y hy]
  have hn := (sub_pos.mpr hab).ne'
  field_simp
  ring

-- Weighted lattice sums. The horizontal axis is kept separate throughout inversion.
private abbrev Row := ℤ × ℤ
private def Q (x y c d : ℝ) := (c * x + d) ^ 2 + (c * y) ^ 2
open scoped Classical

private def hit (x y s c d : ℝ) : Prop := c ≠ 0 ∧ Q x y c d < s ^ 2

private lemma bounds {x y s c d : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) (h : Q x y c d < s ^ 2) :
    |c| * y < s ∧ |c| < 2*s ∧ |d| < 2*s := by
  unfold Q at h
  have hc : |c*y| < s := abs_lt_of_sq_lt_sq
    (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg (c*x+d))) h) hs.le
  rw [abs_mul, abs_of_pos (by linarith : 0 < y)] at hc
  have hc' : |c| < 2*s := by
    linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg c)]
  have hd : |c*x+d| < s := abs_lt_of_sq_lt_sq
    (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg (c*y))) h) hs.le
  refine ⟨hc, hc', ?_⟩
  have h' := abs_sub (c*x+d) (c*x)
  rw [add_sub_cancel_left, abs_mul] at h'
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg c)]

private def box (r : ℝ) := Finset.Icc (-⌊r⌋) ⌊r⌋
private lemma inBox {c : ℤ} {r : ℝ} : c ∈ box r ↔ |(c : ℝ)| ≤ r := by
  rw [box, Finset.mem_Icc, ← Int.cast_abs, ← Int.le_floor, abs_le]

private lemma boxCard {r : ℝ} (hr : 0 ≤ r) : ((box r).card : ℝ) ≤ 2*r+1 := by
  have hp := Int.floor_nonneg.mpr hr
  have h : ((box r).card : ℤ) = ⌊r⌋ + 1 - -⌊r⌋ := Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by omega)
  have he := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at he
  linarith [Int.floor_le r]

private def disk (x y s : ℝ) : Finset Row :=
  ((box (2*s)) ×ˢ (box (2*s))).filter (fun v => hit x y s v.1 v.2)

private lemma inDisk {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) {v : Row} : v ∈ disk x y s ↔ hit x y s v.1 v.2 := by
  classical
  rw [disk, Finset.mem_filter]
  exact and_iff_right_of_imp fun h => Finset.mem_product.mpr
    ⟨inBox.mpr (bounds hx hy hs h.2).2.1.le, inBox.mpr (bounds hx hy hs h.2).2.2.le⟩

-- A section of an ellipse is an interval. A hole at zero can cost one extra interval.
private lemma crossCard (S : Finset ℤ) (P : ℝ → Prop)
    (hP : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b ∨ b = 0)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {L : ℕ} (hl : t ≤ r*L)
    (f g : ℤ → ℝ) (hfg : ∀ i : ℤ, (f i = r*i ∧ g i = r*i-t) ∨
        (f i = r*i-t ∧ g i = r*i))
    (hf : ∀ i ∈ S, P (f i) ∧ ¬ P (g i))
    (ho : (∀ i : ℤ, f i = r*i) ∨ (∀ i : ℤ, f i = r*i-t)) :
    S.card ≤ 2*(L+1) := by
  have span : ∀ i ∈ S, ∀ j ∈ S, (g i ≠ 0 ∧ g j ≠ 0) → j ≤ i + (L : ℤ) := by
    intro i hi j hj hn
    by_contra! h
    have h' : (i : ℝ) + L ≤ j := by exact_mod_cast h.le
    have hh := mul_le_mul_of_nonneg_left h' hr.le
    obtain ⟨pi, ni⟩ := hf i hi
    obtain ⟨pj, nj⟩ := hf j hj
    rcases ho with e | e
    · have ej : g j = r*j-t := by rcases hfg j with h|h <;> linarith [e j, h.1, h.2]
      exact nj ((hP _ _ _ (by rw [e i, ej]; linarith) (by rw [e j, ej]; linarith)
        pi pj).resolve_right hn.2)
    · have ei : g i = r*i := by rcases hfg i with h|h <;> linarith [e i, h.1, h.2]
      exact ni ((hP _ _ _ (by rw [e i, ei]; linarith) (by rw [e j, ei]; linarith)
        pi pj).resolve_right hn.1)
  have count : ∀ A : Finset ℤ, (∀ i ∈ A, ∀ j ∈ A, j ≤ i + (L : ℤ)) → A.card ≤ L+1 := by
    intro A h
    by_cases ha : A.Nonempty
    · let m := A.min' ha
      have sub : A ⊆ Finset.Icc m (m + (L : ℤ)) := fun j hj =>
        Finset.mem_Icc.mpr ⟨A.min'_le j hj, h m (A.min'_mem ha) j hj⟩
      have hh := Finset.card_le_card sub
      rw [Int.card_Icc] at hh
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  have h₁ := count (S.filter fun i => g i ≠ 0) (by
    simp only [Finset.mem_filter]
    exact fun i hi j hj => span i hi.1 j hj.1 ⟨hi.2, hj.2⟩)
  have h₂ := count (S.filter fun i => ¬ g i ≠ 0) (by
    simp only [Finset.mem_filter, ne_eq, not_not]
    intro i hi j hj
    by_contra! h
    have h' : (i : ℝ) + L < j := by exact_mod_cast h
    have hh := mul_lt_mul_of_pos_left h' hr
    rcases hfg i with a|a <;> rcases hfg j with b|b <;>
      linarith [a.2, b.2, hi.2, hj.2])
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (fun i => g i ≠ 0)
  omega

private lemma sectionBound (S : Finset ℤ) (P : ℝ → Prop) [DecidablePred P]
    (hp : ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b ∨ b = 0)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {L : ℕ} (hl : t ≤ r*L)
    (W : ℤ → ℝ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i, |W i| ≤ B) :
    |(∑ i ∈ S, if P (r*i-t) then W i else 0) -
     (∑ i ∈ S, if P (r*i) then W i else 0)| ≤ 4*((L:ℝ)+1)*B := by
  classical
  let A := S.filter fun i : ℤ => P (r * (i : ℝ) - t)
  let C := S.filter fun i : ℤ => P (r * (i : ℝ))
  have aux (U : Finset ℤ) (h : U.card ≤ 2*(L+1)) :
      |∑ i ∈ U, W i| ≤ 2*((L:ℝ)+1)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb
  have h₁ := aux (A \ C) (crossCard _ P hp hr ht hl
    (fun i => r * (i : ℝ) - t) (fun i => r * (i : ℝ))
    (fun _ => Or.inr ⟨rfl,rfl⟩) (by
      intro i h
      obtain ⟨hi,hc⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hi
      exact ⟨hp',fun h' => hc (Finset.mem_filter.mpr ⟨hs,h'⟩)⟩) (Or.inr fun _ => rfl))
  have h₂ := aux (C \ A) (crossCard _ P hp hr ht hl
    (fun i => r * (i : ℝ)) (fun i => r * (i : ℝ) - t)
    (fun _ => Or.inl ⟨rfl,rfl⟩) (by
      intro i h
      obtain ⟨hi,hc⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hi
      exact ⟨hp',fun h' => hc (Finset.mem_filter.mpr ⟨hs,h'⟩)⟩) (Or.inl fun _ => rfl))
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change |(∑ i ∈ A, W i) - ∑ i ∈ C, W i| ≤ _
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private lemma quadraticBetween {a b c u v w s : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hl : (a*u+v)^2 + (a*w)^2 < s^2) (hr : (c*u+v)^2 + (c*w)^2 < s^2) :
    (b*u+v)^2 + (b*w)^2 < s^2 := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rwa [show b = a by linarith]
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (add_nonneg (sq_nonneg u) (sq_nonneg w))
  refine lt_of_mul_lt_mul_left ?_ (sub_nonneg.mpr h.le)
  have hh : 0 < (c-b)*(s^2-((a*u+v)^2+(a*w)^2)) +
      (b-a)*(s^2-((c*u+v)^2+(c*w)^2)) := by
    rcases hb.eq_or_lt with he|he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl.le))
        (mul_pos (by linarith) (sub_pos.mpr hr))
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr hl))
        (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr.le))
  linarith only [hh, mul_nonneg (sub_nonneg.mpr h.le) h₂]

private lemma shifted (A : Finset ℤ) (x y s : ℝ) {r t u : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) (hu : 0 ≤ u) {L : ℕ} (ht' : t ≤ r*L) (hu' : u ≤ r*L)
    (W : Row → ℝ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ v, |W v| ≤ B) :
    let F := fun a b : ℝ => ∑ v ∈ A ×ˢ A,
      if hit x y s (r*v.1-a) (r*v.2-b) then W v else 0
    |F t u - F 0 0| ≤ A.card * (8*((L:ℝ)+1)*B) := by
  classical
  intro F
  have aux (P Q' : ℤ → ℝ) (h : ∀ i, |P i - Q' i| ≤ 4*((L:ℝ)+1)*B) :
      |(∑ i ∈ A, P i) - ∑ i ∈ A, Q' i| ≤ A.card * (4*((L:ℝ)+1)*B) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => h i).trans (by simp))
  have h₁ : |F t u - F t 0| ≤ A.card * (4*((L:ℝ)+1)*B) := by
    simp only [F, Finset.sum_product, sub_zero]
    apply aux
    intro i
    let c := r*i-t
    refine sectionBound A (fun d => hit x y s c d) ?_ hr hu hu'
      (fun j => W (i,j)) hb (fun _ => hw _)
    intro a b d ha hd h₁ h₂
    left
    refine ⟨h₁.1, ?_⟩
    have hi : (c*x+a)^2 + (c*y)^2 < s^2 := h₁.2
    have hj : (c*x+d)^2 + (c*y)^2 < s^2 := h₂.2
    unfold Q
    rcases le_total (c*x+b) 0 with h|h
    · nlinarith only [hi, mul_nonneg (sub_nonneg.mpr ha)
        (show 0 ≤ -(c*x+a)-(c*x+b) by linarith only [ha,h])]
    · nlinarith only [hj, mul_nonneg (sub_nonneg.mpr hd)
        (show 0 ≤ (c*x+d)+(c*x+b) by linarith only [hd,h])]
  have h₂ : |F t 0 - F 0 0| ≤ A.card * (4*((L:ℝ)+1)*B) := by
    simp only [F, Finset.sum_product, sub_zero]
    rw [Finset.sum_comm, Finset.sum_comm (s := A) (t := A) (f := fun i j =>
      if hit x y s (r*i) (r*j) then W (i,j) else 0)]
    apply aux
    intro j
    refine sectionBound A (fun c => hit x y s c (r*j)) ?_ hr ht ht'
      (fun i => W (i,j)) hb (fun _ => hw _)
    intro a b c ha hc h₁ h₂
    by_cases h : b = 0
    · exact Or.inr h
    exact Or.inl ⟨h, quadraticBetween ha hc h₁.2 h₂.2⟩
  linarith [_root_.abs_sub_le (F t u) (F t 0) (F 0 0)]

private def digit (N : ℕ) := Finset.Icc (0:ℤ) N
private def enc (N : ℕ) (i c : ℤ) := ((N:ℤ)+1)*c-N*i

private lemma encInj {N : ℕ} {i j a b : ℤ} (hi : i ∈ digit N) (hj : j ∈ digit N)
    (he : enc N i a = enc N j b) : i = j ∧ a = b := by
  rw [digit, Finset.mem_Icc] at hi hj
  unfold enc at he
  have h : ((N:ℤ)+1)*(a-b-i+j) = j-i := by linarith
  have h' : a-b-i+j = 0 := by
    rcases lt_trichotomy (a-b-i+j) 0 with hl|hl|hl
    · have := mul_le_mul_of_nonneg_left (show a-b-i+j ≤ -1 by omega)
        (show 0 ≤ (N:ℤ)+1 by omega)
      linarith
    · exact hl
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ a-b-i+j by omega)
        (show 0 ≤ (N:ℤ)+1 by omega)
      linarith
  rw [h', mul_zero] at h
  omega

private lemma decode (N : ℕ) {z : ℤ} {s : ℝ} (hz : |(z:ℝ)| < 2*(((N:ℝ)+1)*s)) :
    ∃ i ∈ digit N, ∃ c ∈ box (2*s+N), enc N i c = z := by
  let m := (N:ℤ)+1
  have hm : 0 < m := by unfold m; omega
  let i := z % m
  let c := z / m + i
  have hi : i ∈ digit N := Finset.mem_Icc.mpr
    ⟨Int.emod_nonneg _ hm.ne', Int.lt_add_one_iff.mp (Int.emod_lt_of_pos _ hm)⟩
  have he : enc N i c = z := by
    have h : i + ((N:ℤ)+1)*(z/m) = z := Int.emod_add_mul_ediv z m
    unfold enc c
    linarith
  refine ⟨i, hi, c, inBox.mpr ?_, he⟩
  have hi' : (0:ℝ) ≤ i ∧ (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hi)
  unfold enc at he
  have h := congrArg (Int.cast : ℤ → ℝ) he
  push_cast at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < N+1)
  rw [← abs_of_pos (by positivity : (0:ℝ) < N+1), ← abs_mul]
  rw [abs_of_pos (by positivity : (0:ℝ) < N+1)]
  rw [abs_lt] at hz
  rw [abs_le]
  have hn := Nat.cast_nonneg (α := ℝ) N
  constructor
  · linarith only [hz.1, h, mul_nonneg hn hi'.1, mul_nonneg (add_nonneg hn zero_le_one) hn]
  · linarith only [hz.2, h, hn, mul_le_mul_of_nonneg_left hi'.2 hn]

private abbrev Res (N : ℕ) := ZMod N × ZMod N
private def res (N : ℕ) (v : Row) : Res N := (v.1, v.2)
private def expandRow (N : ℕ) (i v : Row) : Row := (enc N i.1 v.1, enc N i.2 v.2)

private lemma scaleHit {x y s c d m : ℝ} (hm : 0 < m) :
    hit x y (m*s) (m*c) (m*d) ↔ hit x y s c d := by
  unfold hit Q
  rw [mul_ne_zero_iff, and_iff_right hm.ne',
    show (m*c*x+m*d)^2 + (m*c*y)^2 = m^2*((c*x+d)^2+(c*y)^2) by ring, mul_pow m s,
    mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)]

private lemma expandSum {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) (N : ℕ) (W : Res N → ℝ) :
    let r := (N:ℝ)+1
    let A := box (2*s+N)
    ∑ v ∈ disk x y (r*s), W (res N v) =
      ∑ i ∈ digit N ×ˢ digit N, ∑ v ∈ A ×ˢ A,
        if hit x y (r*s) (r*v.1-(N:ℝ)*i.1) (r*v.2-(N:ℝ)*i.2) then W (res N v) else 0 := by
  classical
  intro r A
  have hr : 0 < r := by unfold r; positivity
  let P (p : Row × Row) := hit x y (r*s) (r*p.2.1-(N:ℝ)*p.1.1) (r*p.2.2-(N:ℝ)*p.1.2)
  have mem (i v : Row) : expandRow N i v ∈ disk x y (r*s) ↔ P (i,v) := by
    rw [inDisk hx hy (mul_pos hr hs)]
    simp [expandRow, enc, r, P]
  symm
  rw [← Finset.sum_product', ← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ => expandRow N p.1 p.2)
  · exact fun p hp => (mem _ _).mpr (Finset.mem_filter.mp hp).2
  · rintro ⟨i,v⟩ h ⟨j,w⟩ h' e
    have hi := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    have hj := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h').1).1
    have h₁ := encInj hi.1 hj.1 (congrArg Prod.fst e)
    have h₂ := encInj hi.2 hj.2 (congrArg Prod.snd e)
    exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)
  · rintro ⟨c,d⟩ h
    have hb := bounds hx hy (mul_pos hr hs) ((inDisk hx hy (mul_pos hr hs)).mp h).2
    obtain ⟨i,hi,a,ha,ea⟩ := decode N hb.2.1
    obtain ⟨j,hj,b,hb,eb⟩ := decode N hb.2.2
    have e : expandRow N (i,j) (a,b) = (c,d) := Prod.ext ea eb
    exact ⟨((i,j),(a,b)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hi,hj⟩, Finset.mem_product.mpr ⟨ha,hb⟩⟩,
        (mem _ _).mp (e.symm ▸ h)⟩, e⟩
  · intro p _
    simp [res, expandRow, enc]

private def raw (x y s : ℝ) {N : ℕ} (W : Res N → ℝ) :=
  ∑ v ∈ disk x y s, W (res N v)

private def cost (N : ℕ) : ℝ :=
  ((N:ℝ)+1)^2 * (4 + (2*(N:ℝ)+1)*(2*((N:ℝ)+1))) * (8*((N:ℝ)+1))

private lemma rawDiff {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) {N : ℕ} (W : Res N → ℝ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ v, |W v| ≤ B)
    (hys : y ≤ ((N:ℝ)+1)*s) :
    |raw x y (((N:ℝ)+1)*s) W - ((N:ℝ)+1)^2 * raw x y s W| ≤ cost N * s * B := by
  classical
  let r := (N:ℝ)+1
  let A := box (2*s+N)
  let F := fun a b : ℝ => ∑ v ∈ A ×ˢ A,
    if hit x y (r*s) (r*v.1-a) (r*v.2-b) then W (res N v) else 0
  have hr : 0 < r := by unfold r; positivity
  have h₀ : F 0 0 = raw x y s W := by
    simp only [F, sub_zero, scaleHit hr, raw, ← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter, inDisk hx hy hs]
    refine and_iff_right_of_imp fun h => ?_
    have hh := bounds hx hy hs h.2
    exact Finset.mem_product.mpr ⟨inBox.mpr (by linarith [hh.2.1, Nat.cast_nonneg (α := ℝ) N]),
      inBox.mpr (by linarith [hh.2.2, Nat.cast_nonneg (α := ℝ) N])⟩
  let J := digit N ×ˢ digit N
  have card : (J.card : ℝ) = r^2 := by
    have hd : (digit N).card = N+1 := by rw [digit, Int.card_Icc]; omega
    simp [J, hd, r, sq]
  have hi (i : ℤ) (h : i ∈ digit N) : 0 ≤ (N:ℝ)*i ∧ (N:ℝ)*i ≤ r*N := by
    have he : (0:ℝ) ≤ i ∧ (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp h)
    unfold r
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have e : raw x y (r*s) W = ∑ i ∈ J, F ((N:ℝ)*i.1) ((N:ℝ)*i.2) := expandSum hx hy hs N W
  have e' : r^2 * raw x y s W = ∑ _i ∈ J, F 0 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, card, h₀]
  change |raw x y (r*s) W - r^2 * raw x y s W| ≤ _
  rw [e, e', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (A.card:ℝ) * (8*((N:ℝ)+1)*B)) ?_).trans ?_)
  · intro i h
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    exact shifted A x y (r*s) hr (hi _ h₁).1 (hi _ h₂).1 (hi _ h₁).2 (hi _ h₂).2
      (fun v => W (res N v)) hb (fun v => hw _)
  · rw [Finset.sum_const, nsmul_eq_mul, card]
    have hA : (A.card:ℝ) ≤ (4+(2*(N:ℝ)+1)*(2*r))*s := by
      refine (boxCard (by positivity : (0:ℝ) ≤ 2*s+N)).trans ?_
      have h : 1 ≤ 2*r*s := by unfold r; linarith
      linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(N:ℝ)+1)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 8*((N:ℝ)+1)*B))
      (sq_nonneg r)).trans (by unfold cost r; exact le_of_eq (by ring))

private def prim (x y s : ℝ) {N : ℕ} (W : Res N → ℝ) :=
  ∑ v ∈ (disk x y s).filter (fun v => IsCoprime v.1 v.2), W (res N v)

private def times (m : ℕ) (v : Row) : Row := (m*v.1, m*v.2)
private def timesR {N : ℕ} (m : ℕ) (v : Res N) : Res N := (m*v.1, m*v.2)

private lemma minHeight {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) {v : Row} (hv : v ∈ disk x y s) : y < s := by
  have h := (inDisk hx hy hs).mp hv
  have hn : v.1 ≠ 0 := by exact_mod_cast h.1
  have hl : (1:ℝ) ≤ |(v.1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) hl) (bounds hx hy hs h.2).1

private lemma divRow {m : ℕ} {v : Row} :
    m ∣ Int.gcd v.1 v.2 ↔ (m:ℤ) ∣ v.1 ∧ (m:ℤ) ∣ v.2 := by
  simp only [Int.natCast_dvd, Int.gcd, Nat.dvd_gcd_iff]

private lemma divided {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) {N : ℕ} (W : Res N → ℝ) {m : ℕ} (hm : 0 < m) :
    raw x y (s/m) (W ∘ timesR m) =
      ∑ v ∈ (disk x y s).filter (fun v => m ∣ Int.gcd v.1 v.2), W (res N v) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have e (v : Row) : times m v ∈ disk x y s ↔ v ∈ disk x y (s/m) := by
    rw [inDisk hx hy hs, inDisk hx hy (div_pos hs mp)]
    simpa [times, mul_div_cancel₀ _ mp.ne'] using
      (scaleHit (x := x) (y := y) (s := s/m) (c := v.1) (d := v.2) mp)
  unfold raw
  refine Finset.sum_bij (fun v _ => times m v) (fun v hv => Finset.mem_filter.mpr
    ⟨(e v).mpr hv, divRow.mpr ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩⟩) ?_ ?_ ?_
  · intro v _ w _ eq
    have hn : (m:ℤ) ≠ 0 := by positivity
    exact Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst eq))
      (mul_left_cancel₀ hn (congrArg Prod.snd eq))
  · rintro ⟨c,d⟩ h
    obtain ⟨hv,hg⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := divRow.mp hg
    have he : times m (a,b) = (c,d) := Prod.ext ha.symm hb.symm
    exact ⟨(a,b), (e _).mp (he.symm ▸ hv), he⟩
  · intro v _
    simp [times, timesR, res]

open ArithmeticFunction

private lemma sieve {x y s : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) {N : ℕ} (W : Res N → ℝ) {M : ℕ} (hM : 2*s ≤ M) :
    prim x y s W = ∑ m ∈ Finset.Icc 1 M,
      (moebius m : ℝ) * raw x y (s/m) (W ∘ timesR m) := by
  classical
  have eq (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
      (moebius m : ℝ) * raw x y (s/m) (W ∘ timesR m) =
        ∑ v ∈ disk x y s, if m ∣ Int.gcd v.1 v.2 then
          (moebius m : ℝ) * W (res N v) else 0 := by
    rw [divided hx hy hs W (Finset.mem_Icc.mp hm).1, Finset.mul_sum, Finset.sum_filter]
  rw [prim, Finset.sum_filter, Finset.sum_congr rfl eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  let g := Int.gcd v.1 v.2
  have h := (inDisk hx hy hs).mp hv
  have hc : v.1 ≠ 0 := by exact_mod_cast h.1
  have hg : g ≠ 0 := (Int.gcd_pos_of_ne_zero_left v.2 hc).ne'
  have hg' : g ≤ M := by
    have hh : (v.1.natAbs:ℝ) ≤ M := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using ((bounds hx hy hs h.2).2.1.le.trans hM)
    exact (Nat.gcd_le_left v.2.natAbs (Int.natAbs_pos.mpr hc)).trans (by exact_mod_cast hh)
  have hdiv : (Finset.Icc 1 M).filter (fun m => m ∣ g) = g.divisors := by
    ext m
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hg⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hg),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) h.1).trans hg'⟩,h.1⟩⟩
  have hsum : ∑ m ∈ g.divisors, moebius m = (if g = 1 then 1 else 0 : ℤ) := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul, ← Int.cast_sum, hsum]
  by_cases he : Int.gcd v.1 v.2 = 1 <;> simp [g, Int.isCoprime_iff_gcd_eq_one, he]

private def zetaBound (p : ℝ) := ∑' n : ℕ, ((n:ℝ)^p)⁻¹
private def sieveCost (N : ℕ) (e : ℝ) :=
  cost N * ((N:ℝ)+1)^e * zetaBound (1+e)

private lemma primDiff {x y s e : ℝ} (hx : |x| ≤ 1/2) (hy : 1/2 ≤ y)
    (hs : 0 < s) (he : 0 < e) {N : ℕ} (W : Res N → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ v, |W v| ≤ B) :
    let r := (N:ℝ)+1
    |prim x y (r*s) W - r^2 * prim x y s W| ≤
      sieveCost N e * (s^(1+e)/y^e) * B := by
  intro r
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr' : 0 < r := by linarith
  have hp : 0 < y := by linarith
  have hk : 0 ≤ cost N := by unfold cost; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(r*s))
  have hM' : 2*s ≤ M := by linarith [le_mul_of_one_le_left hs.le hr]
  let K := cost N * r^e * (s^(1+e)/y^e) * B
  have hK : 0 ≤ K := by unfold K; positivity
  rw [sieve hx hy (mul_pos hr' hs) W hM.le, sieve hx hy hs W hM',
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun m : ℕ => K * ((m:ℝ)^(1+e))⁻¹) ?_).trans ?_)
  · intro m hm
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    let V := W ∘ timesR m
    rw [mul_div_assoc, mul_left_comm (r^2), ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (show |(moebius m:ℝ)| ≤ 1 by
      exact_mod_cast (abs_moebius_le_one (n := m)))).trans ?_
    by_cases h : y ≤ r*(s/m)
    · refine (rawDiff hx hy (div_pos hs hm') V hb (fun _ => hw _) h).trans ?_
      have hpow : y^e ≤ (r*(s/m))^e := Real.rpow_le_rpow hp.le h he.le
      rw [Real.mul_rpow hr'.le (by positivity), Real.div_rpow hs.le hm'.le] at hpow
      unfold K
      rw [Real.rpow_add hs, Real.rpow_one, Real.rpow_add hm', Real.rpow_one]
      calc
        _ = cost N * (s/m) * B * (y^e/y^e) := by rw [div_self (by positivity), mul_one]
        _ ≤ cost N * (s/m) * B * ((r^e*(s^e/m^e))/y^e) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
        _ = _ := by field_simp
    · have zero (t : ℝ) (ht : 0 < t) (hle : t ≤ r*(s/m)) : raw x y t V = 0 := by
        apply Finset.sum_eq_zero
        exact fun v hv => (h (((minHeight hx hy ht hv).le).trans hle)).elim
      change |raw x y (r*(s/m)) V - r^2 * raw x y (s/m) V| ≤ _
      rw [zero _ (by positivity) le_rfl, zero _ (by positivity)
        (le_mul_of_one_le_left (by positivity) hr), mul_zero, sub_zero, abs_zero]
      positivity
  · rw [← Finset.mul_sum]
    have hz : Summable (fun n : ℕ => ((n:ℝ)^(1+e))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (hz.sum_le_tsum _ (fun _ _ => by positivity)) hK).trans
      (by unfold K sieveCost zetaBound r; exact le_of_eq (by ring))

open ModularGroup
private abbrev G := SL(2, ℤ)
private lemma actMeas (g : G) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  (Homeomorph.smul (Matrix.SpecialLinearGroup.mapGL ℝ g)).measurableEmbedding
private lemma actVol (g : G) : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) (volume : Measure ℍ)

-- Divide by the actual multiplicity, including at elliptic points.
private def mark : ℍ → ℝ := fd.indicator (fun _ => 1)
private def mult (z : ℍ) := ∑' g : G, mark (g • z)
private def wt (z : ℍ) := mark z / mult z

private lemma fdY {z : ℍ} (hz : z ∈ fd) : 1/2 ≤ z.im := by
  nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]

-- The height bounds the bottom row. For each such row the real part bounds the lift.
private lemma finiteReps (z : ℍ) : {g : G | g • z ∈ fd}.Finite := by
  apply Set.Finite.of_finite_fibers (fun g : G => g 1)
  · have h := (tendsto_normSq_coprime_pair z).eventually (eventually_gt_atTop (2*z.im))
    refine (eventually_cofinite.mp h).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    have hy := fdY (z := g • z) hg
    have he := mobiusC_im_eq g z.im_pos
    rw [mobiusC_eq_smul, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im] at he
    rw [he, le_div_iff₀ (normSq_pos.mpr (mobiusC_denom_ne_zero g z.im_pos))] at hy
    change ¬ 2*z.im < normSq ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ))
    linarith only [hy]
  · rintro _ ⟨g,_,rfl⟩
    have h := (tendsto_abs_re_smul z (p := g 1) (bottom_row_coprime g)).eventually
      (eventually_gt_atTop (1/2 : ℝ))
    refine ((eventually_cofinite.mp h).image Subtype.val).subset ?_
    rintro b ⟨hb,he⟩
    have hx : |(b • z).re| ≤ 1/2 := hb.2
    exact ⟨⟨b,he⟩, not_lt_of_ge hx, rfl⟩

private lemma markSum (z : ℍ) : Summable (fun g : G => mark (g • z)) := by
  apply summable_of_ne_finset_zero (s := (finiteReps z).toFinset)
  intro g hg
  have hn : g • z ∉ fd := fun h => hg ((finiteReps z).mem_toFinset.mpr h)
  exact indicator_of_notMem hn _

private lemma markNN (z : ℍ) : 0 ≤ mark z := indicator_nonneg (fun _ _ => zero_le_one) z
private lemma markMeas : Measurable mark := measurable_const.indicator isClosed_fd.measurableSet

private lemma multOne (z : ℍ) : 1 ≤ mult z := by
  obtain ⟨a,ha⟩ := exists_smul_mem_fd z
  have h := (markSum z).le_tsum a (fun g _ => markNN (g • z))
  simpa only [mark, indicator_of_mem ha, mult] using h

private lemma countG : Countable G :=
  Function.Injective.countable (f := fun g : G => fun i j : Fin 2 => g i j)
    (fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

private lemma wtMeas : Measurable wt := by
  have : Countable G := countG
  exact markMeas.div (Measurable.tsum fun g => markMeas.comp (actMeas g).measurable)

private lemma wtNN (z : ℍ) : 0 ≤ wt z :=
  div_nonneg (markNN z) (zero_le_one.trans (multOne z))

private lemma wtSum (z : ℍ) : HasSum (fun g : G => wt (g⁻¹ • z)) 1 := by
  have hm (g : G) : mult (g⁻¹ • z) = mult z := by
    simpa only [mult, Equiv.coe_mulRight, mul_smul] using
      (Equiv.mulRight g⁻¹).tsum_eq (fun a : G => mark (a • z))
  have hp : 0 < mult z := zero_lt_one.trans_le (multOne z)
  simp only [wt, hm, div_eq_mul_inv]
  have h : HasSum (fun g : G => mark (g⁻¹ • z)) (mult z) :=
    (Equiv.inv G).hasSum_iff.mpr (markSum z).hasSum
  simpa only [mul_inv_cancel₀ hp.ne'] using h.mul_right (mult z)⁻¹

private lemma unfoldBound (F : ℍ → ℝ) (hf : Measurable F) (hi : Integrable F)
    (H : ℍ → ℝ) (hh : IntegrableOn H fd)
    (hb : ∀ z ∈ fd, |∑' g : G, F (g • z)| ≤ H z) :
    |∫ z, F z| ≤ ∫ z in fd, H z := by
  have : Countable G := countG
  let A (g : G) (z : ℍ) := wt (g⁻¹ • z) * F z
  let C (g : G) (z : ℍ) := wt z * F (g • z)
  have e (g : G) : C g = fun z => A g (g • z) := by
    funext z; simp [C,A]
  have ma (g : G) : Measurable (A g) :=
    (wtMeas.comp (actMeas g⁻¹).measurable).mul hf
  have mc (g : G) : Measurable (C g) := by
    rw [e]; exact (ma g).comp (actMeas g).measurable
  have fin : (∑' g : G, ∫⁻ z, ‖A g z‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun g => (ma g).enorm.aemeasurable)]
    suffices h : (fun z => ∑' g : G, ‖A g z‖ₑ) = fun z => ‖F z‖ₑ by
      rw [h]; exact hi.hasFiniteIntegral.ne
    funext z
    simp only [A, enorm_mul, ENNReal.tsum_mul_right]
    have h := ENNReal.ofReal_tsum_of_nonneg (fun g : G => wtNN (g⁻¹ • z)) (wtSum z).summable
    rw [(wtSum z).tsum_eq] at h
    have hw (a : ℍ) : ‖wt a‖ₑ = ENNReal.ofReal (wt a) := Real.enorm_eq_ofReal (wtNN a)
    simp only [hw, ← h, ENNReal.ofReal_one, one_mul]
  have fin' : (∑' g : G, ∫⁻ z, ‖C g z‖ₑ) ≠ ⊤ := by
    have he (g : G) : (∫⁻ z, ‖C g z‖ₑ) = ∫⁻ z, ‖A g z‖ₑ := by
      rw [e]; exact (actVol g).lintegral_comp_emb (actMeas g) (fun z => ‖A g z‖ₑ)
    simp_rw [he]; exact fin
  have eq : (∫ z, F z) = ∫ z, ∑' g : G, C g z := by
    have h : F = fun z => ∑' g : G, A g z := by
      funext z
      simpa only [A, one_mul] using ((wtSum z).mul_right (F z)).tsum_eq.symm
    calc
      _ = ∫ z, ∑' g : G, A g z := congrArg (fun f : ℍ → ℝ => ∫ z, f z) h
      _ = _ := by
        rw [integral_tsum (fun g => (ma g).aestronglyMeasurable) fin,
          integral_tsum (fun g => (mc g).aestronglyMeasurable) fin']
        exact tsum_congr fun g => by rw [e]; exact ((actVol g).integral_comp (actMeas g) (A g)).symm
  rw [eq, ← Real.norm_eq_abs, ← integral_indicator isClosed_fd.measurableSet]
  apply norm_integral_le_of_norm_le (hh.integrable_indicator isClosed_fd.measurableSet)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  simp only [C, tsum_mul_left, abs_mul]
  by_cases hz : z ∈ fd
  · rw [indicator_of_mem hz, abs_of_nonneg (wtNN z)]
    have hw : wt z ≤ 1 := by
      rw [wt, mark, indicator_of_mem hz]
      exact div_le_one_of_le₀ (multOne z) (zero_le_one.trans (multOne z))
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hb z hz)
  · simp [wt, mark, hz]

private def row (g : G) : Row := (g 1 0, g 1 1)

private lemma translate {R : Type*} [CommRing R] (g h : SL(2,R))
    (hc : g 1 0 = h 1 0) (hd : g 1 1 = h 1 1) :
    ∃ t : R, (g*h⁻¹).val = !![1,t;0,1] := by
  have he (j : Fin 2) : (g*h⁻¹) 1 j = (1 : SL(2,R)) 1 j := by
    conv_rhs => rw [← mul_inv_cancel h]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hc, hd]
  have hc' : (g*h⁻¹) 1 0 = 0 := (he 0).trans (by simp)
  have hd' : (g*h⁻¹) 1 1 = 1 := (he 1).trans (by simp)
  have ha := (g*h⁻¹).2
  rw [Matrix.det_fin_two, hc', hd', mul_zero, mul_one, sub_zero] at ha
  refine ⟨(g*h⁻¹) 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hc' | exact hd' | rfl

private lemma rowT (g : G) (k : ℤ) : row (T^k*g) = row g := by
  simp [row]

private lemma rowEq {g h : G} (he : row g = row h) : ∃ k : ℤ, g = T^k*h := by
  obtain ⟨k,hk⟩ := translate g h (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact ⟨k, (mul_inv_eq_iff_eq_mul.mp (Subtype.ext (hk.trans (coe_T_zpow k).symm)))⟩

private def tr (N : ℕ) (u : ℂ → ℝ) (z : ℍ) :=
  ∑ j ∈ Finset.range N, u ((T^j • z : ℍ) : ℂ)

private def Invar (N : ℕ) (u : ℂ → ℝ) :=
  ∀ g : G, g ∈ CongruenceSubgroup.Gamma N → ∀ z : ℍ, u ↑(g • z) = u ↑z

private lemma trT {N : ℕ} {u : ℂ → ℝ} (hu : Invar N u) (k : ℤ) (z : ℍ) :
    tr N u (T^k • z) = tr N u z := by
  have step (w : ℍ) : tr N u (T • w) = tr N u w := by
    let F := fun j : ℕ => u ((T^j • w : ℍ) : ℂ)
    have h : F N = F 0 := by simpa [F] using hu _ (T_pow_mem_gamma N) w
    have h' := Finset.sum_range_succ' F N
    rw [Finset.sum_range_succ, h] at h'
    simpa only [tr, F, ← mul_smul, ← pow_succ] using (add_right_cancel h'.symm)
  have natStep (i : ℕ) (w : ℍ) : tr N u (T^i • w) = tr N u w := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_smul, step, ih]
  rcases le_total 0 k with h|h
  · rw [← Int.toNat_of_nonneg h, zpow_natCast]
    exact natStep _ _
  · have hk : T ^ (-k).toNat = (T^k)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h), zpow_neg]
    have h' := natStep (-k).toNat (T^k • z)
    rw [hk, inv_smul_smul] at h'
    exact h'.symm

private lemma trRes {N : ℕ} {u : ℂ → ℝ} (hu : Invar N u)
    {g h : G} (he : res N (row g) = res N (row h)) (z : ℍ) :
    tr N u (g • z) = tr N u (h • z) := by
  let φ : G →* SL(2,ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  obtain ⟨t,ht⟩ := translate (φ g) (φ h) (congrArg Prod.fst he) (congrArg Prod.snd he)
  let k : ℤ := ZMod.cast t
  have hk : φ g * (φ h)⁻¹ = φ (T^k) := by
    apply Subtype.ext
    rw [ht]
    ext i j
    change _ = ((T^k).val i j : ZMod N)
    rw [coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [k]
  have he' : φ g = φ (T^k*h) := by rw [map_mul, ← hk, inv_mul_cancel_right]
  rw [← trT hu k (h • z), ← mul_smul]
  unfold tr
  refine Finset.sum_congr rfl fun j _ => ?_
  let b := T^j*(T^k*h)
  let a := T^j*g
  have hγ : a*b⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    change φ (a*b⁻¹) = 1
    simp only [a,b,map_mul,map_inv,he',mul_inv_cancel]
  have hh := hu _ hγ (b • z)
  rw [← mul_smul, inv_mul_cancel_right] at hh
  simpa only [a,b,mul_smul] using hh

private def rep (N : ℕ) (v : Res N) : G :=
  if h : ∃ g : G, res N (row g) = v then Classical.choose h else 1

private def weight (N : ℕ) (u : ℂ → ℝ) (z : ℍ) (v : Res N) :=
  tr N u (rep N v • z)

private lemma trWeight {N : ℕ} {u : ℂ → ℝ} (hu : Invar N u) (g : G) (z : ℍ) :
    tr N u (g • z) = weight N u z (res N (row g)) := by
  have h : ∃ a : G, res N (row a) = res N (row g) := ⟨g,rfl⟩
  unfold weight
  apply trRes hu
  rw [rep, dif_pos h]
  exact (Classical.choose_spec h).symm

private def strip (R : ℝ) := {z : ℍ | z.re ∈ Ioc (0:ℝ) 1 ∧ (R^2)⁻¹ < z.im}
private def seed (N : ℕ) (u : ℂ → ℝ) (R : ℝ) := (strip R).indicator (tr N u)
private def radius (z : ℍ) (R : ℝ) := R * Real.sqrt z.im

private lemma height {R : ℝ} (hr : 0 < R) (g : G) (z : ℍ) :
    (R^2)⁻¹ < (g • z).im ↔
      Q z.re z.im (row g).1 (row g).2 < radius z R ^ 2 := by
  let d := ((g 1 0 : ℤ):ℂ) * (z:ℂ) + ((g 1 1 : ℤ):ℂ)
  have hp : 0 < normSq d := normSq_pos.mpr (mobiusC_denom_ne_zero g z.im_pos)
  have h := mobiusC_im_eq g z.im_pos
  rw [mobiusC_eq_smul] at h
  change (R^2)⁻¹ < ((g • z : ℍ) : ℂ).im ↔ _
  rw [h, ← one_div, div_lt_div_iff₀ (sq_pos_of_pos hr) hp, one_mul, radius,
    mul_pow R (Real.sqrt z.im), Real.sq_sqrt z.im_pos.le, UpperHalfPlane.coe_im,
    mul_comm z.im (R^2)]
  simp [d, row, Q, Complex.normSq_apply, sq]

private def axis : Finset Row := {(0,1),(0,-1)}
private def rows (z : ℍ) (R : ℝ) :=
  ((disk z.re z.im (radius z R)).filter fun v => IsCoprime v.1 v.2) ∪
    (if 1 < radius z R ^ 2 then axis else ∅)

private lemma rowMem {z : ℍ} (hz : z ∈ fd) {R : ℝ} (hr : 0 < R) (v : Row) :
    v ∈ rows z R ↔ IsCoprime v.1 v.2 ∧ Q z.re z.im v.1 v.2 < radius z R ^ 2 := by
  have hp := z.im_pos
  rw [rows, Finset.mem_union, Finset.mem_filter,
    inDisk hz.2 (fdY hz) (show 0 < radius z R by unfold radius; positivity)]
  rcases v with ⟨c,d⟩
  by_cases hc : c = 0
  · subst c
    simp only [hit, Int.cast_zero, ne_eq, not_true_eq_false, false_and, false_or,
      isCoprime_zero_left, Int.isUnit_iff]
    by_cases hd : d = 1 ∨ d = -1
    · rcases hd with rfl|rfl <;> by_cases ht : 1 < radius z R ^ 2 <;>
        norm_num [axis, Q, ht]
    · split <;> simp [axis, (not_or.mp hd).1, (not_or.mp hd).2]
  · split <;> simp [hit, axis, hc, and_comm]

private lemma liftRow {z : ℍ} (hz : z ∈ fd) {R : ℝ} (hr : 0 < R)
    {v : Row} (hv : v ∈ rows z R) : ∃ g : G, row g = v ∧ g • z ∈ strip R := by
  obtain ⟨hc,hq⟩ := (rowMem hz hr v).mp hv
  have hc' : ![v.1,v.2] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} := hc
  obtain ⟨a,_,ha⟩ := bottom_row_surj hc'
  have he : row a = v := Prod.ext (congrFun ha 0) (congrFun ha 1)
  let k := 1 - ⌈(a • z).re⌉
  refine ⟨T^k*a, (rowT _ _).trans he, ?_⟩
  rw [mul_smul]
  refine ⟨?_, ?_⟩
  · rw [re_T_zpow_smul]
    unfold k
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one (a • z).re],
      by linarith [Int.le_ceil (a • z).re]⟩
  · rw [im_T_zpow_smul, height hr, he]
    exact hq

private lemma uniqueLift {z : ℍ} {R : ℝ} {g h : G} (hg : g • z ∈ strip R)
    (hh : h • z ∈ strip R) (he : row g = row h) : g = h := by
  obtain ⟨k,rfl⟩ := rowEq he
  have h₁ := hg.1
  rw [mul_smul, re_T_zpow_smul] at h₁
  have h₂ := hh.1
  have hl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [h₁.1,h₂.2])
  have hr : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith [h₁.2,h₂.1])
  simp [show k = 0 by omega]

private def pole (s : ℝ) {N : ℕ} (W : Res N → ℝ) :=
  if 1 < s^2 then ∑ v ∈ axis, W (res N v) else 0
private def total (z : ℍ) (R : ℝ) {N : ℕ} (W : Res N → ℝ) :=
  prim z.re z.im (radius z R) W + pole (radius z R) W

private lemma seedSum {z : ℍ} (hz : z ∈ fd) {R : ℝ} (hr : 0 < R)
    {N : ℕ} {u : ℂ → ℝ} (hu : Invar N u) :
    HasSum (fun g : G => seed N u R (g • z)) (total z R (weight N u z)) := by
  classical
  let L (v : Row) := if h : v ∈ rows z R then (liftRow hz hr h).choose else (1:G)
  have spec (v : Row) (h : v ∈ rows z R) : row (L v) = v ∧ L v • z ∈ strip R := by
    unfold L
    rw [dif_pos h]
    exact (liftRow hz hr h).choose_spec
  have hsum : HasSum (fun g : G => seed N u R (g • z))
      (∑ g ∈ (rows z R).image L, seed N u R (g • z)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro g hg
    unfold seed
    refine indicator_of_notMem ?_ _
    intro h
    have hm := (rowMem hz hr (row g)).mpr ⟨bottom_row_coprime g, (height hr g z).mp h.2⟩
    have hs := spec _ hm
    exact hg (Finset.mem_image.mpr ⟨row g, hm, uniqueLift hs.2 h hs.1⟩)
  have eq : (∑ g ∈ (rows z R).image L, seed N u R (g • z)) =
      ∑ v ∈ rows z R, weight N u z (res N v) := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun v hv => by
        rw [seed, indicator_of_mem (spec v hv).2, trWeight hu, (spec v hv).1]
    · intro v hv w hw he
      exact (spec v hv).1.symm.trans ((congrArg row he).trans (spec w hw).1)
  rw [eq, rows, Finset.sum_union] at hsum
  · unfold total prim pole
    by_cases he : 1 < radius z R ^ 2 <;> simpa only [he, if_true, if_false,
      Finset.sum_empty] using hsum
  · refine Finset.disjoint_left.mpr fun v hv ha => ?_
    have hp := z.im_pos
    have hn := ((inDisk hz.2 (fdY hz) (show 0 < radius z R by unfold radius; positivity)).mp
      (Finset.mem_filter.mp hv).1).1
    split at ha
    · simp only [axis, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp at hn
    · simp at ha

private def growth (e R : ℝ) := R^(1+e) + R^(1-e)
private def constK (N : ℕ) (e : ℝ) :=
  sieveCost N e + 2*(((N:ℝ)+1)^(1-e) + ((N:ℝ)+1)^2)

private lemma poleBound {s e : ℝ} (hs : 0 < s) (he : e < 1)
    {N : ℕ} {W : Res N → ℝ} {B : ℝ} (hb : 0 ≤ B) (hw : ∀ v, |W v| ≤ B) :
    |pole s W| ≤ 2*s^(1-e)*B := by
  unfold pole
  split
  next h =>
    have h' : 1 ≤ s^(1-e) := Real.one_le_rpow (by nlinarith) (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun v _ => hw (res N v))).trans ?_)
    have hc : axis.card = 2 := by decide
    rw [Finset.sum_const, nsmul_eq_mul,hc]
    push_cast
    nlinarith
  next => rw [abs_zero]; positivity

private lemma totalBound {z : ℍ} (hz : z ∈ fd) {R e : ℝ} (hr : 0 < R)
    (he : 0 < e) (he' : e < 1) {N : ℕ} {W : Res N → ℝ}
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ v, |W v| ≤ B) :
    let r := (N:ℝ)+1
    |total z (r*R) W - r^2 * total z R W| ≤
      constK N e * growth e R * (z.im^((1-e)/2)*B) := by
  intro r
  have hp := z.im_pos
  have hR : 0 < radius z R := by unfold radius; positivity
  have h : 0 < r := by unfold r; positivity
  have h₁ : |prim z.re z.im (r * radius z R) W - r^2 * prim z.re z.im (radius z R) W| ≤
      sieveCost N e * (radius z R ^ (1+e)/z.im^e) * B :=
    primDiff hz.2 (fdY hz) hR he W hb hw
  have h₂ := poleBound (mul_pos h hR) he' hb hw
  have h₃ := poleBound hR he' hb hw
  have h₄ : radius z (r*R) = r*radius z R := mul_assoc _ _ _
  have h₅ : radius z R ^ (1+e) / z.im^e = R^(1+e) * z.im^((1-e)/2) := by
    rw [radius, Real.mul_rpow hr.le (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hp.le, mul_div_assoc, ← Real.rpow_sub hp,
      show (1:ℝ)/2 * (1+e) - e = (1-e)/2 by ring]
  have h₆ : radius z R ^ (1-e) = R^(1-e)*z.im^((1-e)/2) := by
    rw [radius, Real.mul_rpow hr.le (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hp.le, show (1:ℝ)/2 * (1-e) = (1-e)/2 by ring]
  rw [h₅] at h₁
  rw [Real.mul_rpow h.le hR.le, h₆] at h₂
  rw [h₆] at h₃
  have hk : 0 ≤ sieveCost N e := by
    unfold sieveCost cost zetaBound
    have ht : 0 ≤ ∑' n : ℕ, ((n:ℝ)^(1+e))⁻¹ := tsum_nonneg (fun n => by positivity)
    positivity
  unfold total
  rw [h₄]
  have hh : 0 ≤ sieveCost N e * R^(1-e) * z.im^((1-e)/2)*B := by positivity
  have hj : 0 ≤ 2*(r^(1-e)+r^2)*R^(1+e)*z.im^((1-e)/2)*B := by positivity
  rw [abs_le] at h₁ h₂ h₃ ⊢
  unfold constK growth
  have h₈ := mul_le_mul_of_nonneg_left h₃.1 (sq_nonneg r)
  have h₉ := mul_le_mul_of_nonneg_left h₃.2 (sq_nonneg r)
  unfold r at h₁ h₂ h₈ h₉ hj ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₈,h₉,hh,hj]

-- Real coordinates for the invariant measure.
private def coord (z : ℍ) : ℝ × ℝ := (z.re, z.im)
private def rect (X Y : Set ℝ) := coord ⁻¹' (X ×ˢ Y)
private def den (z : ℍ) : NNReal := (1 / NNReal.mk z.im z.im_pos.le)^2

private lemma coordEmb : MeasurableEmbedding coord :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

private lemma coordMP {X Y : Set ℝ} (hy : ∀ y ∈ Y, 0 < y) :
    MeasurePreserving coord ((volume.comap UpperHalfPlane.coe).restrict (rect X Y))
      ((volume.restrict X).prod (volume.restrict Y)) := by
  let e := Complex.measurableEquivRealProd
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hm : MeasurePreserving coord (volume.comap UpperHalfPlane.coe)
      (volume.restrict (e '' range UpperHalfPlane.coe)) :=
    (he.restrict_image_emb e.measurableEmbedding _).comp hc
  have hsub : X ×ˢ Y ⊆ e '' range UpperHalfPlane.coe := by
    rintro ⟨x,y⟩ h
    exact ⟨line x y, ⟨⟨line x y, by simp [line,hy y h.2]⟩,rfl⟩, by ext <;> simp [line,e]⟩
  have hh := hm.restrict_preimage_emb coordEmb (X ×ˢ Y)
  rw [Measure.restrict_restrict' (e.measurableEmbedding.measurableSet_image.mpr
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_range),
    inter_eq_self_of_subset_left hsub] at hh
  rw [Measure.prod_restrict]
  exact hh

private lemma rectangle {X Y : Set ℝ} (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hp : ∀ y ∈ Y, 0 < y) (F : ℍ → ℝ) (f : ℝ × ℝ → ℝ)
    (hf : ∀ z : ℍ, f (coord z) = F z / z.im^2) :
    (IntegrableOn F (rect X Y) ↔ Integrable f ((volume.restrict X).prod (volume.restrict Y))) ∧
    (∫ z in rect X Y, F z) = ∫ p, f p ∂((volume.restrict X).prod (volume.restrict Y)) := by
  have hm : Measurable den := by
    unfold den
    refine Measurable.pow_const ?_ 2
    exact measurable_const.div (UpperHalfPlane.continuous_im.measurable.subtype_mk)
  have he : (fun z => (den z : ℝ) • F z) = f ∘ coord := by
    funext z
    rw [Function.comp_apply, hf]
    simp [den, div_eq_mul_inv, mul_comm]
  have hs : MeasurableSet (rect X Y) := (hx.prod hy).preimage coordEmb.measurable
  have hv : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (den z : ENNReal)) := UpperHalfPlane.volume_def
  unfold IntegrableOn
  constructor
  · rw [hv, restrict_withDensity hs, integrable_withDensity_iff_integrable_coe_smul hm, he]
    exact (coordMP (X := X) hp).integrable_comp_emb coordEmb
  · rw [hv, restrict_withDensity hs, integral_withDensity_eq_integral_smul hm]
    change (∫ z, (den z : ℝ) • F z ∂((volume.comap UpperHalfPlane.coe).restrict (rect X Y))) = _
    rw [he]
    exact (coordMP (X := X) hp).integral_comp coordEmb f

private lemma imPower {p : ℝ} (hp : p < 1) :
    IntegrableOn (fun z : ℍ => z.im^p) fd := by
  have h := rectangle (X := Icc (-1:ℝ) 1) (Y := Ioi (1/4:ℝ))
    measurableSet_Icc measurableSet_Ioi (fun y hy => lt_trans (by norm_num) hy)
    (fun z => z.im^p) (fun v => v.2^(p-2)) (by
      intro z; simp only [coord, Real.rpow_sub z.im_pos, Real.rpow_two])
  have hi : IntegrableOn (fun t : ℝ => t^(p-2)) (Ioi (1/4:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  apply (h.1.mpr (hi.comp_snd (volume.restrict (Icc (-1:ℝ) 1)))).mono_set
  intro z hz
  have hr : |z.re| ≤ 1/2 := hz.2
  exact ⟨abs_le.mp (hr.trans (by norm_num)), lt_of_lt_of_le (by norm_num) (fdY hz)⟩

private def band (N : ℕ) (u : ℂ → ℝ) (R : ℝ) := seed N u (2*R) - seed N u R
private def trC (N : ℕ) (u : ℂ → ℝ) (w : ℂ) :=
  ∑ j ∈ Finset.range N, u (w+j)

private lemma trEq (N : ℕ) (u : ℂ → ℝ) (z : ℍ) : tr N u z = trC N u ↑z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zpow_natCast, coe_T_zpow_smul_eq, Int.cast_natCast]

private lemma trSmooth {u : ℂ → ℝ} (hu : Smooth u) (N : ℕ) : Smooth (trC N u) := by
  unfold trC
  refine ContDiffOn.sum fun j _ => ?_
  exact hu.comp (f := fun z : ℂ => z + (j:ℂ)) (contDiffOn_id.add contDiffOn_const)
    (by intro z hz; simpa using hz)

private lemma trMean {u : ℂ → ℝ} (hu : Smooth u) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    avg 1 (trC N u) y = avg N u y := by
  let f := fun x => u (line x y)
  have hc : Continuous f := horiz hu hy
  have h (x : ℝ) : trC N u (line x y) = ∑ j ∈ Finset.range N, f (x+j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, line, ofReal_add, ofReal_natCast]
    congr 1
    ring
  unfold avg
  simp_rw [h]
  have hi (j : ℕ) : IntervalIntegrable (fun x : ℝ => f (x+j)) volume 0 1 :=
    (hc.comp (continuous_id.add (continuous_const (y := (j:ℝ))))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (f := fun j : ℕ => fun x : ℝ => f (x+j))
    (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_comp_add_right]
  simpa [f, add_comm] using intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j => (j:ℝ)) (n := N) (fun j _ => hc.intervalIntegrable (μ := volume) _ _)

private lemma bandIntegral {u : ℂ → ℝ} (hu : Smooth u) (N : ℕ) {R : ℝ} (hr : 0 < R) :
    Measurable (band N u R) ∧ Integrable (band N u R) ∧
    (∫ z, band N u R z) = ∫ y in ((2*R)^2)⁻¹..(R^2)⁻¹, avg N u y / y^2 := by
  let l := ((2*R)^2)⁻¹
  let h := (R^2)⁻¹
  have hl : 0 < l := by unfold l; positivity
  have hh : l ≤ h := by
    unfold l h
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  let S := rect (Ioc 0 1) (Ioc l h)
  have ms : MeasurableSet S := (measurableSet_Ioc.prod measurableSet_Ioc).preimage coordEmb.measurable
  have he : band N u R = S.indicator (tr N u) := by
    funext z
    have hm : z ∈ S ↔ z.re ∈ Ioc (0:ℝ) 1 ∧ l < z.im ∧ z.im ≤ h := Iff.rfl
    have h₁ : z ∈ strip (2*R) ↔ z.re ∈ Ioc (0:ℝ) 1 ∧ l < z.im := Iff.rfl
    have h₂ : z ∈ strip R ↔ z.re ∈ Ioc (0:ℝ) 1 ∧ h < z.im := Iff.rfl
    simp only [band, Pi.sub_apply, seed, indicator, h₁,h₂,hm]
    by_cases hx : z.re ∈ Ioc (0:ℝ) 1
    · by_cases htop : h < z.im
      · simp [hx, htop, hh.trans_lt htop, not_le.mpr htop]
      · simp [hx, htop, le_of_not_gt htop]
    · simp [hx]
  let f := fun p : ℝ × ℝ => trC N u (line p.1 p.2) / p.2^2
  have hs := trSmooth hu N
  have ht : Continuous (tr N u) := by
    rw [show tr N u = trC N u ∘ UpperHalfPlane.coe from funext (trEq N u)]
    exact hs.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  have hc : ContinuousOn f (Icc 0 1 ×ˢ Icc l h) := by
    have hp : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc l h, 0 < p.2 := fun _ h => hl.trans_le h.2.1
    exact (hs.continuousOn.comp
      (by unfold line; fun_prop : Continuous fun p : ℝ × ℝ => line p.1 p.2).continuousOn
      (fun p h => by simp [line, hp p h])).div (continuous_snd.pow 2).continuousOn
        fun p h => pow_ne_zero _ (hp p h).ne'
  have hi : Integrable f ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc l h))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have heq := rectangle (X := Ioc 0 1) (Y := Ioc l h) measurableSet_Ioc measurableSet_Ioc
    (fun _ hy => hl.trans hy.1) (tr N u) f (fun z => by
      rw [trEq]; simp only [f, coord, line, UpperHalfPlane.re_add_im])
  rw [he]
  refine ⟨ht.measurable.indicator ms, (heq.1.mpr hi).integrable_indicator ms, ?_⟩
  rw [integral_indicator ms, heq.2, integral_prod_symm f hi, intervalIntegral.integral_of_le hh]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  rw [← trMean hu N (hl.trans hy.1), avg, intervalIntegral.integral_of_le zero_le_one]
  exact integral_div (y^2) (fun x => trC N u (line x y))

private lemma majorant {N : ℕ} [NeZero N] {u : ℂ → ℝ} {e : ℝ} (he : 0 < e)
    (hi : ∀ g : G, IntegrableOn (fun z : ℍ => u ↑(g • z) ^ 2) fd) :
    ∃ H : ℍ → ℝ, IntegrableOn H fd ∧ ∀ z : ℍ,
      ∃ B : ℝ, 0 ≤ B ∧ (∀ v, |weight N u z v| ≤ B) ∧ z.im^((1-e)/2)*B ≤ H z := by
  let F := fun (v : Res N) (j : ℕ) (z : ℍ) => u ↑((T^j*rep N v) • z)
  let H := fun z : ℍ => ∑ v : Res N, ∑ j ∈ Finset.range N, (z.im^(1-e) + F v j z ^ 2)
  have hH : IntegrableOn H fd := by
    unfold H IntegrableOn
    refine integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun j _ => ?_
    exact (imPower (p := 1-e) (by linarith)).add (hi (T^j*rep N v))
  refine ⟨H,hH,?_⟩
  intro z
  refine ⟨∑ v : Res N, ∑ j ∈ Finset.range N, |F v j z|, by positivity, ?_, ?_⟩
  · intro v
    simp only [weight, tr, ← mul_smul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.single_le_sum
      (f := fun w => ∑ j ∈ Finset.range N, |F w j z|) (by intros; positivity)
      (Finset.mem_univ v))
  · unfold H
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := z.im_pos
    have h : (z.im^((1-e)/2))^2 = z.im^(1-e) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le]; ring_nf
    nlinarith only [sq_nonneg (z.im^((1-e)/2) - |F v j z|), h, sq_abs (F v j z),
      sq_nonneg (F v j z), sq_nonneg (z.im^((1-e)/2))]

private lemma foldedBound {N : ℕ} [NeZero N] {u : ℂ → ℝ} (hu : Smooth u)
    (hv : Invar N u) (hi : ∀ g : G, IntegrableOn (fun z : ℍ => u ↑(g • z) ^ 2) fd)
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ K : ℝ, ∀ R : ℝ, 0 < R →
      let r := (N:ℝ)+1
      |(∫ z, band N u (r*R) z) - r^2 * (∫ z, band N u R z)| ≤ K * growth e R := by
  obtain ⟨H,hH,hh⟩ := majorant (N := N) he hi
  let r := (N:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 ≤ constK N e := by
    unfold constK sieveCost cost zetaBound
    have ht : 0 ≤ ∑' n : ℕ, ((n:ℝ)^(1+e))⁻¹ := tsum_nonneg (fun n => by positivity)
    positivity
  let C := (2:ℝ)^(1+e) + (2:ℝ)^(1-e) + 1
  refine ⟨constK N e * C * (∫ z in fd, H z), ?_⟩
  intro R hR
  let F := fun z => band N u (r*R) z - r^2 * band N u R z
  have h₁ := bandIntegral hu N (mul_pos hr hR)
  have h₂ := bandIntegral hu N hR
  let d := constK N e * C * growth e R
  have hd : 0 ≤ d := by unfold d C growth; positivity
  have h : |∫ z, F z| ≤ ∫ z in fd, d * H z := by
    refine unfoldBound F (h₁.1.sub (measurable_const.mul h₂.1))
      (h₁.2.1.sub (h₂.2.1.const_mul (r^2))) (fun z => d * H z)
      (Integrable.const_mul hH d) ?_
    intro z hz
    obtain ⟨B,hb,hw,hh'⟩ := hh z
    let J := fun t => total z t (weight N u z)
    have hs (t : ℝ) (ht : 0 < t) :
        HasSum (fun g : G => band N u t (g • z)) (J (2*t) - J t) :=
      (seedSum hz (show 0 < 2*t by positivity) hv).sub (seedSum hz ht hv)
    have hsum := (hs _ (mul_pos hr hR)).sub ((hs R hR).mul_left (r^2))
    change |∑' g : G, (band N u (r*R) (g • z) - r^2 * band N u R (g • z))| ≤ _
    rw [hsum.tsum_eq]
    have ha : |J (r*(2*R)) - r^2*J (2*R)| ≤ constK N e * growth e (2*R) *
        (z.im^((1-e)/2)*B) := totalBound hz (by positivity) he he' hb hw
    have hc : |J (r*R) - r^2*J R| ≤ constK N e * growth e R *
        (z.im^((1-e)/2)*B) := totalBound hz hR he he' hb hw
    have hp := z.im_pos
    have hg : growth e (2*R) + growth e R ≤ C * growth e R := by
      unfold growth C
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le]
      linarith only [show 0 ≤ (2:ℝ)^(1+e)*R^(1-e) by positivity,
        show 0 ≤ (2:ℝ)^(1-e)*R^(1+e) by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' hd)
    have hgg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hk)
      (by positivity : 0 ≤ z.im^((1-e)/2)*B)
    rw [show 2*(r*R) = r*(2*R) by ring]
    rw [abs_le] at ha hc ⊢
    unfold d
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hgg]
  unfold F at h
  rw [integral_sub h₁.2.1 (h₂.2.1.const_mul _), integral_const_mul, integral_const_mul] at h
  change |(∫ z, band N u (r*R) z) - r^2 * (∫ z, band N u R z)| ≤ _
  refine h.trans (le_of_eq ?_)
  unfold d
  ring

-- Integrating the two powers over a finite band.
private def coeff (p : ℝ) := ((2:ℝ)^(2*p)-1)/p
private lemma powIntegral {p R : ℝ} (hp : 0 < p) (hr : 0 < R) :
    (∫ y in ((2*R)^2)⁻¹..(R^2)⁻¹, y^(-p-1)) = coeff p * R^(2*p) := by
  have h (x : ℝ) (hx : 0 < x) : ((x^2)⁻¹)^(-p) = x^(2*p) := by
    rw [Real.inv_rpow (sq_nonneg x), Real.rpow_neg (sq_nonneg x), inv_inv,
      Real.rpow_mul hx.le, Real.rpow_two]
  have hh : ((2*R)^2)⁻¹ ≤ (R^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  rw [integral_rpow (r := -p-1) (a := ((2*R)^2)⁻¹) (b := (R^2)⁻¹) (Or.inr ⟨by linarith, by
    rw [uIcc_of_le hh]; exact fun he => not_lt_of_ge he.1 (by positivity)⟩),
    sub_add_cancel, h R hr, h (2*R) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  unfold coeff
  ring

private lemma evaluate {N : ℕ} {u : ℂ → ℝ} (hu : Smooth u)
    {a b U V : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hm : ∀ y : ℝ, 0 < y → avg N u y = U*y^a + V*y^b)
    {R : ℝ} (hr : 0 < R) :
    (∫ z, band N u R z) = U*coeff b*R^(2*b) + V*coeff a*R^(2*a) := by
  have hh : ((2*R)^2)⁻¹ ≤ (R^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hp : ∀ y ∈ uIcc ((2*R)^2)⁻¹ (R^2)⁻¹, 0 < y := by
    rw [uIcc_of_le hh]
    exact fun y hy => lt_of_lt_of_le (by positivity) hy.1
  have hi (c t : ℝ) : IntervalIntegrable (fun y : ℝ => c*y^(-t-1)) volume
      ((2*R)^2)⁻¹ (R^2)⁻¹ :=
    (continuousOn_const.mul (continuousOn_id.rpow_const (fun y hy =>
      Or.inl (hp y hy).ne'))).intervalIntegrable
  rw [(bandIntegral hu N hr).2.2]
  calc
    _ = ∫ y in ((2*R)^2)⁻¹..(R^2)⁻¹, U*y^(-b-1) + V*y^(-a-1) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [hm y (hp y hy), add_div, show -b-1 = a-2 by linarith, show -a-1 = b-2 by linarith,
        Real.rpow_sub (hp y hy), Real.rpow_sub (hp y hy), Real.rpow_two]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hi U b) (hi V a),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        powIntegral ha hr, powIntegral hb hr]
      ring

private lemma leading {A B K p q c d : ℝ} (hq : q < p) (hc : c < p) (hd : d < p)
    (h : ∀ R : ℝ, 0 < R → |A*R^p + B*R^q| ≤ K*(R^c+R^d)) : A = 0 := by
  have lim (t : ℝ) (ht : t < p) :
      Tendsto (fun R : ℝ => R^(t-p)) atTop (𝓝 0) := by
    rw [show t-p = -(p-t) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr ht)
  have hle : |A+B*0| ≤ K*(0+0) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.add ((lim q hq).const_mul B)).abs
      (((lim c hc).add (lim d hd)).const_mul K) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    change |A+B*R^(q-p)| ≤ K*(R^(c-p)+R^(d-p))
    have hp : 0 < R^p := by positivity
    rw [Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_sub hr, ← add_div,
      ← mul_div_assoc, ← mul_div_assoc, show A + B * R^q / R^p = (A*R^p+B*R^q)/R^p by
        rw [add_div, mul_div_cancel_right₀ _ hp.ne'], abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (h R hr) hp.le
  simpa using hle

private lemma bothPowers {A B K a b e : ℝ} (ha : 2*a < 1-e) (hb : 1+e < 2*b)
    (he : 0 < e) (h : ∀ R : ℝ, 0 < R →
      |A*R^(2*b) + B*R^(2*a)| ≤ K * growth e R) : A = 0 ∧ B = 0 := by
  refine ⟨leading (q := 2*a) (d := 1-e) (by linarith) hb (by linarith) h,
    leading (p := -(2*a)) (q := -(2*b)) (c := -(1+e)) (d := -(1-e))
      (B := A) (K := K) (by linarith) (by linarith) (by linarith) ?_⟩
  intro R hr
  have h' := h R⁻¹ (inv_pos.mpr hr)
  rw [add_comm]
  simpa only [growth, Real.inv_rpow hr.le, Real.rpow_neg hr.le] using h'

private lemma coeffNonzero {r p : ℝ} (hr : 1 < r) (hp : 0 < p) (hp' : p < 1) :
    coeff p * (r^(2*p) - r^2) ≠ 0 := by
  have h₁ : 1 < (2:ℝ)^(2*p) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h₂ : r^(2*p) < r^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  exact mul_ne_zero (div_ne_zero (sub_pos.mpr h₁).ne' hp.ne') (sub_neg.mpr h₂).ne

private lemma avgZero {N : ℕ} [NeZero N] {u : ℂ → ℝ} (hu : Smooth u)
    (hv : Invar N u) (hi : ∀ g : G, IntegrableOn (fun z : ℍ => u ↑(g • z) ^ 2) fd)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hs : a+b = 1)
    (hp : ∀ y, 0 < y → Function.Periodic (fun x => u (line x y)) (N:ℝ))
    (hl : ∀ z : ℂ, 0 < z.im →
      -(z.im ^ 2) * (D 1 (D 1 u) z + D I (D I u) z) = a*b*u z)
    (y : ℝ) (hy : 0 < y) : avg N u y = 0 := by
  obtain ⟨U,V,hm⟩ := meanPowers hu (Nat.cast_nonneg N) hs hab hp hl
  let e := (b-a)/2
  have he : 0 < e := by unfold e; linarith
  have he' : e < 1 := by unfold e; linarith
  obtain ⟨K,hK⟩ := foldedBound hu hv hi he he'
  let r := (N:ℝ)+1
  have hr : 1 < r := by
    unfold r
    exact lt_add_of_pos_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hr' : 0 < r := by linarith
  have hb := ha.trans hab
  have h : U*(coeff b*(r^(2*b)-r^2)) = 0 ∧ V*(coeff a*(r^(2*a)-r^2)) = 0 := by
    refine bothPowers (a := a) (b := b) (K := K) (by unfold e; linarith)
      (by unfold e; linarith) he ?_
    intro R hR
    have hh : |(∫ z, band N u (r*R) z) - r^2 * (∫ z, band N u R z)| ≤
        K * growth e R := hK R hR
    rw [evaluate hu ha hb hs hm (mul_pos hr' hR), evaluate hu ha hb hs hm hR,
      Real.mul_rpow hr'.le hR.le, Real.mul_rpow hr'.le hR.le] at hh
    refine le_trans (le_of_eq ?_) hh
    congr 1
    ring
  have hu' := (mul_eq_zero.mp h.1).resolve_right (coeffNonzero hr hb (by linarith))
  have hv' := (mul_eq_zero.mp h.2).resolve_right (coeffNonzero hr ha (by linarith))
  simp [hm y hy, hu', hv']

private lemma roots {l : ℝ} (hl : 0 < l) (hl' : l < 1/4) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ a+b = 1 ∧ a*b = l := by
  have h := Real.sq_sqrt (show 0 ≤ 1-4*l by linarith)
  have hp := Real.sqrt_pos.mpr (show 0 < 1-4*l by linarith)
  refine ⟨(1-Real.sqrt (1-4*l))/2, (1+Real.sqrt (1-4*l))/2, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · ring
  · nlinarith

end OMA.SelbergPeriod

open OMA.SelbergPeriod

theorem OMA.period_zero {N : ℕ} (hN : N ≠ 0) {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlo : 0 < eigenvalue) (hhi : eigenvalue < 1 / 4)
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) =
      eigenvalue • f (z : ℂ)) (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..(N : ℝ),
      f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0 := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨a,b,ha,hab,hs,he⟩ := roots hlo hhi
  let u := fun w => (f (mobiusC g w)).re
  have hu : Smooth u :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)
  have hv : Invar N u := fun γ hγ z =>
    congrArg Complex.re (gamma_inv_comp_mobiusC hinv g ⟨γ,hγ⟩ z)
  have hi (h : SL(2, ℤ)) : IntegrableOn (fun z : ℍ => u ↑(h • z) ^ 2) ModularGroup.fd := by
    have hc : Continuous (fun z : ℍ => u ↑(h • z)) := hu.continuousOn.comp_continuous
      (UpperHalfPlane.continuous_coe.comp (continuous_const_smul
        (Matrix.SpecialLinearGroup.mapGL ℝ h))) (fun z => (h • z).im_pos)
    refine (hL2 (g*h)).mono' (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_smul]
    unfold u
    rw [mobiusC_eq_smul]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2)
  have hp : ∀ t, 0 < t → Function.Periodic (fun x => u (line x t)) (N:ℝ) :=
    fun t ht x => congrArg Complex.re (periodic_of_gamma_inv hinv g t ht x)
  have hl : ∀ z : ℂ, 0 < z.im →
      -(z.im ^ 2) * (D 1 (D 1 u) z + D I (D I u) z) = a*b*u z := by
    intro z hz
    let τ : ℍ := ⟨z, hz⟩
    have hlap := hypLaplacian_comp_mobiusC hf_smooth g τ
    rw [hf_eig (g • τ), ← mobiusC_eq_smul g τ] at hlap
    have hlap_re := congrArg Complex.re hlap
    simp only [Complex.smul_re, smul_eq_mul] at hlap_re
    have hfg : ContDiffAt ℝ 2 (fun w => f (mobiusC g w)) z :=
      ((contDiffOn_comp_mobiusC hf_smooth g).contDiffAt (upperOpen.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hre_lap : (Laplacian.laplacian (fun w => f (mobiusC g w)) z).re = D 1 (D 1 u) z + D I (D I u) z := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, Complex.add_re]
      have h2re : ∀ v : ℂ, (iteratedFDeriv ℝ 2 (fun w => f (mobiusC g w)) z ![v, v]).re =
          fderiv ℝ (fun w => fderiv ℝ u w v) z v := by
        intro v
        have hcomp2 : iteratedFDeriv ℝ 2 u z =
            Complex.reCLM.compContinuousMultilinearMap
              (iteratedFDeriv ℝ 2 (fun w => f (mobiusC g w)) z) :=
          Complex.reCLM.iteratedFDeriv_comp_left hfg le_rfl
        have heval := congrArg (fun M => M ![v, v]) hcomp2
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          Complex.reCLM_apply] at heval
        rw [← heval, iteratedFDeriv_two_apply]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ u) z :=
          ((hu.contDiffAt (upperOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ) ∘ fderiv ℝ u) z v
        rw [((ContinuousLinearMap.apply ℝ ℝ v : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hdiff_fd.hasFDerivAt).fderiv]
        rfl
      rw [h2re 1, h2re I]
      rfl
    rw [hre_lap] at hlap_re
    rw [he]
    exact hlap_re
  have hz := avgZero hu hv hi ha hab hs hp hl y hy
  change (∫ x in (0:ℝ)..(N:ℝ), f (mobiusC g (line x y))) = 0
  calc
    _ = ∫ x in (0:ℝ)..(N:ℝ), Complex.ofRealCLM (u (line x y)) := by
      refine intervalIntegral.integral_congr fun x _ => Complex.ext rfl ?_
      exact hf_real _ (mobiusC_im_pos g (by simp [line,hy]))
    _ = 0 := by
      rw [Complex.ofRealCLM.intervalIntegral_comp_comm ((horiz hu hy).intervalIntegrable _ _)]
      exact (congrArg Complex.ofRealCLM hz).trans (map_zero _)

end

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro N hN f l hlo hhi hs hr _ hinv hL2 he
  rintro ⟨g, y, hy, hne⟩
  have hpos : 0 < l := by linarith
  exact hne (OMA.period_zero (by omega) hpos hhi hs hr hinv hL2 he g y hy)
