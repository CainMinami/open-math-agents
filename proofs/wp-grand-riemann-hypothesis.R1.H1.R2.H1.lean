import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2

-- Credit: @m2 (single-file assembly of the four delivered sub-step proofs and the
-- reduction wp-grand-riemann-hypothesis.R1.H1.R2.H1.R1 into a direct proof of the step
-- wp-grand-riemann-hypothesis.R1.H1.R2.H1).
-- Adapted from ForMathlib/LFunction/Dedekind/Completed.lean,
-- ForMathlib/LFunction/Hecke/Gaussian.lean, ForMathlib/LFunction/Hecke/ArakelovClassGroup.lean,
-- ForMathlib/LFunction/Hecke/Series.lean, ForMathlib/LFunction/Hecke/Theta.lean,
-- ForMathlib/LFunction/Hecke/GammaFactor.lean, ForMathlib/Analysis/Mellin/Basic.lean and
-- ForMathlib/ClassField/RayClassGroup.lean in constantterm/gln at
-- 9924a353b78b2920c20fdf585ae0e302d6206451.
-- The four bodies below are the delivered proofs of H2, H3, H4 and H1 of the reduction
-- wp-grand-riemann-hypothesis.R1.H1.R2.H1.R1, with the theorem names OMA.solution renamed
-- to proof_H2 .. proof_H4 and proof_H1 in that order (H2 first because the H1 body opens
-- the Real namespace); the reduction main is inlined below.

-- Credit: @m7
-- Adapted from ForMathlib/LFunction/Dedekind/Completed.lean,
-- ForMathlib/LFunction/Hecke/GammaFactor.lean and
-- ForMathlib/Analysis/Mellin/Basic.lean in constantterm/gln at
-- 9924a353b78b2920c20fdf585ae0e302d6206451.

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1

open Complex MeasureTheory NumberField NumberField.InfinitePlace

/-- Concrete Hecke data instantiate this with the Arakelov class group,
its theta function, log-covolume, and reflection about the canonical class. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (A : Type) (_ : MeasurableSpace A) (ν : Measure A) (θ : A → ℝ)
      (X : A → ℝ) (c : A ≃ᵐ A) (h : NNReal),
      Measurable X ∧ MeasurePreserving c ν ν ∧ (∀ D, c (c D) = D) ∧
      (∀ D, X (c D) = -X D) ∧ (∀ D, 0 ≤ θ D) ∧
      (∀ D, θ (c D) + 1 = Real.exp (X D) * (θ D + 1)) ∧
      ν.map X = h • volume ∧ ∀ s : ℂ, 1 < s.re →
        Integrable (fun D => (θ D : ℂ) * exp (s * X D)) ν ∧
        (∫ D, (θ D : ℂ) * exp (s * X D) ∂ν) =
          (exp (s * Real.log √|(discr K : ℝ)|) *
            (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)) *
            dedekindZeta K s

/-- The two-sided Mellin integral is entire. -/
def H2 : Prop :=
  ∀ {A : Type} [MeasurableSpace A] {ν : Measure A} {X : A → ℝ} {φ : A → ℂ},
    Measurable X →
    (∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp (s * X u)) ν) →
    (∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp ((1 - s) * X u)) ν) →
    Differentiable ℂ (fun s => ∫ u, φ u * exp (s * X u) ∂ν)

/-- The elementary integral which supplies the two polar terms. -/
def H3 : Prop :=
  ∀ {s : ℂ}, 1 < s.re →
    (∫ t : ℝ, ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)) = 1 / (s * (s - 1))

/-- GLN's Gamma factors are the factors used by the step. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s : ℂ),
    exp (s * Real.log √|(discr K : ℝ)|) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) =
    exp (s * Real.log √|(discr K : ℝ)|) *
      ((exp (log (Real.pi : ℂ) * (-s / 2)) * Gamma (s / 2)) ^
          Fintype.card (InfinitePlace K) *
        (exp (log (Real.pi : ℂ) * (-(s + 1) / 2)) * Gamma ((s + 1) / 2)) ^
          nrComplexPlaces K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H1 := by
  classical
  intro hdata hdifferentiate hpolar hgamma K _ _
  obtain ⟨A, mA, ν, θ, X, c, h, hX, hc, hcc, hXc, hθ, hreflect, hmap, hecke⟩ := hdata K
  letI := mA
  let T (D : A) : ℝ := min (θ D) (Real.exp (-X D) * θ (c D))
  have T_canonical_sub (D : A) : T (c D) = Real.exp (X D) * T D := by
    simp [T, hXc, hcc, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]
  have T_eq (D : A) : T D = θ D - (Real.exp (-X D) - 1)⁺ := by
    have reflected : Real.exp (-X D) * θ (c D) = θ D - (Real.exp (-X D) - 1) := by
      rw [eq_sub_of_add_eq (hreflect D), Real.exp_neg]
      field
    change min (θ D) (Real.exp (-X D) * θ (c D)) = _
    rw [reflected, posPart_def, sub_sup, sub_zero, min_comm]
  have nonneg (D : A) : 0 ≤ T D :=
    le_min (hθ D) (mul_nonneg (Real.exp_nonneg _) (hθ _))
  let P (s : ℂ) (t : ℝ) : ℂ := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  let G (s : ℂ) (D : A) : ℂ := (T D : ℂ) * exp (s * X D)
  have split (s : ℂ) (D : A) : G s D = (θ D : ℂ) * exp (s * X D) - P s (X D) := by
    simp [G, P, T_eq, sub_mul]
  have dominated (s : ℂ) (D : A) :
      ‖P s (X D)‖ ≤ ‖(θ D : ℂ) * exp (s * X D)‖ := by
    simpa [P, norm_exp, Real.exp_pos, abs_of_nonneg, T_eq, hθ] using nonneg D
  have polar {s : ℂ} (hs : 1 < s.re) : Integrable (fun D => P s (X D)) ν :=
    (hecke s hs).1.mono (by fun_prop) (.of_forall (dominated s))
  have reflect (s : ℂ) (D : A) : G (1 - s) D = G s (c D) := by
    simp [G, T_canonical_sub, hXc, sub_mul, exp_sub, exp_neg, field]
  have right (s : ℂ) (hs : 1 < s.re) : Integrable (G s) ν := by
    rw [funext (split s)]
    exact (hecke s hs).1.sub (polar hs)
  have left (s : ℂ) (hs : 1 < s.re) : Integrable (G (1 - s)) ν := by
    rw [funext (reflect s)]
    simpa only [Function.comp_def] using hc.integrable_comp_of_integrable (right s hs)
  let E (s : ℂ) : ℂ := ∫ D, G s D ∂ν
  have functional (s : ℂ) : E (1 - s) = E s := by
    simp only [E, reflect]
    exact hc.integral_comp' (G s)
  have entire : Differentiable ℂ E := hdifferentiate hX right left
  have poles {s : ℂ} (hs : 1 < s.re) : (∫ D, P s (X D) ∂ν) = h / (s * (s - 1)) := by
    rw [← integral_map hX.aemeasurable (by fun_prop), hmap, integral_smul_nnreal_measure,
      hpolar hs, NNReal.smul_def, real_smul, mul_one_div]
  refine ⟨fun s => s * (s - 1) * E s + h, by fun_prop, ?_, ?_⟩
  · intro s hs
    simp only [E, split, integral_sub (hecke s hs).1 (polar hs), (hecke s hs).2, poles hs]
    rw [hgamma K s]
    field [ne_zero_of_one_lt_re hs,
      sub_ne_zero.2 (ne_of_apply_ne re (y := 1) hs.ne')]
  · intro s
    simp only [functional]
    ring

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1

-- Credit: @m3
-- Adapted from ForMathlib/Analysis/Mellin/Basic.lean in constantterm/gln at
-- 9924a353b78b2920c20fdf585ae0e302d6206451.
-- XiAssembly lemmas from the earlier @m7 development in .ultramath/smyanbt0f/m7.


open Complex MeasureTheory Set NumberField NumberField.InfinitePlace

namespace XiAssembly

theorem norm_exp_mul_le {s : ℂ} {a b : ℝ} (hs : s.re ∈ Icc a b) (t : ℝ) :
    ‖exp (s * t)‖ ≤ ‖exp (a * t)‖ + ‖exp (b * t)‖ := by
  simp only [norm_exp, re_mul_ofReal, ofReal_re]
  obtain nonneg | nonpos := le_total 0 t
  · exact le_add_of_nonneg_of_le (by positivity) (by grw [hs.2])
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith [hs.1])) (by positivity)

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} {X : A → ℝ} {φ : A → ℂ}
  {s : ℂ} {a b : ℝ}

theorem aestronglyMeasurable_of_mul_exp (hX : Measurable X)
    (hφ : Integrable (fun u => φ u * exp (s * X u)) ν) : AEStronglyMeasurable φ ν := by
  simpa [mul_assoc, ← exp_add] using hφ.1.fun_mul (g := fun u => exp (-(s * X u))) (by fun_prop)

theorem hasDerivAt_integral_mul_exp (hX : Measurable X)
    (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Ioo a b) :
    Integrable (fun u => φ u * exp (s * X u) * X u) ν ∧
      HasDerivAt (fun s => ∫ u, φ u * exp (s * X u) ∂ν)
        (∫ u, φ u * exp (s * X u) * X u ∂ν) s := by
  let F (z : ℂ) (u) := φ u * exp (z * X u)
  obtain ⟨r, pos, inside : _ ⊆ re ⁻¹' Icc a b⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (continuous_re.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have le (u) {z} (hz : z ∈ Metric.closedBall s r) : ‖F z u‖ ≤ ‖F a u‖ + ‖F b u‖ := by
    grw [norm_mul, norm_mul, norm_mul, norm_exp_mul_le (inside hz), mul_add]
  have measurable (z) : AEStronglyMeasurable (F z) ν :=
    (aestronglyMeasurable_of_mul_exp hX ha).mul (by fun_prop)
  have derivative (u z) : HasDerivAt (F · u) (F z u * X u) z := by
    simpa [F, mul_assoc] using (hasDerivAt_mul_const (X u : ℂ)).cexp.const_mul (φ u)
  have cauchy (u z) (hz : z ∈ Metric.ball s (r / 2)) :
      ‖F z u * X u‖ ≤ (‖F a u‖ + ‖F b u‖) / (r / 2) := by
    rw [← (derivative u z).deriv]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pos)
      (Differentiable.diffContOnCl (by fun_prop)) fun w (hw : dist w z = r / 2) => le u ?_
    grw [Metric.mem_closedBall, dist_triangle w z s, hw, Metric.mem_ball.1 hz, add_halves]
  have ends : Integrable (fun u => ‖F a u‖ + ‖F b u‖) ν := ha.norm.add hb.norm
  have integrable : Integrable (F s) ν :=
    ends.mono' (measurable s) (.of_forall fun u => le u (Metric.mem_closedBall_self pos.le))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos pos))
    (hF_meas := .of_forall measurable) integrable (hF'_meas := (measurable s).mul (by fun_prop))
    (h_bound := .of_forall cauchy) (ends.div_const _) (.of_forall fun u z _ => derivative u z)

end XiAssembly

theorem proof_H2 : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1.H2 := by
  intro A _ ν X φ hX right left s
  have large : 1 < |s.re| + 2 := by grind
  exact (XiAssembly.hasDerivAt_integral_mul_exp hX (a := 1 - (|s.re| + 2))
    (by simpa using left (|s.re| + 2 : ℝ) large) (right _ large) (by grind)).2.differentiableAt

-- Credit: @m7
-- Adapted from ForMathlib/LFunction/Dedekind/Completed.lean in
-- constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.

open Complex MeasureTheory Set

theorem proof_H3 : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1.H3 := by
  intro s hs
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  calc
    _ = ∫ t : ℝ in Iic 0, exp ((s - 1) * t) - exp (s * t) := by
      rw [← integral_indicator measurableSet_Iic]
      congr with t
      obtain le | lt := le_or_gt t 0
      · simp [le, sub_mul, exp_sub, exp_neg, field]
      · simp [lt, lt.le]
    _ = 1 / (s - 1) - 1 / s := by
      rw [integral_sub (integrableOn_exp_mul_complex_Iic pos.2 0)
        (integrableOn_exp_mul_complex_Iic pos.1 0)]
      simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]

-- Credit: @m1
-- Independently derived from the definitions of Deligne's Gamma factors
-- (Mathlib.Analysis.SpecialFunctions.Gamma.Deligne) and the duplication formula
-- Complex.Gamma_mul_Gamma_add_half.  The target identifies GLN's dedekindGammaFactor
-- (ForMathlib/LFunction/Hecke/GammaFactor.lean and Gaussian.lean in constantterm/gln
-- at 9924a353b78b2920c20fdf585ae0e302d6206451) with the D of the step.

open Complex NumberField NumberField.InfinitePlace

lemma gammaR_exp_eq (z : ℂ) :
    Gammaℝ z = exp (log (Real.pi : ℂ) * (-z / 2)) * Gamma (z / 2) := by
  rw [Gammaℝ_def, cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]

lemma gammaC_exp_eq (s : ℂ) :
    Gammaℂ s =
      (exp (log (Real.pi : ℂ) * (-s / 2)) * Gamma (s / 2)) *
        (exp (log (Real.pi : ℂ) * (-(s + 1) / 2)) * Gamma ((s + 1) / 2)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have harg : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
  have hpneg : (Real.pi : ℂ) ^ (-1 / 2 : ℂ) * ↑(Real.sqrt Real.pi) = 1 := by
    rw [hsqrt, ← cpow_add _ _ hp]
    have hzero : (-1 / 2 : ℂ) + ((1 / 2 : ℝ) : ℂ) = 0 := by norm_num
    rw [hzero, cpow_zero]
  have hmul : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) =
      (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    simpa using mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := Real.pi)
      two_pos.le Real.pi_pos.le (-s)
  have htwo : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, cpow_add _ _ h2, cpow_one]
  have h1 : 2 * (s / 2) = s := by ring
  have hdupl : Gamma (s / 2) * Gamma ((s + 1) / 2) =
      Gamma s * (2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi) := by
    rw [harg, Complex.Gamma_mul_Gamma_add_half (s / 2), h1]
  have hpp : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) =
      (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hp, ← cpow_add _ _ hp]
    congr 1
    ring
  have hcollapse : ((Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-1 / 2 : ℂ)) *
        (Gamma s * (2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi)) =
      (2 : ℂ) ^ (1 - s) * ((Real.pi : ℂ) ^ (-s) * Gamma s) := by
    calc
      ((Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-1 / 2 : ℂ)) *
          (Gamma s * (2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi))
          = (Real.pi : ℂ) ^ (-s) *
              ((Real.pi : ℂ) ^ (-1 / 2 : ℂ) * ↑(Real.sqrt Real.pi)) *
              ((2 : ℂ) ^ (1 - s) * Gamma s) := by ring
      _ = (Real.pi : ℂ) ^ (-s) * 1 * ((2 : ℂ) ^ (1 - s) * Gamma s) := by rw [hpneg]
      _ = (2 : ℂ) ^ (1 - s) * ((Real.pi : ℂ) ^ (-s) * Gamma s) := by ring
  rw [Gammaℂ_def, ← cpow_def_of_ne_zero hp (-s / 2),
    ← cpow_def_of_ne_zero hp (-(s + 1) / 2)]
  calc
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s
        = (2 * (2 : ℂ) ^ (-s)) * ((Real.pi : ℂ) ^ (-s) * Gamma s) := by
            rw [hmul]; ring
    _ = (2 : ℂ) ^ (1 - s) * ((Real.pi : ℂ) ^ (-s) * Gamma s) := by rw [← htwo]
    _ = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2)) *
          (Gamma (s / 2) * Gamma ((s + 1) / 2)) := by
            rw [hpp, hdupl, hcollapse]
    _ = ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) *
          ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Gamma ((s + 1) / 2)) := by ring

theorem proof_H4 : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1.H4 := by
  intro K _ _ s
  let G : ℂ → ℂ := fun z => exp (log (Real.pi : ℂ) * (-z / 2)) * Gamma (z / 2)
  have hR : Gammaℝ s = G s := gammaR_exp_eq s
  have hC : Gammaℂ s = G s * G (s + 1) := gammaC_exp_eq s
  have hcard : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
    card_eq_nrRealPlaces_add_nrComplexPlaces K
  have hpow : G s ^ nrRealPlaces K * (G s * G (s + 1)) ^ nrComplexPlaces K =
      G s ^ (nrRealPlaces K + nrComplexPlaces K) * G (s + 1) ^ nrComplexPlaces K := by
    rw [mul_pow, pow_add]
    ring
  change exp (s * Real.log √|(discr K : ℝ)|) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) =
    exp (s * Real.log √|(discr K : ℝ)|) *
      (G s ^ Fintype.card (InfinitePlace K) * G (s + 1) ^ nrComplexPlaces K)
  rw [hR, hC, hcard, hpow]

-- Credit: @m9
-- Adapted from ForMathlib/LFunction/Hecke/Gaussian.lean,
-- ForMathlib/LFunction/Hecke/ArakelovClassGroup.lean,
-- ForMathlib/LFunction/Hecke/Theta.lean,
-- ForMathlib/LFunction/Hecke/Series.lean,
-- ForMathlib/LFunction/Dedekind/Completed.lean and
-- ForMathlib/ClassField/RayClassGroup.lean in constantterm/gln at
-- 9924a353b78b2920c20fdf585ae0e302d6206451.
-- Assembled from the ports by m7, m8, m10, m11 and m12.

open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real

namespace Real

variable {ι : Type*} [Fintype ι]

noncomputable def standardGaussian (x : ι → ℝ) : ℝ := exp (-π * ∑ i, x i ^ 2)

@[simp] theorem standardGaussian_zero : standardGaussian (0 : ι → ℝ) = 1 := by
  simp [standardGaussian]

@[simp] theorem abs_standardGaussian (x : ι → ℝ) :
    |standardGaussian x| = standardGaussian x := abs_exp _

end Real

namespace GeneralLemmas

open MeasureTheory Real Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_comp_exp (g : ℝ → E) : ∫ x, Real.exp x • g (Real.exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← Real.range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

end GeneralLemmas

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

 theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

variable (ε : ℝ) (u : InfinitePlace K → ℝ) (x y : K)

noncomputable def logVolume : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) • LinearMap.proj w

theorem logVolume_apply : logVolume u = ∑ w, w.mult * u w := by
  simp [logVolume]

noncomputable def logAbs : Additive Kˣ →+ InfinitePlace K → ℝ :=
  .mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]

noncomputable def radialGaussian : ℝ := Real.exp (-π * ∑ w, w.mult * Real.exp (u w) ^ 2)

noncomputable def realCoord : K →+ (K →+* ℂ) → ℝ :=
  .mk' (fun x φ => Real.exp (u (.mk φ)) * ((φ x).re + ε * (φ x).im)) fun _ _ => by
    ext
    simp
    ring

theorem sum_realCoord_mul (ε' : ℝ) (u' : InfinitePlace K → ℝ) :
    ∑ φ, realCoord ε u x φ * realCoord ε' u' y φ = ∑ φ, Real.exp (u (.mk φ) + u' (.mk φ)) *
      ((φ x).re * (φ y).re + ε * ε' * ((φ x).im * (φ y).im)) := by
  let mixed (φ : K →+* ℂ) :=
    Real.exp (u (.mk φ) + u' (.mk φ)) * (ε * (φ x).im * (φ y).re + ε' * (φ x).re * (φ y).im)
  have odd (φ) : mixed (star φ) = -mixed φ := by
    simp [mixed, RingHom.star_apply]
    ring
  have cancel : ∑ φ, mixed φ = 0 := by
    simpa [odd, neg_eq_self] using star_involutive.bijective.sum_comp mixed
  rw [← sub_eq_zero, ← cancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp [realCoord, mixed, Real.exp_add]
  ring

variable {ε} in
theorem standardGaussian_realCoord (hε : ε * ε = 1) (x : Additive Kˣ) :
    Real.standardGaussian (realCoord ε u x.toMul) = radialGaussian (logAbs x + u) := by
  have size (w) : Real.exp ((logAbs x + u) w) = Real.exp (u w) * w x.toMul := by
    simp [logAbs, Real.exp_add, Real.exp_log (pos_iff.2 x.toMul.ne_zero), mul_comm]
  have squares := calc ∑ φ, realCoord ε u x.toMul φ ^ 2
    _ = ∑ φ : K →+* ℂ, Real.exp (u (.mk φ)) ^ 2 * normSq (φ x.toMul) := by
        simp [sq, sum_realCoord_mul, hε, Real.exp_add, normSq_apply]
    _ = ∑ w, w.mult * (Real.exp (u w) * w x.toMul) ^ 2 := by
        simp [← sum_comp_mk_eq_sum_mult_mul, mul_pow, normSq_eq_norm_sq]
  simp only [Real.standardGaussian, radialGaussian, size, squares]

section Matrix

open Matrix

variable (b b' : (K →+* ℂ) → K)

noncomputable def coordMatrix : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun i => realCoord ε u (b i)

theorem coordMatrix_mul_transpose : coordMatrix 1 u b * (coordMatrix (-1) (-u) b')ᵀ =
    .of fun i j => (Algebra.trace ℚ K (b i * b' j) : ℝ) := by
  ext i j
  have trace : (Algebra.trace ℚ K (b i * b' j) : ℂ) = ∑ φ : K →+* ℂ, φ (b i * b' j) :=
    (trace_eq_sum_embeddings ℂ).trans ((RingHom.equivRatAlgHom K ℂ).sum_comp (· (b i * b' j))).symm
  exact (sum_realCoord_mul 1 _ _ _ (-1) _).trans
    (by simpa [sub_eq_add_neg] using congr(re $trace.symm))

theorem det_coordMatrix_sq [DecidableEq (K →+* ℂ)] :
    (coordMatrix 1 u b).det ^ 2 = Real.exp (logVolume u) ^ 2 * |(Algebra.discr ℚ b : ℝ)| := by
  let M := coordMatrix 1 0 b
  have dilation : coordMatrix 1 u b = M * diagonal fun φ => Real.exp (u (.mk φ)) := by
    ext i φ
    simp [M, coordMatrix, realCoord, mul_comm]
  have gram : M * (M.submatrix id star_involutive.toPerm)ᵀ = (Algebra.traceMatrix ℚ b).map (↑) := by
    convert! coordMatrix_mul_transpose 0 b b
    ext i φ
    simp [M, coordMatrix, realCoord, RingHom.star_apply]
  have square : |(Algebra.discr ℚ b : ℝ)| = M.det ^ 2 := by
    rw [Algebra.discr_def, Rat.cast_det, ← gram, det_mul, det_transpose, det_permute', abs_mul,
      abs_mul, abs_unit_intCast, one_mul, abs_mul_abs_self, sq]
  rw [square, dilation, det_mul, det_diagonal, ← Real.exp_sum, sum_comp_mk_eq_sum_mult_mul,
    logVolume_apply, mul_pow, mul_comm]

open Classical Submodule in
variable {ε} in
theorem hasSum_radialGaussian_coset (hε : ε * ε = 1) (b : Basis (K →+* ℂ) ℚ K) (z : K) {S : ℝ}
    (series : HasSum (fun n : (K →+* ℂ) → ℤ =>
      Real.standardGaussian ((fun i => b.repr z i + n i) ᵥ* coordMatrix ε u b)) S) :
    HasSum (fun x : Additive Kˣ =>
      if x.toMul - z ∈ span ℤ (Set.range b) then radialGaussian (logAbs x + u) else 0)
      (S - if z ∈ span ℤ (Set.range b) then 1 else 0) := by
  set L := span ℤ (Set.range b)
  let F (x) := Real.standardGaussian (realCoord ε u x)
  have coordinates (n : (K →+* ℂ) → ℤ) : realCoord ε u (z + ∑ i, n i • b i) =
      (fun i => b.repr z i + n i : _ → ℝ) ᵥ* coordMatrix ε u b := by
    nth_rw 1 [← b.sum_repr z]
    simp only [vecMul_eq_sum, add_smul, Finset.sum_add_distrib, map_add, map_sum, map_rat_smul,
      map_zsmul, Rat.cast_smul_eq_qsmul, Int.cast_smul_eq_zsmul]
    rfl
  have lattice : HasSum (fun y : L => F (z + y)) S := by
    rw [← (b.restrictScalars ℤ).equivFun.symm.toEquiv.hasSum_iff]
    simpa [F, ← coordinates, Function.comp_def] using series
  have coset : HasSum (fun x => if x - z ∈ L then F x else 0) S := by
    rw [← (Equiv.addLeft z).hasSum_iff]
    simpa [Function.comp_def]
      using! hasSum_subtype_iff_indicator (f := fun y => F (z + y)).1 lattice
  have punctured : HasSum (fun x : {x : K // x ≠ 0} => if x.1 - z ∈ L then F x else 0) (S - _) :=
    (hasSum_singleton 0 _).hasSum_iff_compl.1 coset
  simpa [F, Function.comp_def, ← standardGaussian_realCoord u hε]
    using! unitsEquivNeZero.hasSum_iff.2 punctured

end Matrix

theorem integral_exp_mul_exp {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp u ^ 2)) * exp (z * u) =
      2⁻¹ * (c ^ (-z / 2) * Gamma (z / 2)) := by
  let g (t : ℝ) : ℂ := t ^ (z / 2 - 1) * exp (-(c * t))
  have integrand (u : ℝ) :
      Real.exp (-(c * Real.exp u ^ 2)) * exp (z * u) = Real.exp (2 * u) • g (Real.exp (2 * u)) := by
    simp [g, cpow_def_of_ne_zero, log_exp, Real.pi_pos, Real.pi_pos.le, ← exp_add, ← exp_nat_mul]
    ring_nf
  calc _ = 2⁻¹ * ∫ t in Set.Ioi 0, g t := by
        simp only [integrand, ← GeneralLemmas.integral_comp_exp]
        simpa using Measure.integral_comp_mul_left (fun v => Real.exp v • g (Real.exp v)) 2
    _ = _ := by
        rw [integral_cpow_mul_exp_neg_mul_Ioi (by simpa) hc, one_div, inv_cpow_ofReal_nonneg hc.le,
          neg_div, cpow_neg]

variable (K) in
noncomputable def dedekindGammaFactor (s : ℂ) : ℂ :=
  exp (s * Real.log √|(discr K : ℝ)|) * (s.Gammaℝ ^ nrRealPlaces K * s.Gammaℂ ^ nrComplexPlaces K)

variable (K) in
theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, Gammaℂ_def, Gamma_ne_zero_of_re_pos, hs]

variable (K) in
theorem integral_radialGaussian_mul_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : InfinitePlace K → ℝ,
      radialGaussian u * exp (s * (logVolume u + Real.log √|(discr K : ℝ)|)) =
      2⁻¹ ^ finrank ℚ K * dedekindGammaFactor K s := by
  classical
  simp only [mul_add, exp_add, ← mul_assoc, integral_mul_const]
  rw [dedekindGammaFactor, mul_comm (exp _), ← mul_assoc]
  congr 1
  have re_pos (w : InfinitePlace K) : 0 < (w.mult * s).re := by simp [hs, w.mult_pos]
  calc ∫ u : InfinitePlace K → ℝ, radialGaussian u * exp (s * logVolume u)
    _ = ∏ w : InfinitePlace K,
        ∫ u : ℝ, Real.exp (-(w.mult * π * Real.exp u ^ 2)) * exp (w.mult * s * u) := by
      rw [← integral_fintype_prod_volume_eq_prod]
      congr with u
      simp [radialGaussian, logVolume_apply, ← exp_sum, ← exp_add, Finset.mul_sum,
        Finset.sum_add_distrib]
      ring_nf
    _ = (∏ _w : {w : InfinitePlace K // w.IsReal}, 2⁻¹ * s.Gammaℝ) *
        ∏ _w : {w : InfinitePlace K // w.IsComplex}, 2⁻¹ ^ 2 * s.Gammaℂ := by
      simp only [integral_exp_mul_exp (mul_pos (Nat.cast_pos.2 mult_pos) Real.pi_pos) (re_pos _)]
      rw [prod_eq_prod_mul_prod]
      congr! 2 with w _ w
      · simp [Gammaℝ_def]
      · simp [Gammaℂ_def, neg_div, field]
    _ = _ := by
      rw [← card_add_two_mul_card_eq_rank, pow_add, pow_mul]
      simp only [Finset.prod_const, Finset.card_univ, mul_pow]
      ring

end NumberField


-- Poisson summation prerequisites, adapted from Analysis/SumBounds.lean,
-- LinearAlgebra/PositiveForm/Basic.lean, and Analysis/Fourier/GaussianSum.lean.

open Finset

namespace Real

theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith

end Real

open MeasureTheory in
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n R 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

section Inverse

variable [DecidableEq n] {Q : Matrix n n ℝ}

theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)

theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

end Inverse

theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v

end Matrix

open Matrix Real

variable {ι : Type*} [Fintype ι]

theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
        exp (c * ∑ i, |x i + n i| - π * s * ∑ i, (x i + n i) ^ 2) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  let f (k : ℤ) := exp (A + s * R) * exp (-s) ^ k.natAbs
  have sum_le (t) : ∑ k ∈ t, f k ≤ exp (A + s * R) * (1 + 2 / s) := by
    grw [← Finset.mul_sum, sum_exp_neg_pow_natAbs_le hs]
  have nonneg (k) : 0 ≤ f k := by positivity
  have product := RCLike.hasSum_pi_prod fun _ : ι => (summable_of_sum_le nonneg sum_le).hasSum
  refine ⟨_, product.summable, ?_, fun n x hx => ?_⟩
  · grw [product.tsum_eq, Finset.prod_const, Real.tsum_le_of_sum_le nonneg sum_le, Finset.card_univ]
  simp only [f, Finset.mul_sum, ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle

open Complex MeasureTheory

variable [DecidableEq ι]

theorem Matrix.integral_comp_mulVec {𝕜 : Type*} [RCLike 𝕜] {P : Matrix ι ι ℝ} (det_ne : P.det ≠ 0)
    {f : (ι → ℝ) → 𝕜} (hf : Continuous f) : ∫ u, f (P *ᵥ u) = |P.det⁻¹| • ∫ v, f v :=
  calc _ = ∫ v, f v ∂volume.map (toLin' P) :=
        (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by simp [Real.map_matrix_volume_pi_eq_smul_volume_pi det_ne]

open scoped MatrixOrder in
theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u : ι → ℝ, rexp (-π * (u ⬝ᵥ Q *ᵥ u)) = (√Q.det)⁻¹ := by
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  calc _ = ∫ u, ∏ i, rexp (-π * (P *ᵥ u) i ^ 2) := by
        simp [← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose, ← Real.exp_sum, sq,
          ← Finset.mul_sum, dotProduct.eq_1 (P *ᵥ _)]
    _ = |P.det⁻¹| • ∫ v : ι → ℝ, ∏ i, rexp (-π * v i ^ 2) :=
        integral_comp_mulVec det_ne (f := fun v ↦ ∏ i, rexp (-π * v i ^ 2)) (by fun_prop)
    _ = _ := by
        rw [integral_fintype_prod_volume_eq_pow fun t : ℝ ↦ rexp (-π * t ^ 2),
          _root_.integral_gaussian]
        simp [pi_ne_zero, Real.sqrt_mul_self_eq_abs]


-- Periodization and invariant quotient measures, adapted from Analysis/Mellin/Basic.lean.

open scoped ENNReal

theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E] {F : ι → α → E}
    (integrable : ∀ i, Integrable (F i) μ) (summable : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨.tsum fun i => (integrable i).aestronglyMeasurable, ?_⟩
  calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ
      ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (integrable i).aestronglyMeasurable.enorm
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) :=
        tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (integrable i)).symm
    _ < ⊤ := summable.tsum_ofReal_lt_top

theorem MeasureTheory.Integrable.tsum_comp_of_sum_map_eq {α β ι E : Type*} [MeasurableSpace α]
    [MeasurableSpace β]
    [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    {ρ : Measure β} {f : β → E} (hf : Integrable f ρ) {T : ι → α → β}
    (hT : ∀ i, MeasurableEmbedding (T i)) (tiling : (Measure.sum fun i => μ.map (T i)) = ρ) :
    Integrable (fun x => ∑' i, f (T i x)) μ ∧ ∫ x, ∑' i, f (T i x) ∂μ = ∫ y, f y ∂ρ := by
  subst tiling
  have integrable (i) : Integrable (f <| T i ·) μ :=
    (hT i).integrable_map_iff.1 (hf.mono_measure (Measure.le_sum (μ.map <| T ·) i))
  have summable : Summable fun i => ∫ x, ‖f (T i x)‖ ∂μ :=
    (hasSum_integral_measure hf.norm).summable.congr fun i => (hT i).integral_map _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm integrable summable, integral_sum_measure hf]
  exact tsum_congr fun i => ((hT i).integral_map f).symm

section Quotient

variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A] (p : Γ →+ A)

noncomputable def AddMonoidHom.periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : A → E) : A ⧸ p.range → E :=
  Quotient.lift (fun a => ∑' γ, g (p γ + a)) fun a b same => by
    obtain ⟨γ, eq⟩ := QuotientAddGroup.leftRel_apply.1 same
    simp [← (Equiv.addRight γ).tsum_eq fun γ => g (p γ + a), eq, add_assoc]

theorem AddMonoidHom.periodize_mul (g : A → ℂ) (F : A ⧸ p.range → ℂ) :
    p.periodize (fun a => g a * F a) = p.periodize g * F :=
  funext <| Quotient.ind fun a => by
    simp [periodize, tsum_mul_right, (QuotientAddGroup.eq_zero_iff _).2, QuotientAddGroup.mk]

variable [MeasurableSpace A] [MeasurableAdd A] [MeasurableNeg A] {H : AddSubgroup A}

open QuotientAddGroup (measurable_coe)

instance instMeasurableAddQuotientAddSubgroup : MeasurableAdd (A ⧸ H) where
  measurable_const_add := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_const_add b))
  measurable_add_const := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_add_const b))

instance instMeasurableNegQuotientAddSubgroup : MeasurableNeg (A ⧸ H) :=
  ⟨measurable_from_quotient.2 (measurable_coe.comp measurable_neg)⟩

omit [AddCommGroup Γ] in
theorem MeasureTheory.sum_map_add_withDensity_of_tsum_eq_one [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant]
    {h : A → ℝ≥0∞} (hh : Measurable h) {v : Γ → A} (unity : ∀ a, ∑' γ, h (a - v γ) = 1) :
    (Measure.sum fun γ => (μ.withDensity h).map (· + v γ)) = μ :=
  Measure.ext_of_lintegral _ fun g hg =>
    calc _ = ∑' γ, ∫⁻ a, h (a - v γ) * g a ∂μ := by
          refine (lintegral_sum_measure ..).trans (tsum_congr fun γ => ?_)
          rw [lintegral_map hg (by fun_prop),
            lintegral_withDensity_eq_lintegral_mul _ hh (by fun_prop),
            ← lintegral_sub_right_eq_self _ (v γ)]
          simp
      _ = ∫⁻ a, (∑' γ, h (a - v γ)) * g a ∂μ := by
          rw [← lintegral_tsum (by fun_prop)]
          simp only [ENNReal.tsum_mul_right]
      _ = _ := by simp only [unity, one_mul]

theorem AddMonoidHom.exists_invariant_measure_integral_periodize [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : A → ℂ} (hf : Measurable f)
    (summable : ∀ a, Summable fun γ => f (p γ + a)) (ne : ∀ a, ∃ γ, f (p γ + a) ≠ 0) :
    ∃ ν : Measure (A ⧸ p.range), ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
      ∀ g : A → ℂ, Measurable g → Integrable g μ →
        Integrable (p.periodize g) ν ∧ ∫ x, p.periodize g x ∂ν = ∫ a, g a ∂μ := by
  let h (a : A) := ‖f a‖ₑ * (p.periodize (‖f ·‖ₑ) a)⁻¹
  have hh : Measurable h := hf.enorm.mul (Measurable.tsum (by fun_prop)).inv
  have periodic (γ) (a : A) : (p γ + a : A) = (a : A ⧸ p.range) := by simp
  have unity (a : A) : ∑' γ, h (a - p γ) = 1 := by
    simp only [h, sub_eq_neg_add, ← map_neg, periodic, ENNReal.tsum_mul_right,
      tsum_comp_neg fun γ => ‖f (p γ + a)‖ₑ]
    exact ENNReal.mul_inv_cancel (by simpa using ne a)
      (tsum_enorm_ne_top_iff_summable_norm.2 (summable a).norm)
  let ρ := μ.withDensity h
  have tiling : (Measure.sum fun γ => ρ.map (p γ + ·)) = μ := by
    simpa only [add_comm] using sum_map_add_withDensity_of_tsum_eq_one μ hh unity
  let ν : Measure (A ⧸ p.range) := ρ.map (↑)
  have reflect (b : A) : MeasurePreserving ((b : A ⧸ p.range) - ·) ν ν := by
    refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    calc ∫⁻ x, F x ∂ν.map ((b : A ⧸ p.range) - ·)
      _ = ∫⁻ a, F (b - a) ∂ρ := by
          rw [lintegral_map hF (by fun_prop), lintegral_map (by fun_prop) measurable_coe]
      _ = ∫⁻ a, h a * F (b - a) ∂μ := lintegral_withDensity_eq_lintegral_mul μ hh (by fun_prop)
      _ = ∫⁻ a, h (b - a) * F a ∂μ := by simp [← lintegral_sub_left_eq_self (fun a => h a * _) b]
      _ = ∑' γ, ∫⁻ a, h (b - a - p γ) * F a ∂ρ := by
          rw [← tiling, lintegral_sum_measure]
          simp (disch := fun_prop) only [lintegral_map, periodic, sub_add_eq_sub_sub_swap]
      _ = ∫⁻ a, ∑' γ, h (b - a - p γ) * F a ∂ρ := (lintegral_tsum (by fun_prop)).symm
      _ = ∫⁻ a, F a ∂ρ := by simp only [ENNReal.tsum_mul_right, unity, one_mul]
      _ = ∫⁻ x, F x ∂ν := (lintegral_map hF measurable_coe).symm
  have neg : MeasurePreserving Neg.neg ν ν := by simpa using reflect 0
  have add (b : A) : ν.map ((b : A ⧸ p.range) + ·) = ν := by
    simpa [Function.comp_def] using ((reflect b).comp neg).map_eq
  refine ⟨ν, ⟨Quotient.ind add⟩, ⟨neg.map_eq⟩, fun g hg integrable => ?_⟩
  have measurable : AEStronglyMeasurable (p.periodize g) ν :=
    (measurable_from_quotient.2 (.tsum (by fun_prop))).aestronglyMeasurable
  rw [integrable_map_measure measurable (by fun_prop), integral_map (by fun_prop) measurable]
  exact integrable.tsum_comp_of_sum_map_eq (fun γ => measurableEmbedding_addLeft _) tiling

end Quotient

-- Multidimensional Fourier series and Poisson summation, adapted from
-- Analysis/Fourier/Torus.lean and Analysis/Fourier/Poisson.lean.

open scoped FourierTransform

namespace TorusFourier

open UnitAddTorus

variable {ι : Type*} [Fintype ι]
variable {F : (ι → ℝ) → ℂ}

def IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)

noncomputable def coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t

theorem mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ Complex.I, Finset.mul_sum, Complex.exp_sum,
    mul_assoc]

theorem isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp

omit [Fintype ι] in
theorem IsPeriodic.exists_eq_comp {E : Type} [Zero E] {F : (ι → ℝ) → E} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → E, F = fun t ↦ G fun i ↦ t i := by
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm

theorem _root_.Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  have mem_iff (x : ι → ℝ) (n : ι → ℤ) : x - Int.cast ∘ n ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, sub_lt_iff_lt_add']
  have tiling :
      (Measure.sum fun n : ι → ℤ => (volume.restrict cube).map (· + Int.cast ∘ n)) = volume := by
    rw [← withDensity_indicator_one measurable]
    exact sum_map_add_withDensity_of_tsum_eq_one _ (measurable_one.indicator measurable)
      (by simp [Set.indicator_apply, mem_iff])
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans
    (hf.tsum_comp_of_sum_map_eq (fun _ => measurableEmbedding_addRight _) tiling).2

end Integral

theorem coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x

theorem IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := (IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i

end TorusFourier

open Matrix MeasureTheory TorusFourier

namespace Real

variable {ι : Type*} [Fintype ι]

theorem poisson_summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (integrable : Integrable f)
    (majorant : ∀ R, ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R → ‖f fun i ↦ x i + n i‖ ≤ b n) {g : (ι → ℤ) → ℂ}
    (transform : ∀ m : ι → ℤ, ∫ x : ι → ℝ, 𝐞 (-∑ i, m i * x i) * f x = g m)
    (summable : Summable g) (a : ι → ℝ) :
    HasSum (fun m ↦ g m * 𝐞 (∑ i, m i * a i)) (∑' n : ι → ℤ, f fun i ↦ a i + n i) := by
  let F (x : ι → ℝ) := ∑' n : ι → ℤ, f fun i ↦ x i + n i
  have periodic : TorusFourier.IsPeriodic F := fun m x ↦ by
    simpa [F, add_assoc] using (Equiv.addLeft m).tsum_eq fun n ↦ f fun i ↦ x i + n i
  have continuous : Continuous F := continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨b, hb, le⟩ := majorant (‖x‖ + 1)
    have ball : Metric.closedBall 0 (‖x‖ + 1) ∈ nhds x :=
      Metric.closedBall_mem_nhds_of_mem (by simp)
    exact (continuousOn_tsum (fun n ↦ by fun_prop) hb (by simpa using le)).continuousAt ball
  obtain rfl : coeff F = g := funext fun m ↦ by
    have character (x : ι → ℝ) (n : ι → ℤ) :
        (𝐞 (-∑ i, m i * (x i + n i)) : ℂ) = 𝐞 (-∑ i, m i * x i) := isPeriodic_fourierChar m n x
    have twisted : Integrable fun x : ι → ℝ ↦ 𝐞 (-∑ i, m i * x i) * f x :=
      integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1)
        (by simp [Circle.norm_coe])
    rw [← transform, ← integral_cube_tsum_translate twisted]
    simp only [F, coeff, character, tsum_mul_left]
  exact periodic.hasSum_coeff continuous summable a

variable [DecidableEq ι] {M M' : Matrix ι ι ℝ} (dual : M * M'ᵀ = 1)
include dual

theorem integral_fourierChar_mul_standardGaussian (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (standardGaussian (x ᵥ* M) : ℂ) =
      |M.det⁻¹| * standardGaussian (y ᵥ* M') := by
  have pairing (x : ι → ℝ) : ∑ i, y i * x i = ∑ i, (y ᵥ* M') i * (x ᵥ* M) i :=
    calc y ⬝ᵥ x = y ⬝ᵥ (M * M'ᵀ)ᵀ *ᵥ x := by simp [dual]
      _ = y ᵥ* M' ⬝ᵥ x ᵥ* M := by simp [← mulVec_transpose M, dotProduct_mulVec]
  let c (i) : ℂ := -2 * π * .I * (y ᵥ* M') i
  let h (v : ι → ℝ) : ℂ := Complex.exp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (Mᵀ *ᵥ x) := by
        simp [standardGaussian, fourierChar_apply, pairing, h, c, mulVec_transpose,
          ← Complex.exp_add, Finset.mul_sum, add_comm, mul_comm, mul_left_comm, mul_assoc]
    _ = |M.det⁻¹| * Complex.exp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [integral_comp_mulVec (by simpa using det_ne_zero_of_right_inverse dual) (by fun_prop),
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        simp only [standardGaussian, c, mul_pow, ← Finset.mul_sum, Complex.I_sq]
        push_cast
        congr 2
        field

theorem exists_summable_standardGaussian_le (R : ℝ) : ∃ b : (ι → ℤ) → ℝ, Summable b ∧
    ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R → standardGaussian ((fun i ↦ x i + n i) ᵥ* M) ≤ b n := by
  have posDef : (M * Mᴴ).PosDef :=
    .mul_conjTranspose_self M (vecMul_injective_of_isUnit (.of_mul_eq_one _ dual))
  obtain ⟨s, pos, long⟩ : ∃ s > 0, ∀ v : ι → ℝ, s * ∑ i, v i ^ 2 ≤ ∑ i, (v ᵥ* M) i ^ 2 := by
    simpa [← mulVec_mulVec, dotProduct_mulVec _ M, mulVec_transpose, sq] using!
      posDef.exists_pos_mul_dotProduct_self_le
  obtain ⟨b, hb, -, le⟩ := exists_summable_gaussian_translate_le (ι := ι) pos 0 R
  refine ⟨b, hb, fun n x hx ↦ ?_⟩
  calc _ ≤ exp (-(π * s * ∑ i, (x i + n i) ^ 2)) := by
        grw [standardGaussian, neg_mul, ← long, mul_assoc]
    _ ≤ b n := by simpa using le n x hx

theorem summable_standardGaussian (x : ι → ℝ) :
    Summable fun n : ι → ℤ ↦ standardGaussian ((fun i ↦ x i + n i) ᵥ* M) :=
  let ⟨_, hb, le⟩ := exists_summable_standardGaussian_le dual ‖x‖
  hb.of_nonneg_of_le (fun _ ↦ exp_nonneg _) (le · x le_rfl)

theorem exists_hasSum_standardGaussian (a : ι → ℝ) :
    ∃ S R : ℝ, HasSum (fun n : ι → ℤ ↦ standardGaussian ((fun i ↦ a i + n i) ᵥ* M)) S ∧
      HasSum (fun n : ι → ℤ ↦ standardGaussian ((fun i ↦ n i) ᵥ* M')) R ∧
        |(|M.det| * S - 1)| ≤ R - 1 := by
  obtain ⟨S, hS⟩ := summable_standardGaussian dual a
  obtain ⟨R, hR⟩ : Summable fun n : ι → ℤ ↦ standardGaussian ((fun i ↦ n i) ᵥ* M') := by
    simpa using summable_standardGaussian (M' := M) (by simpa using congr($dualᵀ)) 0
  let f (x : ι → ℝ) : ℂ := standardGaussian (x ᵥ* M)
  have det_ne : M.det ≠ 0 := det_ne_zero_of_right_inverse dual
  have transform := integral_fourierChar_mul_standardGaussian dual
  have total : ∫ x, f x = |M.det⁻¹| := by simpa using transform 0
  have poisson := poisson_summation (f := f) (by fun_prop [standardGaussian])
    (integrable := .of_integral_ne_zero (by simp [total, det_ne]))
    (majorant := by simpa [f] using exists_summable_standardGaussian_le dual)
    (transform := fun _ ↦ transform _) (summable := .mul_left _ (mod_cast hR.summable)) a
  let t (m : ι → ℤ) : ℂ := standardGaussian ((fun i ↦ m i) ᵥ* M') * 𝐞 (∑ i, m i * a i)
  have series : HasSum t (|M.det| * S) := by
    simpa [t, f, ← Complex.ofReal_tsum, hS.tsum_eq, ← mul_assoc, det_ne] using
      poisson.mul_left (↑|M.det|)
  have norms : HasSum (‖t ·‖) R := by simpa [t, Circle.norm_coe] using hR
  have rest : ‖|M.det| * S - t 0‖ ≤ R - ‖t 0‖ :=
    (hasSum_ite_sub_hasSum series 0).norm_le_of_bounded (hasSum_ite_sub_hasSum norms 0)
      fun m ↦ by split_ifs <;> simp
  have origin : t 0 = 1 := by simp [t, ← Pi.zero_def]
  rw [origin, norm_one] at rest
  exact ⟨S, R, hS, hR, mod_cast rest⟩

end Real

-- Credit: @m10
-- Adapted from ForMathlib/ClassField/RayClassGroup.lean, ForMathlib/NumberField/Order.lean,
-- ForMathlib/NumberField/Ideal/Count.lean and ForMathlib/Valuation/Discrete/{Basic,Dedekind}.lean
-- in constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.

open Module Function Real nonZeroDivisors IsDedekindDomain Ideal
open scoped nonZeroDivisors WithZero

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}

def ord (x : K) : ℤ := -WithZero.log (v x)

@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]

@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]

@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]

@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, WithZero.log_mul, hx, hy, add_comm]

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = WithZero.exp (-v.ord x) := by
  rw [ord, neg_neg, WithZero.exp_log (v.ne_zero_iff.mpr hx)]

theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ WithZero.exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, WithZero.exp_le_exp, neg_le_neg_iff]

theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, v.apply_eq_exp_neg_ord hx]

theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, WithZero.exp_zero]

theorem ord_pos_iff (hx : x ≠ 0) : 0 < v.ord x ↔ v x < 1 := by
  rw [v.apply_eq_exp_neg_ord hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, WithZero.exp_eq_one, neg_eq_zero]

end Valuation

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

noncomputable def ord (x : K) : ℤ := (v.valuation K).ord x

@[simp] theorem ord_zero : v.ord (0 : K) = 0 := Valuation.ord_zero _

@[simp] theorem ord_one : v.ord (1 : K) = 0 := Valuation.ord_one _

@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := Valuation.ord_neg _ x

@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := Valuation.ord_inv _ x

@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := Valuation.ord_pow _ x n

@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := Valuation.ord_zpow _ x n

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y :=
  Valuation.ord_mul _ hx hy

theorem ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y :=
  Valuation.ord_div _ hx hy

theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx

theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx

theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _

theorem ord_pos_iff {x : K} (hx : x ≠ 0) : 0 < v.ord x ↔ v.valuation K x < 1 :=
  Valuation.ord_pos_iff _ hx

theorem ord_eq_zero_iff {x : K} (hx : x ≠ 0) : v.ord x = 0 ↔ v.valuation K x = 1 :=
  Valuation.ord_eq_zero_iff _ hx

theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)

theorem natCast_le_ord_algebraMap_iff {a : R} (ha : a ≠ 0) {n : ℕ} :
    (n : ℤ) ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ n := by
  rw [v.le_ord_iff (by simpa using ha), valuation_of_algebraMap, intValuation_le_pow_iff_mem]

theorem one_le_ord_algebraMap_iff {a : R} (ha : a ≠ 0) :
    1 ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal := by
  simpa using v.natCast_le_ord_algebraMap_iff (K := K) ha (n := 1)

theorem ord_eq_count {x : K} (hx : x ≠ 0) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [ord, Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]

theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count hx]
  exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (FractionalIdeal.spanSingleton_le_iff_mem.2 hxI)

theorem _root_.FractionalIdeal.mem_iff_forall_count_le_ord
    {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} (hx : x ≠ 0) :
    x ∈ I ↔ ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v I ≤ v.ord x := by
  refine ⟨fun hxI v ↦ v.count_le_ord hxI hx, fun count_le ↦ ?_⟩
  have integral : FractionalIdeal.spanSingleton R⁰ x * I⁻¹ ≤ 1 := by
    refine FractionalIdeal.spanSingleton_mul_le_iff.mpr fun y hyI ↦ ?_
    obtain rfl | hy := eq_or_ne y 0
    · simp
    refine (FractionalIdeal.mem_one_iff _).mpr (mem_integers_of_valuation_le_one K _ fun v ↦ ?_)
    rw [← v.ord_nonneg_iff, v.ord_mul hx hy]
    linarith [count_le v, v.count_le_ord hyI hy, FractionalIdeal.count_inv K v I]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  simpa [inv_mul_cancel_right₀ hI] using mul_le_mul_left integral I

variable (K) in
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩

theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [HasFiniteSupport]
  · simp only [ord_eq_count _ hx]
    exact FractionalIdeal.finite_factors _

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

open NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)

theorem logNorm_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < v.logNorm :=
  Real.log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem ord_natCast_le_of_dvd (v : HeightOneSpectrum (𝓞 K)) {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) := by
  obtain ⟨c, rfl⟩ := hab
  have ha0 : a ≠ 0 := fun ha ↦ hb (by simp [ha])
  have hc0 : c ≠ 0 := fun hc ↦ hb (by simp [hc])
  have ha : (a : K) ≠ 0 := by exact_mod_cast ha0
  have hc : (c : K) ≠ 0 := by exact_mod_cast hc0
  rw [Nat.cast_mul, v.ord_mul ha hc]
  have hnonneg : 0 ≤ v.ord (c : K) := by
    simpa using v.ord_algebraMap_nonneg (K := K) c
  omega

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K

section PrimeAverage

variable {b : HeightOneSpectrum (𝓞 K) → ℝ}

theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]

theorem primeAverage_count {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : I ≠ 0) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  have finite_factors : HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ FractionalIdeal.count K v I :=
    I.finite_factors.subset fun v hv hcount ↦ hv (by simp [show I.count K v = 0 from hcount])
  have norm_eq : (FractionalIdeal.absNorm I : ℝ) = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : ℝ) ^ FractionalIdeal.count K v I := by
    simpa [FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
      FractionalIdeal.coeIdeal_absNorm] using
      map_finprod ((Rat.castHom ℝ).toMonoidWithZeroHom.comp FractionalIdeal.absNorm) finite_factors
  have norm_pos (v : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [norm_eq, log_finprod fun v ↦ zpow_pos (norm_pos v) _]
  simp only [primeAverage, log_zpow, HeightOneSpectrum.logNorm]

end PrimeAverage

open InfinitePlace in
theorem exists_mk0_eq_and_absNorm_le_natAbs_discr (C : ClassGroup (𝓞 K)) :
    ∃ I, ClassGroup.mk0 I = C ∧ Ideal.absNorm I.1 ≤ (discr K).natAbs := by
  obtain ⟨I, hI, norm_le⟩ := exists_ideal_in_class_of_norm_le C
  have two_mul_le := (InfinitePlace.card_add_two_mul_card_eq_rank K).le
  generalize InfinitePlace.nrComplexPlaces K = s at *
  generalize finrank ℚ K = n at *
  have factorial_le : 2 ^ s * n.factorial ≤ n ^ n :=
    calc 2 ^ s * n.factorial = 2 ^ s * (s.factorial * n.descFactorial (n - s)) := by
          rw [← Nat.factorial_mul_descFactorial (n.sub_le s), Nat.sub_sub_self (by omega)]
      _ ≤ (2 * s) ^ s * n ^ (n - s) := by
          grw [Nat.factorial_le_pow, Nat.descFactorial_le_pow, mul_pow, mul_assoc]
      _ ≤ n ^ n := by grw [show 2 * s ≤ n by omega, pow_mul_pow_sub n (by omega)]
  have sqrt_le : Real.sqrt |(discr K : ℝ)| ≤ |(discr K : ℝ)| :=
    Real.sqrt_le_self_iff.2 (.inr (mod_cast Int.one_le_abs (discr_ne_zero K)))
  have pi_le : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])
  refine ⟨I, hI, (Nat.cast_le (α := ℝ)).1 ?_⟩
  calc (Ideal.absNorm I.1 : ℝ) ≤ 2 ^ s * n.factorial / n ^ n * |(discr K : ℝ)| := by
        grw [norm_le, sqrt_le, pi_le, mul_div_assoc, mul_assoc]
    _ ≤ (discr K).natAbs := by
        grw [div_le_one_of_le₀ (mod_cast factorial_le) (by positivity)]
        simp [Nat.cast_natAbs]

open IsDedekindDomain FractionalIdeal in
theorem exists_ord_sub_mem_Icc {n : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n.HasFiniteSupport) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ x ≠ (0 : K), ∀ v,
      v.ord x - n v ∈ Set.Icc 0 (v.ord (m : K)) := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K hn
  obtain ⟨J, class_eq, le⟩ := exists_mk0_eq_and_absNorm_le_natAbs_discr (.mk K (.mk0 I hI))⁻¹
  have hJ := (coeIdeal_ne_zero (K := K)).2 (nonZeroDivisors.coe_ne_zero J)
  have pos := Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨x, eq⟩ : ∃ x, coeIdeal J * I = spanSingleton _ x := by
    rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul] at class_eq
    simpa [← isPrincipal_iff] using ClassGroup.mk_eq_one_iff.1 class_eq
  have ne : x ≠ 0 := fun zero ↦ by simp [zero, hI, hJ] at eq
  refine ⟨_, ⟨pos, le⟩, x, ne, fun v ↦ ?_⟩
  rw [v.ord_eq_count ne, ← eq, count_mul K v hJ hI, count_eq, add_sub_cancel_right]
  exact ⟨count_coe_nonneg K v J.1,
    v.count_le_ord (mem_coeIdeal_of_mem _ J.1.absNorm_mem)
      (RingOfIntegers.coe_ne_zero_iff.mpr (Nat.cast_ne_zero.2 pos.ne'))⟩

abbrev Divisor (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K) →₀ ℤ

namespace Divisor

variable {K : Type*} [Field K] [NumberField K]
variable {I J : Ideal (𝓞 K)}

variable (K) in
noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun v => v.ord_one
  map_add' x y := Finsupp.ext fun v => v.ord_mul x.toMul.ne_zero y.toMul.ne_zero

@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl

theorem principal_eq_zero_iff {x : Kˣ} : principal K (.ofMul x) = 0 ↔
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = x := by
  simp only [Finsupp.ext_iff, principal_apply, Finsupp.zero_apply,
    HeightOneSpectrum.ord_eq_zero_iff _ x.ne_zero]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K) fun v => (hx v).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)⁻¹
      fun v => by simp [hx]
    have mul_eq : a * b = 1 := RingOfIntegers.coe_injective (by simp [ha, hb])
    exact ⟨.mkOfMulEqOne a b mul_eq, Units.ext ha⟩
  · rintro ⟨u, rfl⟩ v
    exact (v.valuation_eq_one_iff_notMem (K := K)).2 (v.asIdeal.notMem_of_isUnit u.isUnit)

noncomputable def ofIdeal (I : Ideal (𝓞 K)) : Divisor K :=
  .ofSupportFinite (fun v => FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.finite_factors _)

theorem ofIdeal_apply (I : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal I v = FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := rfl

theorem ofIdeal_mul (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : ofIdeal (I * J) = ofIdeal I + ofIdeal J := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.count_mul, hI, hJ]

theorem ofIdeal_pow (I : Ideal (𝓞 K)) (n : ℕ) : ofIdeal (I ^ n) = n • ofIdeal I := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]

@[simp] theorem ofIdeal_top : ofIdeal (⊤ : Ideal (𝓞 K)) = 0 := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.count_one]

@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, FractionalIdeal.count_maximal, Finsupp.single_apply]

theorem principal_eq_ofIdeal {x : Kˣ} {a : 𝓞 K} (eq : (x : K) = a) :
    principal K (.ofMul x) = ofIdeal (span {a}) := by
  ext v
  rw [ofIdeal_apply, principal_apply, v.ord_eq_count x.ne_zero, eq,
    FractionalIdeal.coeIdeal_span_singleton]

section Sections

variable {a b : Divisor K} {x y : K} {𝔟 : FractionalIdeal (𝓞 K)⁰ K}

instance : Countable (Divisor K) := by
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ideal.finite_setOfPred_absNorm_eq n).countable
  have := (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).countable
  infer_instance

noncomputable def degree : Divisor K →+ ℝ := Finsupp.liftAddHom fun v => zmultiplesHom _ v.logNorm

theorem degree_eq_log {a : Divisor K} {𝔟 : FractionalIdeal (𝓞 K)⁰ K}
    (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = a v) : degree a =
    Real.log 𝔟.absNorm := by
  have average := primeAverage_count ne
  rw [primeAverage_eq_sum (S := a.support) (by simp [eq]), div_left_inj' (mod_cast finrank_pos.ne')]
    at average
  simp [← average, degree, eq, Finsupp.sum]

theorem degree_ofIdeal (hI : I ≠ ⊥) : degree (ofIdeal I) = Real.log I.absNorm := by
  rw [degree_eq_log (FractionalIdeal.coeIdeal_ne_zero.2 hI) fun _ => rfl]
  simp [FractionalIdeal.coeIdeal_absNorm]

variable (a) in
noncomputable def sections : AddSubgroup K :=
  ⨅ v : HeightOneSpectrum (𝓞 K), (v.valuation K).leAddSubgroup (.exp (a v))

theorem mem_sections :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) :=
  AddSubgroup.mem_iInf

theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    simpa [← neg_le_iff_add_nonneg] using! (v.le_ord_iff x.toMul.ne_zero (n := -a v)).symm

theorem mem_iff_mem_sections (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = -a v) : x ∈ 𝔟 ↔
    x ∈ sections a := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [𝔟.zero_mem]
  · simp [𝔟.mem_iff_forall_count_le_ord ne hx, eq, mem_sections, HeightOneSpectrum.le_ord_iff _ hx]

open FractionalIdeal in
theorem bijOn_ofIdeal : Set.BijOn (ofIdeal (K := K)) {⊥}ᶜ (.Ici 0) := by
  have product := @finprod_heightOneSpectrum_factorization' (𝓞 K) _ K
  refine ⟨fun I _ v => count_coe_nonneg K v I, fun I hI J hJ eq => ?injective,
    fun a effective => ?surjective⟩
  case injective =>
    rw [← coeIdeal_inj (K := K), ← product (coeIdeal_ne_zero.2 hI),
      ← product (coeIdeal_ne_zero.2 hJ)]
    simp only [← ofIdeal_apply, eq]
  case surjective =>
    obtain ⟨𝔟, ne, eq⟩ := exists_count_eq K a.hasFiniteSupport
    have integral : 𝔟 ≤ 1 := by
      rw [← product ne]
      exact finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun v => zpow_le_one₀
        (by simp [pos_iff_ne_zero, v.ne_bot]) coeIdeal_le_one ((effective v).trans_eq (eq v).symm)
    obtain ⟨I, rfl⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, coeIdeal_ne_zero.1 ne, Finsupp.ext eq⟩

end Sections

section Support

variable {T : Set (HeightOneSpectrum (𝓞 K))} {a : Divisor K} {v : HeightOneSpectrum (𝓞 K)}

noncomputable def supportedOn (T : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup (Divisor K) :=
  (Finsupp.supported ℤ ℤ T).toAddSubgroup

theorem mem_supportedOn : a ∈ supportedOn T ↔ ∀ v ∉ T, a v = 0 := Finsupp.mem_supported' ℤ a

theorem single_mem_supportedOn (hv : v ∈ T) (k : ℤ) : Finsupp.single v k ∈ supportedOn T :=
  Finsupp.single_mem_supported ℤ k hv

theorem supportedOn_le_iff {H : AddSubgroup (Divisor K)} :
    supportedOn T ≤ H ↔ ∀ v ∈ T, Finsupp.single v 1 ∈ H := by
  simp [supportedOn, Finsupp.supported_eq_span_single, Submodule.span_int_eq_addSubgroupClosure,
    Set.subset_def]

theorem supportedOn_sup_compl : supportedOn T ⊔ supportedOn Tᶜ = ⊤ := by
  rw [supportedOn, supportedOn, ← Submodule.sup_toAddSubgroup, ← Finsupp.supported_union]
  simp

end Support

open Finset in
theorem card_Icc_ofIdeal_le_absNorm (hI : I ≠ ⊥) :
    Nat.card (Set.Icc 0 (ofIdeal I)) ≤ absNorm I := by
  classical
  set a := ofIdeal I
  have local_le (v) : #(Icc 0 (a v)) ≤ Real.exp (a v • v.logNorm) := by
    obtain ⟨k, eq⟩ := Int.eq_ofNat_of_zero_le (bijOn_ofIdeal.mapsTo hI v)
    have one_lt := HeightOneSpectrum.one_lt_absNorm v
    have le : (k + 1 : ℝ) ≤ absNorm v.asIdeal ^ k := mod_cast Nat.lt_pow_self one_lt
    simpa [a, eq, HeightOneSpectrum.logNorm, Real.exp_nat_mul, Real.exp_log, one_lt.pos] using le
  rw [← Nat.cast_le (α := ℝ)]
  calc _ = ∏ v ∈ a.support, (#(Icc 0 (a v)) : ℝ) := by simp [Finsupp.card_Icc]
    _ ≤ ∏ v ∈ a.support, Real.exp (a v • v.logNorm) := by grw [local_le]
    _ = Real.exp (degree a) := by simp [degree, Finsupp.sum, Real.exp_sum]
    _ = absNorm I := by
      have pos : (0 : ℝ) < Ideal.absNorm I := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
      simp only [a, degree_ofIdeal hI]
      exact Real.exp_log pos

theorem exists_principal_add_mem_Icc (a : Divisor K) : ∃ x,
    principal K x + a ∈ Set.Icc 0 (ofIdeal (span {((discr K).natAbs.factorial : 𝓞 K)})) := by
  have ne := (discr K).natAbs.factorial_ne_zero
  obtain ⟨m, ⟨pos, le⟩, x, x_ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  rw [← principal_eq_ofIdeal (x := .mk0 _ (Nat.cast_ne_zero.2 ne)) (by simp)]
  refine ⟨.ofMul (.mk0 x x_ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  simpa using (order v).2.trans (v.ord_natCast_le_of_dvd ne (Nat.dvd_factorial pos le))

end Divisor

end NumberField

-- Credit: @m11
-- Harness-free m11 body for assembly with the actual m8/m10 modules.
-- Adapted from ForMathlib/LFunction/Hecke/ArakelovClassGroup.lean and the reflection
-- used in ForMathlib/LFunction/Dedekind/Completed.lean in constantterm/gln
-- at 9924a353b78b2920c20fdf585ae0e302d6206451.

open MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real

open NumberField.Divisor

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)

instance : MeasurableSpace (Divisor K) := ⊤

instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)

instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩

variable (K) in
noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)

instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩

variable (K) in
noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod logAbs

variable (K) in
abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range

namespace ArakelovClassGroup

variable (a : Divisor K) (u : InfinitePlace K → ℝ) (D : ArakelovClassGroup K)

noncomputable abbrev mk : ArakelovClassGroup K := QuotientAddGroup.mk (a, u)

noncomputable def logNorm : ArakelovClassGroup K →+ ℝ :=
  QuotientAddGroup.lift _ ((-degree).coprod logVolume.toAddMonoidHom) <| by
    rintro _ ⟨x, rfl⟩
    have finite := degree_eq_log (a := principal K x) (by simp [FractionalIdeal.spanSingleton_eq_zero_iff])
      fun v => (v.ord_eq_count x.toMul.ne_zero).symm
    simp [ArakelovDivisor.principal, finite, logVolume_apply, logAbs, ← prod_eq_abs_norm,
      Real.log_prod, -Rat.cast_abs]

theorem logNorm_mk : logNorm (mk a u) = -degree a + logVolume u := rfl

theorem exists_logNorm_mk_eq (t : ℝ) : ∃ u, logNorm (mk a u) = t :=
  ⟨fun _ => (degree a + t) / finrank ℚ K, by simp [logNorm_mk, logVolume_apply,
    ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩

noncomputable def logCovolume : ℝ := logNorm D + Real.log √|(discr K : ℝ)|

theorem measurable_logCovolume : Measurable (logCovolume (K := K)) :=
  have volume := (logVolume (K := K)).continuous_of_finiteDimensional.measurable
  .add_const (measurable_from_quotient.2 <| measurable_from_prod_countable_right fun a =>
    volume.const_add (-degree a)) _

theorem exists_map_logCovolume_eq_smul {ν : Measure (ArakelovClassGroup K)} [ν.IsAddLeftInvariant]
    {f : ℝ → ℂ} (hf : Continuous f) {x : ℝ} (ne : f x ≠ 0)
    (integrable : Integrable (fun D => f D.logCovolume) ν) :
    ∃ h : NNReal, ν.map logCovolume = h • volume := by
  set μ := ν.map logCovolume
  have : μ.IsAddLeftInvariant := ⟨fun t => by
    obtain ⟨u, rfl⟩ := exists_logNorm_mk_eq (K := K) 0 t
    have shift (D) : logCovolume (mk 0 u + D) = logNorm (mk 0 u) + logCovolume D := by
      simp [logCovolume, add_assoc]
    exact ((measurable_logCovolume.measurePreserving ν).of_semiconj
      (measurePreserving_add_left ν _) shift (by fun_prop)).map_eq⟩
  have pos := norm_pos_iff.2 ne
  have image : Integrable f μ := (integrable_map_measure (by fun_prop) measurable_logCovolume.aemeasurable).2 integrable
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ => measure_lt_top_of_isCompact_of_isAddLeftInvariant
    {t | ‖f x‖ / 2 < ‖f t‖} (isOpen_lt (by fun_prop) (by fun_prop)) ⟨x, half_lt_self pos⟩
    (image.measure_norm_gt_lt_top (half_pos pos)).ne⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩

variable (K) in
noncomputable def canonical : ArakelovClassGroup K := mk (ofIdeal (differentIdeal ℤ (𝓞 K))) 0

@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  have norm_eq : logNorm (canonical K) = -Real.log |(discr K : ℝ)| := by
    simp [canonical, logNorm_mk, degree_ofIdeal differentIdeal_ne_bot, absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, norm_eq, Real.log_sqrt (abs_nonneg _)]
  ring

-- Package the reflection as the measurable involution required by the abstract H1 data.
variable (K) in
noncomputable abbrev canonicalSub : ArakelovClassGroup K ≃ᵐ ArakelovClassGroup K :=
  MeasurableEquiv.subLeft (canonical K)

@[simp] theorem canonicalSub_apply : canonicalSub K D = canonical K - D := rfl

theorem canonicalSub_involutive : Function.Involutive (canonicalSub K) :=
  Equiv.subLeft_involutive (canonical K)

theorem measurePreserving_canonicalSub (ν : Measure (ArakelovClassGroup K))
    [ν.IsAddLeftInvariant] [ν.IsNegInvariant] :
    MeasurePreserving (canonicalSub K) ν ν := by
  change MeasurePreserving (fun D => canonical K - D) ν ν
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_left ν (canonical K)).comp (Measure.measurePreserving_neg ν)

@[simp] theorem logCovolume_canonicalSub_apply :
    (canonicalSub K D).logCovolume = -D.logCovolume :=
  logCovolume_canonical_sub D

end ArakelovClassGroup

end NumberField

-- Credit: @m12
-- Adapted from ForMathlib/LFunction/Hecke/Theta.lean,
-- ForMathlib/Valuation/Discrete/Dedekind.lean, and
-- ForMathlib/ClassField/RayClassGroup.lean in constantterm/gln at
-- 9924a353b78b2920c20fdf585ae0e302d6206451.
-- Pinned Mathlib already provides the basis, determinant, trace-dual, count,
-- and different-ideal lemmas used below; only missing or specialized results
-- are declared here.

open Function Module NumberField Submodule
open scoped Classical nonZeroDivisors


namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem absNorm_differentIdeal_ringOfIntegers :
    Ideal.absNorm (differentIdeal ℤ (𝓞 K)) = (discr K).natAbs := by
  exact absNorm_differentIdeal K (𝓞 K)

theorem log_absNorm_differentIdeal_ringOfIntegers :
    Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 K))) =
      Real.log (discr K).natAbs := by
  rw [absNorm_differentIdeal_ringOfIntegers]

namespace Divisor

theorem degree_ofIdeal_differentIdeal_of
    (ofIdeal : Ideal (𝓞 K) → (IsDedekindDomain.HeightOneSpectrum (𝓞 K) →₀ ℤ))
    (degree : (IsDedekindDomain.HeightOneSpectrum (𝓞 K) →₀ ℤ) → ℝ)
    (hdegree : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      degree (ofIdeal I) = Real.log I.absNorm) :
    degree (ofIdeal (differentIdeal ℤ (𝓞 K))) = Real.log (discr K).natAbs := by
  rw [hdegree _ differentIdeal_ne_bot, absNorm_differentIdeal_ringOfIntegers]

end Divisor

theorem traceDual_span_of_fractionalIdeal_basis
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : (I : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b)) :
    ((FractionalIdeal.dual ℤ ℚ I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ (Set.range b.traceDual) := by
  rw [FractionalIdeal.coe_dual ℤ ℚ hI]
  exact Submodule.traceDual_span_of_basis ℤ (I : Submodule (𝓞 K) K) b hb

namespace ArakelovClassGroup

open FractionalIdeal nonZeroDivisors

theorem exists_basis_discr_eq_absNorm_sq_mul_discr
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (K →+* ℂ) ℚ K,
      (I.val : Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ (Set.range b) ∧
      Algebra.discr ℚ b = I.val.absNorm ^ 2 * discr K := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ I.val :=
    Fintype.equivOfCardEq (by
      simp only [← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank])
  let b := (basisOfFractionalIdeal K I).reindex e.symm
  refine ⟨b.reindex (equivReindex K).symm,
    Submodule.ext fun _ => by
      simpa [b] using (mem_span_basisOfFractionalIdeal K).symm, ?_⟩
  calc
    _ = (integralBasis K).det b ^ 2 * discr K := by
      rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr, Basis.det_apply,
        ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by rw [← sq_abs, det_basisOfFractionalIdeal_eq_absNorm]

end ArakelovClassGroup

end NumberField

-- END OF INTEGRATED DEPENDENCIES; BEGIN M7 THETA MODULE.


open Complex Matrix MeasureTheory Module NumberField.Divisor Submodule
open scoped Classical

namespace NumberField.ArakelovClassGroup

variable {K : Type*} [Field K] [NumberField K] (c : Divisor K → ℂ) (a : Divisor K)
  (u : InfinitePlace K → ℝ) (D : ArakelovClassGroup K)

noncomputable def effectivity (D : ArakelovDivisor K) : ℂ :=
  if 0 ≤ D.1 then c D.1 * radialGaussian D.2 else 0

noncomputable def theta : ArakelovClassGroup K → ℂ :=
  (ArakelovDivisor.principal K).periodize (effectivity c)

theorem effectivity_principal_add (x : Additive Kˣ) :
    effectivity c (ArakelovDivisor.principal K x + (a, u)) =
      if ↑x.toMul ∈ sections a then c (principal K x + a) * radialGaussian (logAbs x + u) else 0 :=
  if_congr coe_mem_sections.symm rfl rfl

open scoped ComplexOrder in
@[simp] theorem coe_norm_theta_one : ‖theta 1 D‖ = theta 1 D := by
  have nonneg (E : ArakelovDivisor K) : 0 ≤ effectivity 1 E :=
    ite_nonneg (by simp [radialGaussian, Real.exp_nonneg, -ofReal_exp]) le_rfl
  obtain ⟨D⟩ := D
  exact norm_of_nonneg' (tsum_nonneg fun _ => nonneg _)

theorem norm_theta_one_mk : ‖theta 1 (mk a u)‖ =
    ∑' x : Additive Kˣ, if ↑x.toMul ∈ sections a then radialGaussian (logAbs x + u) else 0 := by
  rw [← ofReal_inj, coe_norm_theta_one, ofReal_tsum]
  exact tsum_congr (by simp [effectivity_principal_add, apply_ite ofReal])

open FractionalIdeal nonZeroDivisors

theorem exists_basis : ∃ b : Basis (K →+* ℂ) ℚ K,
    (∀ x, x ∈ sections a ↔ x ∈ span ℤ (Set.range b)) ∧
    (∀ x, x ∈ sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - a) ↔
      x ∈ span ℤ (Set.range b.traceDual)) ∧
    |(coordMatrix 1 u b).det| = Real.exp (mk a u).logCovolume := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K (-a).hasFiniteSupport
  obtain ⟨b, span_eq, discr_eq⟩ := exists_basis_discr_eq_absNorm_sq_mul_discr (.mk0 I hI)
  have count_dual (v) : (I.dual ℤ ℚ).count K v = -(ofIdeal (differentIdeal ℤ (𝓞 K)) - a) v := by
    simp [dual_eq_mul_inv ℤ ℚ I, count_mul, count_inv, hI, count_eq, ofIdeal_apply,
      coeIdeal_differentIdeal ℤ ℚ K, add_comm]
  have norm_eq : I.absNorm = Real.exp (-degree a) := by
    rw [← map_neg, degree_eq_log hI count_eq,
      Real.exp_log (mod_cast (absNorm_nonneg _).lt_of_ne' (by simpa))]
  refine ⟨b, fun x => ?_, fun x => ?_, ?_⟩
  · rw [← mem_iff_mem_sections hI count_eq, ← span_eq]
    rfl
  · rw [← mem_iff_mem_sections (dual_ne_zero ℤ ℚ hI) count_dual,
      ← traceDual_span_of_basis ℤ _ b span_eq, Units.val_mk0, ← FractionalIdeal.coe_dual ℤ ℚ hI]
    rfl
  ·
    rw [← sq_eq_sq₀ (abs_nonneg _) (Real.exp_nonneg _), sq_abs, det_coordMatrix_sq, discr_eq]
    simp [norm_eq, logCovolume, logNorm_mk, Real.exp_add, Real.exp_log, discr_ne_zero, abs_mul,
      mul_pow, mul_left_comm, mul_assoc]

theorem poisson_summation_gaussian_coset_le (z : K) : ∃ T : ℝ,
    HasSum (fun x : Additive Kˣ =>
      if x.toMul - z ∈ sections a then radialGaussian (logAbs x + u) else 0) T ∧
    |Real.exp (mk a u).logCovolume * (T + if z ∈ sections a then 1 else 0) - 1| ≤
      ‖theta 1 (canonical K - mk a u)‖ := by
  obtain ⟨b, mem_iff, mem_dual_iff, det_eq⟩ := exists_basis a u
  let M := coordMatrix 1 u b
  let M' := coordMatrix (-1) (-u) b.traceDual
  have dual : M * M'ᵀ = 1 := (coordMatrix_mul_transpose ..).trans <| Matrix.ext fun i j => by
    simp [Basis.trace_mul_traceDual, Matrix.one_apply, apply_ite Rat.cast]
  obtain ⟨S, R, hS, hR, poisson⟩ := Real.exists_hasSum_standardGaussian dual (b.repr z ·)
  have theta_eq : ‖theta 1 (canonical K - mk a u)‖ = R - 1 := by
    rw [canonical, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk, zero_sub, norm_theta_one_mk]
    simpa [mem_dual_iff] using (hasSum_radialGaussian_coset (ε := -1) (-u) (by simp) b.traceDual 0
      (by simpa using hR)).tsum_eq
  simp only [mem_iff]
  exact ⟨_, hasSum_radialGaussian_coset u (by simp) b z hS,
    by rwa [sub_add_cancel, theta_eq, ← det_eq]⟩

theorem norm_theta_canonical_sub :
    ‖theta 1 (canonical K - D)‖ + 1 = Real.exp D.logCovolume * (‖theta 1 D‖ + 1) := by
  have le (D : ArakelovClassGroup K) :
      Real.exp D.logCovolume * (‖theta 1 D‖ + 1) ≤ ‖theta 1 (canonical K - D)‖ + 1 := by
    obtain ⟨⟨a, u⟩, rfl⟩ := QuotientAddGroup.mk_surjective D
    obtain ⟨T, lattice, close⟩ := poisson_summation_gaussian_coset_le a u 0
    have sum_eq : ‖theta 1 (mk a u)‖ = T := by simpa [norm_theta_one_mk] using lattice.tsum_eq
    simpa [sum_eq] using le_of_abs_le close
  refine le_antisymm ?_ (le D)
  simpa [Real.exp_neg, inv_mul_le_iff₀, Real.exp_pos] using le (canonical K - D)

variable {c} in
theorem integral_effectivity_mul_exp {s L : ℂ} (hs : 0 < s.re)
    (series : HasSum (fun a => if 0 ≤ a then c a * Complex.exp (-(s * degree a)) else 0) L) :
    let g (D : ArakelovDivisor K) := effectivity c D * Complex.exp (s * logCovolume (K := K) D)
    Integrable g (ArakelovDivisor.haar K) ∧
      ∫ D, g D ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * L := by
  intro g
  set b := fun a => if 0 ≤ a then c a * Complex.exp (-(s * degree a)) else 0
  let W (u : InfinitePlace K → ℝ) :=
    radialGaussian u * Complex.exp (s * (logVolume u + Real.log √|(discr K : ℝ)|))
  have product : g = fun D => b D.1 * W D.2 := funext fun ⟨a, u⟩ => by
    simp [g, b, W, effectivity, logCovolume, logNorm_mk, mul_add, Complex.exp_add, mul_assoc, mul_left_comm]
  have counting : Integrable b .count := integrable_count_iff.2 series.summable.norm
  have mellin : ∫ u, W u = _ := integral_radialGaussian_mul_exp K hs
  have gamma : Integrable W :=
    .of_integral_ne_zero (by simp [mellin, dedekindGammaFactor_ne_zero_of_re_pos K hs])
  rw [product, integral_prod_mul b W, integral_countable counting, integral_smul_nnreal_measure,
    mellin]
  exact ⟨counting.mul_prod gamma.smul_measure_nnreal,
    by simp [series.tsum_eq, NNReal.smul_def, mul_comm L]⟩

variable (K) in
theorem hecke_integral_formula : ∃ ν : Measure (ArakelovClassGroup K),
    ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧ ∀ {c : Divisor K → ℂ} {s L : ℂ}, 0 < s.re →
      HasSum (fun a => if 0 ≤ a then c a * Complex.exp (-(s * degree a)) else 0) L →
        Integrable (fun D => theta c D * Complex.exp (s * D.logCovolume)) ν ∧
          ∫ D, theta c D * Complex.exp (s * D.logCovolume) ∂ν = dedekindGammaFactor K s * L := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Additive Kˣ) := Units.val_injective.countable
  have measurable (c) : Measurable (effectivity (K := K) c) := by
    refine measurable_from_prod_countable_right fun _ => ?_
    simp only [effectivity, radialGaussian]
    split_ifs <;> fun_prop
  let p := ArakelovDivisor.principal K
  have summable (a u) : Summable fun x => effectivity 1 (p x + (a, u)) := by
    obtain ⟨_, lattice, -⟩ := poisson_summation_gaussian_coset_le a u 0
    simpa [p, effectivity_principal_add, apply_ite ofReal] using summable_ofReal.2 lattice.summable
  have positive (a u) : ∃ x, effectivity 1 (p x + (a, u)) ≠ 0 := by
    obtain ⟨x, effective, -⟩ := exists_principal_add_mem_Icc a
    exact ⟨x, by simp [p, effectivity_principal_add, coe_mem_sections, effective, radialGaussian]⟩
  obtain ⟨ν, add, neg, unfolding⟩ :=
    p.exists_invariant_measure_integral_periodize (ArakelovDivisor.haar K)
      (measurable 1) (fun D => summable D.1 D.2) fun D => positive D.1 D.2
  refine ⟨ν, add, neg, fun {c s L} hs series => ?_⟩
  obtain ⟨integrable, eq⟩ := integral_effectivity_mul_exp hs series
  have measurable_exp (s : ℂ) :
      Measurable (fun D : ArakelovDivisor K =>
        Complex.exp (s * logCovolume (K := K) D)) :=
    ((measurable_logCovolume.comp QuotientAddGroup.measurable_coe).complex_ofReal.const_mul s).cexp
  have unfolded := unfolding _ ((measurable c).fun_mul (measurable_exp s)) integrable
  rwa [eq, p.periodize_mul _ (Complex.exp <| s * logCovolume ·)] at unfolded

end NumberField.ArakelovClassGroup

open Complex Filter IsDedekindDomain Module
open scoped Classical

theorem Finsupp.hasProd_one_sub_of_hasSum {ι : Type*} {c : (ι →₀ ℤ) → ℂ} {L : ℂ}
    (hL : HasSum (fun a => if 0 ≤ a then c a else 0) L) (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) :
    HasProd (fun w => 1 - c (single w 1)) L⁻¹ := by
  let t (w : ι) := c (single w 1)
  let g (T : Finset ι) (a : ι →₀ ℤ) := if 0 ≤ a ∧ ∀ v ∈ T, a v = 0 then c a else 0
  have remove {w T} (hw : w ∉ T) (a) : g (T.cons w hw) a = g T a - t w * g T (a - single w 1) := by
    have multiple_iff : 0 ≤ a - single w 1 ↔ 0 ≤ a ∧ a w ≠ 0 := by
      simp only [sub_nonneg, le_def]
      grind
    by_cases multiple : 0 ≤ a - single w 1
    · have split : c a = t w * c (a - single w 1) := by simp [t, ← map_add _ multiple]
      simp +contextual [g, multiple, multiple_iff.1 multiple, split,
        single_eq_of_ne (ne_of_mem_of_not_mem _ hw)]
    · grind
  have sieve (T) : HasSum (g T) ((∏ v ∈ T, (1 - t v)) * L) := by
    induction T using Finset.cons_induction with
    | empty => simpa [g] using hL
    | cons w T hw ih =>
      rw [Finset.prod_cons, mul_assoc, one_sub_mul, funext (remove hw)]
      exact ih.sub (((Equiv.subRight (single w 1)).hasSum_iff.2 ih).mul_left (t w))
  have limit (a) : ∀ᶠ T in atTop, g T a = if a = 0 then 1 else 0 := by
    filter_upwards [eventually_ge_atTop a.support] with T subset
    have iff : (∀ v ∈ T, a v = 0) ↔ a = 0 := by
      rw [Finsupp.ext_iff]
      grind
    by_cases zero : a = 0 <;> simp [g, iff, zero, map_zero]
  have dominated (T a) : ‖g T a‖ ≤ ‖if 0 ≤ a then c a else 0‖ := by grind [norm_nonneg, norm_zero]
  have sums : Tendsto (fun T => (∏ v ∈ T, (1 - t v)) * L) atTop (nhds 1) := by
    simpa only [(sieve _).tsum_eq, tsum_ite_eq] using tendsto_tsum_of_dominated_convergence
      hL.summable.norm (fun a => tendsto_nhds_of_eventually_eq (limit a)) (.of_forall dominated)
  have ne : L ≠ 0 := fun zero => by simp [zero] at sums
  simpa [HasProd, ne] using sums.mul_const L⁻¹

theorem hasSum_LSeries_sum {α : Type*} {N : α → ℕ} {F : ℕ → Finset α}
    (mem_iff : ∀ {n x}, x ∈ F n ↔ N x = n) (w : α → ℂ) {s : ℂ} (hs : s ≠ 0)
    (summable : LSeriesSummable (fun n => ∑ x ∈ F n, ‖w x‖) s) :
    HasSum (fun x => w x / (N x : ℂ) ^ s) (LSeries (fun n => ∑ x ∈ F n, w x) s) := by
  set u := fun x => w x / (N x : ℂ) ^ s
  have term_eq (n) : LSeries.term (fun n => ∑ x ∈ F n, w x) s n = ∑ x ∈ F n, u x := by
    rw [LSeries.term_of_ne_zero' hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [← mem_iff.1 mem]
  have norm_eq (n) : ‖LSeries.term (fun n => ∑ x ∈ F n, ‖w x‖) s n‖ = ∑ x ∈ F n, ‖u x‖ := by
    rw [LSeries.term_of_ne_zero' hs, norm_div, ← ofReal_sum, Complex.norm_of_nonneg (by positivity),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [norm_div, mem_iff.1 mem]
  have converges : Summable u := .of_norm <|
    (summable_partition (s := (F ·)) (fun _ => norm_nonneg _) (by simp [mem_iff])).2
      ⟨fun n => (F n).summable (‖u ·‖),
        by simpa [norm_eq, Finset.sum_attach _ (‖u ·‖)] using summable.norm⟩
  have fibre (n) : N ⁻¹' {n} = F n := by ext; simp [mem_iff]
  rw [converges.hasSum_iff, ← (converges.hasSum.tsum_fiberwise N).tsum_eq]
  exact tsum_congr fun n => by rw [term_eq, fibre, Finset.tsum_subtype']

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem norm_absNorm_cpow_neg_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos (HeightOneSpectrum.one_lt_absNorm v).pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast HeightOneSpectrum.one_lt_absNorm v)
    (by linarith)

variable (K) in
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  obtain ⟨σ, ne_zero : (σ - 1) * dedekindZeta K σ ≠ 0, -, le⟩ :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  have series : LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
    refine .of_re_le_re (s := σ) le ?_
    by_contra diverges
    exact right_ne_zero_of_mul ne_zero (tsum_eq_zero_of_not_summable diverges)
  let F (n : ℕ) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset
  have card_eq (n) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} = (F n).card :=
    Nat.subtype_card _ fun _ => Set.Finite.mem_toFinset _
  simpa [dedekindZeta, card_eq, cpow_neg] using hasSum_LSeries_sum (F := F)
    (Set.Finite.mem_toFinset _) 1 (ne_zero_of_one_lt_re hs) (by simpa [card_eq] using series)

end NumberField


namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

open Divisor

theorem exp_neg_mul_degree {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : ℂ) :
    exp (-(s * degree (ofIdeal I))) = (Ideal.absNorm I : ℂ) ^ (-s) := by
  have hN : (Ideal.absNorm I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  rw [degree_ofIdeal hI, cpow_def_of_ne_zero hN, Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 1
  simp only [Complex.ofReal_natCast]
  ring

variable (K) in
theorem hasSum_exp_neg_mul_degree_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Divisor K =>
      if 0 ≤ a then exp (-(s * degree a)) else 0) (dedekindZeta K s) := by
  have ideals := (hasSum_subtype_iff_of_support_subset (s := {⊥}ᶜ)
    (by simp [ne_zero_of_one_lt_re hs])).2 (hasSum_dedekindZeta K hs)
  refine hasSum_subtype_iff_indicator (s := Set.Ici 0).1 ((bijOn_ofIdeal.equiv _).hasSum_iff.1 ?_)
  exact ideals.congr_fun fun I => exp_neg_mul_degree I.2 s


end NumberField

-- H1 assembly, adapted from ForMathlib/LFunction/Dedekind/Completed.lean.
set_option maxHeartbeats 1000000 in
theorem proof_H1 : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1.H1 := by
  classical
  intro K _ _
  obtain ⟨ν, hadd, hneg, hecke⟩ := NumberField.ArakelovClassGroup.hecke_integral_formula K
  letI : ν.IsAddLeftInvariant := hadd
  letI : ν.IsNegInvariant := hneg
  let X := NumberField.ArakelovClassGroup.logCovolume (K := K)
  let θ : NumberField.ArakelovClassGroup K → ℝ :=
    fun D => ‖NumberField.ArakelovClassGroup.theta 1 D‖
  let c : NumberField.ArakelovClassGroup K ≃ᵐ NumberField.ArakelovClassGroup K :=
    MeasurableEquiv.subLeft (NumberField.ArakelovClassGroup.canonical K)
  have hX : Measurable X := NumberField.ArakelovClassGroup.measurable_logCovolume
  have hc : MeasurePreserving c ν ν := by
    change MeasurePreserving
      (fun D => NumberField.ArakelovClassGroup.canonical K - D) ν ν
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left ν (NumberField.ArakelovClassGroup.canonical K)).comp
        (Measure.measurePreserving_neg ν)
  have hcc : ∀ D, c (c D) = D := by
    intro D
    change NumberField.ArakelovClassGroup.canonical K -
      (NumberField.ArakelovClassGroup.canonical K - D) = D
    abel
  have hXc : ∀ D, X (c D) = -X D := by
    intro D
    exact NumberField.ArakelovClassGroup.logCovolume_canonical_sub D
  have hθ : ∀ D, 0 ≤ θ D := fun D => norm_nonneg _
  have hreflect : ∀ D, θ (c D) + 1 = Real.exp (X D) * (θ D + 1) := by
    intro D
    exact NumberField.ArakelovClassGroup.norm_theta_canonical_sub D
  have heckeθ {s : ℂ} (hs : 1 < s.re) :
      Integrable (fun D => (θ D : ℂ) * Complex.exp (s * X D)) ν ∧
        (∫ D, (θ D : ℂ) * Complex.exp (s * X D) ∂ν) =
          (Complex.exp (s * Real.log √|(NumberField.discr K : ℝ)|) *
            (Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
              Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)) *
            NumberField.dedekindZeta K s := by
    have series : HasSum (fun a : NumberField.Divisor K =>
        if 0 ≤ a then (1 : NumberField.Divisor K → ℂ) a *
          Complex.exp (-(s * NumberField.Divisor.degree a)) else 0)
        (NumberField.dedekindZeta K s) := by
      simpa using NumberField.hasSum_exp_neg_mul_degree_dedekindZeta K hs
    simpa only [θ, X, NumberField.dedekindGammaFactor,
      NumberField.ArakelovClassGroup.coe_norm_theta_one] using
      hecke (one_pos.trans hs) series
  let P (s : ℂ) (t : ℝ) : ℂ := ((Real.exp (-t) - 1)⁺ : ℝ) * Complex.exp (s * t)
  let T (D : NumberField.ArakelovClassGroup K) : ℝ :=
    min (θ D) (Real.exp (-X D) * θ (c D))
  have T_eq (D : NumberField.ArakelovClassGroup K) :
      T D = θ D - (Real.exp (-X D) - 1)⁺ := by
    have reflected : Real.exp (-X D) * θ (c D) =
        θ D - (Real.exp (-X D) - 1) := by
      rw [eq_sub_of_add_eq (hreflect D), Real.exp_neg]
      field
    change min (θ D) (Real.exp (-X D) * θ (c D)) = _
    rw [reflected, posPart_def, sub_sup, sub_zero, min_comm]
  have nonneg (D : NumberField.ArakelovClassGroup K) : 0 ≤ T D :=
    le_min (hθ D) (mul_nonneg (Real.exp_nonneg _) (hθ _))
  have dominated (s : ℂ) (D : NumberField.ArakelovClassGroup K) :
      ‖P s (X D)‖ ≤ ‖(θ D : ℂ) * Complex.exp (s * X D)‖ := by
    simpa [P, Complex.norm_exp, Real.exp_pos, abs_of_nonneg, T_eq, hθ] using nonneg D
  have polar {s : ℂ} (hs : 1 < s.re) : Integrable (fun D => P s (X D)) ν :=
    (heckeθ hs).1.mono (by
      have hP : Measurable (P s) := by
        unfold P
        fun_prop
      exact (hP.comp hX).aestronglyMeasurable) (.of_forall (dominated s))
  obtain ⟨h, law : ν.map X = h • MeasureTheory.volume⟩ :=
    NumberField.ArakelovClassGroup.exists_map_logCovolume_eq_smul
      (f := P 2) (by fun_prop) (x := -1)
      (by simp [P, sub_eq_zero, -Complex.ofReal_sub]) (polar (by norm_num))
  exact ⟨NumberField.ArakelovClassGroup K, inferInstance, ν, θ, X, c, h,
    hX, hc, hcc, hXc, hθ, hreflect, law, fun _ hs => heckeθ hs⟩

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H1 :=
  OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H1_R1.main proof_H1 proof_H2 proof_H3 proof_H4
