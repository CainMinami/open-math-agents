import OMAStatements.S_mo_187168
import Mathlib

-- Credit: @DanielZagaynov (#117414), original Lean proof. Statement by @huddster2000.
-- Source: https://mathoverflow.net/questions/187168
-- Related construction for a real Arens algebra in K. Schmüdgen,
-- https://arxiv.org/abs/1712.06360, Example 7.

noncomputable section

open MeasureTheory

namespace OMA

abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

-- On a finite measure space the integer exponents suffice for the Arens
-- algebra. Holder with exponents 2n and 2n gives closure under products.
def B : StarSubalgebra ℂ (ℝ → ℂ) where
  carrier := {f | ∀ n : ℕ, MemLp f n μ}
  mul_mem' hf hg n := by
    have : ENNReal.HolderTriple ↑(2 * n : ℕ) ↑(2 * n : ℕ) ↑n :=
      ⟨by simp [ENNReal.mul_inv, ← add_mul, ENNReal.inv_two_add_inv_two]⟩
    exact (hg (2 * n)).mul (hf (2 * n))
  one_mem' _ := memLp_const 1
  add_mem' hf hg n := (hf n).add (hg n)
  zero_mem' _ := memLp_const 0
  algebraMap_mem' c _ := memLp_const c
  star_mem' hf n := (hf n).star

-- The ideal of functions vanishing almost everywhere.
def I : Ideal B :=
  RingHom.ker ((Filter.Germ.coeRingHom (ae μ)).comp B.toSubalgebra.val.toRingHom)

abbrev A := B ⧸ I

instance : Star A :=
  ⟨Ideal.quotientMap I (starRingEnd B) fun _ h =>
    Filter.Germ.coe_eq.2 <| (Filter.Germ.coe_eq.1 h).mono fun _ h => star_eq_zero.2 h⟩

instance : StarRing A where
  star_involutive := Quot.ind fun b => congrArg _ (star_star b)
  star_mul := Quot.ind fun a => Quot.ind fun b => congrArg _ (star_mul a b)
  star_add := Quot.ind fun a => Quot.ind fun b => congrArg _ (star_add a b)

instance : StarModule ℂ A := ⟨fun r => Quot.ind fun b => congrArg _ (star_smul r b)⟩

lemma intB (b : B) : Integrable b.1 μ := (b.2 1).integrable Nat.cast_one.ge

-- The state: integration against Lebesgue measure on the unit interval.
def τ : A →ₗ[ℂ] ℂ where
  toFun := Quotient.lift (fun b : B => ∫ ω, b.1 ω ∂μ) fun _ _ h =>
    integral_congr_ae <| (Filter.Germ.coe_eq.1 <| (Submodule.quotientRel_def I).1 h).mono
      fun _ => sub_eq_zero.1
  map_add' := Quot.ind fun a => Quot.ind fun b => integral_add (intB a) (intB b)
  map_smul' r := Quot.ind fun _ => integral_const_mul r _

lemma inner_self (b : B) : τ (star (Ideal.Quotient.mk I b) * Ideal.Quotient.mk I b)
    = ((∫ ω, ‖b.1 ω‖ ^ 2 ∂μ : ℝ) : ℂ) :=
  (integral_congr_ae <| .of_forall fun _ => (Complex.conj_mul' _).trans (by norm_cast)).trans
    integral_complex_ofReal

lemma τ_star : ∀ a : A, τ (star a) = star (τ a) := Quot.ind fun _ => integral_conj

abbrev coreA : InnerProductSpace.Core ℂ A where
  inner x y := τ (star x * y)
  conj_inner_symm _ _ := (τ_star _).symm.trans (by rw [star_mul, star_star])
  re_inner_nonneg := Quot.ind fun b =>
    (integral_nonneg fun _ => sq_nonneg _).trans_eq (congrArg Complex.re (inner_self b)).symm
  add_left _ _ _ := (congrArg τ (by rw [star_add, add_mul])).trans (map_add τ _ _)
  smul_left _ _ _ := (congrArg τ (by rw [star_smul, smul_mul_assoc]; rfl)).trans (map_smul τ _ _)
  definite := Quot.ind fun b h => Ideal.Quotient.eq_zero_iff_mem.2 <| Filter.Germ.coe_eq.2 <|
    ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (b.2 2).integrable_norm_pow').1 <|
      Complex.ofReal_eq_zero.1 <| (inner_self b).symm.trans h).mono fun _ h => norm_eq_zero.1 (sq_eq_zero_iff.1 h)

theorem noChar (φ : A →⋆ₙₐ[ℂ] ℂ) (hφ : φ ≠ 0) : False := by
  have h1 : φ 1 = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1
      (by rw [IsIdempotentElem, ← map_mul, one_mul])).resolve_left fun h =>
    hφ <| DFunLike.ext _ _ fun a => by rw [← mul_one a, map_mul, h, mul_zero]; rfl
  let xB : B := ⟨fun ω : ℝ => (ω : ℂ), fun _ => .of_bound (by fun_prop) 1 <|
    (ae_restrict_mem measurableSet_Icc).mono fun _ h => by simpa [abs_of_nonneg h.1] using h.2⟩
  obtain ⟨t, hxt⟩ : ∃ t : ℝ, φ (Ideal.Quotient.mk I xB) = t := Complex.conj_eq_iff_real.1 <|
    (map_star φ _).symm.trans <| congrArg (fun b => φ (Ideal.Quotient.mk I b))
      (Subtype.ext <| funext Complex.conj_ofReal : star xB = xB)
  -- The logarithm has exponential moments on both sides, so it is in every Lᵖ.
  let gB : B := ⟨fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ), fun n => by
    refine (ProbabilityTheory.memLp_of_mem_interior_integrableExpSet (μ := μ)
      (X := fun ω => -Real.log |ω - t|)
      (mem_interior.2 ⟨Set.Ioo (-1) 1, fun s hs => ?_, isOpen_Ioo, by simp⟩) n).ofReal
    have h := locallyIntegrable_of_norm_le_rpow (f := fun x : ℝ => |x| ^ (-s)) (C := 1)
      (μ := volume) (α := s) (by simp) (by simpa using hs.2)
      (.of_forall fun x => by simp [Real.abs_rpow_of_nonneg])
      (Measurable.aestronglyMeasurable (by fun_prop))
    have := (h.integrableOn_isCompact
      (isCompact_uIcc (a := -t) (b := 1 - t))).intervalIntegrable.comp_sub_right t
    rw [neg_add_cancel, sub_add_cancel,
      intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
    refine this.congr <| ae_restrict_of_ae <|
      ((Set.countable_singleton t).ae_notMem volume).mono fun ω h => ?_
    simp [Real.rpow_def_of_pos (abs_pos.2 <| sub_ne_zero.2 h), mul_comm]⟩
  -- Both g - z and x - t vanish under the character, yet the combination below
  -- has real part at least one off t, hence is invertible.
  let z := φ (Ideal.Quotient.mk I gB)
  let y : B := xB - (t : ℂ) • 1
  let F : B := gB - z • 1 + (Real.exp (2 * z.re + 1) : ℂ) • (y * y)
  have hF : ∀ᵐ ω ∂μ, 1 ≤ ‖F.1 ω‖ := by
    refine ae_restrict_of_ae <| ((Set.countable_singleton t).ae_notMem volume).mono fun ω h => ?_
    have hp := pow_pos (abs_pos.2 <| sub_ne_zero.2 h) 2
    have hl := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (2 * z.re + 1)) hp)
    rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
    have hr : (F.1 ω).re = -Real.log |ω - t| - z.re + Real.exp (2 * z.re + 1) * |ω - t| ^ 2 := by
      simp [F, y, gB, xB, sq, -Complex.ofReal_exp]
    refine le_trans ?_ (Complex.re_le_norm _)
    linarith [mul_pos (Real.exp_pos (2 * z.re + 1)) hp]
  -- A measurable reciprocal bounded by one belongs to every finite Lᵖ.
  have hc : F.1⁻¹ ∈ B := fun _ => .of_bound (F.2 1).1.inv₀ 1 <| hF.mono fun _ h => by
    simpa using inv_le_one_of_one_le₀ h
  have h0 : φ (Ideal.Quotient.mk I F) = 0 := by
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ]
    simp only [F, y, map_add, map_sub, map_smul, map_mul, map_one]
    simp [h1, hxt, z, Ideal.Quotient.mkₐ_eq_mk]
  have hinv : Ideal.Quotient.mk I F * Ideal.Quotient.mk I ⟨_, hc⟩ = 1 :=
    Ideal.Quotient.eq.2 <| Filter.Germ.coe_eq.2 <| hF.mono fun _ h =>
      sub_eq_zero.2 <| mul_inv_cancel₀ <| norm_pos_iff.1 <| one_pos.trans_le h
  simpa [h0, h1] using congrArg φ hinv

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187168.main) := by
  intro h
  let := InnerProductSpace.Core.toNormedAddCommGroup (cd := OMA.coreA)
  let := InnerProductSpace.ofCore OMA.coreA.toCore
  obtain ⟨φ, hφ⟩ := h OMA.A OMA.A (Algebra.lmul ℂ OMA.A).toNonUnitalAlgHom
    (fun h0 => by
      have h1 : ∫ _, (1 : ℂ) * 1 ∂OMA.μ = ∫ _, (0 : ℂ) ∂OMA.μ :=
        congrArg (fun p => OMA.τ (p 1 1)) h0
      simp at h1)
    fun a v w => congrArg OMA.τ <|
      show star (a * v) * w = star v * (star a * w) by rw [star_mul, mul_assoc]
  exact OMA.noChar φ hφ

end
