import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6db3bae771d5b7c393f1a530029ecf0a4c0b212/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H3.lean

/-!
# Finite generation for weight-one coefficients

The period pairing of a weight-two cusp form with a finite generating
set of its congruence subgroup is injective. Hecke correspondences at
every prime take integral sums of periods. By extending the first
Fourier coefficient to the period coordinates and inducting on the
index we obtain finite generation for arbitrary weight-two forms.
Multiplication by a theta series of constant coefficient one and
triangular recursion transfer the result to weight one.
-/

namespace WeightTwoPeriods

/-- The Hecke relations put every coefficient in the image of a finite product of
the integral period span. The induction applies to all vectors with periods in that span. -/
theorem span_of_periods {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (N : ℕ) (j : V →ₗ[ℂ] (ι → ℂ)) (hj : Function.Injective j)
    (a : ℕ → V → ℂ) (az : ∀ f, a 0 f = 0)
    (l : V →ₗ[ℂ] ℂ) (hl : ∀ f, a 1 f = l f)
    (step : ∀ p : ℕ, p.Prime → ∀ f : V, ∃ g : V,
      (∀ i, j g i ∈ Submodule.span ℤ (Set.range (j f))) ∧
      ∀ n : ℕ, 0 < n → a n g = a (p * n) f +
        (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n / p) f else 0))
    (f : V) : (Submodule.span ℤ (Set.range (fun n => a n f))).FG := by
  let S : Submodule ℤ ℂ := Submodule.span ℤ (Set.range (j f))
  let P : Submodule ℤ (ι → ℂ) :=
    Submodule.pi (φ := fun _ : ι => ℂ) Set.univ (fun _ => S)
  let L : (ι → ℂ) →ₗ[ℤ] ℂ := (l.comp j.leftInverse).restrictScalars ℤ
  let T : Submodule ℤ ℂ := P.map L
  have hS : S.FG := Submodule.fg_span (Set.finite_range (j f))
  have hP : P.FG :=
    Submodule.fg_pi (M := fun _ : ι => ℂ) (p := fun _ => S) (fun _ => hS)
  have hT : T.FG := hP.map L
  have hcoeff : ∀ n : ℕ, ∀ v : V, (∀ i, j v i ∈ S) → a n v ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hn : n = 0
      · rw [hn, az]
        exact T.zero_mem
      by_cases hn1 : n = 1
      · rw [hn1, hl]
        have hvP : j v ∈ P := fun i _ => hv i
        refine Submodule.mem_map.mpr ⟨j v, hvP, ?_⟩
        change l (j.leftInverse (j v)) = l v
        rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      let m := n / p
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hnpos hpn) hp.pos
      have hmn : m < n := Nat.div_lt_self hnpos hp.one_lt
      have hpm : p * m = n := Nat.mul_div_cancel' hpn
      obtain ⟨g, hg, he⟩ := step p hp v
      have hsv : Submodule.span ℤ (Set.range (j v)) ≤ S := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact hv i
      have hs := ih m hmn g (fun i => hsv (hg i))
      rw [he m hmpos, hpm] at hs
      have hc : (if p ∣ N then 0 else if p ∣ m then (p : ℂ) * a (m / p) v else 0) ∈ T := by
        split_ifs
        · exact T.zero_mem
        · have hlt : m / p < n := (Nat.div_le_self m p).trans_lt hmn
          simpa only [zsmul_eq_mul, Int.cast_natCast] using
            T.smul_mem (p : ℤ) (ih (m / p) hlt v hv)
        · exact T.zero_mem
      simpa only [add_sub_cancel_right] using T.sub_mem hs hc
  apply hT.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact hcoeff n f (fun i => Submodule.subset_span ⟨i, rfl⟩)

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable {p N : ℕ} [NeZero p]

def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x*d - (a+x*c)*y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod N) = 0
      simp [hc]
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a,c,d,x,y] <;>
      first | ring1 | linear_combination ht'

lemma invariant (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc


open Function.Periodic

lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m)^i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

lemma coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p*n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

end HasseWeilUp
end
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm Topology Pointwise
open Matrix UpperHalfPlane CongruenceSubgroup Filter Function SpecialLinearGroup
open ConjAct Metric

namespace HassePrimitive

noncomputable abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem discPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      IsZeroAtImInfty F := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hp : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  let g := cuspFunction h f
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := fun _ hz =>
    (ModularFormClass.differentiableAt_cuspFunction f hh hp (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne')
  have hdiff : DifferentiableOn ℂ (fun q => dslope g 0 q / c) (Metric.ball 0 1) :=
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hg).div_const _
  obtain ⟨P, hP, hP'⟩ := hdiff.isExactOn_ball.with_val_at 0 0
  let F := fun z : ℍ => P (Periodic.qParam h z)
  refine ⟨F, ?_, ?_⟩
  · intro z
    have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa [Periodic.qParam, c] using! (((hasDerivAt_id' (z : ℂ)).const_mul
        (2 * Real.pi * Complex.I)).div_const (h : ℂ)).cexp
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one hh z.im_pos)
    have hd := (hP' _ hm).comp (z : ℂ) hq
    have ha : Periodic.qParam h z * dslope g 0 (Periodic.qParam h z) = f z := by
      have h0 : g 0 = 0 := CuspFormClass.cuspFunction_apply_zero f hh hp
      simpa only [sub_zero, smul_eq_mul, h0,
        show g (Periodic.qParam h z) = f z from SlashInvariantFormClass.eq_cuspFunction f z hp hh.ne']
        using sub_smul_dslope g 0 (Periodic.qParam h z)
    rw [show dslope g 0 (Periodic.qParam h z) / c * (Periodic.qParam h z * c) =
      f z by field_simp; rwa [mul_comm]] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    exact congrArg (P ∘ Periodic.qParam h) hw
  · have hct := (hP' 0 (Metric.mem_ball_self one_pos)).continuousAt
    have ht := hct.tendsto.comp (qParam_tendsto_atImInfty hh)
    rw [hP] at ht
    exact ht

private theorem boundedOfPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) :
    IsBoundedAtImInfty F := by
  obtain ⟨P, dP, hP⟩ := discPrimitive f
  have hp := (UpperHalfPlane.mdifferentiable_iff (f := P)).mp (fun z => mdifferentiableAt_iff.mpr (dP z).differentiableAt)
  have hf := (UpperHalfPlane.mdifferentiable_iff (f := F)).mp (fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt)
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hf hp
    (fun _ hz => (dF ⟨_, hz⟩).deriv.trans (dP ⟨_, hz⟩).deriv.symm)
  have heq : F = P + Function.const ℍ a := by
    funext z
    simpa using ha (show 0 < (z : ℂ).im from z.im_pos)
  rw [heq]
  exact BoundedAtFilter.add hP.isBoundedAtImInfty (const_boundedAtFilter _ _)

private theorem boundedSlash {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty (F ∣[(0 : ℤ)] g) := by
  have : ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  refine boundedOfPrimitive (CuspForm.translate f g) _ fun z => ?_
  let B : GL (Fin 2) ℝ := g
  have hdet : B.val.det = 1 := by exact (g.map (Int.castRingHom ℝ)).property
  have hd := (hasStrictDerivAt_smul (g := B) (by rw [hdet]; norm_num) z).hasDerivAt
  have aux : HasDerivAt (F ∘ ofComplex) (f (B • z)) (↑(B • ofComplex (z : ℂ)) : ℂ) := by
    simpa using dF (B • z)
  have hs := aux.comp (z : ℂ) hd
  simp only [CuspForm.coe_translate, ModularForm.SL_slash_def]
  rw [hdet] at hs
  simpa [Function.comp_def, B, div_eq_mul_inv] using! hs

theorem primitive {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (hf : (f : ℍ → ℂ) ≠ 0) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) := by
  obtain ⟨F, dF, _⟩ := discPrimitive f
  refine ⟨F, dF, fun hinv => hf ?_⟩
  let m : ModularForm (G N) 0 := {
    toFun := F
    holo' := fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt
    slash_action_eq' := by
      intro B hB
      obtain ⟨g, hg, rfl⟩ := hB
      change F ∣[(0 : ℤ)] g = F
      funext z
      simpa [ModularForm.SL_slash_apply] using! hinv (mapGL ℝ g) ⟨g, hg, rfl⟩ z
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun g _ => boundedSlash f F dF g }
  obtain ⟨a, ha⟩ := ModularForm.eq_const_of_weight_zero m
  change F = Function.const ℍ a at ha
  funext z
  have h := dF z
  rw [ha] at h
  exact h.unique (hasDerivAt_const (z : ℂ) a)

end HassePrimitive
end

section
/- The good-prime Hecke representatives are permuted under the right action of Γ₀(N). -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) = slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) := by
          exact (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p*b; t, d], by
        simp [Matrix.det_fin_two]
        linear_combination hd + b * ht⟩
      have hB : B ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mpr tn
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x*c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b+x*d; c, p*d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,a,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,b,c,d,x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d-c*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p*a, b-a*y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y,d,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,c,y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b+x*d - (a+x*c)*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x,y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
        simp [Matrix.det_fin_two]
        linear_combination hd + c * ht⟩
      have hB : B ∈ Gamma0 N := by
        rw [Gamma0_mem]
        change (((p : ℤ) * c : ℤ) : ZMod N) = 0
        simp [hc]
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,y,a,b,c,d] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,c,d,x,y] <;> first | ring1 | linear_combination ht'

end GoodCosets
end
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PeriodLattice

variable {N p : ℕ}

def A (B : Gamma0 N) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ B.val

lemma A_mem (B : Gamma0 N) : A B ∈ G N := ⟨B, B.property, rfl⟩

lemma diff_eq (u : ℍ → ℂ) (hu : ∀ z : ℍ, HasDerivAt (u ∘ ofComplex) 0 (z : ℂ))
    (z w : ℍ) : u z = u w := by
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (f := u ∘ ofComplex)
    (fun x hx => (hu ⟨x,hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (hu ⟨x,hx⟩).deriv) z.im_pos w.im_pos
  simpa using h

lemma translate_deriv {f F : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (B : GL (Fin 2) ℝ) (hB : 0 < B.det.val) (z : ℍ) :
    HasDerivAt (fun x : ℂ => F (B • ofComplex x)) ((f ∣[(2 : ℤ)] B) z) (z : ℂ) := by
  have h : HasDerivAt (F ∘ ofComplex) (f (B • z))
      ((B • ofComplex z : ℍ) : ℂ) := by simpa using hF (B • z)
  have ht := h.comp (z : ℂ) (hasStrictDerivAt_smul (g := B) hB z).hasDerivAt
  have eq : (f ∣[(2 : ℤ)] B) z = f (B • z) * (B.val.det / denom B z ^ 2) := by
    have de : B.val.det = B.det.val := rfl
    rw [ModularForm.slash_def, de, abs_of_pos hB]; simp [UpperHalfPlane.σ, show 0 < B.val.det from hB, div_eq_mul_inv, mul_assoc]
  rw [eq]
  simpa only [Function.comp_def, ofComplex_apply] using ht

def v {N : ℕ} (F : ℍ → ℂ) (z₀ : ℍ) (B : Gamma0 N) : ℂ :=
  F (A B • z₀) - F z₀

lemma v_eq {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) (B : Gamma0 N) (z : ℍ) :
    F (A B • z) - F z = v F z₀ B := by
  apply diff_eq (fun w => F (A B • w) - F w) _ z z₀
  intro w
  have hd : 0 < (A B).det.val := by
    change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ B.val).det.val
    simp
  have h := (translate_deriv (f := ⇑f) hF (A B) hd w).sub (hF w)
  rw [SlashInvariantFormClass.slash_action_eq f _ (A_mem B), sub_self] at h
  exact h


/-- Taking a primitive is unique up to a constant, so the period depends linearly on
the form even though the choice of primitive need not be linear. -/
lemma pick {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ((∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) → f = 0) := by
  by_cases h : (f : ℍ → ℂ) = 0
  · have hf : f = 0 := by ext z; exact congrFun h z
    refine ⟨fun _ => 0, ?_, fun _ => hf⟩
    intro z
    rw [hf]
    exact hasDerivAt_const (z : ℂ) (0 : ℂ)
  obtain ⟨F, hF, hne⟩ := HassePrimitive.primitive f h
  exact ⟨F, hF, fun hi => (hne hi).elim⟩

variable [NeZero N]

def integrate (f : CuspForm (G N) 2) : ℍ → ℂ := (pick f).choose

lemma d_int (f : CuspForm (G N) 2) (z : ℍ) :
    HasDerivAt (integrate f ∘ ofComplex) (f z) (z : ℂ) :=
  (pick f).choose_spec.1 z

def pairing (z₀ : ℍ) (S : Finset (Gamma0 N)) :
    CuspForm (G N) 2 →ₗ[ℂ] (↥S → ℂ) where
  toFun f B := v (integrate f) z₀ B.val
  map_add' f g := by
    funext B
    have h := diff_eq (fun w => integrate (f+g) w - (integrate f w + integrate g w))
      (fun z => by
        have e := (d_int (f+g) z).sub ((d_int f z).add (d_int g z))
        rw [show (f+g) z = f z + g z by rfl, sub_self] at e
        exact e) (A B.val • z₀) z₀
    change v (integrate (f+g)) z₀ B.val = v (integrate f) z₀ B.val + v (integrate g) z₀ B.val
    unfold v
    linear_combination h
  map_smul' c f := by
    funext B
    have h := diff_eq (fun w => integrate (c • f) w - c * integrate f w)
      (fun z => by
        have e := (d_int (c • f) z).sub ((d_int f z).const_mul c)
        rw [show (c • f) z = c * f z by rfl, sub_self] at e
        exact e) (A B.val • z₀) z₀
    change v (integrate (c • f)) z₀ B.val = c * v (integrate f) z₀ B.val
    unfold v
    linear_combination h

lemma generators (z₀ : ℍ) (S : Finset (Gamma0 N))
    (hS : Subgroup.closure (S : Set (Gamma0 N)) = ⊤)
    (f : CuspForm (G N) 2) (B : Gamma0 N) :
    v (integrate f) z₀ B ∈ Submodule.span ℤ (Set.range (pairing z₀ S f)) := by
  let F := integrate f
  have mul (B C : Gamma0 N) : v F z₀ (B*C) = v F z₀ B + v F z₀ C := by
    rw [← v_eq (d_int f) z₀ B (A C • z₀)]
    have h : A (B*C) = A B * A C := by simp [A]
    unfold v
    rw [h, mul_smul]
    abel
  have one : v F z₀ (1 : Gamma0 N) = 0 := by simp [v,A]
  let U := Submodule.span ℤ (Set.range (pairing z₀ S f))
  have hb : B ∈ Subgroup.closure (S : Set (Gamma0 N)) := by rw [hS]; exact Subgroup.mem_top _
  change v F z₀ B ∈ U
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  | one => rw [one]; exact U.zero_mem
  | mul x y _ _ hx hy => rw [mul]; exact U.add_mem hx hy
  | inv x _ hx =>
    have h := mul x⁻¹ x
    rw [inv_mul_cancel, one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact U.neg_mem hx

lemma pairing_injective (z₀ : ℍ) (S : Finset (Gamma0 N))
    (hS : Subgroup.closure (S : Set (Gamma0 N)) = ⊤) :
    Function.Injective (pairing z₀ S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f h
  apply (pick f).choose_spec.2
  rintro _ ⟨B, hB, rfl⟩ z
  apply sub_eq_zero.mp
  change integrate f (A (⟨B,hB⟩ : Gamma0 N) • z) - integrate f z = 0
  rw [v_eq (d_int f) z₀]
  have hsub : Submodule.span ℤ (Set.range (pairing z₀ S f)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [h]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot (R := ℤ)).mp (hsub (generators z₀ S hS f ⟨B,hB⟩))

lemma preserve (z₀ : ℍ) (S : Finset (Gamma0 N))
    (hS : Subgroup.closure (S : Set (Gamma0 N)) = ⊤)
    (f g : CuspForm (G N) 2) {ι : Type} [Fintype ι] (d : ι → GL (Fin 2) ℝ)
    (hd : ∀ i, 0 < (d i).det.val)
    (hp : ∀ B : Gamma0 N, ∃ e : ι → ι, Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G N, d i * A B = C * d (e i))
    (he : ∀ z : ℍ, (∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) z) = g z) :
    ∀ B, pairing z₀ S g B ∈ Submodule.span ℤ (Set.range (pairing z₀ S f)) := by
  intro B
  let F := integrate f
  have h : (∑ i, F (d i • A B.val • z₀)) - integrate g (A B.val • z₀) =
      (∑ i, F (d i • z₀)) - integrate g z₀ := by
    apply diff_eq (fun w => (∑ i, F (d i • w)) - integrate g w) _ (A B.val • z₀) z₀
    intro w
    have e := (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i x => F (d i • ofComplex x))
      (A' := fun i => ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) w)
      (fun i _ => translate_deriv (f := ⇑f) (d_int f) _ (hd i) w)).sub (d_int g w)
    rw [he,sub_self] at e
    exact e
  obtain ⟨e, bij, rel⟩ := hp B.val
  have re : (∑ i, F (d (e i) • z₀)) = ∑ i, F (d i • z₀) :=
    Equiv.sum_comp (Equiv.ofBijective e bij) (fun j => F (d j • z₀))
  have eq : pairing z₀ S g B = ∑ i, (F (d i • A B.val • z₀) - F (d (e i) • z₀)) := by
    change v (integrate g) z₀ B.val = _
    rw [Finset.sum_sub_distrib, re, v]
    linear_combination -h
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨_,⟨C,hC,rfl⟩,r⟩ := rel i
  rw [← mul_smul, r, mul_smul]
  change integrate f (A (⟨C,hC⟩ : Gamma0 N) • d (e i) • z₀) - _ ∈ _
  rw [v_eq (d_int f) z₀]
  exact generators z₀ S hS f _

end PeriodLattice
end
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets Function.Periodic
noncomputable section
namespace PeriodLattice
variable {p N : ℕ} [NeZero N] [NeZero p]

lemma detE : 0 < (E p).det.val := by
  change 0 < (E p).val.det
  simp [matrixE, Matrix.det_fin_two, NeZero.pos p]

lemma actE (z : ℍ) : ((E p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  rw [coe_smul_of_det_pos (detE (p:=p))]
  simp [num, denom, matrixE]

lemma slashE (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] E p) z = p * f (E p • z) := by
  have det : (E p).det.val = p := by
    change (E p).val.det = _
    simp [matrixE, Matrix.det_fin_two]
  rw [ModularForm.slash_def]
  simp [UpperHalfPlane.σ, denom, matrixE, det, NeZero.pos p, mul_comm]

lemma q_pow_E (z : ℍ) : qParam 1 ((E p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
  simp only [qParam, actE, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma hasSumD (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff (p*n) * qParam 1 z ^ n)
      (∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  simp only [slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow] using S'

lemma hasSumE (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p)
      else 0) * qParam 1 z ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  rw [slashE]
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
      pow_mul, q_pow_E, mul_assoc] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (E p • z)).mul_left (p : ℂ)
  · intro m hm
    have h : ¬ p ∣ m := fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h]


-- The extra diagonal representative is rational and therefore preserves cusps.
private lemma good_sum_zero (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2 : ℤ)] Dext i) 2 := by
  have hE : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) 2 := by
    let M : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
      (by simp [Matrix.det_fin_two, NeZero.ne p])
    have hM : GeneralLinearGroup.map (Rat.castHom ℝ) M = E p := by
      apply GeneralLinearGroup.ext
      intro a b
      rw [GeneralLinearGroup.map_apply, matrixE]
      change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
      fin_cases a <;> fin_cases b <;> simp
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    rw [← hM]
    exact ⟨M • x, OnePoint.map_smul (Rat.castHom ℝ) M x⟩
  rw [Fintype.sum_option]
  exact hE.add (HasseWeilUp.zero (p := p) f hc)

lemma good_form (f : CuspForm (G N) 2) (hp : p.Prime) (h : ¬ p ∣ N) :
    ∃ g : CuspForm (G N) 2,
      (∀ z : ℍ, (∑ i : Option (Fin p), ((f : ℍ → ℂ) ∣[(2 : ℤ)] Dext i) z) = g z) ∧
      ∀ n : ℕ, (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p*n) +
        (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) := by
  let g : CuspForm (G N) 2 := {
    toFun := ∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2 : ℤ)] Dext i
    slash_action_eq' := by
      intro γ hγ
      obtain ⟨A, hA, rfl⟩ := hγ
      obtain ⟨e, he, hcoset⟩ := GoodCosets.permute_good A hA hp h
      rw [SlashAction.sum_slash]
      apply Finset.sum_bijective e he (by simp)
      intro i _
      obtain ⟨B, hB, hAB⟩ := hcoset i
      rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f B hB]
    holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Option (Fin p))))
      (fun i _ => (CuspFormClass.holo f).slash 2 (Dext i))
    zero_at_cusps' hc := good_sum_zero (p := p) f hc }
  have heval (z : ℍ) :
      g z = ∑ i : Option (Fin p), ((f : ℍ → ℂ) ∣[(2 : ℤ)] Dext i) z := by
    change (∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2 : ℤ)] Dext i) z = _
    rw [Finset.sum_apply]
  refine ⟨g, fun z => (heval z).symm, ?_⟩
  intro n
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun m => (qExpansion 1 f).coeff (p*m) +
      (if p ∣ m then (p : ℂ) * (qExpansion 1 f).coeff (m/p) else 0))
    (f := g) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  rw [heval, Fintype.sum_option, add_comm]
  simpa only [Dext, smul_eq_mul, add_mul] using
    (hasSumD (p := p) f z).add (hasSumE (p := p) f z)

end PeriodLattice
end
end

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets PeriodLattice

/-- All coefficients of a fixed form of weight two lie in a finite integral span.
The form need not be an eigenform. -/
theorem finite_all (N : ℕ) (hN : 0 < N) (f : CuspForm (G N) 2) :
    (Submodule.span ℤ (Set.range fun n : ℕ => (qExpansion 1 f).coeff n)).FG := by
  classical
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Group.FG SL(2, ℤ) :=
    ⟨⟨{ModularGroup.S, ModularGroup.T}, by
      simpa using _root_.SpecialLinearGroup.SL2Z_generators⟩⟩
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG (Gamma0 N)).1
  let z₀ : ℍ := UpperHalfPlane.I
  have per : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  let l : CuspForm (G N) 2 →ₗ[ℂ] ℂ := {
    toFun := fun g => (qExpansion 1 g).coeff 1
    map_add' := by
      intro u v
      change (qExpansion 1 (⇑u + ⇑v)).coeff 1 = _
      rw [ModularForm.qExpansion_add one_pos per u v]
      simp
    map_smul' := by
      intro a u
      change (qExpansion 1 (a • ⇑u)).coeff 1 = _
      rw [ModularForm.qExpansion_smul one_pos per a u]
      simp }
  refine span_of_periods N (pairing z₀ S) (pairing_injective z₀ S hS)
    (fun n g => (qExpansion 1 g).coeff n)
    (fun g => CuspFormClass.qExpansion_coeff_zero g one_pos per) l (fun _ => rfl) ?_ f
  intro p hp u
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hd (i : Fin p) : 0 < (D i).det.val := by rw [detD]; exact_mod_cast hp.pos
  by_cases h : p ∣ N
  · refine ⟨up u h, preserve z₀ S hS u (up u h) D hd (fun B => permute B.val B.property h) ?_, ?_⟩
    · intro z
      change _ = (∑ i : Fin p, (u : ℍ → ℂ) ∣[(2 : ℤ)] D i) z
      rw [Finset.sum_apply]
    · intro n _
      simp only [if_pos h, add_zero, HasseWeilUp.coeff]
  · obtain ⟨g, he, hc⟩ := good_form u hp h
    have hd' : ∀ i : Option (Fin p), 0 < (Dext i).det.val := by
      rintro (_|i)
      · exact detE
      · exact hd i
    refine ⟨g, preserve z₀ S hS u g Dext hd' (fun B => permute_good B.val B.property hp h) he, ?_⟩
    intro n _
    simpa only [if_neg h] using hc n

end WeightTwoPeriods

theorem allWeightTwo (K : ℕ) (hK : 0 < K)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 K).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (Submodule.span ℤ (Set.range fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n)).FG :=
  WeightTwoPeriods.finite_all K hK f

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.lean#L244-L292
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.lean#L380-L392

/-!
Multiplication by the hexagonal lattice theta series cancels the quadratic
character. This gives a weight-two cusp form on Γ₀(K). The theta series
has constant coefficient one and integral coefficients, so the coefficients
of the original cusp form lie in the same finitely generated additive group.
-/

namespace WeightOneThetaTransfer

namespace E1ChiNeg3

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Filter Topology
open scoped Classical ModularForm MatrixGroups Manifold

private noncomputable def thetaA2Fun (τ : ℂ) : ℂ :=
  jacobiTheta (2 * τ) * jacobiTheta (6 * τ) +
    (jacobiTheta (τ / 2) - jacobiTheta (2 * τ)) *
      (jacobiTheta (3 * τ / 2) - jacobiTheta (6 * τ))

private noncomputable def thetaA2 (τ : ℍ) : ℂ := thetaA2Fun (τ : ℂ)

private lemma im_pos_mul_of_pos {c : ℝ} (hc : 0 < c) (τ : ℍ) :
    0 < ((c : ℂ) * (τ : ℂ)).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos hc τ.im_pos

private lemma im_pos_div_of_pos {c : ℝ} (hc : 0 < c) (τ : ℍ) :
    0 < ((τ : ℂ) / (c : ℂ)).im := by
  rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
  exact im_pos_mul_of_pos (inv_pos.mpr hc) τ

private lemma cpow_ofReal_mul_half {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * z ^ (1 / 2 : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hz), Complex.cpow_def_of_ne_zero hz,
      Complex.log_ofReal_mul hc hz, add_mul, Complex.exp_add]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc, Complex.ofReal_exp, Complex.ofReal_mul]
    push_cast
    rfl

private lemma jacobiTheta_neg_inv {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * jacobiTheta z := by
  let w : ℍ := ⟨z, hz⟩
  have h := jacobiTheta_S_smul w
  have hS : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / z := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [w, neg_div, one_div]
  rwa [hS] at h

private lemma thetaA2_W3 (τ : ℍ) :
    thetaA2Fun (-1 / (3 * (τ : ℂ))) =
      (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * thetaA2Fun (τ : ℂ) := by
  have h2 : 0 < (2 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 2) τ
  have h6 : 0 < (6 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 6) τ
  have hh : 0 < ((τ : ℂ) / 2).im := by
    simpa using im_pos_div_of_pos (by norm_num : (0 : ℝ) < 2) τ
  have h3h : 0 < (3 * (τ : ℂ) / 2).im := by
    have : 3 * (τ : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) * (τ : ℂ) := by push_cast; ring
    rw [this]
    exact im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 3 / 2) τ
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simp [τ.im_pos.ne'])
  have ha1 : 2 * (-1 / (3 * (τ : ℂ))) = -1 / (3 * (τ : ℂ) / 2) := by field_simp [hτ0]
  have ha2 : 6 * (-1 / (3 * (τ : ℂ))) = -1 / ((τ : ℂ) / 2) := by field_simp [hτ0]; ring
  have ha3 : (-1 / (3 * (τ : ℂ))) / 2 = -1 / (6 * (τ : ℂ)) := by field_simp [hτ0]; ring
  have ha4 : 3 * (-1 / (3 * (τ : ℂ))) / 2 = -1 / (2 * (τ : ℂ)) := by field_simp [hτ0]
  set u : ℂ := (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) with hu_def
  have hu2 : u ^ 2 = -Complex.I * (τ : ℂ) := by
    rw [hu_def, sq, ← Complex.cpow_add _ _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0)]
    norm_num
  have ht1 : jacobiTheta (2 * (-1 / (3 * (τ : ℂ)))) =
      (Real.sqrt (3 / 2) : ℂ) * u * jacobiTheta (3 * (τ : ℂ) / 2) := by
    rw [ha1, jacobiTheta_neg_inv h3h]
    have : -Complex.I * (3 * (τ : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) := by
      push_cast; ring
    rw [this, cpow_ofReal_mul_half (by norm_num : (0 : ℝ) < 3 / 2), hu_def]
  have ht2 : jacobiTheta (6 * (-1 / (3 * (τ : ℂ)))) =
      (Real.sqrt (1 / 2) : ℂ) * u * jacobiTheta ((τ : ℂ) / 2) := by
    rw [ha2, jacobiTheta_neg_inv hh]
    have : -Complex.I * ((τ : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) := by
      push_cast; ring
    rw [this, cpow_ofReal_mul_half (by norm_num : (0 : ℝ) < 1 / 2), hu_def]
  have ht3 : jacobiTheta ((-1 / (3 * (τ : ℂ))) / 2) =
      (Real.sqrt 6 : ℂ) * u * jacobiTheta (6 * (τ : ℂ)) := by
    rw [ha3, jacobiTheta_neg_inv h6]
    have : -Complex.I * (6 * (τ : ℂ)) = ((6 : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) := by
      push_cast; ring
    rw [this, cpow_ofReal_mul_half (by norm_num : (0 : ℝ) < 6), hu_def]
  have ht4 : jacobiTheta (3 * (-1 / (3 * (τ : ℂ))) / 2) =
      (Real.sqrt 2 : ℂ) * u * jacobiTheta (2 * (τ : ℂ)) := by
    rw [ha4, jacobiTheta_neg_inv h2]
    have : -Complex.I * (2 * (τ : ℂ)) = ((2 : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) := by
      push_cast; ring
    rw [this, cpow_ofReal_mul_half (by norm_num : (0 : ℝ) < 2), hu_def]
  have hs1 : (Real.sqrt (3 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hq : (3 / 2 : ℝ) * (1 / 2) = 3 / 4 := by norm_num
    rw [hq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by norm_num]
    push_cast; rfl
  have hs2 : (Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hq : (6 : ℝ) * 2 = 4 * 3 := by norm_num
    rw [hq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    push_cast; rfl
  have hs3 : (Real.sqrt 6 : ℂ) * (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hs4 : (Real.sqrt (3 / 2) : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  unfold thetaA2Fun
  rw [ht1, ht2, ht3, ht4]
  set A := jacobiTheta (2 * (τ : ℂ))
  set B := jacobiTheta (6 * (τ : ℂ))
  set C := jacobiTheta ((τ : ℂ) / 2)
  set D := jacobiTheta (3 * (τ : ℂ) / 2)
  have hcalc :
      (Real.sqrt (3 / 2) : ℂ) * u * D * ((Real.sqrt (1 / 2) : ℂ) * u * C) +
        ((Real.sqrt 6 : ℂ) * u * B - (Real.sqrt (3 / 2) : ℂ) * u * D) *
          ((Real.sqrt 2 : ℂ) * u * A - (Real.sqrt (1 / 2) : ℂ) * u * C) =
      u ^ 2 * (Real.sqrt 3 : ℂ) * (A * B + (C - A) * (D - B)) := by
    linear_combination
      (2 * u ^ 2 * D * C) * hs1 + (u ^ 2 * B * A) * hs2 - (u ^ 2 * B * C) * hs3 -
        (u ^ 2 * D * A) * hs4
  rw [hcalc, hu2]
  ring

private lemma jacobiTheta_odd_sum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℤ => Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * z / 4))
      (jacobiTheta (z / 4) - jacobiTheta z) := by
  have hz4 : 0 < (z / 4).im := by
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (by norm_num) hz
  have hall : Summable (fun n : ℤ => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (z / 4))) := by
    have hnorm : ∀ n : ℤ, ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (z / 4))‖ ≤
        Real.exp (-Real.pi * (z / 4).im) ^ n.natAbs := fun n => norm_exp_mul_sq_le hz4 n
    have hlt : Real.exp (-Real.pi * (z / 4).im) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz4)
    have hsum_nat : Summable (fun n : ℕ => Real.exp (-Real.pi * (z / 4).im) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    have hsum_int : Summable (fun n : ℤ => Real.exp (-Real.pi * (z / 4).im) ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hsum_nat, by simpa using hsum_nat⟩
    exact Summable.of_norm_bounded hsum_int hnorm
  let f : ℤ → ℂ := fun n => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (z / 4))
  let s : Set ℤ := { n : ℤ | n % 2 = 0 }
  have heven : Summable (fun k : ℤ => f (2 * k)) :=
    hall.comp_injective fun a b hab => by linarith
  have hodd : Summable (fun k : ℤ => f (2 * k + 1)) :=
    hall.comp_injective fun a b hab => by linarith
  have heven_val : HasSum (fun k : ℤ => f (2 * k)) (jacobiTheta z) := by
    have hcongr : (fun k : ℤ => f (2 * k)) =
        (fun k : ℤ => Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * z)) := by
      funext k
      simp only [f]
      congr 1
      push_cast
      ring
    rw [hcongr]
    exact (heven.congr (fun k => congrFun hcongr k)).hasSum
  let eEven : ℤ ≃ s :=
    { toFun := fun k => ⟨2 * k, by simp [s]⟩
      invFun := fun x => x.1 / 2
      left_inv := fun k => by change (2 * k) / 2 = k; omega
      right_inv := fun x => by
        apply Subtype.ext
        change 2 * (x.1 / 2) = x.1
        have hx : x.1 % 2 = 0 := x.2
        omega }
  let eOdd : ℤ ≃ (sᶜ : Set ℤ) :=
    { toFun := fun k => ⟨2 * k + 1, by simp [s]⟩
      invFun := fun x => (x.1 - 1) / 2
      left_inv := fun k => by change (2 * k + 1 - 1) / 2 = k; omega
      right_inv := fun x => by
        apply Subtype.ext
        change 2 * ((x.1 - 1) / 2) + 1 = x.1
        have hx : x.1 % 2 ≠ 0 := x.2
        omega }
  have hs_even : HasSum (f ∘ (↑) : s → ℂ) (jacobiTheta z) := by
    rw [← eEven.hasSum_iff]
    exact heven_val
  have hs_odd : HasSum (f ∘ (↑) : (sᶜ : Set ℤ) → ℂ) (∑' k : ℤ, f (2 * k + 1)) := by
    rw [← eOdd.hasSum_iff]
    exact hodd.hasSum
  have hsum_add : jacobiTheta (z / 4) = jacobiTheta z + ∑' k : ℤ, f (2 * k + 1) :=
    hall.hasSum.unique (hs_even.add_compl hs_odd)
  have htarget : ∑' k : ℤ, f (2 * k + 1) = jacobiTheta (z / 4) - jacobiTheta z := by
    linear_combination -hsum_add
  rw [← htarget]
  refine hodd.hasSum.congr_fun fun k => ?_
  simp only [f]
  congr 1
  ring

private lemma thetaA2_add_one (τ : ℍ) :
    thetaA2Fun ((τ : ℂ) + 1) = thetaA2Fun (τ : ℂ) := by
  have h2 : jacobiTheta (2 * ((τ : ℂ) + 1)) = jacobiTheta (2 * (τ : ℂ)) := by
    rw [show 2 * ((τ : ℂ) + 1) = 2 + 2 * (τ : ℂ) by ring, jacobiTheta_two_add]
  have h6 : jacobiTheta (6 * ((τ : ℂ) + 1)) = jacobiTheta (6 * (τ : ℂ)) := by
    rw [show 6 * ((τ : ℂ) + 1) = 2 + (2 + (2 + 6 * (τ : ℂ))) by ring,
      jacobiTheta_two_add, jacobiTheta_two_add, jacobiTheta_two_add]
  have h2im : 0 < (2 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 2) τ
  have h6im : 0 < (6 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 6) τ
  have h2im' : 0 < (2 * ((τ : ℂ) + 1)).im := by
    simpa [Complex.add_im] using h2im
  have h6im' : 0 < (6 * ((τ : ℂ) + 1)).im := by
    simpa [Complex.add_im] using h6im
  have hodd1 : jacobiTheta (((τ : ℂ) + 1) / 2) - jacobiTheta (2 * ((τ : ℂ) + 1)) =
      Complex.I * (jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) := by
    have hL := jacobiTheta_odd_sum h2im'
    have hR := (jacobiTheta_odd_sum h2im).mul_left Complex.I
    rw [show 2 * ((τ : ℂ) + 1) / 4 = ((τ : ℂ) + 1) / 2 by ring] at hL
    rw [show 2 * (τ : ℂ) / 4 = (τ : ℂ) / 2 by ring] at hR
    refine hL.unique (hR.congr_fun fun k => ?_)
    have hterm : Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (2 * ((τ : ℂ) + 1)) / 4) =
        Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 2) *
          Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (2 * (τ : ℂ)) / 4) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hterm]
    congr 1
    have hsq : ((2 * k + 1 : ℤ) : ℂ) ^ 2 = 4 * ((k ^ 2 + k : ℤ) : ℂ) + 1 := by
      push_cast; ring
    rw [hsq]
    have hexp : Real.pi * Complex.I * (4 * ((k ^ 2 + k : ℤ) : ℂ) + 1) / 2 =
        ((k ^ 2 + k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I / 2 := by ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      show Real.pi * Complex.I / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hodd2 : jacobiTheta (3 * ((τ : ℂ) + 1) / 2) - jacobiTheta (6 * ((τ : ℂ) + 1)) =
      (-Complex.I) * (jacobiTheta (3 * (τ : ℂ) / 2) - jacobiTheta (6 * (τ : ℂ))) := by
    have hL := jacobiTheta_odd_sum h6im'
    have hR := (jacobiTheta_odd_sum h6im).mul_left (-Complex.I)
    rw [show 6 * ((τ : ℂ) + 1) / 4 = 3 * ((τ : ℂ) + 1) / 2 by ring] at hL
    rw [show 6 * (τ : ℂ) / 4 = 3 * (τ : ℂ) / 2 by ring] at hR
    refine hL.unique (hR.congr_fun fun k => ?_)
    have hterm : Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (6 * ((τ : ℂ) + 1)) / 4) =
        Complex.exp (3 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 2) *
          Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (6 * (τ : ℂ)) / 4) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hterm]
    congr 1
    have hsq : ((2 * k + 1 : ℤ) : ℂ) ^ 2 = 4 * ((k ^ 2 + k : ℤ) : ℂ) + 1 := by
      push_cast; ring
    rw [hsq]
    have hexp : 3 * Real.pi * Complex.I * (4 * ((k ^ 2 + k : ℤ) : ℂ) + 1) / 2 =
        ((3 * (k ^ 2 + k) + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) -
          (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      one_div, Complex.inv_I]
  unfold thetaA2Fun
  rw [hodd1, hodd2, h2, h6]
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  linear_combination
    (jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) *
      (jacobiTheta (3 * (τ : ℂ) / 2) - jacobiTheta (6 * (τ : ℂ))) * hI

private lemma denom_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma neg_one_smul_uhp (τ : ℍ) : ((-1 : SL(2, ℤ)) • τ : ℍ) = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma thetaA2_slash_T (τ : ℍ) :
    (thetaA2 ∣[(1 : ℤ)] mapGL ℝ ModularGroup.T) τ = thetaA2 τ := by
  change (thetaA2 ∣[(1 : ℤ)] ModularGroup.T) τ = thetaA2 τ
  rw [ModularForm.SL_slash_apply, denom_SL2Z]
  have hden : ((ModularGroup.T 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by
    simp [ModularGroup.T]
  rw [hden, one_zpow, mul_one]
  unfold thetaA2
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, add_comm]
  exact thetaA2_add_one τ

private lemma thetaA2_slash_neg_one (τ : ℍ) :
    (thetaA2 ∣[(1 : ℤ)] mapGL ℝ (-1 : SL(2, ℤ))) τ = -thetaA2 τ := by
  change (thetaA2 ∣[(1 : ℤ)] (-1 : SL(2, ℤ))) τ = -thetaA2 τ
  rw [ModularForm.SL_slash_apply, denom_SL2Z]
  have hden : ((((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ℂ)) = -1 := by
    simp
  rw [hden, neg_one_smul_uhp]
  norm_num

private noncomputable def U3 : SL(2, ℤ) :=
  ⟨!![1, 0; 3, 1], by decide⟩

private lemma thetaA2_slash_U3 (τ : ℍ) :
    (thetaA2 ∣[(1 : ℤ)] mapGL ℝ U3) τ = thetaA2 τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simp [τ.im_pos.ne'])
  have h3τ1 : 3 * (τ : ℂ) + 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have h3im : (3 * (τ : ℂ) + 1).im = 3 * τ.im := by
      rw [Complex.add_im, Complex.one_im, add_zero,
        show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rfl
    rw [h3im, Complex.zero_im] at him
    linarith [τ.im_pos]
  have hUcoe : ((U3 • τ : ℍ) : ℂ) = (τ : ℂ) / (3 * (τ : ℂ) + 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [U3]
  have hw_im : 0 < (-1 / (3 * (τ : ℂ))).im := by
    have : (-1 / (3 * (τ : ℂ))) = -((3 * (τ : ℂ))⁻¹) := by ring
    rw [this, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    have h3im : 0 < (3 * (τ : ℂ)).im := by
      simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 3) τ
    exact div_pos h3im (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hτ0))
  let w : ℍ := ⟨-1 / (3 * (τ : ℂ)), hw_im⟩
  have hw1_im : 0 < ((w : ℂ) - 1).im := by
    simpa [Complex.sub_im] using w.im_pos
  let w1 : ℍ := ⟨(w : ℂ) - 1, hw1_im⟩
  have hconj : -1 / (3 * (w1 : ℂ)) = (τ : ℂ) / (3 * (τ : ℂ) + 1) := by
    change -1 / (3 * (-1 / (3 * (τ : ℂ)) - 1)) = (τ : ℂ) / (3 * (τ : ℂ) + 1)
    have hden' : -1 / (3 * (τ : ℂ)) - 1 ≠ 0 := by
      intro h0
      have : 3 * (τ : ℂ) + 1 = 0 := by
        have := congrArg (fun x => x * (3 * (τ : ℂ))) h0
        field_simp [hτ0] at this
        linear_combination -this
      exact h3τ1 this
    have hden'' : -1 - 3 * (τ : ℂ) ≠ 0 := by
      intro h; apply h3τ1; linear_combination -h
    have h1 : 3 * (-1 / (3 * (τ : ℂ)) - 1) = (-1 - 3 * (τ : ℂ)) / (τ : ℂ) := by
      field_simp [hτ0]
    rw [h1]
    field_simp [hτ0, h3τ1, hden'']
    ring
  have hstep1 : thetaA2Fun (w : ℂ) = (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * thetaA2Fun (τ : ℂ) :=
    thetaA2_W3 τ
  have hstep2 : thetaA2Fun (w1 : ℂ) = thetaA2Fun (w : ℂ) := by
    have h := thetaA2_add_one w1
    change thetaA2Fun (((w : ℂ) - 1) + 1) = thetaA2Fun (w1 : ℂ) at h
    rw [sub_add_cancel] at h
    exact h.symm
  have hstep3 : thetaA2Fun ((τ : ℂ) / (3 * (τ : ℂ) + 1)) =
      (-Complex.I * (Real.sqrt 3 : ℂ) * (w1 : ℂ)) * thetaA2Fun (w1 : ℂ) := by
    rw [← hconj]
    exact thetaA2_W3 w1
  have hval : thetaA2 (U3 • τ) = (3 * (τ : ℂ) + 1) * thetaA2 τ := by
    unfold thetaA2
    rw [hUcoe, hstep3, hstep2, hstep1]
    change (-Complex.I * (Real.sqrt 3 : ℂ) * (-1 / (3 * (τ : ℂ)) - 1)) *
      ((-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * thetaA2Fun (τ : ℂ)) =
      (3 * (τ : ℂ) + 1) * thetaA2Fun (τ : ℂ)
    have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_cast
    have hIS3 : (-Complex.I * (Real.sqrt 3 : ℂ)) * (-Complex.I * (Real.sqrt 3 : ℂ)) = -3 := by
      calc (-Complex.I * (Real.sqrt 3 : ℂ)) * (-Complex.I * (Real.sqrt 3 : ℂ))
          = (Complex.I * Complex.I) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) := by ring
        _ = (-1) * 3 := by rw [Complex.I_mul_I, hsq3]
        _ = -3 := by norm_num
    have hmul : (-Complex.I * (Real.sqrt 3 : ℂ) * (-1 / (3 * (τ : ℂ)) - 1)) *
        ((-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * thetaA2Fun (τ : ℂ)) =
        ((-Complex.I * (Real.sqrt 3 : ℂ)) * (-Complex.I * (Real.sqrt 3 : ℂ))) *
          ((-1 / (3 * (τ : ℂ)) - 1) * (τ : ℂ)) * thetaA2Fun (τ : ℂ) := by ring
    rw [hmul, hIS3]
    field_simp [hτ0]
    ring
  change (thetaA2 ∣[(1 : ℤ)] U3) τ = thetaA2 τ
  rw [ModularForm.SL_slash_apply, denom_SL2Z, hval]
  have hden : ((U3 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((U3 1 1 : ℤ) : ℂ) = 3 * (τ : ℂ) + 1 := by
    simp [U3]
  rw [hden]
  simp only [zpow_neg, zpow_one]
  field_simp [h3τ1]

private lemma gamma0_3_gen (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
    γ ∈ Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, U3} : Set SL(2, ℤ)) := by
  let G := Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, U3} : Set SL(2, ℤ))
  have hneg : (-1 : SL(2, ℤ)) ∈ G := Subgroup.subset_closure (by simp)
  have hT : ModularGroup.T ∈ G := Subgroup.subset_closure (by simp)
  have hU : U3 ∈ G := Subgroup.subset_closure (by simp)
  suffices ∀ (m : ℕ) (g : SL(2, ℤ)), g ∈ Gamma0 3 → (g 0 0).natAbs + (g 1 0).natAbs = m → g ∈ G from
    this ((γ 0 0).natAbs + (γ 1 0).natAbs) γ hγ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g hg hm
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.prop
      rwa [Matrix.det_fin_two] at h
    have hc3 : (3 : ℤ) ∣ g 1 0 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
      exact hg
    obtain ⟨c, hc⟩ := hc3
    by_cases hc0 : c = 0
    · have hg10 : g 1 0 = 0 := by omega
      rw [hg10, mul_zero, sub_zero] at hdet
      have ha_cases : (g 0 0 = 1 ∧ g 1 1 = 1) ∨ (g 0 0 = -1 ∧ g 1 1 = -1) := by
        have := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
        exact this
      rcases ha_cases with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · have heq : g = ModularGroup.T ^ (g 0 1) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hg10]
        rw [heq]
        exact G.zpow_mem hT _
      · have heq : g = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-g 0 1) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hg10]
        rw [heq]
        exact G.mul_mem hneg (G.zpow_mem hT _)
    · have ha0 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_sub, hc] at hdet
        have h3dvd1 : (3 : ℤ) ∣ 1 := ⟨-g 0 1 * c, by linarith⟩
        omega
      by_cases hcmp : 2 * (g 0 0).natAbs > (g 1 0).natAbs
      · let k : ℤ := if (0 < g 0 0 ∧ 0 < g 1 0) ∨ (g 0 0 < 0 ∧ g 1 0 < 0) then 1 else -1
        let g' : SL(2, ℤ) := (ModularGroup.T ^ (-k)) * g
        have hg'00 : g' 0 0 = g 0 0 - k * g 1 0 := by
          simp [g', ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
          ring
        have hg'10 : g' 1 0 = g 1 0 := by
          simp [g', ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
        have hg'_mem : g' ∈ Gamma0 3 := by
          rw [Gamma0_mem, hg'10]
          exact Gamma0_mem.mp hg
        have hlt : (g' 0 0).natAbs + (g' 1 0).natAbs < m := by
          rw [← hm, hg'00, hg'10]
          have hlt0 : (g 0 0 - k * g 1 0).natAbs < (g 0 0).natAbs := by
            dsimp [k]
            split_ifs <;> omega
          omega
        have hg'_in : g' ∈ G := ih _ hlt g' hg'_mem rfl
        have hrec : g = (ModularGroup.T ^ k) * g' := by
          simp [g', ← mul_assoc, ← zpow_add]
        rw [hrec]
        exact G.mul_mem (G.zpow_mem hT k) hg'_in
      · let k : ℤ := if (0 < g 0 0 ∧ 0 < g 1 0) ∨ (g 0 0 < 0 ∧ g 1 0 < 0) then 1 else -1
        let g' : SL(2, ℤ) := (U3 ^ (-k)) * g
        have hU_zpow : ∀ n : ℤ, ((U3 ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 3 * n, 1] := by
          intro n
          have hnat : ∀ r : ℕ, ((U3 ^ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 3 * (r : ℤ), 1] := by
            intro r
            induction r with
            | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
            | succ r ihr =>
              rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ihr]
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [U3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
          cases n with
          | ofNat r => simpa using hnat r
          | negSucc r =>
            let M : SL(2, ℤ) := ⟨!![1, 0; -3 * ((r + 1 : ℕ) : ℤ), 1], by simp [Matrix.det_fin_two]⟩
            have hmulM : (U3 ^ (r + 1) : SL(2, ℤ)) * M = 1 := by
              ext i j
              rw [Matrix.SpecialLinearGroup.coe_mul, hnat (r + 1)]
              fin_cases i <;> fin_cases j <;>
                simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
            have hinv : (U3 ^ (r + 1) : SL(2, ℤ))⁻¹ = M := inv_eq_of_mul_eq_one_right hmulM
            rw [zpow_negSucc, hinv]
            ext i j; fin_cases i <;> fin_cases j <;> simp [M, Int.negSucc_eq] <;> ring
        have hg'00 : g' 0 0 = g 0 0 := by
          simp [g', hU_zpow, Matrix.mul_apply, Fin.sum_univ_two]
        have hg'10 : g' 1 0 = g 1 0 - 3 * k * g 0 0 := by
          simp [g', hU_zpow, Matrix.mul_apply, Fin.sum_univ_two]
          ring
        have hg'_mem : g' ∈ Gamma0 3 := by
          rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hg'10, hc]
          exact ⟨c - k * g 0 0, by ring⟩
        have hlt : (g' 0 0).natAbs + (g' 1 0).natAbs < m := by
          rw [← hm, hg'00, hg'10]
          have hlt1 : (g 1 0 - 3 * k * g 0 0).natAbs < (g 1 0).natAbs := by
            dsimp [k]
            split_ifs <;> omega
          omega
        have hg'_in : g' ∈ G := ih _ hlt g' hg'_mem rfl
        have hrec : g = (U3 ^ k) * g' := by
          simp [g', ← mul_assoc, ← zpow_add]
        rw [hrec]
        exact G.mul_mem (G.zpow_mem hU k) hg'_in

private lemma chi3_mul {γ₁ γ₂ : SL(2, ℤ)} (h₁ : γ₁ ∈ Gamma0 3) (h₂ : γ₂ ∈ Gamma0 3) :
    (if ((γ₁ * γ₂) 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) =
      (if (γ₁ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) *
        (if (γ₂ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) := by
  have hc1 : (γ₁ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp h₁
  have hc2 : (γ₂ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp h₂
  have hd1 : (γ₁ 1 1 : ZMod 3) ≠ 0 := by
    intro h0
    have hdet : ((γ₁ 0 0 * γ₁ 1 1 - γ₁ 0 1 * γ₁ 1 0 : ℤ) : ZMod 3) = 1 := by
      have h := γ₁.prop; rw [Matrix.det_fin_two] at h; rw [h]; rfl
    push_cast at hdet
    rw [h0, hc1, mul_zero, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hd2 : (γ₂ 1 1 : ZMod 3) ≠ 0 := by
    intro h0
    have hdet : ((γ₂ 0 0 * γ₂ 1 1 - γ₂ 0 1 * γ₂ 1 0 : ℤ) : ZMod 3) = 1 := by
      have h := γ₂.prop; rw [Matrix.det_fin_two] at h; rw [h]; rfl
    push_cast at hdet
    rw [h0, hc2, mul_zero, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hmul : ((γ₁ * γ₂) 1 1 : ZMod 3) = (γ₁ 1 1 : ZMod 3) * (γ₂ 1 1 : ZMod 3) := by
    have h : (γ₁ * γ₂) 1 1 = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]; push_cast; rw [hc1, zero_mul, zero_add]
  rw [hmul]
  generalize (γ₁ 1 1 : ZMod 3) = x at hd1 ⊢
  generalize (γ₂ 1 1 : ZMod 3) = y at hd2 ⊢
  have hx : x = 1 ∨ x = 2 := by
    fin_cases x <;> first | exact absurd rfl hd1 | exact Or.inl rfl | exact Or.inr rfl
  have hy : y = 1 ∨ y = 2 := by
    fin_cases y <;> first | exact absurd rfl hd2 | exact Or.inl rfl | exact Or.inr rfl
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [show (2 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) * 2 = 1 by decide]

private lemma smul_slash_SL (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    ((c • f) ∣[(1 : ℤ)] mapGL ℝ γ) = c • (f ∣[(1 : ℤ)] mapGL ℝ γ) := by
  funext τ
  change ((c • f) ∣[(1 : ℤ)] γ) τ = c * (f ∣[(1 : ℤ)] γ) τ
  simp only [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma thetaA2_slash_Gamma0_3 :
    ∀ γ ∈ Gamma0 3, ∀ τ : ℍ,
      (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * thetaA2 τ := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := { γ | γ ∈ Gamma0 3 ∧ ∀ τ : ℍ,
        (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ) τ =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * thetaA2 τ }
      one_mem' := by
        refine ⟨(Gamma0 3).one_mem, fun τ => ?_⟩
        simp
      mul_mem' := by
        rintro γ₁ γ₂ ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩
        refine ⟨(Gamma0 3).mul_mem h₁ h₂, fun τ => ?_⟩
        rw [map_mul, SlashAction.slash_mul]
        have hstep : (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ₁) =
            (if (γ₁ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • thetaA2 := funext hf₁
        rw [hstep, smul_slash_SL]
        change (if (γ₁ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) *
            (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ₂) τ = _
        rw [hf₂ τ, ← mul_assoc, ← chi3_mul h₁ h₂]
      inv_mem' := by
        rintro γ ⟨hγ, hf⟩
        have hinv : γ⁻¹ ∈ Gamma0 3 := (Gamma0 3).inv_mem hγ
        refine ⟨hinv, fun τ => ?_⟩
        have hchi := chi3_mul hγ hinv
        rw [mul_inv_cancel] at hchi
        have h1 : ((1 : SL(2, ℤ)) 1 1 : ZMod 3) = 1 := by decide
        rw [if_pos h1] at hchi
        have hstep : (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • thetaA2 := funext hf
        have hcomp : ((thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ) ∣[(1 : ℤ)] mapGL ℝ γ⁻¹) τ = thetaA2 τ := by
          rw [← SlashAction.slash_mul, ← map_mul, mul_inv_cancel, map_one, SlashAction.slash_one]
        rw [hstep, smul_slash_SL] at hcomp
        change (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) *
            (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ⁻¹) τ = thetaA2 τ at hcomp
        have hmul := congrArg (fun z => (if (γ⁻¹ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * z) hcomp
        rw [← mul_assoc, mul_comm (if (γ⁻¹ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1), ← hchi,
          one_mul] at hmul
        exact hmul }
  have hle : Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, U3} : Set SL(2, ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro γ (rfl | rfl | rfl)
    · refine ⟨by rw [Gamma0_mem]; decide, fun τ => ?_⟩
      have hne : (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 3) ≠ 1 := by decide
      rw [if_neg hne, neg_one_mul]
      exact thetaA2_slash_neg_one τ
    · refine ⟨by rw [Gamma0_mem]; decide, fun τ => ?_⟩
      simpa [ModularGroup.T] using thetaA2_slash_T τ
    · refine ⟨by rw [Gamma0_mem]; decide, fun τ => ?_⟩
      simpa [U3] using thetaA2_slash_U3 τ
  intro γ hγ
  exact (hle (gamma0_3_gen γ hγ)).2

private lemma thetaA2_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) thetaA2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hzim : 0 < z.im := hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2 * w)) z :=
    (differentiableAt_jacobiTheta (by
      rw [Complex.mul_im]; simp; linarith)).comp z (differentiableAt_id.const_mul 2)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (6 * w)) z :=
    (differentiableAt_jacobiTheta (by
      rw [Complex.mul_im]; simp; linarith)).comp z (differentiableAt_id.const_mul 6)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (w / 2)) z :=
    (differentiableAt_jacobiTheta (by
      rw [div_eq_mul_inv, Complex.mul_im]; simp; linarith)).comp z
      (differentiableAt_id.div_const 2)
  have h4 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (3 * w / 2)) z :=
    (differentiableAt_jacobiTheta (by
      have : (3 * z / 2).im = (3 / 2 : ℝ) * z.im := by
        rw [show 3 * z / 2 = ((3 / 2 : ℝ) : ℂ) * z by push_cast; ring, Complex.mul_im]
        simp
      rw [this]; linarith)).comp z ((differentiableAt_id.const_mul 3).div_const 2)
  have hdiff : DifferentiableAt ℂ thetaA2Fun z :=
    (h1.mul h2).add ((h3.sub h1).mul (h4.sub h2))
  refine hdiff.differentiableWithinAt.congr (fun w hw => ?_) ?_
  · simp [thetaA2, ofComplex_apply_of_im_pos hw]
  · simp [thetaA2, ofComplex_apply_of_im_pos hz]

private lemma isBoundedAtImInfty_jacobiTheta_mul {c : ℝ} (hc : 0 < c) :
    IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ))) := by
  have hsub := isBigO_at_im_infty_jacobiTheta_sub_one
  have h1 : (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ)) - 1) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := by
    have hcomp : Tendsto (fun τ : ℍ => (c : ℂ) * (τ : ℂ)) atImInfty (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      have heq : Complex.im ∘ (fun τ : ℍ => (c : ℂ) * (τ : ℂ)) = (fun τ : ℍ => c * τ.im) := by
        funext τ; simp only [Function.comp_apply, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; rfl
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop hc tendsto_comap
    have hO := hsub.comp_tendsto hcomp
    have hle : (fun τ : ℍ => Real.exp (-Real.pi * ((c : ℂ) * (τ : ℂ)).im)) =O[atImInfty]
        (fun _ : ℍ => (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, Real.abs_exp, norm_one, mul_one, Real.exp_le_one_iff]
      have him : 0 < ((c : ℂ) * (τ : ℂ)).im := im_pos_mul_of_pos hc τ
      nlinarith [Real.pi_pos]
    exact hO.trans hle
  have hone : (fun _ : ℍ => (1 : ℂ)) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with _
    simp
  have hadd := h1.add hone
  show (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ))) =O[atImInfty] (fun _ : ℍ => (1 : ℝ))
  simpa only [sub_add_cancel] using hadd

private lemma isBoundedAtImInfty_thetaA2_mul {c : ℝ} (hc : 0 < c) :
    IsBoundedAtImInfty (fun τ : ℍ => thetaA2Fun ((c : ℂ) * (τ : ℂ))) := by
  have hb1 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (2 * ((c : ℂ) * (τ : ℂ)))) := by
    simpa [← mul_assoc] using isBoundedAtImInfty_jacobiTheta_mul (show 0 < 2 * c by positivity)
  have hb2 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (6 * ((c : ℂ) * (τ : ℂ)))) := by
    simpa [← mul_assoc] using isBoundedAtImInfty_jacobiTheta_mul (show 0 < 6 * c by positivity)
  have hb3 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (((c : ℂ) * (τ : ℂ)) / 2)) := by
    have heq : (fun τ : ℍ => jacobiTheta (((c : ℂ) * (τ : ℂ)) / 2)) =
        (fun τ : ℍ => jacobiTheta (((c / 2 : ℝ) : ℂ) * (τ : ℂ))) := by
      funext τ; congr 1; push_cast; ring
    rw [heq]
    exact isBoundedAtImInfty_jacobiTheta_mul (by positivity)
  have hb4 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (3 * ((c : ℂ) * (τ : ℂ)) / 2)) := by
    have heq : (fun τ : ℍ => jacobiTheta (3 * ((c : ℂ) * (τ : ℂ)) / 2)) =
        (fun τ : ℍ => jacobiTheta (((3 * c / 2 : ℝ) : ℂ) * (τ : ℂ))) := by
      funext τ; congr 1; push_cast; ring
    rw [heq]
    exact isBoundedAtImInfty_jacobiTheta_mul (by positivity)
  have hprod1 : IsBoundedAtImInfty
      (fun τ : ℍ => jacobiTheta (2 * ((c : ℂ) * (τ : ℂ))) * jacobiTheta (6 * ((c : ℂ) * (τ : ℂ)))) :=
    hb1.mul hb2
  have hs1 : IsBoundedAtImInfty
      (fun τ : ℍ => jacobiTheta (((c : ℂ) * (τ : ℂ)) / 2) - jacobiTheta (2 * ((c : ℂ) * (τ : ℂ)))) :=
    hb3.sub hb1
  have hs2 : IsBoundedAtImInfty
      (fun τ : ℍ => jacobiTheta (3 * ((c : ℂ) * (τ : ℂ)) / 2) - jacobiTheta (6 * ((c : ℂ) * (τ : ℂ)))) :=
    hb4.sub hb2
  have hprod2 : IsBoundedAtImInfty
      (fun τ : ℍ => (jacobiTheta (((c : ℂ) * (τ : ℂ)) / 2) - jacobiTheta (2 * ((c : ℂ) * (τ : ℂ)))) *
        (jacobiTheta (3 * ((c : ℂ) * (τ : ℂ)) / 2) - jacobiTheta (6 * ((c : ℂ) * (τ : ℂ))))) :=
    hs1.mul hs2
  exact hprod1.add hprod2

private lemma thetaA2_bdd_at_cusps {c : OnePoint ℝ}
    (hc : IsCusp c ((Gamma1 3).map (mapGL ℝ))) :
    c.IsBoundedAt thetaA2 1 := by
  have : NeZero 3 := ⟨by decide⟩
  have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
  intro γ _
  change IsBoundedAtImInfty (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ)
  by_cases h3 : (3 : ℤ) ∣ γ 1 0
  · have hγ0 : γ ∈ Gamma0 3 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h3
    have hfun : (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • thetaA2 :=
      funext (thetaA2_slash_Gamma0_3 γ hγ0)
    rw [hfun]
    have hb : IsBoundedAtImInfty thetaA2 := by
      have h := isBoundedAtImInfty_thetaA2_mul one_pos
      have heq : (fun τ : ℍ => thetaA2Fun (((1 : ℝ) : ℂ) * (τ : ℂ))) = thetaA2 := by
        funext τ; simp [thetaA2]
      rwa [heq] at h
    by_cases h1 : (γ 1 1 : ZMod 3) = 1
    · rw [if_pos h1, one_smul]; exact hb
    · rw [if_neg h1, _root_.neg_smul, one_smul]; exact hb.neg
  · have h3' : γ 1 0 % 3 ≠ 0 := fun h0 => h3 (Int.dvd_of_emod_eq_zero h0)
    have hex : ∃ k : ℤ, (3 : ℤ) ∣ (γ 1 0 * k + γ 1 1) := by
      have ha : γ 1 0 % 3 = 1 ∨ γ 1 0 % 3 = 2 := by omega
      have hb : γ 1 1 % 3 = 0 ∨ γ 1 1 % 3 = 1 ∨ γ 1 1 % 3 = 2 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb | hb
      · exact ⟨0, by omega⟩
      · exact ⟨2, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨k, hk⟩ := hex
    let γ₀ : SL(2, ℤ) := γ * (ModularGroup.T ^ k) * ModularGroup.S
    have hγ₀ : γ₀ ∈ Gamma0 3 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h10 : γ₀ 1 0 = γ 1 0 * k + γ 1 1 := by
        have hmul1 : ((γ * ModularGroup.T ^ k) * ModularGroup.S : SL(2, ℤ)) 1 0 =
            (γ * ModularGroup.T ^ k) 1 0 * ModularGroup.S 0 0 +
            (γ * ModularGroup.T ^ k) 1 1 * ModularGroup.S 1 0 := by
          change ((((γ * ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) = _
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hmul2 : (γ * ModularGroup.T ^ k : SL(2, ℤ)) 1 1 =
            γ 1 0 * (ModularGroup.T ^ k) 0 1 + γ 1 1 * (ModularGroup.T ^ k) 1 1 := by
          change (((γ : Matrix (Fin 2) (Fin 2) ℤ) *
            ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1) = _
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hS00 : ModularGroup.S 0 0 = 0 := rfl
        have hS10 : ModularGroup.S 1 0 = 1 := rfl
        have hT01 : (ModularGroup.T ^ k) 0 1 = k := by simp [ModularGroup.coe_T_zpow]
        have hT11 : (ModularGroup.T ^ k) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
        dsimp only [γ₀]
        rw [hmul1, hS00, hS10, mul_zero, zero_add, mul_one, hmul2, hT01, hT11, mul_one]
      rw [h10]
      exact hk
    have hdecomp : γ = γ₀ * ModularGroup.S⁻¹ * (ModularGroup.T ^ (-k)) := by
      simp [γ₀, mul_assoc, ← zpow_add]
    rw [hdecomp, map_mul, map_mul, SlashAction.slash_mul, SlashAction.slash_mul]
    have hstep0 : (thetaA2 ∣[(1 : ℤ)] mapGL ℝ γ₀) =
        (if (γ₀ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • thetaA2 :=
      funext (thetaA2_slash_Gamma0_3 γ₀ hγ₀)
    rw [hstep0, smul_slash_SL, smul_slash_SL]
    have hT10 : (mapGL ℝ (ModularGroup.T ^ (-k))) 1 0 = 0 := by
      change ((ModularGroup.T ^ (-k) : SL(2, ℤ)) 1 0 : ℝ) = 0
      simp [ModularGroup.coe_T_zpow]
    have hSinv : (thetaA2 ∣[(1 : ℤ)] mapGL ℝ ModularGroup.S⁻¹) =
        fun τ : ℍ => (Complex.I / (Real.sqrt 3 : ℂ)) * thetaA2Fun (((1 / 3 : ℝ) : ℂ) * (τ : ℂ)) := by
      funext τ
      have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simp [τ.im_pos.ne'])
      have hSinv_eq : ModularGroup.S⁻¹ = (-1 : SL(2, ℤ)) * ModularGroup.S := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      have hsmul : ((ModularGroup.S⁻¹ • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
        rw [hSinv_eq, mul_smul, neg_one_smul_uhp, UpperHalfPlane.modular_S_smul]
        simp [neg_div, one_div]
      change (thetaA2 ∣[(1 : ℤ)] ModularGroup.S⁻¹) τ = _
      rw [ModularForm.SL_slash_apply, denom_SL2Z]
      have hSinv10 : (ModularGroup.S⁻¹ : SL(2, ℤ)) 1 0 = -1 := by rw [hSinv_eq]; decide
      have hSinv11 : (ModularGroup.S⁻¹ : SL(2, ℤ)) 1 1 = 0 := by rw [hSinv_eq]; decide
      have hden : ((ModularGroup.S⁻¹ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((ModularGroup.S⁻¹ 1 1 : ℤ) : ℂ) =
          -(τ : ℂ) := by
        rw [hSinv10, hSinv11]; simp
      rw [hden]
      let τ3 : ℍ := ⟨((1 / 3 : ℝ) : ℂ) * (τ : ℂ), im_pos_mul_of_pos (by norm_num) τ⟩
      have hW := thetaA2_W3 τ3
      have harg : -1 / (3 * (τ3 : ℂ)) = -1 / (τ : ℂ) := by
        change -1 / (3 * (((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) = -1 / (τ : ℂ)
        push_cast; field_simp [hτ0]
      rw [harg] at hW
      change thetaA2Fun ((ModularGroup.S⁻¹ • τ : ℍ) : ℂ) * (-(τ : ℂ)) ^ (-(1 : ℤ)) = _
      rw [hsmul, hW, zpow_neg, zpow_one]
      change (-Complex.I * (Real.sqrt 3 : ℂ) * (((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) *
          thetaA2Fun (((1 / 3 : ℝ) : ℂ) * (τ : ℂ)) * (-(τ : ℂ))⁻¹ = _
      have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_cast
      have hconst : (-Complex.I * (Real.sqrt 3 : ℂ) * (((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) *
          (-(τ : ℂ))⁻¹ = Complex.I / (Real.sqrt 3 : ℂ) := by
        push_cast
        rw [← hs3_sq]
        field_simp [hτ0, hs3]
      rw [mul_right_comm, hconst]
    have hbd_S : IsBoundedAtImInfty (thetaA2 ∣[(1 : ℤ)] mapGL ℝ ModularGroup.S⁻¹) := by
      rw [hSinv]
      exact (isBoundedAtImInfty_thetaA2_mul (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_left _
    have hbd_ST : IsBoundedAtImInfty ((thetaA2 ∣[(1 : ℤ)] mapGL ℝ ModularGroup.S⁻¹) ∣[(1 : ℤ)]
        mapGL ℝ (ModularGroup.T ^ (-k))) :=
      UpperHalfPlane.IsBoundedAtImInfty.slash 1 hT10 hbd_S
    by_cases h1 : (γ₀ 1 1 : ZMod 3) = 1
    · rw [if_pos h1, one_smul]; exact hbd_ST
    · rw [if_neg h1, _root_.neg_smul, one_smul]; exact hbd_ST.neg

private def rA2 (n : ℕ) : ℕ :=
  (((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ))).card

private lemma rA2_zero : rA2 0 = 1 := by decide

private lemma hasSum_thetaA2_qExpansion (τ : ℍ) :
    HasSum (fun n : ℕ => (rA2 n : ℂ) • (Function.Periodic.qParam (1 : ℝ) τ) ^ n) (thetaA2 τ) := by
  have h2im : 0 < (2 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 2) τ
  have h6im : 0 < (6 * (τ : ℂ)).im := by
    simpa using im_pos_mul_of_pos (by norm_num : (0 : ℝ) < 6) τ
  have hsum_even_a : HasSum (fun a : ℤ => Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * (2 * (τ : ℂ))))
      (jacobiTheta (2 * (τ : ℂ))) := by
    have hall : Summable (fun a : ℤ => Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * (2 * (τ : ℂ)))) := by
      have hlt : Real.exp (-Real.pi * (2 * (τ : ℂ)).im) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h2im)
      have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * (2 * (τ : ℂ)).im) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt
      refine Summable.of_norm_bounded ?_ (fun a => norm_exp_mul_sq_le h2im a)
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat, by simpa using hnat⟩
    exact hall.hasSum
  have hsum_even_b : HasSum (fun b : ℤ => Complex.exp (Real.pi * Complex.I * (b : ℂ) ^ 2 * (6 * (τ : ℂ))))
      (jacobiTheta (6 * (τ : ℂ))) := by
    have hall : Summable (fun b : ℤ => Complex.exp (Real.pi * Complex.I * (b : ℂ) ^ 2 * (6 * (τ : ℂ)))) := by
      have hlt : Real.exp (-Real.pi * (6 * (τ : ℂ)).im) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h6im)
      have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * (6 * (τ : ℂ)).im) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt
      refine Summable.of_norm_bounded ?_ (fun b => norm_exp_mul_sq_le h6im b)
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat, by simpa using hnat⟩
    exact hall.hasSum
  have hsum_odd_a := jacobiTheta_odd_sum h2im
  rw [show 2 * (τ : ℂ) / 4 = (τ : ℂ) / 2 by ring] at hsum_odd_a
  have hsum_odd_b := jacobiTheta_odd_sum h6im
  rw [show 6 * (τ : ℂ) / 4 = 3 * (τ : ℂ) / 2 by ring] at hsum_odd_b
  let g : ℤ × ℤ → ℂ := fun p =>
    Complex.exp (2 * Real.pi * Complex.I * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ) * (τ : ℂ))
  have hprod_even : HasSum (fun p : ℤ × ℤ => g (p.1, 2 * p.2))
      (jacobiTheta (2 * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ))) := by
    have hp := hsum_even_a.mul hsum_even_b (by
      have hlt2 : Real.exp (-Real.pi * (2 * (τ : ℂ)).im) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h2im)
      have hlt6 : Real.exp (-Real.pi * (6 * (τ : ℂ)).im) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h6im)
      have ha : Summable (fun a : ℤ => ‖Complex.exp (Real.pi * Complex.I * (a : ℂ) ^ 2 * (2 * (τ : ℂ)))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => norm_exp_mul_sq_le h2im a) ?_
        rw [summable_int_iff_summable_nat_and_neg]
        have h := summable_geometric_of_lt_one (Real.exp_pos _).le hlt2
        exact ⟨h, by simpa using h⟩
      have hb : Summable (fun b : ℤ => ‖Complex.exp (Real.pi * Complex.I * (b : ℂ) ^ 2 * (6 * (τ : ℂ)))‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => norm_exp_mul_sq_le h6im b) ?_
        rw [summable_int_iff_summable_nat_and_neg]
        have h := summable_geometric_of_lt_one (Real.exp_pos _).le hlt6
        exact ⟨h, by simpa using h⟩
      exact ((ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun p => (norm_mul _ _).symm).of_norm)
    let e_even : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    have hp' := (e_even.hasSum_iff).mpr hp
    refine hp'.congr_fun fun p => ?_
    change g (p.1, 2 * p.2) =
      Complex.exp (Real.pi * Complex.I * ((p.1 + p.2 : ℤ) : ℂ) ^ 2 * (2 * (τ : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ((p.2 : ℤ) : ℂ) ^ 2 * (6 * (τ : ℂ)))
    rw [← Complex.exp_add]
    dsimp only [g]
    congr 1
    push_cast
    ring
  have hprod_odd : HasSum (fun p : ℤ × ℤ => g (p.1, 2 * p.2 + 1))
      ((jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) *
        (jacobiTheta (3 * (τ : ℂ) / 2) - jacobiTheta (6 * (τ : ℂ)))) := by
    have hnorm_odd : ∀ (z : ℂ) (hz : 0 < z.im),
        Summable (fun k : ℤ => ‖Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * z / 4)‖) := by
      intro z hz
      have hz4 : 0 < (z / 4).im := by
        rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos (by norm_num) hz
      have hlt : Real.exp (-Real.pi * (z / 4).im) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz4)
      have hnat : Summable (fun n : ℕ => Real.exp (-Real.pi * (z / 4).im) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt
      have hint : Summable (fun n : ℤ => Real.exp (-Real.pi * (z / 4).im) ^ n.natAbs) := by
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨hnat, by simpa using hnat⟩
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hint.comp_injective (show Function.Injective (fun k : ℤ => 2 * k + 1) from fun a b hab => by dsimp at hab; omega))
      have heq : Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * z / 4 =
          Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 4) := by ring
      rw [heq]
      exact norm_exp_mul_sq_le hz4 (2 * k + 1)
    have hp := hsum_odd_a.mul hsum_odd_b
      ((((hnorm_odd _ h2im).mul_of_nonneg (hnorm_odd _ h6im) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm).of_norm)
    let e_odd : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    have hp' := (e_odd.hasSum_iff).mpr hp
    refine hp'.congr_fun fun p => ?_
    change g (p.1, 2 * p.2 + 1) =
      Complex.exp (Real.pi * Complex.I * ((2 * (p.1 + p.2) + 1 : ℤ) : ℂ) ^ 2 * (2 * (τ : ℂ)) / 4) *
      Complex.exp (Real.pi * Complex.I * ((2 * p.2 + 1 : ℤ) : ℂ) ^ 2 * (6 * (τ : ℂ)) / 4)
    rw [← Complex.exp_add]
    dsimp only [g]
    congr 1
    push_cast
    ring
  have hsum_all : HasSum g (thetaA2 τ) := by
    let sPair : Set (ℤ × ℤ) := { p : ℤ × ℤ | p.2 % 2 = 0 }
    let eEvenP : ℤ × ℤ ≃ sPair :=
      { toFun := fun p => ⟨(p.1, 2 * p.2), by simp [sPair]⟩
        invFun := fun x => (x.1.1, x.1.2 / 2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun x => by
          apply Subtype.ext; ext
          · rfl
          · dsimp; have hx : x.1.2 % 2 = 0 := x.2; omega }
    let eOddP : ℤ × ℤ ≃ (sPairᶜ : Set (ℤ × ℤ)) :=
      { toFun := fun p => ⟨(p.1, 2 * p.2 + 1), by simp [sPair]⟩
        invFun := fun x => (x.1.1, (x.1.2 - 1) / 2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun x => by
          apply Subtype.ext; ext
          · rfl
          · dsimp; have hx : x.1.2 % 2 ≠ 0 := x.2; omega }
    have hsE : HasSum (g ∘ (↑) : sPair → ℂ) (jacobiTheta (2 * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ))) := by
      rw [← eEvenP.hasSum_iff]
      exact hprod_even
    have hsO : HasSum (g ∘ (↑) : (sPairᶜ : Set (ℤ × ℤ)) → ℂ)
        ((jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) *
          (jacobiTheta (3 * (τ : ℂ) / 2) - jacobiTheta (6 * (τ : ℂ)))) := by
      rw [← eOddP.hasSum_iff]
      exact hprod_odd
    exact hsE.add_compl hsO
  let fiber : ℤ × ℤ → ℕ := fun p => (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat
  have hfiber_sum : HasSum (fun n : ℕ => ∑' p : fiber ⁻¹' {n}, g p) (thetaA2 τ) :=
    hsum_all.tsum_fiberwise fiber
  refine hfiber_sum.congr_fun fun n => ?_
  let Sn : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p : ℤ × ℤ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ))
  have hset : fiber ⁻¹' {n} = (Sn : Set (ℤ × ℤ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Sn, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, fiber]
    have hnn : 0 ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
      nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
    constructor
    · intro hp
      have heq : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := by
        have := congrArg (fun k : ℕ => (k : ℤ)) hp
        rwa [Int.toNat_of_nonneg hnn] at this
      have h1 : 3 * p.1 ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (p.1 + 2 * p.2), heq]
      have h2 : 3 * p.2 ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (2 * p.1 + p.2), heq]
      have h1' : p.1 ^ 2 ≤ (n : ℤ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn <;> nlinarith
      have h2' : p.2 ^ 2 ≤ (n : ℤ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn <;> nlinarith
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, heq⟩
    · rintro ⟨_, heq⟩
      rw [heq, Int.toNat_natCast]
  have htsum : (∑' p : fiber ⁻¹' {n}, g p) = ∑ p ∈ Sn, g p := by
    have h1 : (∑' p : fiber ⁻¹' {n}, g p) = ∑' p : (Sn : Set (ℤ × ℤ)), g p :=
      tsum_congr_set_coe g hset
    rw [h1, tsum_fintype]
    exact Finset.sum_attach Sn g
  rw [htsum]
  have hconst : ∀ p ∈ Sn, g p = (Function.Periodic.qParam (1 : ℝ) τ) ^ n := by
    intro p hp
    simp only [Sn, Finset.mem_filter] at hp
    simp only [g, hp.2, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_one, div_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  rfl

end E1ChiNeg3

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

private lemma gamma0_le_of_dvd {M K : ℕ} (h : M ∣ K) : Gamma0 K ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact (Int.natCast_dvd_natCast.mpr h).trans hγ

private lemma mul_wt1_cuspForm {K : ℕ} [NeZero K] (h3K : 3 ∣ K)
    (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)
    (hf₁ : ∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
      ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * f₁ τ)
    (hE₁ : ∀ γ ∈ Gamma0 3, ∀ τ : ℍ,
      ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * E₁ τ) :
    ∃ h : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2,
      ∀ τ : ℍ, h τ = f₁ τ * E₁ τ := by
  have : NeZero 3 := ⟨by decide⟩
  let h : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2 :=
    { toFun := fun τ => f₁ τ * E₁ τ
      slash_action_eq' := by
        intro g hg
        rcases hg with ⟨γ, hγ, rfl⟩
        ext τ
        have hγ3 : γ ∈ Gamma0 3 := gamma0_le_of_dvd h3K hγ
        have hmul : (((fun z : ℍ => f₁ z * E₁ z) ∣[(2 : ℤ)] mapGL ℝ γ) τ) =
            ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ *
              ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ := by
          change (((f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] mapGL ℝ γ) τ = _
          rw [ModularForm.mul_slash]
          simp [Matrix.SpecialLinearGroup.det_mapGL]
        rw [hmul, hf₁ γ hγ τ, hE₁ γ hγ3 τ]
        split_ifs <;> ring
      holo' := f₁.holo'.mul E₁.holo'
      zero_at_cusps' := by
        intro c hc g hg
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
        have hc1K : IsCusp c ((Gamma1 K).map (mapGL ℝ)) :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hcSL
        have hc13 : IsCusp c ((Gamma1 3).map (mapGL ℝ)) :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hcSL
        have hzero : IsZeroAtImInfty (((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] g)) :=
          f₁.zero_at_cusps' hc1K g hg
        have hbdd : IsBoundedAtImInfty (((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] g)) :=
          E₁.bdd_at_cusps' hc13 g hg
        change IsZeroAtImInfty (((f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] g)
        rw [ModularForm.mul_slash]
        exact (hzero.mul_boundedAtFilter hbdd).smul _ }
  exact ⟨h, fun _ => rfl⟩

private lemma sign_eq (d : ℤ) (hd : (d : ZMod 3) ≠ 0) :
    ((if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0 : ℤ) : ℂ) =
      (if (d : ZMod 3) = 1 then (1 : ℂ) else -1) := by
  have h0 : d % 3 ≠ 0 := by
    intro h
    apply hd
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h
  have h1 : (d : ZMod 3) = 1 ↔ d % 3 = 1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff'] <;> norm_num
  by_cases h : d % 3 = 1
  · simp [h, h1.mpr h]
  · have h2 : d % 3 = 2 := by omega
    simp [h2, mt h1.mp h]

private lemma recover_coefficients (A B : PowerSeries ℂ)
    (hb0 : B.coeff 0 = 1) (hb : ∀ n : ℕ, ∃ m : ℕ, B.coeff n = (m : ℂ))
    (hfg : (Submodule.span ℤ (Set.range fun n : ℕ => (A * B).coeff n)).FG) :
    (Submodule.span ℤ (Set.range fun n : ℕ => A.coeff n)).FG := by
  let M := Submodule.span ℤ (Set.range fun n : ℕ => (A * B).coeff n)
  apply hfg.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  change A.coeff n ∈ M
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmain : (A * B).coeff n ∈ M := Submodule.subset_span ⟨n, rfl⟩
    have hsum : (∑ i ∈ Finset.range n, A.coeff i * B.coeff (n - i)) ∈ M := by
      refine M.sum_mem fun i hi => ?_
      obtain ⟨m, hm⟩ := hb (n - i)
      rw [hm, mul_comm]
      simpa only [zsmul_eq_mul, Int.cast_natCast] using
        M.smul_mem (m : ℤ) (ih i (Finset.mem_range.mp hi))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, hb0, mul_one] at hmain
    exact (M.add_mem_iff_right hsum).mp hmain

private lemma from_weight_two (K : ℕ) (hK : 0 < K) (h3K : 3 ∣ K)
    (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hchar : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (f₁ : ℍ → ℂ) ∣[(1 : ℤ)] γ =
        ((if γ 1 1 % 3 = 1 then 1 else if γ 1 1 % 3 = 2 then -1 else 0 : ℤ) : ℂ) •
          (f₁ : ℍ → ℂ)) :
    (Submodule.span ℤ (Set.range fun n : ℕ => (qExpansion 1 f₁).coeff n)).FG := by
  have : NeZero K := ⟨hK.ne'⟩
  have : NeZero 3 := ⟨by decide⟩
  let E₁ : ModularForm ((CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 1 :=
    { toFun := E1ChiNeg3.thetaA2
      slash_action_eq' := by
        intro g hg
        rcases hg with ⟨γ, hγ, rfl⟩
        have hγ_mem := (CongruenceSubgroup.Gamma1_mem 3 γ).mp hγ
        have hγ0 : γ ∈ CongruenceSubgroup.Gamma0 3 := by
          rw [CongruenceSubgroup.Gamma0_mem]
          exact hγ_mem.2.2
        funext τ
        have h := E1ChiNeg3.thetaA2_slash_Gamma0_3 γ hγ0 τ
        simp [hγ_mem.2.1] at h
        exact h
      holo' := E1ChiNeg3.thetaA2_holo
      bdd_at_cusps' := fun hc => E1ChiNeg3.thetaA2_bdd_at_cusps hc }
  have hΓ13 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma1 3).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    have h1 := ((CongruenceSubgroup.Gamma1 3).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1 3] at h1
  have hcoeff : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 E₁).coeff n = (E1ChiNeg3.rA2 n : ℂ) :=
    fun n => (ModularFormClass.qExpansion_coeff_unique (f := E₁) zero_lt_one hΓ13
      E1ChiNeg3.hasSum_thetaA2_qExpansion n).symm
  have hf₁_neb : ∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
      ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * f₁ τ := by
    intro γ hγ τ
    have hc : (γ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp (gamma0_le_of_dvd h3K hγ)
    have hd : (γ 1 1 : ZMod 3) ≠ 0 := by
      intro h0
      have hdet : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod 3) = 1 := by
        have h := γ.prop
        rw [Matrix.det_fin_two] at h
        rw [h] <;> rfl
      push_cast at hdet
      rw [h0, hc, mul_zero, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    have h := congrFun (hchar γ hγ) τ
    rw [Pi.smul_apply, smul_eq_mul, sign_eq _ hd] at h
    exact h
  have hE₁_neb : ∀ γ ∈ Gamma0 3, ∀ τ : ℍ,
      ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * E₁ τ :=
    E1ChiNeg3.thetaA2_slash_Gamma0_3
  obtain ⟨h, hh_eq⟩ := mul_wt1_cuspForm h3K f₁ E₁ hf₁_neb hE₁_neb
  have hh_fun : (h : ℍ → ℂ) = (f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ) := funext hh_eq
  have hΓ1K : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h1 := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h1
  have hqmul : qExpansion 1 h = qExpansion 1 f₁ * qExpansion 1 E₁ := by
    rw [hh_fun]
    exact UpperHalfPlane.qExpansion_mul
      (ModularFormClass.analyticAt_cuspFunction_zero f₁ one_pos hΓ1K)
      (ModularFormClass.analyticAt_cuspFunction_zero E₁ one_pos hΓ13)
  have htwo := allWeightTwo K hK h
  rw [hqmul] at htwo
  refine recover_coefficients (qExpansion 1 f₁) (qExpansion 1 E₁) ?_
    (fun n => ⟨E1ChiNeg3.rA2 n, hcoeff n⟩) htwo
  rw [hcoeff 0, E1ChiNeg3.rA2_zero, Nat.cast_one]

end WeightOneThetaTransfer

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2]
  intro K hK h3K f hf
  exact WeightOneThetaTransfer.from_weight_two K hK h3K f hf
