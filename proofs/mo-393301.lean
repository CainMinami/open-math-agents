import OMAStatements.S_mo_393301
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of `OMA.S_mo_393301.main` (MathOverflow 393301):
Every `w ∈ C_c^∞(D)` satisfying `(1 - r²)² Δw + w = 0` on the open unit disc `D ⊂ ℝ²` vanishes
identically.

Method (Picone / divergence identity):
For a direction `e` put `V = w (∂_e w + (p · e) w / (1 - r²))`. Then `V` is `C¹` with compact
support, so `∫ ∂_e V = 0` for a coordinate direction `e` (Fubini and the fundamental theorem of
calculus on each coordinate line). The PDE gives
  `∂_x V₁ + ∂_y V₂ = (∂_x w + x w / (1 - r²))² + (∂_y w + y w / (1 - r²))² + w² / (1 - r²) ≥ 0`,
a continuous compactly supported function of integral zero, which is positive where `w ≠ 0`.
-/

namespace OMA.P_mo_393301

open OMA.S_mo_393301 MeasureTheory
open scoped ContDiff

private lemma partialX_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialX f = fun p => fderiv ℝ f p (1, 0) :=
  funext fun p => ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma partialY_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialY f = fun p => fderiv ℝ f p (0, 1) :=
  funext fun p => ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma contDiff_dir {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (e : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p e) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma intzero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {e : ℝ × ℝ} {φ : ℝ → ℝ × ℝ} {π : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hπ : Continuous π)
    (h : ∀ t, π (φ t) = t) (hd : ∀ t, HasDerivAt φ e t) : ∫ t, fderiv ℝ f (φ t) e = 0 := by
  have hsl : ∀ g : ℝ × ℝ → ℝ, Continuous g → HasCompactSupport g → Integrable (g ∘ φ) :=
    fun g hg hgs => (hg.comp hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hgs.isCompact.image hπ) fun t ht =>
        image_eq_zero_of_notMem_tsupport (f := g) fun h' => ht ⟨_, h', h t⟩)
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hf.differentiable one_ne_zero (φ t)).hasFDerivAt.comp_hasDerivAt t (hd t))
    (hsl _ ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hs.fderiv_apply ℝ e))
    (hsl f hf.continuous hs)

private lemma key {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    (hsub : tsupport w ⊆ unitDisc) (e : ℝ × ℝ) :
    ∃ V : ℝ × ℝ → ℝ, ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ ∀ p : ℝ × ℝ,
      fderiv ℝ V p e = fderiv ℝ w p e ^ 2 + w p * fderiv ℝ (fun q => fderiv ℝ w q e) p e +
        ((e.1 ^ 2 + e.2 ^ 2) * w p ^ 2 + 2 * (p.1 * e.1 + p.2 * e.2) * w p * fderiv ℝ w p e) *
          (1 - (p.1 ^ 2 + p.2 ^ 2))⁻¹ +
        2 * (p.1 * e.1 + p.2 * e.2) ^ 2 * w p ^ 2 * (1 - (p.1 ^ 2 + p.2 ^ 2))⁻¹ ^ 2 := by
  let V : ℝ × ℝ → ℝ := fun p => w p * (fderiv ℝ w p e +
    (p.1 * e.1 + p.2 * e.2) * w p * (1 - (p.1 ^ 2 + p.2 ^ 2))⁻¹)
  have hV0 : ∀ p ∉ tsupport w, V =ᶠ[nhds p] 0 := fun p hp =>
    (notMem_tsupport_iff_eventuallyEq.1 hp).mono fun q hq => by simp [V, hq]
  have h1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have h2 : ContDiff ℝ 1 (fun q => fderiv ℝ w q e) := (contDiff_dir hw e).of_le (by simp)
  have hne : ∀ p ∈ tsupport w, 1 - (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := fun p hp => (sub_pos.2 (hsub hp)).ne'
  have hV : ContDiff ℝ 1 V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport w
    · have := hne p hp
      dsimp only [V]
      fun_prop (disch := assumption)
    · exact contDiffAt_const.congr_of_eventuallyEq (hV0 p hp)
  refine ⟨V, hV, hs.mul_right, fun p => ?_⟩
  by_cases hp : p ∈ tsupport w
  · have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have hd := (h1.differentiable one_ne_zero p).hasFDerivAt
    have h : HasFDerivAt V _ p := hd.mul ((h2.differentiable one_ne_zero p).hasFDerivAt.add
      ((((hx.mul_const e.1).add (hy.mul_const e.2)).mul hd).mul
        ((hasDerivAt_inv (hne p hp)).comp_hasFDerivAt p (((hx.pow 2).add (hy.pow 2)).const_sub 1))))
    simp [h.fderiv]
    ring
  · simp [(hV0 p hp).fderiv_eq, fderiv_of_notMem_tsupport ℝ hp, image_eq_zero_of_notMem_tsupport hp]

end OMA.P_mo_393301

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_393301.main := by
  open OMA.S_mo_393301 OMA.P_mo_393301 MeasureTheory in
  intro w hw hsupp htsupp hpde p
  by_contra hwp
  obtain ⟨V, hV, hVs, hg⟩ := key hw hsupp htsupp (1, 0)
  obtain ⟨U, hU, hUs, hk⟩ := key hw hsupp htsupp (0, 1)
  set g := fun q => fderiv ℝ V q (1, 0)
  set k := fun q => fderiv ℝ U q (0, 1)
  have hgc : Continuous g := (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hkc : Continuous k := (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs : HasCompactSupport g := hVs.fderiv_apply ℝ _
  have hks : HasCompactSupport k := hUs.fderiv_apply ℝ _
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have hg0 : ∫ q, g q = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hgi]
    simp [g, fun y => intzero hV hVs (φ := fun x => (x, y)) (e := (1, 0)) (by fun_prop)
      continuous_fst (fun _ => rfl) fun t => (hasDerivAt_id t).prodMk (hasDerivAt_const t y)]
  have hk0 : ∫ q, k q = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ hki]
    simp [k, fun x => intzero hU hUs (φ := fun y => (x, y)) (e := (0, 1)) (by fun_prop)
      continuous_snd (fun _ => rfl) fun t => (hasDerivAt_const t x).prodMk (hasDerivAt_id t)]
  have hpos : ∀ q ∈ tsupport w, 0 < 1 - (q.1 ^ 2 + q.2 ^ 2) := fun q hq => sub_pos.2 (htsupp hq)
  have hG : ∀ q ∈ tsupport w, g q + k q =
      (fderiv ℝ w q (1, 0) + q.1 * w q * (1 - (q.1 ^ 2 + q.2 ^ 2))⁻¹) ^ 2 +
      (fderiv ℝ w q (0, 1) + q.2 * w q * (1 - (q.1 ^ 2 + q.2 ^ 2))⁻¹) ^ 2 +
      w q ^ 2 * (1 - (q.1 ^ 2 + q.2 ^ 2))⁻¹ := by
    intro q hq
    have := (hpos q hq).ne'
    have h := hpde q (htsupp hq)
    rw [laplacian, partialX_eq hw, partialY_eq hw, partialX_eq (contDiff_dir hw _),
      partialY_eq (contDiff_dir hw _)] at h
    simp only [g, k, hg, hk]
    field_simp
    linear_combination w q * h
  have hnn : 0 ≤ fun q => g q + k q := fun q => by
    by_cases hq : q ∈ tsupport w
    · have := hpos q hq
      simp only [Pi.zero_apply, hG q hq]
      positivity
    · simp [g, k, hg, hk, fderiv_of_notMem_tsupport ℝ hq, image_eq_zero_of_notMem_tsupport hq]
  have := (hgc.add hkc).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := p)
    (hgs.add hks) hnn <| by
      have := hpos p (subset_tsupport w hwp)
      have : w p ≠ 0 := hwp
      rw [Pi.add_apply, hG p (subset_tsupport w hwp)]
      positivity
  simp [integral_add hgi hki, hg0, hk0] at this
