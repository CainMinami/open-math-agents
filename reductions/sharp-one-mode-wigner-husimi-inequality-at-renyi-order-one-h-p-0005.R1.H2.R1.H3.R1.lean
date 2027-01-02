import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1.H3.R1 of step sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1.H3
-- Credit: @knewberg
-- Finite odd-mass test for the unrestricted polynomial inequality.
-- The statements below are open. The implication and parity identity are proved here.
-- Background on unpenalized compactness and local stability: Zirun Nie, Sections 4 and 6,
-- https://github.com/GhoulRabbit/wigner-husimi-local/blob/3ca803aed1b1c4f150c110675a267c2becd3a98b/paper.tex
-- The parity calculation uses the L² reflection argument of @knewberg in R1.H2.R1.H1.

namespace OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1_H3_R1

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

lemma origin_parity {f : Wavefunction} (hf : IsWavefunction f) :
    Real.pi * pureWigner f 0 = 1 - 2 * ((∫ t : ℝ, ‖f t - f (-t)‖ ^ 2) / 4) := by
  have hg : MemLp (fun t : ℝ => f (-t)) 2 volume := by
    simpa [Function.comp_def] using hf.1.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
  have hn := (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).mp hf.1
  have hj := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hi : Integrable (fun t : ℝ => conj (f t) * f (-t)) volume := by
    refine ((hn.add hj).div_const 2).mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable hf.1.aestronglyMeasurable).mul
        hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖f y‖ - ‖f (-y)‖)]
  have hu : (∫ t : ℝ, ‖f t‖^2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hf.2
  have ht : (fun t : ℝ => ‖f t - f (-t)‖^2) =
      fun t => ‖f t‖^2 + ‖f (-t)‖^2 - 2*(conj (f t) * f (-t)).re := by
    funext t
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hri : Integrable (fun t : ℝ => (conj (f t) * f (-t)).re) volume := hi.re
  have he : (∫ t : ℝ, (conj (f t) * f (-t)).re) =
      (∫ t : ℝ, conj (f t) * f (-t)).re := integral_re hi
  have hw : pureWigner f 0 = (∫ t : ℝ, conj (f t) * f (-t)).re / Real.pi := by
    simp [pureWigner]
  rw [hw, mul_div_cancel₀ _ Real.pi_ne_zero,ht,integral_sub (show Integrable (fun t => ‖f t‖^2 + ‖f (-t)‖^2) volume from hn.add hj) (hri.const_mul 2),
    integral_add hn hj,integral_const_mul,he, integral_neg_eq_self (fun t : ℝ => ‖f t‖^2),hu]
  ring

-- Attainment above 1 for the ratio with a positive squared-depth penalty.
-- The bound is needed on polynomial Gaussians. The extremizer ranges over all
-- unit vectors with finite integrated Husimi amplitude.
def H1 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let D (f : Wavefunction) : ℝ := (max 0 (-(Real.pi * pureWigner f 0))) ^ 2
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  let Poly (g : Wavefunction) : Prop :=
    ∃ (N : ℕ) (a : ℕ → ℂ), ∀ t : ℝ,
      g t = (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k) *
        Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)
  ∀ d : ℝ, 0 < d → d ≤ 0.145 → ∃ C : ℝ, 1 ≤ C ∧
    (∀ g, IsWavefunction g → Poly g → L g + d * D g ≤ C * A g) ∧
    (1 < C → ∃ f, Ok f ∧ 0 < A f ∧ L f + d * D f = C * A f ∧
      ∀ u, Ok u → L u + d * D u ≤ C * A u)

-- A maximizer above 1 has appreciable depth at the penalty point and an
-- exponential moment about that same origin. The radius is in coherent units.
def H2 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let D (f : Wavefunction) : ℝ := (max 0 (-(Real.pi * pureWigner f 0))) ^ 2
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  let Y (f : Wavefunction) (x : PhaseSpace) : ℝ :=
    Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)
  let β : ℝ := Real.exp (-4000) / (64 * 10 ^ 48)
  ∀ d C : ℝ, 0 < d → d ≤ 0.145 → 1 < C →
    ∀ f, Ok f → 0 < A f → L f + d * D f = C * A f →
    (∀ u, Ok u → L u + d * D u ≤ C * A u) →
    β * A f ≤ D f ∧ Integrable (Y f) volume ∧
    (∫ x, Y f x) ≤ 8 * Real.exp (10 ^ 12 / 128000000) *
      (∫ x, Real.sqrt (pureHusimi f x))

-- Approximate two scale-invariant observables by the same finite expansion.
-- This step only uses the exponential moment, with no extremality assumption.
def H3 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let D (f : Wavefunction) : ℝ := (max 0 (-(Real.pi * pureWigner f 0))) ^ 2
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  let Y (f : Wavefunction) (x : PhaseSpace) : ℝ :=
    Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)
  let err (n : ℕ) : ℝ := 10 ^ 60 * Real.exp (-Real.sqrt n / 1024000000)
  ∀ f, Ok f → 0 < A f → Integrable (Y f) volume →
    (∫ x, Y f x) ≤ 8 * Real.exp (10 ^ 12 / 128000000) *
      (∫ x, Real.sqrt (pureHusimi f x)) →
    ∀ n : ℕ, 10 ^ 26 ≤ n → ∃ g, IsWavefunction g ∧
      (∃ a : ℕ → ℂ, ∀ t : ℝ, g t =
        (∑ k ∈ Finset.range (n + 1), a k * (t : ℂ) ^ k) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) ∧
      0 < A g ∧ |L f / A f - L g / A g| ≤ 9 * err n ∧
      |D f / A f - D g / A g| ≤ 12 * err n

-- One finite cut-off and one coefficient with a positive tolerance.
-- The odd mass O is the squared norm of the odd projection of g.
def H4 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let O (g : Wavefunction) : ℝ := (∫ t : ℝ, ‖g t - g (-t)‖ ^ 2) / 4
  let β : ℝ := Real.exp (-4000) / (64 * 10 ^ 48)
  let err (n : ℕ) : ℝ := 10 ^ 60 * Real.exp (-Real.sqrt n / 1024000000)
  ∃ (c : ℝ) (n : ℕ), 0 < c ∧ c ≤ 0.145 ∧ 10 ^ 26 ≤ n ∧ 48 * err n ≤ c * β ∧
    ∀ g, IsWavefunction g →
      (∃ a : ℕ → ℂ, ∀ t : ℝ, g t =
        (∑ k ∈ Finset.range (n + 1), a k * (t : ℂ) ^ k) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) →
      L g + c * (max 0 (2 * O g - 1)) ^ 2 ≤ (1 + c * β / 4) * A g

-- Compare the coefficient c/2 on the extremizer to c on the finite test.
-- This proves a positive odd-mass margin in addition to the requested bound.
theorem odd_margin : H1 → H2 → H3 → H4 →
    ∃ d : ℝ, 0 < d ∧ ∀ g : Wavefunction, IsWavefunction g →
      (∃ (N : ℕ) (a : ℕ → ℂ), ∀ t : ℝ,
        g t = (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) →
      (∫ x : PhaseSpace, |pureWigner g x|) +
        d * (max 0 (2 * ((∫ t : ℝ, ‖g t - g (-t)‖ ^ 2) / 4) - 1)) ^ 2 ≤
        (∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)) ^ 2 / (8 * Real.pi) := by
  intro attain localize approx test
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let D (f : Wavefunction) : ℝ := (max 0 (-(Real.pi * pureWigner f 0))) ^ 2
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  let O (g : Wavefunction) : ℝ := (∫ t : ℝ, ‖g t - g (-t)‖ ^ 2) / 4
  let β : ℝ := Real.exp (-4000) / (64 * 10 ^ 48)
  let err (n : ℕ) : ℝ := 10 ^ 60 * Real.exp (-Real.sqrt n / 1024000000)
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨c,n,hc,hc',hn,ht,hfinite⟩ := test
  change 48 * err n ≤ c * β at ht
  have he : 0 ≤ err n := by unfold err; positivity
  have hd : 0 < c/2 := by positivity
  have hd' : c/2 ≤ 0.145 := by linarith
  obtain ⟨C,hC,hpoly,hex⟩ := attain (c/2) hd hd'
  have hp (g : Wavefunction) (hg : IsWavefunction g) :
      D g = (max 0 (2 * O g - 1)) ^ 2 := by
    unfold D O
    rw [origin_parity hg, neg_sub]
  have hle : C ≤ 1 := by
    by_contra! habove
    obtain ⟨f,hf,ha,heq,hbound⟩ := hex habove
    obtain ⟨hdeep,hi,hw⟩ := localize (c/2) C hd hd' habove f hf ha heq hbound
    obtain ⟨g,hg,hdeg,hag,hl,hj⟩ := approx f hf ha hi hw n hn
    change 0 < A f at ha
    change 0 < A g at hag
    change L f + c/2 * D f = C * A f at heq
    change β * A f ≤ D f at hdeep
    change |L f / A f - L g / A g| ≤ 9 * err n at hl
    change |D f / A f - D g / A g| ≤ 12 * err n at hj
    have htest : L g + c * D g ≤ (1 + c*β/4) * A g := by
      rw [hp g hg]
      exact hfinite g hg hdeg
    have hu : L g / A g + c * (D g / A g) ≤ 1 + c*β/4 := by
      rw [← mul_div_assoc, ← add_div]
      exact (div_le_iff₀ hag).mpr htest
    have hlower : L f / A f + c/2 * (D f / A f) = C := by
      rw [← mul_div_assoc, ← add_div]
      exact (div_eq_iff ha.ne').mpr heq
    have hb : β ≤ D f / A f := (le_div_iff₀ ha).mpr hdeep
    have hcβ := mul_pos hc hβ
    linarith only [habove,ht,he,hu,hlower,(abs_le.mp hl).2,hcβ,
      mul_le_mul_of_nonneg_left hb hc.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hj).2 hc.le,
      mul_le_mul_of_nonneg_right hc' he]
  refine ⟨c/2,hd,?_⟩
  intro g hg hdeg
  have h : L g + c/2 * D g ≤ C * A g := hpoly g hg hdeg
  rw [hp g hg, le_antisymm hle hC, one_mul] at h
  exact h

theorem main : H1 → H2 → H3 → H4 → OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨d,hd,hw⟩ := odd_margin h1 h2 h3 h4
  intro g hg hpoly
  exact (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))).trans (hw g hg hpoly)

end OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1_H3_R1
