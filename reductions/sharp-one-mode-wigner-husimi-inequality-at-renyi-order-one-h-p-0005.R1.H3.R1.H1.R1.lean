import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

-- Reduction sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H3.R1.H1.R1
-- Credit: @knewberg
-- Strictness from extremal attainment, quantitative polynomial approximation
-- of extremizers, and an inverse-degree gap for finite Hermite expansions.
-- The analytic motivation for attainment is Zirun Nie, Section 4,
-- https://github.com/GhoulRabbit/wigner-husimi-local/blob/3ca803aed1b1c4f150c110675a267c2becd3a98b/paper.tex

namespace OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1_H1_R1

open MeasureTheory
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

-- An optimal upper factor. Above one it is attained on a negative vector.
def H1 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  ∃ C : ℝ, 1 ≤ C ∧ (∀ f, Ok f → L f ≤ C * A f) ∧
    (1 < C → ∃ f, Ok f ∧ L f = C * A f ∧ ∃ z, pureWigner f z < 0)

-- Approximate the three observables of a maximizing vector at arbitrarily
-- large cutoffs. The rate is only required at a maximizer.
def H2 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  ∀ (C : ℝ), 1 ≤ C → (∀ g, Ok g → L g ≤ C * A g) →
    ∀ f, Ok f → L f = C * A f →
    ∀ (z : PhaseSpace) (N : ℕ), ∃ n : ℕ, N ≤ n ∧
      ∃ g : Wavefunction, Ok g ∧
        (∃ c : ℕ → ℂ, ∀ t : ℝ, g t =
          (∑ k ∈ Finset.range (n + 1), c k * (t : ℂ) ^ k) *
            Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) ∧
        |A g - A f| ≤ (1 / ((n : ℝ) + 1)) ^ 2 ∧
        |L g - L f| ≤ (1 / ((n : ℝ) + 1)) ^ 2 ∧
        |pureWigner g z - pureWigner f z| ≤ (1 / ((n : ℝ) + 1)) ^ 2

-- At a fixed negative witness and bounded integrated amplitude, the
-- required lower bound goes to zero with the polynomial cutoff.
def H3 : Prop :=
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  ∀ (z : PhaseSpace) (B η : ℝ), 0 < B → 0 < η →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : Wavefunction, IsWavefunction g →
      (∃ c : ℕ → ℂ, ∀ t : ℝ, g t =
        (∑ k ∈ Finset.range (n + 1), c k * (t : ℂ) ^ k) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) →
      A g ≤ B → pureWigner g z ≤ -η → 1 / ((n : ℝ) + 1) ≤ A g - L g

theorem main : H1 → H2 → H3 → OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1.H1 := by
  intro attain approx margin ψ hψ hQ hn
  let A (f : Wavefunction) : ℝ :=
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)
  let L (f : Wavefunction) : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  let Ok (f : Wavefunction) : Prop :=
    IsWavefunction f ∧ Integrable (fun x => Real.sqrt (pureHusimi f x)) volume
  change L ψ < A ψ
  by_contra! hfail
  obtain ⟨C, hC, bound, witness⟩ := attain
  change ∀ g, Ok g → L g ≤ C * A g at bound
  have hext : ∃ f, Ok f ∧ L f = C * A f ∧ ∃ z, pureWigner f z < 0 := by
    rcases hC.eq_or_lt with h | h
    · have hu : Ok ψ := ⟨hψ, hQ⟩
      refine ⟨ψ, hu, le_antisymm (bound ψ hu) ?_, hn⟩
      rw [← h, one_mul]
      exact hfail
    · exact witness h
  obtain ⟨f, hf, heq, z, hz⟩ := hext
  have ha : 0 ≤ A f := by unfold A; positivity
  have hbad : A f ≤ L f := by
    rw [heq]
    exact le_mul_of_one_le_left ha hC
  let η := -pureWigner f z / 2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨N, hN⟩ := margin z (A f + 1) η (by linarith) hη
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (1 / η))
  obtain ⟨n, hn', g, hg, poly, hA, hL, hW⟩ :=
    approx C hC bound f hf heq z (max N K)
  change |A g - A f| ≤ (1 / ((n : ℝ) + 1)) ^ 2 at hA
  change |L g - L f| ≤ (1 / ((n : ℝ) + 1)) ^ 2 at hL
  have hKN : (K : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N K).trans hn')
  have h2 : 2 < (n : ℝ) + 1 := by linarith [le_max_left (2 : ℝ) (1 / η)]
  have hi : 1 / η < (n : ℝ) + 1 := by linarith [le_max_right (2 : ℝ) (1 / η)]
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h2
  have hsmall : t < η := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp hi
  have hsq : t ^ 2 < t := by nlinarith
  have hgb : A g ≤ A f + 1 := by linarith only [(abs_le.mp hA).2, hsq, ht2]
  have hgw : pureWigner g z ≤ -η := by
    have hneg : pureWigner f z = -2 * η := by unfold η; ring
    linarith only [(abs_le.mp hW).2, hneg, hsq, hsmall]
  have hgap : t ≤ A g - L g :=
    hN n ((le_max_left N K).trans hn') g hg.1 poly hgb hgw
  have hrate : 2 * t ^ 2 < t := by nlinarith
  linarith only [hgap, (abs_le.mp hA).2, (abs_le.mp hL).1, hbad, hrate]

end OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1_H1_R1
