import OMAStatements.S_mo_315059_c2
import Mathlib

open OMA.S_mo_315059_c2

namespace Ribbon315059

/-- The function `1 - x² - y²` that defines the disk. -/
private noncomputable def rho (u : Plane) : ℝ := 1 - u.1 ^ 2 - u.2 ^ 2

private lemma rho_smooth : ContDiff ℝ (⊤ : ℕ∞) rho := by
  unfold rho; fun_prop

/-- Along the radius, `rho` has derivative `-2` at a point of the circle. -/
private lemma rho_radial {u : Plane} (hu : u ∈ circle) : fderiv ℝ rho u u = -2 := by
  have hu' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have h1 : HasFDerivAt (fun v : Plane => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : Plane => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun v : Plane => v.1 * v.1)
      (u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u := h1.mul h1
  have h4 : HasFDerivAt (fun v : Plane => v.2 * v.2)
      (u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) u := h2.mul h2
  have h := (h3.const_sub (1 : ℝ)).sub h4
  have e : rho = (fun v : Plane => (1 : ℝ) - v.1 * v.1 - v.2 * v.2) := by
    funext v; simp only [rho]; ring
  rw [e]
  refine (congrArg (fun L : Plane →L[ℝ] ℝ => L u) h.fderiv).trans ?_
  simp
  nlinarith

/-- A smooth positive weight which is `1` on `B` and at least `1 + 1/ε` on `A`. -/
private lemma exists_weight {A B : Set Plane} (hA : IsCompact A) (hAd : A ⊆ openDisk)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ u, 1 ≤ φ u) ∧ (∀ u ∈ B, φ u = 1) ∧
      ∀ u ∈ A, 1 < rho u * φ u := by
  obtain ⟨ε, hε, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ A, ε ≤ rho u := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn h rho_smooth.continuous.continuousOn
      refine ⟨rho a, ?_, fun u hu => hmin hu⟩
      have : a.1 ^ 2 + a.2 ^ 2 < 1 := hAd ha
      simp only [rho]; linarith
  obtain ⟨g, hg0, hg1, hg⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ Plane) hB hA.isClosed hAB.symm
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (g : Plane → ℝ) := g.contMDiff.contDiff
  refine ⟨fun u => 1 + ε⁻¹ * g u, contDiff_const.add (contDiff_const.mul hgs), ?_, ?_, ?_⟩
  · intro u
    have := mul_nonneg (inv_pos.2 hε).le (hg u).1
    linarith
  · intro u hu
    have : g u = 0 := hg0 hu
    simp [this]
  · intro u hu
    have h1 : g u = 1 := hg1 hu
    have h2 : ε * (1 + ε⁻¹) = ε + 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_right (hεA u hu) (by positivity : 0 ≤ 1 + ε⁻¹)
    simp only [h1, mul_one]
    linarith

end Ribbon315059

open Ribbon315059 in
theorem OMA.solution : type_of% @OMA.S_mo_315059_c2.main := by
  intro K f hf
  obtain ⟨A, B, hA, hAd, hB, hAB, hdouble⟩ := hf.ribbon
  obtain ⟨φ, hφ, hφ1, hφB, hφA⟩ := exists_weight hA hAd hB hAB
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun u => rho u * φ u) := rho_smooth.mul hφ
  have hhd : Differentiable ℝ (fun u => rho u * φ u) := hh.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.smooth.differentiable (by simp)
  have hlow : ∀ u ∈ B, rho u * φ u ≤ 1 := by
    intro u hu
    rw [hφB u hu, mul_one]
    simp only [rho]; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  refine ⟨fun u => rho u * φ u, hf.smooth.prodMk hh, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    by_contra hne
    have h1 : f u = f v := congrArg Prod.fst huv
    have h2 : rho u * φ u = rho v * φ v := congrArg Prod.snd huv
    rcases hdouble u hu v hv hne h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · linarith [hφA u ha, hlow v hb]
    · linarith [hφA v ha, hlow u hb]
  · intro u hu x y hxy
    rw [((hfd u).hasFDerivAt.prodMk (hhd u).hasFDerivAt).fderiv] at hxy
    exact hf.immersion u hu (congrArg Prod.fst hxy)
  · intro u hu
    have hu' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
    have : rho u = 0 := by simp only [rho]; linarith
    simp [this, hf.boundary hu]
  · intro u hu
    have hu' : u.1 ^ 2 + u.2 ^ 2 < 1 := hu
    have : 0 < rho u := by simp only [rho]; linarith
    exact mul_pos this (by linarith [hφ1 u])
  · intro u hu h0
    have hu' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
    have hr : rho u = 0 := by simp only [rho]; linarith
    have hd := ((rho_smooth.differentiable (by simp) u).hasFDerivAt.mul
      (hφ.differentiable (by simp) u).hasFDerivAt).fderiv
    have h0' : fderiv ℝ (fun v => rho v * φ v) u u = 0 := by
      have : fderiv ℝ (fun v => rho v * φ v) u = 0 := h0
      rw [this]; rfl
    have hd' : fderiv ℝ (fun v => rho v * φ v) u = _ := hd
    rw [hd'] at h0'
    simp [hr, rho_radial hu] at h0'
    linarith [hφ1 u]
