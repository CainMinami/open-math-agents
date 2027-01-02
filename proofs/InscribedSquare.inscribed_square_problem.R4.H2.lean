import OMAReductions.R_InscribedSquare_inscribed_square_problem_R4

/-
Step InscribedSquare.inscribed_square_problem.R4.H2:
Centrally-symmetric star-shaped Jordan curves (Emch 1913 / Christensen 1950):
every continuous Jordan curve centrally symmetric around a point `c` not on the curve
such that every ray from `c` meets the curve at a unique positive radius admits an
inscribed square.
-/

namespace OMA.Proof_InscribedSquare_inscribed_square_problem_R4_H2

open Topology InscribedSquare
open OMA.R_InscribedSquare_inscribed_square_problem_R4

/-- Unit complex number associated to a nonzero point `p ∈ ℝ²`. -/
private noncomputable def radialDir (p : EuclideanSpace ℝ (Fin 2)) (hp : p ≠ 0) : Circle :=
  ⟨⟨p 0 / ‖p‖, p 1 / ‖p‖⟩, by
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ({ re := p 0 / ‖p‖, im := p 1 / ‖p‖ } : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    dsimp
    have hsum : (p 0 / ‖p‖) ^ 2 + (p 1 / ‖p‖) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hpos.ne')]
    rw [hsum, Real.sqrt_one]⟩

end OMA.Proof_InscribedSquare_inscribed_square_problem_R4_H2

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R4.H2 := by
  intro γ hγ hstar
  open Topology InscribedSquare
    OMA.R_InscribedSquare_inscribed_square_problem_R4
    OMA.Proof_InscribedSquare_inscribed_square_problem_R4_H2 in
  obtain ⟨c, hne_c, hcent, hray⟩ := hstar
  let p : Circle → EuclideanSpace ℝ (Fin 2) := fun z => γ z - c
  have hp_ne : ∀ z : Circle, p z ≠ 0 := fun z h => hne_c z (sub_eq_zero.mp h)
  have hp_cont : Continuous p := hγ.continuous.sub continuous_const
  let π : Circle → Circle := fun z => radialDir (p z) (hp_ne z)
  have hπ_cont : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    have hre_cont : Continuous (fun z : Circle => p z 0 / ‖p z‖) :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hp_cont).div
        hp_cont.norm (fun z => (norm_pos_iff.mpr (hp_ne z)).ne')
    have him_cont : Continuous (fun z : Circle => p z 1 / ‖p z‖) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hp_cont).div
        hp_cont.norm (fun z => (norm_pos_iff.mpr (hp_ne z)).ne')
    have hc_cont : Continuous (fun z : Circle =>
        ((p z 0 / ‖p z‖ : ℝ) : ℂ) + ((p z 1 / ‖p z‖ : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hre_cont).add
        ((Complex.continuous_ofReal.comp him_cont).mul continuous_const)
    have heq : (fun z : Circle => ((π z : ℂ))) =
        fun z => ((p z 0 / ‖p z‖ : ℝ) : ℂ) + ((p z 1 / ‖p z‖ : ℝ) : ℂ) * Complex.I := by
      funext z
      apply Complex.ext <;> simp [π, radialDir]
    change Continuous (fun z : Circle => ((π z : ℂ)))
    rw [heq]
    exact hc_cont
  have hπ_coords : ∀ z : Circle,
      ((π z : ℂ)).re = p z 0 / ‖p z‖ ∧ ((π z : ℂ)).im = p z 1 / ‖p z‖ := fun z => ⟨rfl, rfl⟩
  have hπ_bij : Function.Bijective π := by
    constructor
    · intro z₁ z₂ heq
      have hre : p z₁ 0 / ‖p z₁‖ = p z₂ 0 / ‖p z₂‖ :=
        congrArg (fun u : Circle => (u : ℂ).re) heq
      have him : p z₁ 1 / ‖p z₁‖ = p z₂ 1 / ‖p z₂‖ :=
        congrArg (fun u : Circle => (u : ℂ).im) heq
      let θ : ℝ := Complex.arg (π z₁ : ℂ)
      have hnorm_u : ‖(π z₁ : ℂ)‖ = 1 := Circle.norm_coe (π z₁)
      have hcos : Real.cos θ = p z₁ 0 / ‖p z₁‖ := by
        rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hnorm_u; norm_num at hnorm_u),
          hnorm_u, div_one]; rfl
      have hsin : Real.sin θ = p z₁ 1 / ‖p z₁‖ := by
        rw [Complex.sin_arg, hnorm_u, div_one]; rfl
      have hr1_pos : 0 < ‖p z₁‖ := norm_pos_iff.mpr (hp_ne z₁)
      have hr2_pos : 0 < ‖p z₂‖ := norm_pos_iff.mpr (hp_ne z₂)
      have hz1_ray : 0 < ‖p z₁‖ ∧ ∃ z : Circle,
          γ z 0 - c 0 = ‖p z₁‖ * Real.cos θ ∧ γ z 1 - c 1 = ‖p z₁‖ * Real.sin θ := by
        refine ⟨hr1_pos, z₁, ?_, ?_⟩
        · rw [hcos, mul_div_cancel₀ _ hr1_pos.ne']; rfl
        · rw [hsin, mul_div_cancel₀ _ hr1_pos.ne']; rfl
      have hz2_ray : 0 < ‖p z₂‖ ∧ ∃ z : Circle,
          γ z 0 - c 0 = ‖p z₂‖ * Real.cos θ ∧ γ z 1 - c 1 = ‖p z₂‖ * Real.sin θ := by
        refine ⟨hr2_pos, z₂, ?_, ?_⟩
        · rw [hcos, hre, mul_div_cancel₀ _ hr2_pos.ne']; rfl
        · rw [hsin, him, mul_div_cancel₀ _ hr2_pos.ne']; rfl
      obtain ⟨r₀, _, huniq⟩ := hray θ
      have hr_eq : ‖p z₁‖ = ‖p z₂‖ := (huniq _ hz1_ray).trans (huniq _ hz2_ray).symm
      have hp_eq : p z₁ = p z₂ := by
        ext i; fin_cases i
        · have := congrArg (· * ‖p z₁‖) hre
          rw [div_mul_cancel₀ _ hr1_pos.ne', hr_eq, div_mul_cancel₀ _ hr2_pos.ne'] at this
          exact this
        · have := congrArg (· * ‖p z₁‖) him
          rw [div_mul_cancel₀ _ hr1_pos.ne', hr_eq, div_mul_cancel₀ _ hr2_pos.ne'] at this
          exact this
      have hγ_eq : γ z₁ = γ z₂ := by
        have := congrArg (· + c) hp_eq
        simpa [p] using this
      exact hγ.injective hγ_eq
    · intro u
      let θ : ℝ := Complex.arg (u : ℂ)
      have hnorm_u : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
      have hcos : Real.cos θ = (u : ℂ).re := by
        rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hnorm_u; norm_num at hnorm_u),
          hnorm_u, div_one]
      have hsin : Real.sin θ = (u : ℂ).im := by
        rw [Complex.sin_arg, hnorm_u, div_one]
      obtain ⟨r, ⟨hr_pos, z, hz0, hz1⟩, _⟩ := hray θ
      have hnorm_p : ‖p z‖ = r := by
        refine (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (γ z 0 - c 0) ^ 2 + (γ z 1 - c 1) ^ 2 = r ^ 2
        rw [hz0, hz1]
        have hcs := Real.cos_sq_add_sin_sq θ
        linear_combination r ^ 2 * hcs
      refine ⟨z, ?_⟩
      apply Subtype.ext
      apply Complex.ext
      · change p z 0 / ‖p z‖ = (u : ℂ).re
        rw [hnorm_p, ← hcos]
        change (γ z 0 - c 0) / r = Real.cos θ
        rw [hz0, mul_div_cancel_left₀ _ hr_pos.ne']
      · change p z 1 / ‖p z‖ = (u : ℂ).im
        rw [hnorm_p, ← hsin]
        change (γ z 1 - c 1) / r = Real.sin θ
        rw [hz1, mul_div_cancel_left₀ _ hr_pos.ne']
  let e : Circle ≃ₜ Circle :=
    hπ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hπ_bij)
  have he_symm_apply : ∀ u : Circle, π (e.symm u) = u := fun u => e.apply_symm_apply u
  let rad : ℝ → ℝ := fun θ => ‖p (e.symm (Circle.exp θ))‖
  have hrad_cont : Continuous rad := by
    dsimp [rad]
    exact hp_cont.norm.comp (e.symm.continuous.comp Circle.exp.continuous)
  have hrad_pos : ∀ θ : ℝ, 0 < rad θ := fun θ => norm_pos_iff.mpr (hp_ne _)
  have hrad_coords : ∀ θ : ℝ,
      γ (e.symm (Circle.exp θ)) 0 - c 0 = rad θ * Real.cos θ ∧
      γ (e.symm (Circle.exp θ)) 1 - c 1 = rad θ * Real.sin θ := by
    intro θ
    have hπeq : π (e.symm (Circle.exp θ)) = Circle.exp θ := he_symm_apply (Circle.exp θ)
    have hre : p (e.symm (Circle.exp θ)) 0 / rad θ = Real.cos θ := by
      have := congrArg (fun u : Circle => (u : ℂ).re) hπeq
      simpa [π, radialDir, rad, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
    have him : p (e.symm (Circle.exp θ)) 1 / rad θ = Real.sin θ := by
      have := congrArg (fun u : Circle => (u : ℂ).im) hπeq
      simpa [π, radialDir, rad, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
    constructor
    · change p (e.symm (Circle.exp θ)) 0 = rad θ * Real.cos θ
      rw [← hre, mul_div_cancel₀ _ (hrad_pos θ).ne']
    · change p (e.symm (Circle.exp θ)) 1 = rad θ * Real.sin θ
      rw [← him, mul_div_cancel₀ _ (hrad_pos θ).ne']
  have hrad_periodic : ∀ θ : ℝ, rad (θ + Real.pi) = rad θ := by
    intro θ
    let z := e.symm (Circle.exp θ)
    obtain ⟨w, hw0, hw1⟩ := hcent z
    have hnorm_w : ‖p w‖ = ‖p z‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (γ w 0 - c 0) ^ 2 + (γ w 1 - c 1) ^ 2 = (γ z 0 - c 0) ^ 2 + (γ z 1 - c 1) ^ 2
      rw [hw0, hw1]; ring
    have hπw : π w = Circle.exp (θ + Real.pi) := by
      have hz := hrad_coords θ
      apply Subtype.ext
      apply Complex.ext
      · change (γ w 0 - c 0) / ‖p w‖ = ((Circle.exp (θ + Real.pi) : ℂ)).re
        rw [hw0, hnorm_w, hz.1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi]
        change -(rad θ * Real.cos θ) / rad θ = -Real.cos θ
        rw [neg_div, mul_div_cancel_left₀ _ (hrad_pos θ).ne']
      · change (γ w 1 - c 1) / ‖p w‖ = ((Circle.exp (θ + Real.pi) : ℂ)).im
        rw [hw1, hnorm_w, hz.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi]
        change -(rad θ * Real.sin θ) / rad θ = -Real.sin θ
        rw [neg_div, mul_div_cancel_left₀ _ (hrad_pos θ).ne']
    have hw_eq : e.symm (Circle.exp (θ + Real.pi)) = w := by
      rw [← hπw]
      exact e.symm_apply_apply w
    change ‖p (e.symm (Circle.exp (θ + Real.pi)))‖ = ‖p z‖
    rw [hw_eq, hnorm_w]
  let g : ℝ → ℝ := fun θ => rad θ - rad (θ + Real.pi / 2)
  have hg_cont : Continuous g :=
    hrad_cont.sub (hrad_cont.comp (continuous_id.add continuous_const))
  have hg_anti : g (Real.pi / 2) = -g 0 := by
    dsimp [g]
    have hadd : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    rw [hadd, hrad_periodic 0, zero_add]
    ring
  have hzero : ∃ θ₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g θ₀ = 0 := by
    have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    by_cases h0 : g 0 ≤ 0
    · have h1 : 0 ≤ g (Real.pi / 2) := by linarith
      exact intermediate_value_Icc hle hg_cont.continuousOn ⟨h0, h1⟩
    · have h0' : 0 ≤ g 0 := le_of_not_ge h0
      have h1 : g (Real.pi / 2) ≤ 0 := by linarith
      exact intermediate_value_Icc' hle hg_cont.continuousOn ⟨h1, h0'⟩
  obtain ⟨θ₀, _, hg0⟩ := hzero
  have hR_eq : rad (θ₀ + Real.pi / 2) = rad θ₀ := (sub_eq_zero.mp hg0).symm
  let R : ℝ := rad θ₀
  have hR_pos : 0 < R := hrad_pos θ₀
  let t₁ : Circle := e.symm (Circle.exp θ₀)
  let t₂ : Circle := e.symm (Circle.exp (θ₀ + Real.pi / 2))
  let t₃ : Circle := e.symm (Circle.exp (θ₀ + Real.pi))
  let t₄ : Circle := e.symm (Circle.exp (θ₀ + Real.pi / 2 + Real.pi))
  have h1 := hrad_coords θ₀
  have h2 := hrad_coords (θ₀ + Real.pi / 2)
  have h3 := hrad_coords (θ₀ + Real.pi)
  have h4 := hrad_coords (θ₀ + Real.pi / 2 + Real.pi)
  have hr2 : rad (θ₀ + Real.pi / 2) = R := hR_eq
  have hr3 : rad (θ₀ + Real.pi) = R := hrad_periodic θ₀
  have hr4 : rad (θ₀ + Real.pi / 2 + Real.pi) = R := (hrad_periodic (θ₀ + Real.pi / 2)).trans hR_eq
  rw [hr2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h2
  rw [hr3, Real.cos_add_pi, Real.sin_add_pi] at h3
  rw [hr4, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h4
  have e10 : γ t₁ 0 = c 0 + R * Real.cos θ₀ := by linarith [h1.1]
  have e11 : γ t₁ 1 = c 1 + R * Real.sin θ₀ := by linarith [h1.2]
  have e20 : γ t₂ 0 = c 0 - R * Real.sin θ₀ := by linarith [h2.1]
  have e21 : γ t₂ 1 = c 1 + R * Real.cos θ₀ := by linarith [h2.2]
  have e30 : γ t₃ 0 = c 0 - R * Real.cos θ₀ := by linarith [h3.1]
  have e31 : γ t₃ 1 = c 1 - R * Real.sin θ₀ := by linarith [h3.2]
  have e40 : γ t₄ 0 = c 0 + R * Real.sin θ₀ := by linarith [h4.1]
  have e41 : γ t₄ 1 = c 1 - R * Real.cos θ₀ := by linarith [h4.2]
  refine ⟨t₁, t₂, t₃, t₄, isRectangle_one_of_coords (γ t₁) (γ t₂) (γ t₃) (γ t₄) ?_ ?_ ?_ ?_⟩
  · ext i; fin_cases i
    · change γ t₁ 0 + γ t₃ 0 = γ t₂ 0 + γ t₄ 0; linarith
    · change γ t₁ 1 + γ t₃ 1 = γ t₂ 1 + γ t₄ 1; linarith
  · intro heq
    have hd0 : dist (γ t₁) (γ t₂) ^ 2 = 0 := by rw [heq, dist_self]; norm_num
    rw [dist_sq_fin2, e10, e11, e20, e21] at hd0
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have h2R : 2 * R ^ 2 = 0 := by linear_combination hd0 - 2 * R ^ 2 * hcs
    nlinarith
  · rw [dist_sq_fin2, dist_sq_fin2, e10, e11, e20, e21, e30, e31]; ring
  · rw [dist_sq_fin2, dist_sq_fin2, e10, e11, e20, e21, e30, e31, e40, e41]; ring
