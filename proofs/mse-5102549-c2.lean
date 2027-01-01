import OMAStatements.S_mse_5102549_c2
import Mathlib

namespace SqAux

open OMA.S_mse_5102549_c2 Complex

lemma norm_ge (ε : ℝ) (γ : Circle → ℂ) (h : ∀ z : Circle, ‖γ z - z‖ ≤ ε) (z : Circle) : 1 - ε ≤ ‖γ z‖ := by
  have h1 := norm_sub_norm_le (z : ℂ) (γ z)
  have h2 := h z
  rw [norm_sub_rev] at h2
  rw [Circle.norm_coe] at h1
  linarith

/-- a point whose quarter turns all lie in the set spans an inscribed square -/
lemma of_turns (K : Set ℂ) (c : ℝ) (q : ℂ) (hc : c ≤ ‖q‖) (h0 : q ∈ K) (h1 : I * q ∈ K)
    (h2 : -q ∈ K) (h3 : -(I * q) ∈ K) : ∃ a : ℝ, √2 * c ≤ a ∧ HasInscribedSquare K a := by
  refine ⟨‖(I - 1) * q‖, ?_, q, (I - 1) * q, rfl, h0, ?_, ?_, ?_⟩
  · have : ‖(I - 1 : ℂ)‖ = √2 := by
      rw [Complex.norm_def]
      congr 1
      simp [Complex.normSq_apply]; norm_num
    rw [norm_mul, this]
    gcongr
  · convert h1 using 1; ring
  · convert h2 using 1
    linear_combination q * I_mul_I
  · convert h3 using 1
    linear_combination q * I_mul_I

/-- the curve meets every line through the centre -/
lemma meets (ε : ℝ) (γ : Circle → ℂ) (he : ε < 1) (hγ : Continuous γ)
    (h : ∀ z : Circle, ‖γ z - z‖ ≤ ε) (w : Circle) : ∃ z : Circle, ∃ r : ℝ, γ z = r * (w : ℂ) := by
  let g : ℝ → ℝ := fun t => (γ (w * Circle.exp t) * (starRingEnd ℂ) (w : ℂ)).im
  have hg : Continuous g := by
    apply Complex.continuous_im.comp
    exact (hγ.comp (continuous_const.mul Circle.exp.continuous)).mul continuous_const
  have hw : (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  have key : ∀ t : ℝ, |g t - Real.sin t| ≤ ε := by
    intro t
    have e : g t - Real.sin t =
        ((γ (w * Circle.exp t) - (w * Circle.exp t : Circle)) * (starRingEnd ℂ) (w : ℂ)).im := by
      have : ((w * Circle.exp t : Circle) : ℂ) * (starRingEnd ℂ) (w : ℂ) = Complex.exp (t * I) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        linear_combination Complex.exp (t * I) * hw
      rw [sub_mul, this, Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    rw [e]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact h _
  have h1 : g (-(Real.pi / 2)) ≤ 0 := by
    have := (abs_le.1 (key (-(Real.pi / 2)))).2
    rw [Real.sin_neg, Real.sin_pi_div_two] at this
    linarith
  have h2 : 0 ≤ g (Real.pi / 2) := by
    have := (abs_le.1 (key (Real.pi / 2))).1
    rw [Real.sin_pi_div_two] at this
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
    hg.continuousOn ⟨h1, h2⟩
  refine ⟨w * Circle.exp t, (γ (w * Circle.exp t) * (starRingEnd ℂ) (w : ℂ)).re, ?_⟩
  have h3 : (((γ (w * Circle.exp t) * (starRingEnd ℂ) (w : ℂ)).re : ℝ) : ℂ) =
      γ (w * Circle.exp t) * (starRingEnd ℂ) (w : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; exact ht.symm
  rw [h3]
  linear_combination -γ (w * Circle.exp t) * hw

end SqAux

open SqAux OMA.S_mse_5102549_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mse_5102549_c2.main := by
  intro ε γ he hγ h hsym
  rcases hsym with ⟨u, hr, hr'⟩ | hI
  · -- the diagonal direction between the two axes
    obtain ⟨z, r, hz⟩ := meets ε γ he hγ h (u * Circle.exp (Real.pi / 4))
    have hmem : γ z ∈ Set.range γ := ⟨z, rfl⟩
    have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe]; simp
    have hexp : (Circle.exp (Real.pi / 4) : ℂ) = I * (starRingEnd ℂ) (Circle.exp (Real.pi / 4) : ℂ) := by
      rw [Circle.coe_exp]
      conv_rhs => enter [1]; rw [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_div, map_div₀, Complex.ofReal_ofNat, h4]
      ring
    have key : I * reflect u (γ z) = γ z := by
      rw [reflect, hz, map_mul, Circle.coe_mul, map_mul, Complex.conj_ofReal]
      linear_combination (r * u * I * (starRingEnd ℂ) (Circle.exp (Real.pi / 4) : ℂ)) * hu
        - (r * u : ℂ) * hexp
    have e1 : I * γ z = -reflect u (γ z) := by
      linear_combination -I * key + reflect u (γ z) * I_mul_I
    have hneg : -γ z ∈ Set.range γ := by
      have h1 := hr' _ (hr _ hmem)
      have : reflect u (reflect u (γ z)) = γ z := by
        simp only [reflect, map_mul, map_pow, Complex.conj_conj]
        linear_combination (γ z * (u * (starRingEnd ℂ) (u : ℂ) + 1)) * hu
      rwa [this] at h1
    exact of_turns _ _ (γ z) (norm_ge ε γ h z) hmem (e1 ▸ hr' _ hmem) hneg
      (by rw [e1, neg_neg]; exact hr _ hmem)
  · have h0 : γ 1 ∈ Set.range γ := ⟨1, rfl⟩
    have h2 : -γ 1 ∈ Set.range γ := by
      have := hI _ (hI _ h0)
      rwa [← mul_assoc, I_mul_I, neg_one_mul] at this
    have h3 := hI _ h2
    rw [mul_neg] at h3
    exact of_turns _ _ (γ 1) (norm_ge ε γ h 1) h0 (hI _ h0) h2 h3
