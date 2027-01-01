import OMAStatements.S_mo_438485_c2
import Mathlib

namespace MO438485K
open OMA.S_mo_438485_c2 Filter Topology Asymptotics

lemma Q_smul (t : ℝ) (x : Fin 2 → ℂ) : Q (t • x) = t ^ 2 * Q x := by
  simp only [Q, Fin.sum_univ_two, Pi.smul_apply, Complex.real_smul, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma Q_cont : Continuous Q := by unfold Q; fun_prop

/-- The linear part only matters: `f(F(tx))` is `c + t² Q(Ax) + o(t²)`. -/
lemma lim (u : (Fin 2 → ℂ) → ℝ) (c : ℝ)
    (hu : (fun x => u x - (c + Q x)) =o[𝓝 0] (fun x => ‖x‖ ^ 2))
    (F : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (A : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) (h0 : F 0 = 0)
    (hF : HasFDerivAt F A 0) (x : Fin 2 → ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ ^ 2 * (u (F (t • x)) - c)) (𝓝[≠] 0) (𝓝 (Q (A x))) := by
  have hl : HasDerivAt (fun t : ℝ => F (t • x)) (A x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const x
    have h2 : HasFDerivAt F A ((0:ℝ) • x) := by rwa [zero_smul]
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have hs : Tendsto (fun t : ℝ => t⁻¹ • F (t • x)) (𝓝[≠] 0) (𝓝 (A x)) := by
    have := hl.tendsto_slope_zero
    simpa [h0] using this
  have hq : Tendsto (fun t : ℝ => Q (t⁻¹ • F (t • x))) (𝓝[≠] 0) (𝓝 (Q (A x))) :=
    (Q_cont.tendsto _).comp hs
  have hz : Tendsto (fun t : ℝ => F (t • x)) (𝓝[≠] 0) (𝓝 0) := by
    have := hl.continuousAt.tendsto
    simp only [zero_smul, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ho : Tendsto (fun t : ℝ => t⁻¹ ^ 2 * (u (F (t • x)) - (c + Q (F (t • x)))))
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 := hu.comp_tendsto hz
    have h2 : (fun t : ℝ => ‖F (t • x)‖ ^ 2) =O[𝓝[≠] 0] (fun t : ℝ => t ^ 2) := by
      have h3 : (fun t : ℝ => F (t • x)) =O[𝓝[≠] 0] (fun t : ℝ => t) := by
        have := hl.isBigO_sub
        simp only [zero_smul, h0, sub_zero] at this
        exact this.mono nhdsWithin_le_nhds
      exact h3.norm_left.pow 2
    have h4 := (h1.trans_isBigO h2).tendsto_div_nhds_zero
    refine h4.congr fun t => ?_
    simp only [Function.comp]
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have := ho.add hq
  rw [zero_add] at this
  refine this.congr fun t => ?_
  rw [Q_smul]; ring

lemma torus_inv (h : CP2 → ℝ) (hh : HeightLike h) (i : Fin 3) (x y : Fin 2 → ℂ)
    (hxy : ∀ j, ‖x j‖ = ‖y j‖) : h (chart i x) = h (chart i y) := by
  obtain ⟨g, hg⟩ := hh
  unfold chart
  rw [hg, hg]
  congr 1
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp [hxy]

lemma no_model (A : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))
    (hA : ∀ v w, omega (A v) (A w) = omega v w)
    (hT : ∀ x y : Fin 2 → ℂ, (∀ j, ‖x j‖ = ‖y j‖) → Q (A x) = Q (A y)) : False := by
  -- the polar form of `Q ∘ A`
  let B : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℝ := fun x y => ∑ j, (A x j * A y j).re
  have hB : ∀ x y, 2 * B x y = Q (A (x + y)) - Q (A x) - Q (A y) := by
    intro x y
    simp only [B, Q, map_add, Pi.add_apply, Fin.sum_univ_two, pow_two, Complex.mul_re,
      Complex.add_re, Complex.add_im]
    ring
  have hBT : ∀ x y x' y' : Fin 2 → ℂ, (∀ j, ‖x j‖ = ‖x' j‖) → (∀ j, ‖y j‖ = ‖y' j‖) →
      (∀ j, ‖(x + y) j‖ = ‖(x' + y') j‖) → B x y = B x' y' := by
    intro x y x' y' h1 h2 h3
    have := hB x y; have := hB x' y'
    rw [hT _ _ h1, hT _ _ h2, hT _ _ h3] at *
    linarith
  have hneg : ∀ x y, B x (-y) = - B x y := by
    intro x y; simp only [B, map_neg, Pi.neg_apply, mul_neg, Complex.neg_re, Finset.sum_neg_distrib]
  have hadd : ∀ x y z, B (x + y) z = B x z + B y z := by
    intro x y z
    simp only [B, map_add, Pi.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y; simp only [B, mul_comm]
  -- `A` is bijective
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := hA v (fun j => Complex.I * v j)
    rw [hv] at h1
    simp only [omega, Pi.zero_apply, map_zero, zero_mul, Complex.zero_im, Finset.sum_const_zero,
      Fin.sum_univ_two, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.mul_re] at h1
    have e : (v 0).re = 0 ∧ (v 0).im = 0 ∧ (v 1).re = 0 ∧ (v 1).im = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im,
        sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    funext j; fin_cases j
    · exact Complex.ext e.1 e.2.1
    · exact Complex.ext e.2.2.1 e.2.2.2
  have hsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := (A : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ))) hinj
  obtain ⟨x, hx⟩ := hsurj (fun _ => 1 - Complex.I)
  have hpair : ∀ y, B x y = omega x y := by
    intro y
    rw [← hA x y]
    simp only [B, omega, hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.mul_im]
    try ring
  have hsplit : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) := by
    funext j; fin_cases j <;> simp
  have k0 : ∀ a b : ℂ, B (Pi.single 0 a) (Pi.single 1 b) = 0 := by
    intro a b
    have := hBT (Pi.single 0 a) (Pi.single 1 b) (Pi.single 0 a) (-Pi.single 1 b)
      (fun _ => rfl) (fun j => by simp) (fun j => by fin_cases j <;> simp)
    rw [hneg] at this; linarith
  have k1 : ∀ (j : Fin 2) (a : ℂ), B (Pi.single j a) (Pi.single j (Complex.I * a)) = 0 := by
    intro j a
    have := hBT (Pi.single j a) (Pi.single j (Complex.I * a)) (Pi.single j (Complex.I * a))
      (-Pi.single j a) (fun k => by by_cases h : k = j <;> [subst h; skip] <;> simp [*])
      (fun k => by by_cases h : k = j <;> [subst h; skip] <;> simp [*])
      (fun k => by
        by_cases h : k = j
        · subst h
          have : Complex.I * a + -a = Complex.I * (a + Complex.I * a) := by
            linear_combination -a * Complex.I_mul_I
          simp [this]
        · simp [h])
    rw [hneg, hsymm (Pi.single j (Complex.I * a))] at this; linarith
  have z0 : ∀ j : Fin 2, x j = 0 := by
    intro j
    have h1 := hpair (Pi.single j (Complex.I * x j))
    have h2 : omega x (Pi.single j (Complex.I * x j)) = ‖x j‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      fin_cases j <;> simp [omega, Fin.sum_univ_two, Complex.mul_im, Complex.mul_re]
    have h3 : B x (Pi.single j (Complex.I * x j)) = 0 := by
      conv_lhs => rw [hsplit]
      rw [hadd]
      fin_cases j
      · have a := k1 0 (x 0)
        have b := k0 (Complex.I * x 0) (x 1)
        rw [hsymm] at b
        simpa using by rw [a, b, add_zero]
      · have a := k1 1 (x 1)
        have b := k0 (x 0) (Complex.I * x 1)
        simpa using by rw [a, b, add_zero]
    rw [h2, h3] at h1
    have : ‖x j‖ = 0 := by nlinarith
    exact norm_eq_zero.1 this
  have : x = 0 := funext z0
  rw [this, map_zero] at hx
  have := congrArg Complex.re (congrFun hx 0)
  simp at this

/-- The real-linear change of variables of part (1). -/
noncomputable def L : (Fin 2 → ℂ) ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun x := ![⟨(x 0).re, (x 1).re⟩, ⟨(x 0).im, (x 1).im⟩]
  invFun x := ![⟨(x 0).re, (x 1).re⟩, ⟨(x 0).im, (x 1).im⟩]
  map_add' x y := by funext j; fin_cases j <;> apply Complex.ext <;> simp
  map_smul' r x := by funext j; fin_cases j <;> apply Complex.ext <;> simp
  left_inv x := by funext j; fin_cases j <;> simp
  right_inv x := by funext j; fin_cases j <;> simp

end MO438485K

open MO438485K OMA.S_mo_438485_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_438485_c2.main := by
  refine ⟨⟨L, fun x => ?_⟩, fun f c hf Φ i F A hΦ h0 hF hA hh => ?_⟩
  · rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp [Q, L, Fin.sum_univ_two, pow_two, Complex.mul_re]
  · refine no_model A hA fun x y hxy => ?_
    have hx := lim (fun x => f (chart 2 x)) c hf F A h0 hF x
    have hy := lim (fun x => f (chart 2 x)) c hf F A h0 hF y
    have ev : ∀ x : Fin 2 → ℂ, ∀ᶠ t : ℝ in 𝓝[≠] 0, Φ (chart i (t • x)) = chart 2 (F (t • x)) := by
      intro x
      have : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous (fun t : ℝ => t • x) := by fun_prop
        have := this.tendsto 0
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact this.eventually hΦ
    refine tendsto_nhds_unique hx (hy.congr' ?_)
    filter_upwards [ev x, ev y] with t h1 h2
    rw [← h1, ← h2]
    have := torus_inv _ hh i (t • x) (t • y) (fun j => by simp [hxy j])
    simp only [Function.comp] at this
    rw [this]
