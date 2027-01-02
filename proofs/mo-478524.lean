import OMAStatements.S_mo_478524
import Mathlib

/-! The parts are proved one by one, as in the previous proof. New: translation and scaling are `deriv_comp_add_const` and `deriv_comp_mul_left` on
updated points; the law `|R|² + |T|² = 1` is the constancy of the Wronskian of `f` and its conjugate; the Pöschl-Teller identities follow from
`tanh' = sech²` and `sech' = -sech tanh`; both far field bounds come from `1 - tanh x ≤ 2 exp (-2 x)`; and `-exp (i k x) sech x` is an
antiderivative of the last integrand. -/

open OMA.S_mo_478524 Complex Filter Function Topology ComplexConjugate SignType
open OMA.S_mo_478524 renaming ptBound → σ, ptPsi → ψ, ptPhi → φ, green1D → G, pDerivC → P, planeWave → Ω, ptTrans → τ
open Real renaming tanh → θ, exp → ε, cosh → χ

theorem s (f : ℝ → ℂ) : deriv (fun t ↦ conj (f t)) = fun x ↦ conj (deriv f x) := deriv.star'

theorem M {n} j c (f : (Fin n → ℝ) → ℂ) x : P n j (fun y ↦ c * f y) x = c * P n j f x := by simp [P]

theorem V x : ptPot x = -2 * σ x ^ 2 := by simp [ptPot, σ, div_eq_mul_inv]

theorem E c (x : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (c * t)) (c * exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).ofReal_comp.const_mul c).cexp

theorem T x : HasDerivAt θ (σ x ^ 2) x := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv (by simp [σ, ← sq, Real.cosh_sq])

theorem S x : HasDerivAt σ (-σ x * θ x) x := ((Real.hasDerivAt_cosh x).fun_inv (Real.cosh_pos x).ne').congr_deriv (by simp [σ, Real.tanh_eq_sinh_div_cosh]; field_simp)

theorem B x : 1 - θ x ≤ 2 * ε (-2 * x) := by
  have h := Real.cosh_pos x
  have : ε (-2 * x) * ε x = ε (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have := mul_pos (Real.exp_pos (-2 * x)) (Real.exp_pos (-x))
  rw [Real.tanh_eq_sinh_div_cosh, one_sub_div h.ne', div_le_iff₀ h, Real.cosh_sub_sinh, Real.cosh_eq]
  grind

theorem K : Continuous σ := continuous_iff_continuousAt.2 fun x ↦ (S x).continuousAt

theorem L c : Tendsto (fun x : ℝ ↦ c * ε (-2 * x)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul c

theorem D x : 0 < σ x ∧ σ x ≤ 2 * ε (-|x|) := by
  have := Real.cosh_pos x
  refine ⟨inv_pos.2 this, ?_⟩
  rw [σ, Real.exp_neg, inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ this (Real.exp_pos _)]
  linarith [Real.exp_abs_le x, Real.cosh_eq x]

theorem OMA.solution : type_of% @OMA.S_mo_478524.main := by
  refine ⟨fun n l w x h ↦ ⟨?_, ?_⟩, fun n q f x a ↦ ?_, fun n q f x ↦ ?_, fun n q f x a ↦ ?_, (and_iff_left_of_imp fun W ↦ ⟨?_, ?_, fun k ↦ ?_, fun x ↦ ⟨?_, D x⟩, ?_, fun k ↦ ?_⟩).2 ?_⟩
  · have g j : P n j (Ω n l w) = fun y ↦ I * l * w j * Ω n l w y := funext fun y ↦ (HasDerivAt.cexp (.const_mul _ (.fun_sum fun i (_ : i ∈ Finset.univ) ↦ .const_mul _ (hasDerivAt_pi.1 (hasDerivAt_update y j _) i).ofReal_comp))).deriv.trans (by simp [Ω, Pi.single_apply, apply_ite ofReal]; ring)
    have k j : P n j (P n j (Ω n l w)) x = -(l ^ 2 * w j ^ 2) * Ω n l w x := by
      simp [g, M]
      grind [I_sq]
    simp [schrodOp, k, ← Finset.sum_mul, ← Finset.mul_sum]
    norm_cast
    simp [h]
  · simp [Ω, norm_exp]
  · have s f j x : P n j (fun y ↦ f (y + a)) x = P n j f (x + a) := by
      simpa [P, update_add] using deriv_comp_add_const (fun t ↦ f (update (x + a) j t)) (a j) (x j)
    simp [schrodOp, funext (s _ _), s]
  · simp [schrodOp, P, s]
  · have s f j x : P n j (fun y ↦ f (a • y)) x = a * P n j f (a • x) := by
      simpa [P, ← update_smul] using deriv_comp_mul_left a (fun t ↦ f (update (a • x) j t)) (x j)
    simp [schrodOp, funext (s _ _), M, s, ← Finset.mul_sum]
    ring
  · intro q E f g a b c d
    have w x := ((a.differentiable two_ne_zero x).hasDerivAt.fun_mul (b.differentiable_deriv_two x).hasDerivAt).fun_sub ((a.differentiable_deriv_two x).hasDerivAt.fun_mul (b.differentiable two_ne_zero x).hasDerivAt)
    exact is_const_of_deriv_eq_zero (fun x ↦ (w x).differentiableAt) fun x ↦ (w x).deriv.trans (by linear_combination g x * c x - f x * d x)
  · intro q k L R T f h l d e a b
    have := W _ _ _ (fun x ↦ conj (f x)) d (conjCLE.contDiff.comp d) e (fun x ↦ by simpa [s] using congrArg conj (e x)) (-L - 1) (L + 1)
    have A : deriv f (-L - 1) = _ := (((E (I * k) (-L - 1)).fun_add ((E (-(I * k)) _).const_mul R)).congr_of_eventuallyEq ((eventually_lt_nhds (by linarith : -L - 1 < -L)).mono fun x y ↦ by simp [a x y])).deriv
    have B : deriv f (L + 1) = _ := (((E (I * k) (L + 1)).const_mul T).congr_of_eventuallyEq ((eventually_gt_nhds (by linarith : L < L + 1)).mono b)).deriv
    simp [wronskian1D, s, A, B, a (-L - 1) (by linarith), b (L + 1) (by linarith), ← exp_conj, exp_neg] at this
    apply ofReal_injective
    simp [← mul_conj']
    field_simp at this
    grind [exp_ne_zero (I * k * (-L - 1)), ofReal_ne_zero]
  · intro k h
    have g r (o : r ≠ 0) : HasDerivAt (G k) (I * k * (sign r : ℝ) * G k r) r := (((hasDerivAt_abs o).ofReal_comp.const_mul (I * k)).cexp.const_mul _).congr_deriv (by simp [G]; ring)
    have t : Tendsto (fun r ↦ I * k * G k r) (𝓝 0) (𝓝 (-(1 / 2))) := Continuous.tendsto' (by unfold G; fun_prop) _ _ (by simp [G]; field_simp; simp [h])
    refine ⟨fun r ↦ ⟨by simp [G], by simp [G, norm_exp]⟩, fun r o ↦ ?_, .congr' (eventually_mem_nhdsWithin.mono fun r (o : 0 < r) ↦ by simp [(g r o.ne').deriv, o]) (t.mono_left nhdsWithin_le_nhds), neg_neg (1 / 2 : ℂ) ▸ .congr' (eventually_mem_nhdsWithin.mono fun r (o : r < 0) ↦ by simp [(g r o.ne).deriv, o]) (t.neg.mono_left nhdsWithin_le_nhds)⟩
    · have : ∀ᶠ x in 𝓝 r, sign x = sign r := by simpa [ContinuousAt] using continuousAt_sign_of_ne_zero o
      rw [(((g r o).const_mul (I * k * (sign r : ℝ))).congr_of_eventuallyEq (by filter_upwards [this, eventually_ne_nhds o] with x y z; rw [(g x z).deriv, y])).deriv]
      rcases o.lt_or_gt with o | o <;> simp [o] <;> ring_nf <;> simp
  · have p : deriv (ψ k) = fun x : ℝ ↦ exp (I * k * x) * (I * k * (θ x - I * k) + σ x ^ 2) := funext fun x ↦ ((E (I * k) x).fun_mul ((T x).ofReal_comp.sub_const (I * k))).deriv.trans (by push_cast; ring)
    have q x : -deriv (deriv (ψ k)) x + ptPot x * ψ k x = k ^ 2 * ψ k x := by
      rw [p, ((E (I * k) x).fun_mul (((T x).ofReal_comp.sub_const (I * k)).const_mul (I * k) |>.fun_add ((S x).ofReal_comp.fun_pow 2))).deriv, V, ψ]
      push_cast
      grind [I_sq]
    have c : (1 : ℂ) - I * k ≠ 0 := by simp [Complex.ext_iff]
    have n {x u y : ℝ} (h : |u| ≤ 2 * ε y) : ‖exp (I * k * x) * (u / (1 - I * k))‖ ≤ 2 / √(1 + k ^ 2) * ε y := by
      simp [norm_exp, norm_def (1 - _), normSq_apply, ← sq, div_mul_eq_mul_div]
      gcongr
    have a x : ‖φ k x - exp (I * k * x)‖ ≤ 2 / √(1 + k ^ 2) * ε (-2 * x) := by
      rw [show φ k x - exp (I * k * x) = exp (I * k * x) * ((θ x - 1 : ℝ) / (1 - I * k)) by simp [φ, ψ]; field_simp; ring]
      exact n (by grind [B x, Real.tanh_lt_one x])
    have b x : ‖φ k x - τ k * exp (I * k * x)‖ ≤ 2 / √(1 + k ^ 2) * ε (2 * x) := by
      rw [show φ k x - τ k * exp (I * k * x) = exp (I * k * x) * ((θ x + 1 : ℝ) / (1 - I * k)) by simp [φ, ψ, τ]; field_simp; ring]
      exact n (by grind [B (-x), Real.neg_one_lt_tanh x, Real.tanh_neg])
    refine ⟨by simp [q], fun x ↦ ?_, a, squeeze_zero (fun _ ↦ norm_nonneg _) a (L _), ?_, b, squeeze_zero (fun _ ↦ norm_nonneg _) b (by simpa [comp_def] using (L _).comp tendsto_neg_atBot_atTop)⟩
    · simp [show φ k = fun x ↦ (1 - I * k)⁻¹ * ψ k x by ext; simp [φ, div_eq_inv_mul]]
      linear_combination q x / (1 - I * k)
    · simp [τ, norm_def, normSq_apply, ← sq]
      positivity
  · rw [show deriv σ = fun x ↦ -σ x * θ x from funext fun x ↦ (S x).deriv, ((S x).fun_neg.fun_mul (T x)).deriv, V]
    simp [σ, Real.tanh_eq_sinh_div_cosh]
    field_simp
    grind [Real.cosh_sq]
  · simp only [fun R : ℝ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R) (fun x _ ↦ T x) ((K.pow 2).intervalIntegrable _ _)]
    have := (squeeze_zero (fun x ↦ sub_nonneg.2 (Real.tanh_lt_one x).le) B (L 2)).const_sub 1 |>.const_mul 2
    simpa [two_mul]
  · refine squeeze_zero_norm (a := fun R ↦ 4 * ε (-|R|)) (fun R ↦ ?_) ?_
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -(exp (I * k * x) * σ x)) (fun x _ ↦ (((E (I * k) x).fun_mul (S x).ofReal_comp).fun_neg).congr_deriv (by simp [ψ]; ring)) (by
        apply Continuous.intervalIntegrable
        have := K
        have := continuous_iff_continuousAt.2 fun x ↦ (T x).continuousAt
        unfold ψ
        fun_prop)]
      refine (norm_sub_le _ _).trans ?_
      have := D R
      simp [norm_exp, show σ (-R) = σ R by simp [σ], abs_of_pos this.1]
      linarith
    · simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atTop_atTop).const_mul 4)
