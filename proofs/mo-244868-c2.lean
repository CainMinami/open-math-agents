import OMAStatements.S_mo_244868_c2

open Polynomial OMA.S_mo_244868_c2

namespace TorusProof

private lemma iterZero (k : ℕ) : deriv^[k] (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; funext x; simp

private lemma onConstant (p : ℂ[X]) (c : ℂ) (t : ℝ) :
    act p (fun _ => c) t = p.eval 0 * c := by
  rw [act, eval_eq_sum, sum_def, sum_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply, show deriv (fun _ : ℝ => c) = fun _ => 0 by
      funext x; simp, iterZero]
    simp

private lemma unitForm (d : ℕ) : formAt d (fun _ => 1) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact differentiable_const _
    | succ n =>
      rw [Function.iterate_succ_apply, show deriv (fun _ : ℝ => (1 : ℂ)) = fun _ => 0 by
        funext x; simp]
      rw [iterZero]
      exact differentiable_const _
  · exact ⟨{fun _ => 1}, Set.finite_singleton _, fun _ => Submodule.subset_span rfl⟩
  · refine ⟨{fun _ => 1}, Set.finite_singleton _, fun p => ?_⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨p.eval 0, by funext t; simp [onConstant]⟩
  · intro p
    refine ⟨‖p.eval 0‖ + 1, by positivity, fun t => ?_⟩
    simp [onConstant]

private lemma periodicAffine {f : ℝ → ℂ} {d : ℕ} (hf : formAt d f)
    (h : ∀ t, deriv (deriv f) t = 0) : f = fun _ => f 0 := by
  have h₁ : Differentiable ℝ f := hf.2.1 0
  have h₂ : Differentiable ℝ (deriv f) := hf.2.1 1
  let c := deriv f 0
  have hc (x : ℝ) : deriv f x = c := is_const_of_deriv_eq_zero h₂ h x 0
  have hz (x : ℝ) : HasDerivAt (fun t : ℝ => f t - t • c) 0 x := by
    have a := (h₁ x).hasDerivAt.sub ((hasDerivAt_id' x).smul_const c)
    rw [hc x, one_smul, sub_self] at a
    exact a
  have he (t : ℝ) : f t - t • c = f 0 := by
    simpa using is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt)
      (fun x => (hz x).deriv) t 0
  have hp : f (Real.pi / 2) = f 0 := by simpa using hf.1 0
  have eq := he (Real.pi / 2)
  rw [hp, sub_eq_self] at eq
  have hzero := (smul_eq_zero.mp eq).resolve_left (by positivity)
  funext t
  simpa [hzero] using he t

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_244868_c2.main := by
  constructor
  · refine ⟨Ideal.span {X^2}, Ideal.span {X}, ?_, ?_, ?_, ?_⟩
    · exact Ideal.span_singleton_lt_span_singleton.mpr
        ⟨X_ne_zero, X, not_isUnit_X, pow_two _⟩
    · exact (AdjoinRoot.powerBasis (pow_ne_zero 2 (X_ne_zero (R := ℂ)))).finite
    · exact (AdjoinRoot.powerBasis (X_ne_zero (R := ℂ))).finite
    · rintro ⟨f, ⟨d, hf⟩, ha, hn⟩
      have h (t : ℝ) : deriv (deriv f) t = 0 := by
        have e := ha (X^2) (Ideal.subset_span (Set.mem_singleton _)) t
        simp only [act, sum_def, support_X_pow, Finset.sum_singleton,
          coeff_X_pow, ite_true, one_mul] at e
        exact e
      apply hn
      intro p hp t
      have he := X_dvd_iff.mp (Ideal.mem_span_singleton.mp hp)
      rw [coeff_zero_eq_eval_zero] at he
      rw [periodicAffine hf h, onConstant, he, zero_mul]
  constructor
  · rintro I J _ _ _ hi ⟨p, hp, hn⟩ d
    refine ⟨fun _ => 1, unitForm d, ?_, ?_⟩
    · intro q hq t
      simp [onConstant, hi q hq]
    · intro ha
      exact hn (by simpa [onConstant] using ha p hp 0)
  · rintro d f ⟨B, hB, h⟩
    funext t
    change f t = 0
    by_contra hn
    have ht := norm_pos_iff.mpr hn
    let r := (B + 1) / ‖f t‖
    have hr : 0 < r := by unfold r; positivity
    have hb := h (C (r : ℂ)) t
    have he : act (C (r : ℂ)) f t = (r : ℂ) * f t := by
      rw [act, sum_C_index (by simp)]
      rfl
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      one_pow, mul_one] at hb
    unfold r at hb
    rw [div_mul_cancel₀ _ ht.ne'] at hb
    linarith
