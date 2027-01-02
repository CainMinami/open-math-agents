import OMAStatements.S_mo_177396_c2

open OMA.S_mo_177396_c2 MvPolynomial

private theorem rotate (w : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (u * w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨0, by simp, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨starRingEnd ℂ w / (‖w‖ : ℂ), ?_, ?_⟩
  · simp [div_self hn]
  · rw [div_mul_eq_mul_div, mul_comm _ w, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re,
      sq, mul_div_cancel_right₀ _ hn]

private theorem sharpen {K B A : ℝ} (hb : 0 ≤ B)
    (h : ∀ m : ℕ, A ^ m ≤ K * B ^ m) : A ≤ B := by
  rcases hb.eq_or_lt with e | b
  · simpa [← e] using h 1
  by_contra! ha
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K ((one_lt_div b).mpr ha)
  rw [div_pow, lt_div_iff₀ (pow_pos b m)] at hm
  exact hm.not_ge (h m)

theorem OMA.solution : type_of% @OMA.S_mo_177396_c2.main := by
  classical
  intro d z
  constructor
  · rintro ⟨K, _, hK⟩ n s hs
    by_contra hz
    unfold body at hz
    obtain ⟨f, b, hf, hbig⟩ := RCLike.geometric_hahn_banach_closed_point
      (𝕜 := ℂ) (convex_convexHull ℝ _).closure isClosed_closure hz
    have bound (x) (hx : x ∈ cube d) : ‖f (liftVec s x)‖ < b := by
      obtain ⟨u, hu, he⟩ := rotate (f (liftVec s x))
      have t := hf (u • liftVec s x) (subset_closure
        (subset_convexHull ℝ _ ⟨x, hx, u, hu, rfl⟩))
      rw [map_smul, smul_eq_mul] at t
      rw [← he]
      exact t
    have hb : 0 ≤ b := (norm_nonneg _).trans (bound 0
      (fun i => ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)).le
    let c (a : s) := f (Pi.single a 1)
    let p : MvPolynomial (Fin d) ℂ := ∑ a : s, monomial a.val (c a)
    have hp : p.IsHomogeneous n := IsHomogeneous.sum _ _ _ fun a _ =>
      isHomogeneous_monomial _ (hs _ a.property)
    have ev (x) : eval x p = f (liftVec s x) := by
      have decomp : liftVec s x = ∑ a : s, liftVec s x a • (Pi.single a 1 : s → ℂ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [decomp, map_sum]
      simp only [map_sum, eval_monomial]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have he : ‖eval z p‖ ≤ b := by
      apply sharpen hb
      intro m
      have hm := hK _ _ (hp.pow m) _ (pow_nonneg hb m) (by
        intro x hx
        rw [map_pow, norm_pow, ev]
        exact pow_le_pow_left₀ (norm_nonneg _) (bound x hx).le m)
      rwa [map_pow, norm_pow] at hm
    rw [ev] at he
    exact (not_lt_of_ge ((Complex.re_le_norm _).trans he)) hbig
  · intro h
    refine ⟨1, one_pos, ?_⟩
    intro n p hp B _ hB
    have hz := h n p.support (by
      intro a ha
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ha))
    let f : (p.support → ℂ) →L[ℂ] ℂ :=
      ∑ a : p.support, coeff a.val p • (ContinuousLinearMap.proj a :
        (p.support → ℂ) →L[ℂ] ℂ)
    have ev (x) : f (liftVec p.support x) = eval x p := by
      conv => rhs; rw [p.as_sum, ← Finset.sum_attach, map_sum]
      simp [f, eval_monomial, liftVec]
    let T := f ⁻¹' Metric.closedBall (0 : ℂ) B
    have hc : Convex ℝ T := (convex_closedBall (0 : ℂ) B).linear_preimage
      (f.toLinearMap.restrictScalars ℝ)
    have ht : IsClosed T := Metric.isClosed_closedBall.preimage f.continuous
    have mem : liftVec p.support z ∈ T := by
      refine closure_minimal (convexHull_min ?_ hc) ht hz
      rintro _ ⟨x, hx, u, hu, rfl⟩
      change f (u • liftVec p.support x) ∈ Metric.closedBall (0 : ℂ) B
      rw [Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul, ev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hB x hx)
    simpa [T, Metric.mem_closedBall, ev] using mem
