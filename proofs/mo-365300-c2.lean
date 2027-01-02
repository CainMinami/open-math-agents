import OMAStatements.S_mo_365300_c2
open OMA.S_mo_365300_c2
open scoped Manifold ContDiff
noncomputable section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Type) [TopologicalSpace P] [ChartedSpace E P]

private def R (t : ℝ) := (t + t^3) / 2
private def W (t : ℝ) := (1 + 3 * t^2) / 2
private def transform (f : Forms E P) : Forms E P :=
  ⟨fun x => R (f x), by
    unfold R
    exact (f.contMDiff.add (f.contMDiff.pow 3)).div_const 2⟩

private def D (f : Forms E P) (x : P) : Cov E P x :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x

private theorem chain (f : Forms E P) (x : P) :
    D E P (transform E P f) x =
      W (f x) • D E P f x := by
  have d : HasDerivAt R (W (f x)) (f x) := by
    unfold R W
    simpa only [Nat.cast_ofNat, mul_one] using! ((hasDerivAt_id' (f x)).add ((hasDerivAt_id' (f x)).pow 3)).div_const 2
  have e := d.hasFDerivAt.hasMFDerivAt.comp x
    ((f.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (R ∘ f) x = _
  rw [e.mfderiv]
  ext v
  change D E P f x v * W (f x) = W (f x) * D E P f x v
  exact mul_comm _ _

private theorem increasing : StrictMono R := by
  intro a b hab
  have h : 0 < 1 + a^2 + a*b + b^2 := by
    nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  unfold R
  nlinarith [mul_pos (sub_pos.mpr hab) h]

end

theorem OMA.solution : type_of% @OMA.S_mo_365300_c2.main := by
  intro E _ _ P _ _ B inst
  let x₀ := Classical.choice inst
  refine ⟨?_, ?_, transform E P, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro g hg
    refine ⟨g, fun _ => 1, fun _ => one_pos, rfl, fun _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl, ?_⟩
    intro f h x
    unfold bracket
    change B.pair x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ g) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (h ∘ g) x) = _
    have dg := g.contMDiff.mdifferentiable (by simp) x
    rw [mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) _) dg,
        mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _) dg,
        one_mul, one_mul]
    exact hg x _ _
  · rintro c ⟨g, w, _, _, _, ord, _⟩
    exact lt_irrefl (c x₀) ((ord (ContMDiffMap.const 0) (ContMDiffMap.const 1) x₀).mpr zero_lt_one)
  · refine ⟨⟨id, contMDiff_id⟩, W, fun t => by unfold W; positivity, ?_, ?_, ?_, ?_⟩
    · ext x
      change R 1 = 1
      norm_num [R]
    · intro f x
      change R (f x) = 0 ↔ f x = 0
      have hz : R 0 = 0 := by norm_num [R]
      simpa only [hz] using (show R (f x) = R 0 ↔ f x = 0 from increasing.injective.eq_iff)
    · intro f h x
      exact increasing.lt_iff_lt
    · intro f h x
      change B.pair x (D E P (transform E P f) x) (D E P (transform E P h) x) =
        W (f x) * W (h x) * B.pair x (D E P f x) (D E P h x)
      rw [chain, chain]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
  · intro f h eq
    ext x
    apply increasing.injective
    exact congrArg (fun k : Forms E P => k x) eq
  · intro g eq
    have bad := congrArg (fun T : Forms E P → Forms E P => T (ContMDiffMap.const 2) x₀) eq
    change R 2 = 2 at bad
    norm_num [R] at bad
