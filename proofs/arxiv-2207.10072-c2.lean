import OMAStatements.S_arxiv_2207_10072_c2
import Mathlib

namespace GW2207

open Topology Set Metric OMA.S_arxiv_2207_10072_c2
open scoped Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slab around the critical level, cut by a ball whose sphere it avoids. -/
theorem core (f : E → ℝ) (x₀ : E) (hf : Continuous f) (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀)
    (hsph : ∀ x, dist x x₀ = R → ε < |f x - f x₀|)
    (hconv : Convex ℝ {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R}) :
    IsCylindricalBallNhd f x₀ ε {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} := by
  set U : Set E := {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} with hU
  have hc1 : Continuous fun x => |f x - f x₀| := by fun_prop
  have hc2 : Continuous fun x => dist x x₀ := by fun_prop
  have hcl : IsClosed U := (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)
  have hsub : U ⊆ closedBall x₀ R := fun x hx => hx.2
  have hopen : IsOpen {x | |f x - f x₀| < ε ∧ dist x x₀ < R} :=
    (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
  have hint : {x | |f x - f x₀| < ε ∧ dist x x₀ < R} ⊆ interior U :=
    interior_maximal (fun x hx => ⟨hx.1.le, hx.2.le⟩) hopen
  have hx0 : x₀ ∈ interior U := hint ⟨by simpa using hε, by simpa using hR⟩
  have hslab : ∀ y, |y - f x₀| ≤ ε ↔ y ∈ Icc (f x₀ - ε) (f x₀ + ε) := by
    intro y; rw [abs_le, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨hε, (isCompact_closedBall x₀ R).of_isClosed_subset hcl hsub, mem_interior_iff_mem_nhds.1 hx0,
    fun x hx => hcrit x (hsub hx), fun x hx => (hslab _).1 hx.1, ?_, ?_, ?_⟩
  · rintro γ a b hγ hlev ⟨t₀, ht₀, hγt₀⟩ t ht
    have hgc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousWithinAt
    have hcont : ContinuousOn (fun t => dist (γ t) x₀) (Icc a b) :=
      hc2.comp_continuousOn hgc
    refine ⟨(hslab _).2 (hlev t ht), ?_⟩
    by_contra hlt
    push Not at hlt
    have hpre := (isPreconnected_Icc.image _ hcont).ordConnected.out ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hsR⟩ := hpre ⟨hγt₀.2, hlt.le⟩
    exact absurd ((hslab _).2 (hlev s hs)) (not_le.2 (hsph _ hsR))
  · obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
      ⟨x₀, hx0⟩ (isBounded_closedBall.subset hsub)
    rw [hcl.closure_eq] at h2
    exact ⟨(h.image U).trans (Homeomorph.setCongr h2)⟩
  · intro x hx
    rw [hcl.frontier_eq] at hx
    have h1 : ¬ (|f x - f x₀| < ε ∧ dist x x₀ < R) := fun h => hx.2 (hint h)
    have h2 : dist x x₀ ≠ R := fun h => absurd hx.1.1 (not_le.2 (hsph x h))
    have h3 : |f x - f x₀| = ε :=
      le_antisymm hx.1.1 (not_lt.1 fun h => h1 ⟨h, lt_of_le_of_ne hx.1.2 h2⟩)
    rcases abs_eq hε.le |>.1 h3 with h | h
    · right; linarith
    · left; linarith

theorem exists_radius {f : E → ℝ} {x₀ : E} (h : IsIsolatedCritical f x₀) {W : Set E} (hW : W ∈ 𝓝 x₀)
    {r : ℝ} (hr : 0 < r) : ∃ R > 0, R < r ∧ closedBall x₀ R ⊆ W ∧
      ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀ := by
  have h1 : ∀ᶠ x in 𝓝 x₀, x ≠ x₀ → ∇ f x ≠ 0 := by
    have := h.2; rwa [eventually_nhdsWithin_iff] at this
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hW h1)
  refine ⟨min ρ (r / 2), lt_min hρ (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_, ?_⟩
  · exact (closedBall_subset_closedBall (min_le_left _ _)).trans (hρs.trans inter_subset_left)
  · intro x hx hx0
    by_contra hne
    exact (hρs (closedBall_subset_closedBall (min_le_left _ _) hx)).2 hne hx0

theorem fderiv_zero {f : E → ℝ} {x : E} (h : ∇ f x = 0) : fderiv ℝ f x = 0 := by
  have h1 : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) = 0 := h
  simpa using h1

theorem grad_zero {f : E → ℝ} {x : E} (h : fderiv ℝ f x = 0) : ∇ f x = 0 := by
  rw [gradient, h, map_zero]

/-- a critical point of a convex function is a minimum -/
theorem convex_min {f : E → ℝ} {x₀ : E} {r : ℝ} (hr : 0 < r) (hf : ConvexOn ℝ (ball x₀ r) f)
    (hd : DifferentiableAt ℝ f x₀) (h0 : ∇ f x₀ = 0) {y : E} (hy : y ∈ ball x₀ r) : f x₀ ≤ f y := by
  have h1 : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀ := by rw [← fderiv_zero h0]; exact hd.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have h2 : HasDerivAt (fun t : ℝ => f (x₀ + t • (y - x₀))) 0 0 := by
    have h1' : HasFDerivAt f (0 : E →L[ℝ] ℝ) (x₀ + (0 : ℝ) • (y - x₀)) := by simpa using h1
    exact h1'.comp_hasDerivAt (0 : ℝ) hline
  have h3 := h2.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at h3
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x₀ + t • (y - x₀)) - f x₀) ≤ f y - f x₀ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h5 := hf.2 (mem_ball_self hr) hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
    have h6 : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by module
    rw [h6] at h5
    simp only [smul_eq_mul] at h5
    rw [inv_mul_le_iff₀ ht.1]; linarith
  have := le_of_tendsto h3 h4
  linarith

/-- the convex case, in a form that is invariant under `f ↦ -f` -/
theorem convex_raw [Nontrivial E] {f : E → ℝ} {x₀ : E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {r R δ : ℝ} (hR : 0 < R)
    (hRr : R < r) (hδ : 0 < δ) (h0 : ∇ f x₀ = 0) (hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀)
    (hconv : ConvexOn ℝ (ball x₀ r) f) : ∃ ε > 0, ε < δ ∧
      (∀ x, dist x x₀ = R → ε < |f x - f x₀|) ∧
      Convex ℝ {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hmin : ∀ y ∈ ball x₀ r, f x₀ ≤ f y := fun y hy =>
    convex_min (hR.trans hRr) hconv (hdiff x₀) h0 hy
  have hstrict : ∀ y, dist y x₀ = R → f x₀ < f y := by
    intro y hy
    have hyr : y ∈ ball x₀ r := by rw [mem_ball, hy]; exact hRr
    refine lt_of_le_of_ne (hmin y hyr) fun heq => ?_
    have hloc : IsLocalMin f y := by
      filter_upwards [isOpen_ball.mem_nhds hyr] with z hz
      rw [← heq]; exact hmin z hz
    have := hcrit y (by rw [mem_closedBall, hy]) (grad_zero hloc.fderiv_eq_zero)
    rw [this, dist_self] at hy; exact hR.ne hy
  obtain ⟨y₀, hy₀, hy₀min⟩ := (isCompact_sphere x₀ R).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hR.le) hdiff.continuous.continuousOn
  have hpos : 0 < f y₀ - f x₀ := sub_pos.2 (hstrict y₀ hy₀)
  refine ⟨min (δ / 2) ((f y₀ - f x₀) / 2), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), ?_, ?_⟩
  · intro x hx
    have h1 : f y₀ ≤ f x := hy₀min hx
    calc _ ≤ (f y₀ - f x₀) / 2 := min_le_right _ _
      _ < f x - f x₀ := by linarith
      _ ≤ _ := le_abs_self _
  · generalize min (δ / 2) ((f y₀ - f x₀) / 2) = ε
    have hsub : closedBall x₀ R ⊆ ball x₀ r := closedBall_subset_ball hRr
    have e : {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} =
        {x | x ∈ closedBall x₀ R ∧ f x ≤ f x₀ + ε} := by
      ext x
      simp only [mem_setOf_eq, mem_closedBall]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by have := (abs_le.1 h1).2; linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [abs_of_nonneg (sub_nonneg.2 (hmin x (hsub h1)))]; linarith
    rw [e]
    exact (hconv.subset hsub (convex_closedBall _ _)).convex_le _

theorem grad_neg (f : E → ℝ) (x : E) : ∇ (-f) x = -∇ f x := by
  rw [gradient, gradient, fderiv_neg, map_neg]

/-- one side of the critical point on the line -/
theorem mono_side {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, deriv f x ≠ 0) : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun x _ => (hf x).hasDerivAt.hasDerivWithinAt) h with h1 | h1
  · right
    exact strictAntiOn_of_deriv_neg (convex_Icc a b) hf.continuous.continuousOn
      (by rwa [interior_Icc])
  · left
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
      (by rwa [interior_Icc])

theorem line_raw {f : ℝ → ℝ} {x₀ : ℝ} (hf : Differentiable ℝ f) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀) : ∃ ε > 0, ε < δ ∧
      (∀ x, dist x x₀ = R → ε < |f x - f x₀|) ∧
      Convex ℝ {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} := by
  have hd : ∀ x, |x - x₀| ≤ R → x ≠ x₀ → deriv f x ≠ 0 := by
    intro x hx hne h
    exact hne (hcrit x (by rwa [mem_closedBall, Real.dist_eq]) (by rw [gradient_eq_deriv', h]))
  have hr := mono_side hf (a := x₀) (b := x₀ + R) fun x hx =>
    hd x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) hx.1.ne'
  have hl := mono_side hf (a := x₀ - R) (b := x₀) fun x hx =>
    hd x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) hx.2.ne
  -- `|f - f x₀|` increases strictly with the distance on each side
  have hr' : ∀ x y, x₀ ≤ x → x < y → y ≤ x₀ + R → |f x - f x₀| < |f y - f x₀| := by
    intro x y h1 h2 h3
    have mx : x ∈ Icc x₀ (x₀ + R) := ⟨h1, by linarith⟩
    have my : y ∈ Icc x₀ (x₀ + R) := ⟨by linarith, h3⟩
    have m0 : x₀ ∈ Icc x₀ (x₀ + R) := ⟨le_rfl, by linarith⟩
    rcases hr with h | h
    · have a1 := h mx my h2
      have a2 := h.monotoneOn m0 mx h1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := h mx my h2
      have a2 := h.antitoneOn m0 mx h1
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hl' : ∀ x y, x₀ - R ≤ x → x < y → y ≤ x₀ → |f y - f x₀| < |f x - f x₀| := by
    intro x y h1 h2 h3
    have mx : x ∈ Icc (x₀ - R) x₀ := ⟨h1, by linarith⟩
    have my : y ∈ Icc (x₀ - R) x₀ := ⟨by linarith, h3⟩
    have m0 : x₀ ∈ Icc (x₀ - R) x₀ := ⟨by linarith, le_rfl⟩
    rcases hl with h | h
    · have a1 := h mx my h2
      have a2 := h.monotoneOn my m0 h3
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have a1 := h mx my h2
      have a2 := h.antitoneOn my m0 h3
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have p1 : 0 < |f (x₀ + R) - f x₀| := by
    have := hr' x₀ (x₀ + R) le_rfl (by linarith) le_rfl; simpa using this
  have p2 : 0 < |f (x₀ - R) - f x₀| := by
    have := hl' (x₀ - R) x₀ le_rfl (by linarith) le_rfl; simpa using this
  obtain ⟨ε, hε, hε1⟩ := exists_between (lt_min hδ (lt_min p1 p2))
  refine ⟨ε, hε, hε1.trans_le (min_le_left _ _), ?_, ?_⟩
  · intro x hx
    rw [Real.dist_eq, abs_eq hR.le] at hx
    rcases hx with h | h
    · rw [show x = x₀ + R by linarith]
      exact hε1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [show x = x₀ - R by linarith]
      exact hε1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  · refine Set.OrdConnected.convex ⟨?_⟩
    rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ x ⟨hax, hxb⟩
    rw [Real.dist_eq, abs_le] at ha2 hb2
    refine ⟨?_, by rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
    rcases le_total x x₀ with h | h
    · rcases hax.eq_or_lt with rfl | h'
      · exact ha1
      · exact (hl' a x (by linarith) h' h).le.trans ha1
    · rcases hxb.eq_or_lt with rfl | h'
      · exact hb1
      · exact (hr' x b h h' (by linarith)).le.trans hb1

end GW2207

open GW2207 Topology Set Metric OMA.S_arxiv_2207_10072_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072_c2.main := by
  constructor
  · rintro m hm f x₀ hf hcr ⟨r, hr, hcc⟩ W hW δ hδ
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨R, hR, hRr, hRW, hcrit⟩ := exists_radius hcr hW hr
    obtain ⟨ε, hε, hεδ, hs, hconv⟩ : ∃ ε > 0, ε < δ ∧
      (∀ x, dist x x₀ = R → ε < |f x - f x₀|) ∧
      Convex ℝ {x | |f x - f x₀| ≤ ε ∧ dist x x₀ ≤ R} := by
      rcases hcc with h | h
      · exact convex_raw hf hR hRr hδ hcr.1 hcrit h
      · have h1 := convex_raw (f := -f) hf.neg hR hRr hδ (by rw [grad_neg, hcr.1, neg_zero])
          (fun x hx h => hcrit x hx (by rwa [grad_neg, neg_eq_zero] at h)) h.neg
        have e : ∀ x, |(-f) x - (-f) x₀| = |f x - f x₀| := by
          intro x; rw [Pi.neg_apply, Pi.neg_apply, ← abs_neg]; congr 1; ring
        simpa only [e] using h1
    exact ⟨ε, hεδ, _, fun x hx => hRW hx.2, core f x₀ hf.continuous ε R hε hR hcrit hs hconv⟩
  · intro f x₀ hf hcr W hW δ hδ
    obtain ⟨R, hR, -, hRW, hcrit⟩ := exists_radius hcr hW one_pos
    obtain ⟨ε, hε, hεδ, hs, hconv⟩ := line_raw (hf.differentiable (by simp)) hR hδ hcrit
    exact ⟨ε, hεδ, _, fun x hx => hRW hx.2, core f x₀ hf.continuous ε R hε hR hcrit hs hconv⟩
