import OMAStatements.S_mo_366807_c2

open Filter Set Metric
open scoped Manifold Topology

/-!
Pull the two differentials back to the plane and rescale to get vector
coefficients bounded by 2 on expanding disks, with norm 1 at the origin.
By compactness the centers and central coefficients have a convergent
subsequence. Schwarz's lemma gives uniform convergence of the coefficients
on the unit disk to a fixed unit vector v. A nonzero linear functional
annihilating v then gives a primitive with arbitrarily small variation
along the rescaled maps. Its isolated level at the limiting center traps
the unit disk in an arbitrarily small neighborhood there. Cauchy's estimate
for the pair of primitives contradicts the normalization.
-/

namespace MordellCurve

variable {X : Type} [TopologicalSpace X]

/- A scalar primitive which is not locally constant somewhere has discrete
level sets in each sufficiently small chart, by analytic continuation. -/
private theorem isolated [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] {U : X → Set X} {Q : X → X → ℂ}
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hd : ∀ x, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Q x) (U x))
    (ht : ∀ x y, y ∈ U x → ∀ᶠ w in 𝓝 y, Q x w - Q y w = Q x y - Q y y)
    (hne : ∃ x, ¬ ∀ᶠ y in 𝓝 x, Q x y = Q x x)
    (x : X) : ∀ᶠ y in 𝓝 x, Q x y = Q x x → y = x := by
  let S := {a : X | ∀ᶠ b in 𝓝 a, Q a b = Q a a}
  have charts (a : X) :
      ∃ r : ℝ, 0 < r ∧
        AnalyticOnNhd ℂ (Q a ∘ (chartAt ℂ a).symm) (ball (chartAt ℂ a a) r) := by
    let e := chartAt ℂ a
    have ha : a ∈ e.source := mem_chart_source ℂ a
    have hta := e.map_source ha
    have hu : U a ∈ 𝓝 (e.symm (e a)) := by
      rw [e.left_inv ha]
      exact (ho a).1.mem_nhds (ho a).2
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem
      (e.open_target.mem_nhds hta) ((e.continuousAt_symm hta) hu))
    have diff : DifferentiableOn ℂ (Q a ∘ e.symm) (ball (e a) r) := by
      intro z hz
      have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) (h hz).1
      exact (mdifferentiableAt_iff_differentiableAt.mp
        (((hd a).mdifferentiableAt ((ho a).1.mem_nhds (h hz).2)).comp z h1)).differentiableWithinAt
    exact ⟨r, hr, fun _ hz => diff.analyticAt (isOpen_ball.mem_nhds hz)⟩
  have hs : IsClopen S := by
    refine ⟨?_, ?_⟩
    swap
    · apply isOpen_iff_mem_nhds.mpr
      intro a ha
      change ∀ᶠ b in 𝓝 a, b ∈ S
      filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ b in 𝓝 a, Q a b = Q a a from ha),
        (ho a).1.mem_nhds (ho a).2] with b hb hU
      change ∀ᶠ c in 𝓝 b, Q b c = Q b b
      filter_upwards [hb, ht a b hU] with c hc he
      rw [hc, hb.self_of_nhds] at he
      exact sub_right_injective he
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro a ha
      obtain ⟨r, hr, h⟩ := charts a
      let e := chartAt ℂ a
      have ha' : a ∈ e.source := mem_chart_source ℂ a
      have hb : e ⁻¹' ball (e a) r ∈ 𝓝 a := e.continuousAt ha' (ball_mem_nhds _ hr)
      change ∀ᶠ b in 𝓝 a, b ∉ S
      filter_upwards [hb, e.open_source.mem_nhds ha', (ho a).1.mem_nhds (ho a).2] with b hbr hbs hbu
      intro hbc
      have he : (Q a ∘ e.symm) =ᶠ[𝓝 (e b)] fun _ => Q a b := by
        have hq : ∀ᶠ c in 𝓝 b, Q a c = Q a b := by
          filter_upwards [ht a b hbu, (show ∀ᶠ c in 𝓝 b, Q b c = Q b b from hbc)] with c hc hc'
          rw [hc'] at hc
          exact sub_left_injective hc
        have hh := e.continuousAt_symm (e.map_source hbs)
        rw [ContinuousAt, e.left_inv hbs] at hh
        exact hh.eventually hq
      have eq := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hbr he
      apply ha
      have hq : ∀ᶠ c in 𝓝 a, Q a c = Q a b := by
        filter_upwards [hb, e.open_source.mem_nhds ha'] with c hcr hcs
        have hh : Q a (e.symm (e c)) = Q a b := eq hcr
        rwa [e.left_inv hcs] at hh
      exact hq.mono fun c hc => hc.trans hq.self_of_nhds.symm
  obtain ⟨b, hb⟩ := hne
  have hx : x ∉ S := fun h => hb (show b ∈ S by rw [hs.eq_univ ⟨x, h⟩]; trivial)
  obtain ⟨r, hr, h⟩ := charts x
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hxs
  rcases (h _ (mem_ball_self hr)).eventually_eq_or_eventually_ne
      (analyticAt_const (v := Q x x)) with he | he
  · exfalso
    apply hx
    change ∀ᶠ y in 𝓝 x, Q x y = Q x x
    filter_upwards [h1, (e.continuousAt hxs).eventually he] with y hy hz
    change Q x (e.symm (e y)) = Q x x at hz
    rwa [e.left_inv hy] at hz
  · filter_upwards [h1, (e.continuousAt hxs).eventually
      (eventually_nhdsWithin_iff.mp he)] with y hy hz
    intro hyq
    by_contra hne'
    have hne'' : e y ≠ e x := fun hh => hne' (e.injOn hy hxs hh)
    apply hz hne''
    change Q x (e.symm (e y)) = Q x x
    rwa [e.left_inv hy]

/- Maximize the norm of the pulled-back forms times the distance to the
boundary, then zoom in so that the derivative at the center has norm one. -/
private theorem peak {H : ℂ → (ℂ × ℂ)} (hd : Differentiable ℂ H)
    (hn : ∃ z, H z ≠ 0) (R : ℝ) (hr : 0 < R) :
    ∃ p t : ℂ, ‖t • H p‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) R, ‖t • H (p + t * z)‖ ≤ 2 := by
  obtain ⟨a, ha⟩ := hn
  have hpos := norm_pos_iff.mpr ha
  let D := 2 * R / ‖H a‖
  have hD : 0 < D := by unfold D; positivity
  let g (z : ℂ) := (D - dist z a) * ‖H z‖
  have cg : Continuous g := (continuous_const.sub (continuous_id.dist continuous_const)).mul
    hd.continuous.norm
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall a D).exists_isMaxOn
    ⟨a, mem_closedBall_self hD.le⟩ cg.continuousOn
  have hbig : 2 * R ≤ (D - dist p a) * ‖H p‖ := by
    have h : g a ≤ g p := hmax (mem_closedBall_self hD.le)
    simpa only [g, dist_self, sub_zero, D, div_mul_cancel₀ _ hpos.ne'] using h
  have hM : 0 < ‖H p‖ := (norm_nonneg _).lt_of_ne (by
    intro he
    rw [← he, mul_zero] at hbig
    linarith)
  let t : ℂ := (‖H p‖ : ℂ)⁻¹
  have ht : ‖t‖ = ‖H p‖⁻¹ := by simp [t]
  refine ⟨p, t, by rw [norm_smul, ht, inv_mul_cancel₀ hM.ne'], ?_⟩
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  let q := p + t * z
  have hqp : dist q p = ‖z‖ / ‖H p‖ := by
    rw [dist_eq_norm, show q - p = t * z by unfold q; abel, norm_mul, ht, div_eq_mul_inv, mul_comm]
  have hgap : 2 * dist q p < D - dist p a := by
    rw [hqp, ← mul_div_assoc, div_lt_iff₀ hM]
    linarith
  have hnear := dist_triangle q p a
  have hdist := dist_nonneg (x := q) (y := p)
  have hqa : dist q a < D := by linarith
  have hcmp : (D - dist q a) * ‖H q‖ ≤ (D - dist p a) * ‖H p‖ :=
    hmax (mem_closedBall.mpr hqa.le)
  rw [norm_smul, ht, inv_mul_le_iff₀ hM]
  change ‖H q‖ ≤ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hqa)
  nlinarith [mul_le_mul_of_nonneg_right
    (show D - dist p a ≤ 2 * (D - dist q a) by linarith) hM.le]

private def Pull {Y : Type} (U : Y → Set Y) (P : Y → Y → (ℂ × ℂ))
    (f : ℂ → Y) (H : ℂ → (ℂ × ℂ)) : Prop :=
  ∀ x z, f z ∈ U x → HasDerivAt (P x ∘ f) (H z) z

private theorem pullback [ChartedSpace ℂ X] {U : X → Set X} {P : X → X → (ℂ × ℂ)}
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hd : ∀ x, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ)) (P x) (U x))
    (ht : ∀ x y z, z ∈ U x → z ∈ U y →
      ∀ᶠ w in 𝓝 z, P x w - P y w = P x z - P y z)
    {f : ℂ → X} (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    ∃ H, Differentiable ℂ H ∧ Pull U P f H := by
  let H := fun z => deriv (P (f z) ∘ f) z
  have diff (x z) (hz : f z ∈ U x) : DifferentiableAt ℂ (P x ∘ f) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((hd x).mdifferentiableAt ((ho x).1.mem_nhds hz)).comp z (hf z))
  have h : Pull U P f H := by
    intro x z hz
    have h0 : HasDerivAt (P (f z) ∘ f) (H z) z :=
      (diff _ _ (ho (f z)).2).hasDerivAt
    apply (h0.add_const (P x (f z) - P (f z) (f z))).congr_of_eventuallyEq
    filter_upwards [(hf z).continuousAt.eventually (ht x (f z) (f z) hz (ho _).2)] with w hw
    dsimp only [Function.comp_apply]
    rw [← hw]
    abel
  refine ⟨H, ?_, h⟩
  intro z
  let s := f ⁻¹' U (f z)
  have hs : IsOpen s := (ho _).1.preimage hf.continuous
  have hn : s ∈ 𝓝 z := hs.mem_nhds (ho (f z)).2
  have dd : DifferentiableOn ℂ (P (f z) ∘ f) s :=
    fun w hw => (diff _ _ hw).differentiableWithinAt
  apply ((dd.deriv hs).differentiableAt hn).congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  exact (h _ _ hw).deriv.symm

private theorem transverse (v : (ℂ × ℂ)) (hv : ‖v‖ = 1) :
    ∃ L : (ℂ × ℂ) →L[ℂ] ℂ, L ≠ 0 ∧ L v = 0 := by
  let L := v.2 • ContinuousLinearMap.fst ℂ ℂ ℂ - v.1 • ContinuousLinearMap.snd ℂ ℂ ℂ
  refine ⟨L, ?_, by simp [L, mul_comm]⟩
  intro h
  have h1 := DFunLike.congr_fun h ((0, 1) : (ℂ × ℂ))
  have h2 := DFunLike.congr_fun h ((1, 0) : (ℂ × ℂ))
  simp [L] at h1 h2
  have : v = 0 := Prod.ext h1 h2
  simp [this] at hv

private theorem nonzero {U : X → Set X} {P : X → X → (ℂ × ℂ)}
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hi : ∀ x, ∀ᶠ y in 𝓝 x, P x y = P x x → y = x)
    {f : ℂ → X} {H : ℂ → (ℂ × ℂ)} (cf : Continuous f) (hp : Pull U P f H)
    (hn : ∃ z w, f z ≠ f w) : ∃ z, H z ≠ 0 := by
  by_contra! h
  have hc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
      ((ho (f z)).1.preimage cf |>.mem_nhds (x := z) (ho (f z)).2)
    have dh (w) (hw : w ∈ ball z r) : HasDerivAt (P (f z) ∘ f) (0 : (ℂ × ℂ)) w := by
      rw [← h w]
      exact hp _ _ (hs hw)
    filter_upwards [ball_mem_nhds z hr, cf.continuousAt.eventually (hi (f z))] with w hw he
    apply he
    have heq := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : (ℂ × ℂ))) (C := 0)
      (fun y hy => (dh y hy).hasDerivWithinAt) (fun _ _ => (norm_zero).le)
      (mem_ball_self hr) hw
    rw [zero_mul] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm heq (norm_nonneg _)))
  obtain ⟨z, w, hzw⟩ := hn
  exact hzw (hc.apply_eq_of_preconnectedSpace z w)

/- A first exit from the interior of K lies in K. -/
private theorem first_exit {f : ℂ → X} (cf : Continuous f) {K : Set X} (hk : IsClosed K)
    (h0 : f 0 ∈ interior K) (hbad : ¬ MapsTo f (closedBall 0 1) K) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ f z ∉ interior K ∧ MapsTo f (closedBall 0 ‖z‖) K := by
  let s := closedBall (0 : ℂ) 1 ∩ (f ⁻¹' interior K)ᶜ
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right
    (isOpen_interior.preimage cf).isClosed_compl
  have hne : s.Nonempty := by
    by_contra hn
    exact hbad fun z hz => interior_subset (by
      by_contra h
      exact hn ⟨z, hz, h⟩)
  obtain ⟨z, ⟨hz, hout⟩, hmin⟩ := hs.exists_isMinOn hne continuous_norm.continuousOn
  rw [mem_closedBall, dist_zero_right] at hz
  have hnz : z ≠ 0 := by rintro rfl; exact hout h0
  refine ⟨z, hz, hout, ?_⟩
  change closedBall 0 ‖z‖ ⊆ f ⁻¹' K
  rw [← closure_ball _ (norm_ne_zero_iff.mpr hnz), (hk.preimage cf).closure_subset_iff]
  intro w hw
  rw [mem_ball, dist_zero_right] at hw
  apply interior_subset (s := K)
  by_contra hh
  exact hw.not_ge (hmin (show w ∈ s from ⟨by simpa using hw.le.trans hz, hh⟩))

/- If a projection of the primitive changes very little, the image cannot
leave K. Cauchy's estimate then bounds the full derivative at zero. -/
private theorem trap {U : X → Set X} {P : X → X → (ℂ × ℂ)}
    {x : X} {K : Set X} (hk : IsClosed K) (hu : K ⊆ U x)
    (hsmall : ∀ y ∈ K, ‖P x y - P x x‖ ≤ 1/2)
    {L : (ℂ × ℂ) →L[ℂ] ℂ} {δ : ℝ} (hd : 0 < δ)
    (hsep : ∀ y ∈ K, dist (L (P x y)) (L (P x x)) < δ → y ∈ interior K)
    {f : ℂ → X} {H : ℂ → (ℂ × ℂ)} (cf : Continuous f) (hp : Pull U P f H)
    (h0 : f 0 ∈ interior K) (hclose : dist (L (P x (f 0))) (L (P x x)) < δ/2)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L (H z)‖ ≤ δ/2) :
    ‖H 0‖ ≤ 1/2 := by
  have hstay : MapsTo f (closedBall 0 1) K := by
    by_contra h
    obtain ⟨z, hz, hout, hin⟩ := first_exit cf hk h0 h
    have dh (w) (hw : w ∈ closedBall (0 : ℂ) ‖z‖) :
        HasDerivAt (L ∘ (P x ∘ f)) (L (H w)) w :=
      L.hasFDerivAt.comp_hasDerivAt w (hp x w (hu (hin hw)))
    have hz' : z ∈ closedBall (0 : ℂ) ‖z‖ := by simp
    have heq := (convex_closedBall 0 ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun w => L (H w)) (fun w hw => (dh w hw).hasDerivWithinAt)
      (fun w hw => hb w (closedBall_subset_closedBall hz hw))
      (mem_closedBall_self (norm_nonneg _)) hz'
    simp only [Function.comp_apply, sub_zero] at heq
    apply hout
    apply hsep _ (hin hz')
    refine lt_of_le_of_lt (dist_triangle _ (L (P x (f 0))) _) ?_
    rw [dist_eq_norm (L (P x (f z)))]
    nlinarith
  let g := fun z => (P x ∘ f) z - P x x
  have dg (z) (hz : z ∈ closedBall (0 : ℂ) 1) : HasDerivAt g (H z) z :=
    (hp x z (hu (hstay hz))).sub_const _
  have diff : DifferentiableOn ℂ g (closedBall 0 1) :=
    fun z hz => (dg z hz).differentiableAt.differentiableWithinAt
  have bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (R := 1) (C := 1/2) zero_lt_one (diff.diffContOnCl_ball subset_rfl)
    (fun z hz => hsmall _ (hstay (sphere_subset_closedBall hz)))
  rwa [(dg 0 (mem_closedBall_self zero_le_one)).deriv, div_one] at bound

private theorem neighborhood [T2Space X] [CompactSpace X] {x : X} {U : Set X}
    {P : X → (ℂ × ℂ)} (hu : U ∈ 𝓝 x) (cp : ContinuousOn P U)
    {L : (ℂ × ℂ) →L[ℂ] ℂ} (hi : ∀ᶠ y in 𝓝 x, L (P y) = L (P x) → y = x) :
    ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧ K ⊆ U ∧
      (∀ y ∈ K, ‖P y - P x‖ ≤ 1/2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, dist (L (P y)) (L (P x)) < δ → y ∈ interior K := by
  have hs : ∀ᶠ y in 𝓝 x, ‖P y - P x‖ ≤ 1/2 := by
    filter_upwards [(cp.continuousAt hu) (ball_mem_nhds (P x)
      (show (0 : ℝ) < 1/2 by norm_num))] with y hy
    exact (dist_eq_norm (P y) (P x)) ▸ (mem_ball.mp hy).le
  obtain ⟨W, hw, hwo, hx⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hs hi))
  obtain ⟨K, hk, hxi, hkw⟩ := exists_compact_subset hwo hx
  have hku : K ⊆ U := fun _ hy => (hw (hkw hy)).1
  refine ⟨K, hk.isClosed, hxi, hku, fun y hy => (hw (hkw hy)).2.1, ?_⟩
  let B := K ∩ (interior K)ᶜ
  have hB : IsCompact B := hk.inter_right isOpen_interior.isClosed_compl
  have cb : ContinuousOn (L ∘ P) B :=
    L.continuous.comp_continuousOn (cp.mono (fun _ hy => hku hy.1))
  have hn : L (P x) ∈ ((L ∘ P) '' B)ᶜ := by
    rintro ⟨y, ⟨hy, hny⟩, he⟩
    have heq : y = x := (hw (hkw hy)).2.2 he
    exact hny (heq.symm ▸ hxi)
  obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp
    ((hB.image_of_continuousOn cb).isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨δ, hd, fun y hy he => ?_⟩
  by_contra hout
  exact hh (mem_ball.mpr he) ⟨y, ⟨hy, hout⟩, rfl⟩

/- On fixed disks the normalized derivatives approach their central
value uniformly, by the Schwarz lemma on the expanding disks. -/
private theorem flat {G : ℕ → ℂ → (ℂ × ℂ)} {r : ℕ → ℝ}
    (dg : ∀ n, Differentiable ℂ (G n)) (hg : ∀ n, ‖G n 0‖ = 1)
    (hb : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), ‖G n z‖ ≤ 2)
    (hr : Tendsto r atTop atTop)
    {v : (ℂ × ℂ)} (hv : Tendsto (fun n => G n 0) atTop (𝓝 v))
    {L : (ℂ × ℂ) →L[ℂ] ℂ} (hl : L v = 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖L (G n z)‖ ≤ δ / 2 := by
  have hL : ∀ᶠ u in 𝓝 v, ‖L u‖ ≤ δ / 2 :=
    (L.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖L v‖ < δ/2 by rw [hl, norm_zero]; positivity))).mono
        fun _ h => le_of_lt h
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hL
  have ht : Tendsto (fun n => 3 / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [hr.eventually (eventually_gt_atTop 1),
    ht.eventually (gt_mem_nhds (half_pos he)), Metric.tendsto_nhds.mp hv _ (half_pos he)]
    with n hn hq hc
  intro z hz
  have hmaps : MapsTo (G n) (ball 0 (r n)) (closedBall (G n 0) 3) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg n, hb n w hw])
  have hz' := mem_closedBall.mp hz
  have hc' := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (dg n).differentiableOn hmaps (mem_ball.mpr (hz'.trans_lt hn))
  apply hε
  rw [mem_ball]
  refine (dist_triangle _ (G n 0) _).trans_lt ?_
  have hpos : 0 < r n := lt_trans zero_lt_one hn
  have hm := mul_le_mul_of_nonneg_left hz' (show 0 ≤ 3 / r n by positivity)
  change 3 / r n < ε / 2 at hq
  linarith

private theorem rescale {U : X → Set X} {P : X → X → (ℂ × ℂ)}
    {f : ℂ → X} {H : ℂ → (ℂ × ℂ)} (cf : Continuous f) (hp : Pull U P f H)
    (dh : Differentiable ℂ H) (hn : ∃ z, H z ≠ 0) (n : ℕ) :
    ∃ (F : ℂ → X) (G : ℂ → (ℂ × ℂ)), Continuous F ∧ Pull U P F G ∧
      Differentiable ℂ G ∧ ‖G 0‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) (n + 1 : ℝ), ‖G z‖ ≤ 2 := by
  obtain ⟨p, t, he, hb⟩ := peak dh hn (n + 1) (by positivity)
  let a (z : ℂ) := p + t * z
  have da (z) : HasDerivAt a t z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul t).const_add p)
  have ad : Differentiable ℂ a := fun z => (da z).differentiableAt
  refine ⟨f ∘ a, fun z => t • H (a z), cf.comp ad.continuous, ?_,
    (dh.comp ad).const_smul t, by simpa [a] using he, hb⟩
  intro x z hz
  exact (hp x (a z) hz).scomp z (da z)

private theorem impossible [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    {U : X → Set X} {P : X → X → (ℂ × ℂ)}
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (cp : ∀ x, ContinuousOn (P x) (U x))
    (hi : ∀ L : (ℂ × ℂ) →L[ℂ] ℂ, L ≠ 0 → ∀ x,
      ∀ᶠ y in 𝓝 x, L (P x y) = L (P x x) → y = x)
    {f : ℂ → X} {H : ℂ → (ℂ × ℂ)} (cf : Continuous f) (hp : Pull U P f H)
    (dh : Differentiable ℂ H) (hn : ∃ z, H z ≠ 0) : False := by
  choose F G hF hP dG hG hb using rescale cf hp dh hn
  have hcompact := (isCompact_univ (X := X)).prod (isCompact_sphere (0 : (ℂ × ℂ)) 1)
  obtain ⟨⟨x, v⟩, hmem, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := fun n => (F n 0, G n 0)) (fun n => ⟨mem_univ _, by simp [hG n]⟩)
  have hx : Tendsto (fun n => F (φ n) 0) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, v)).comp hlim
  have hv : Tendsto (fun n => G (φ n) 0) atTop (𝓝 v) :=
    (continuous_snd.tendsto (x, v)).comp hlim
  have hv1 : ‖v‖ = 1 := by simpa using (show v ∈ sphere (0 : (ℂ × ℂ)) 1 from hmem.2)
  obtain ⟨L, hnL, hl⟩ := transverse v hv1
  have hu := (ho x).1.mem_nhds (ho x).2
  obtain ⟨K, hk, hxi, hku, hs, δ, hd, hsep⟩ := neighborhood hu (cp x) (hi L hnL x)
  have hr : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hflat := flat (G := G ∘ φ) (r := fun n => (φ n : ℝ) + 1)
    (fun n => dG (φ n)) (fun n => hG (φ n)) (fun n => hb (φ n)) hr hv hl hd
  have hc : Tendsto (fun n => L (P x (F (φ n) 0))) atTop (𝓝 (L (P x x))) :=
    L.continuous.continuousAt.tendsto.comp (((cp x).continuousAt hu).tendsto.comp hx)
  obtain ⟨n, h0, hclose, hbound⟩ := ((hx.eventually
    (isOpen_interior.mem_nhds hxi)).and ((Metric.tendsto_nhds.mp hc _ (half_pos hd)).and
      hflat)).exists
  have h := trap hk hku hs hd hsep (hF (φ n)) (hP (φ n)) h0 hclose hbound
  rw [hG] at h
  norm_num at h

end MordellCurve

open MordellCurve

theorem OMA.solution : type_of% @OMA.S_mo_366807_c2.main := by
  intro X _ _ _ _ _ _ _ hg
  obtain ⟨U, P, ho, hd, ht, hi⟩ := hg
  have hiso (L : (ℂ × ℂ) →L[ℂ] ℂ) (hl : L ≠ 0) (x : X) :
      ∀ᶠ y in 𝓝 x, L (P x y) = L (P x x) → y = x := by
    apply isolated (Q := fun a => L ∘ P a) ho _ _ (hi L hl) x
    · intro a b hb
      have hL : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) L (P a b) :=
        mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
      exact (hL.comp b ((hd a).mdifferentiableAt
        ((ho a).1.mem_nhds hb))).mdifferentiableWithinAt
    · intro a b hb
      filter_upwards [ht a b b hb (ho b).2] with c hc
      simpa only [Function.comp_apply, map_sub] using congrArg L hc
  have hdiscrete (x : X) : ∀ᶠ y in 𝓝 x, P x y = P x x → y = x := by
    obtain ⟨L, hn, _⟩ := transverse ((1, 0) : ℂ × ℂ) (by simp [Prod.norm_def])
    exact (hiso L hn x).mono fun y h e => h (congrArg L e)
  have hempty : IsEmpty {f : ℂ → X // MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∧
      ∃ z w : ℂ, f z ≠ f w} := by
    constructor
    rintro ⟨f, hf, hn⟩
    obtain ⟨H, dh, hp⟩ := pullback ho hd ht hf
    exact impossible ho (fun x => (hd x).continuousOn) hiso hf.continuous hp dh
      (nonzero ho hdiscrete hf.continuous hp hn)
  infer_instance
