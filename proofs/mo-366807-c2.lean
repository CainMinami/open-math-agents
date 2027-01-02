import OMAStatements.S_mo_366807_c2

section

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
  have charts (a : X) : ∃ r > 0,
      AnalyticOnNhd ℂ (Q a ∘ (chartAt ℂ a).symm) (ball (chartAt ℂ a a) r) := by
    let e := chartAt ℂ a
    have ha : a ∈ e.source := mem_chart_source ℂ a
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm (ho a).1) (e a)
      ⟨e.map_source ha, by simp [ha, ho a]⟩
    exact ⟨r, hr, (mdifferentiableOn_iff_differentiableOn.mp ((hd a).comp
      ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ a)).mono fun _ hz => (h hz).1)
      fun _ hz => (h hz).2)).analyticOnNhd isOpen_ball⟩
  have hs : IsLocallyConstant fun a => ∀ᶠ b in 𝓝 a, Q a b = Q a a := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    obtain ⟨r, hr, h⟩ := charts a
    let e := chartAt ℂ a
    let W := e.source ∩ e ⁻¹' ball (e a) r
    have hW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
    have haW : a ∈ W := ⟨mem_chart_source ℂ a, mem_ball_self hr⟩
    have key : ∀ b ∈ W, ∀ c ∈ W, (∀ᶠ y in 𝓝 b, Q a y = Q a b) →
        ∀ᶠ y in 𝓝 c, Q a y = Q a c := fun b hb c hc hc' => by
      have eq : ∀ y ∈ W, Q a y = Q a b := fun y hy =>
        (congrArg (Q a) (e.left_inv hy.1)).symm.trans
          (h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
            (convex_ball _ _).isPreconnected hb.2
            ((e.eventually_nhds' (fun y => Q a y = Q a b) hb.1).mpr hc') hy.2)
      filter_upwards [hW.mem_nhds hc] with y hy
      rw [eq y hy, eq c hc]
    filter_upwards [hW.mem_nhds haW, (ho a).1.mem_nhds (ho a).2] with b hbW hbU
    exact propext ((eventually_congr ((ht a b hbU).mono fun c hc =>
      (eq_iff_eq_of_sub_eq_sub (sub_eq_sub_iff_sub_eq_sub.mp hc)).symm)).trans
        ⟨key b hbW a haW, key a haW b hbW⟩)
  obtain ⟨b, hb⟩ := hne
  obtain ⟨r, hr, h⟩ := charts x
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  rcases (h _ (mem_ball_self hr)).eventually_eq_or_eventually_ne
      (analyticAt_const (v := Q x x)) with he | he
  · exact (hb ((hs.apply_eq_of_preconnectedSpace x b).mp
      ((e.eventually_nhds' (fun y => Q x y = Q x x) hxs).mp he))).elim
  · filter_upwards [e.open_source.mem_nhds hxs,
      (e.eventually_nhds _ hxs).mp (eventually_nhdsWithin_iff.mp he)] with y hy hz hyq
    by_contra hn
    exact hz (fun hh => hn (e.injOn hy hxs hh)) ((congrArg (Q x) (e.left_inv hy)).trans hyq)

/- Maximize the norm of the pulled-back forms times the distance to the
boundary, then zoom in so that the derivative at the center has norm one. -/
private theorem peak {H : ℂ → ℂ × ℂ} (hd : Differentiable ℂ H)
    (hn : ∃ z, H z ≠ 0) (R : ℝ) (hr : 0 < R) :
    ∃ p t : ℂ, ‖t • H p‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) R, ‖t • H (p + t * z)‖ ≤ 2 := by
  obtain ⟨a, ha⟩ := hn
  let D := 2 * R / ‖H a‖
  have hD : 0 < D := div_pos (by positivity) (norm_pos_iff.mpr ha)
  obtain ⟨p, -, hmax⟩ := (isCompact_closedBall a D).exists_isMaxOn
    ⟨a, mem_closedBall_self hD.le⟩ (f := fun z => (D - dist z a) * ‖H z‖)
    (by have := hd.continuous; fun_prop)
  have hbig : 2 * R ≤ (D - dist p a) * ‖H p‖ := by
    simpa [D, ha] using isMaxOn_iff.mp hmax a (mem_closedBall_self hD.le)
  have hM : 0 < ‖H p‖ := norm_pos_iff.mpr fun h => by
    rw [h, norm_zero] at hbig; linarith
  let t : ℂ := (‖H p‖ : ℂ)⁻¹
  have ht : ‖t‖ = ‖H p‖⁻¹ := by simp [t]
  refine ⟨p, t, by rw [norm_smul, ht, inv_mul_cancel₀ hM.ne'], fun z hz => ?_⟩
  rw [mem_ball_zero_iff] at hz
  let q := p + t * z
  have hqp : dist q p = ‖z‖ / ‖H p‖ := by simp [q, ht, div_eq_inv_mul]
  have hgap : 2 * dist q p < D - dist p a := by
    rw [hqp, ← mul_div_assoc, div_lt_iff₀ hM]
    linarith
  have hqa : dist q a < D := by
    linarith [dist_triangle q p a, dist_nonneg (x := q) (y := p)]
  have hcmp : (D - dist q a) * ‖H q‖ ≤ (D - dist p a) * ‖H p‖ :=
    hmax (mem_closedBall.mpr hqa.le)
  rw [norm_smul, ht, inv_mul_le_iff₀ hM]
  change ‖H q‖ ≤ _
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hqa)
  nlinarith [mul_le_mul_of_nonneg_right (show D - dist p a ≤ 2 * (D - dist q a) by
    linarith [dist_triangle q p a]) hM.le]

private def Pull (U : X → Set X) (P : X → X → ℂ × ℂ) (f : ℂ → X) (H : ℂ → ℂ × ℂ) : Prop :=
  ∀ x z, f z ∈ U x → HasDerivAt (P x ∘ f) (H z) z

variable {U : X → Set X} {P : X → X → ℂ × ℂ} {f : ℂ → X} {H : ℂ → ℂ × ℂ}

private theorem pullback [ChartedSpace ℂ X]
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hd : ∀ x, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (P x) (U x))
    (ht : ∀ x y z, z ∈ U x → z ∈ U y →
      ∀ᶠ w in 𝓝 z, P x w - P y w = P x z - P y z)
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    ∃ H, Differentiable ℂ H ∧ Pull U P f H := by
  let H := fun z => deriv (P (f z) ∘ f) z
  have diff (x z) (hz : f z ∈ U x) : DifferentiableAt ℂ (P x ∘ f) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((hd x).mdifferentiableAt ((ho x).1.mem_nhds hz)).comp z (hf z))
  have h : Pull U P f H := fun x z hz => by
    apply ((diff _ _ (ho (f z)).2).hasDerivAt.add_const
      (P x (f z) - P (f z) (f z))).congr_of_eventuallyEq
    filter_upwards [(hf z).continuousAt.eventually (ht x (f z) (f z) hz (ho _).2)] with w hw
    simp [← hw]
  refine ⟨H, fun z => ?_, h⟩
  have hn : f ⁻¹' U (f z) ∈ 𝓝 z := hf.continuous.continuousAt ((ho _).1.mem_nhds (ho _).2)
  have dd : DifferentiableOn ℂ (P (f z) ∘ f) (f ⁻¹' U (f z)) :=
    fun w hw => (diff _ _ hw).differentiableWithinAt
  exact (dd.analyticAt hn).deriv.differentiableAt.congr_of_eventuallyEq
    (eventually_of_mem hn fun w hw => (h _ _ hw).deriv.symm)

private theorem nonzero (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hi : ∀ x, ∀ᶠ y in 𝓝 x, P x y = P x x → y = x)
    (cf : Continuous f) (hp : Pull U P f H)
    (hn : ∃ z w, f z ≠ f w) : ∃ z, H z ≠ 0 := by
  by_contra! h
  have hc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ((ho (f z)).1.preimage cf) z (ho (f z)).2
    have dh (w) (hw : w ∈ ball z r) : HasDerivAt (P (f z) ∘ f) 0 w := h w ▸ hp _ _ (hs hw)
    filter_upwards [ball_mem_nhds z hr, cf.continuousAt.eventually (hi (f z))] with w hw he
    exact he (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (fun y hy => (dh y hy).differentiableAt.differentiableWithinAt) (fun y hy => (dh y hy).deriv)
      hw (mem_ball_self hr))
  obtain ⟨z, w, hzw⟩ := hn
  exact hzw (hc.apply_eq_of_preconnectedSpace z w)

/- Rescale around the peaks. A functional annihilating the limit of the central
derivatives is small on the unit disk (Schwarz), so the disk cannot leave a small
neighborhood of the limit point. Cauchy's estimate then bounds the derivative. -/
private theorem impossible [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (ho : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (cp : ∀ x, ContinuousOn (P x) (U x))
    (hi : ∀ L : ℂ × ℂ →L[ℂ] ℂ, L ≠ 0 → ∀ x,
      ∀ᶠ y in 𝓝 x, L (P x y) = L (P x x) → y = x)
    (cf : Continuous f) (hp : Pull U P f H)
    (dh : Differentiable ℂ H) (hn : ∃ z, H z ≠ 0) : False := by
  choose p t he hb using fun n : ℕ => peak dh hn (n + 1) (by positivity)
  let a n z := p n + t n * z
  let G n z := t n • H (a n z)
  have hG n : ‖G n 0‖ = 1 := by simpa [G, a] using he n
  obtain ⟨⟨x, v⟩, ⟨-, hv1⟩, φ, hφ, hlim⟩ := (isCompact_univ.prod
    (isCompact_sphere (0 : ℂ × ℂ) 1)).tendsto_subseq
    (x := fun n => (f (a n 0), G n 0)) fun n => ⟨mem_univ _, by simp [hG]⟩
  have hx : Tendsto (fun n => f (a (φ n) 0)) atTop (𝓝 x) := hlim.fst_nhds
  have hv : Tendsto (fun n => G (φ n) 0) atTop (𝓝 v) := hlim.snd_nhds
  rw [mem_sphere_zero_iff_norm] at hv1
  let L : ℂ × ℂ →L[ℂ] ℂ := v.2 • .fst ℂ ℂ ℂ - v.1 • .snd ℂ ℂ ℂ
  have hnL : L ≠ 0 := fun h => by
    have h1 := congr($h (0, 1))
    have h2 := congr($h (1, 0))
    simp [L] at h1 h2
    simp [show v = 0 from Prod.ext h1 h2] at hv1
  have hl : L v = 0 := by simp [L, mul_comm]
  have hu := (ho x).1.mem_nhds (ho x).2
  have hs := (((cp x).continuousAt hu).sub_const (P x x)).norm.eventually
    (ge_mem_nhds (show ‖P x x - P x x‖ < 1/2 by norm_num))
  obtain ⟨W, hw, hwo, hxW⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hs (hi L hnL x)))
  obtain ⟨K, hk, hxi, hkw⟩ := exists_compact_subset hwo hxW
  have hku : K ⊆ U x := fun _ hy => (hw (hkw hy)).1
  obtain ⟨δ, hd, hsep⟩ := (hk.diff isOpen_interior).exists_forall_le' (a := (0:ℝ))
    (f := fun y => dist (L (P x y)) (L (P x x)))
    ((L.continuous.dist continuous_const).comp_continuousOn ((cp x).mono (sdiff_subset.trans hku)))
    fun y hy => dist_pos.mpr fun h => hy.2 ((hw (hkw hy.1)).2.2 h ▸ hxi)
  have hr : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hflat := (((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hr).add
    (tendsto_iff_dist_tendsto_zero.mp hv)).const_mul ‖L‖
  have hc : Tendsto (fun n => L (P x (f (a (φ n) 0)))) atTop (𝓝 (L (P x x))) :=
    (L.continuous.continuousAt.comp ((cp x).continuousAt hu)).tendsto.comp hx
  obtain ⟨n, h0, hclose, hn1, hsmall⟩ := ((hx.eventually (isOpen_interior.mem_nhds hxi)).and
    ((Metric.tendsto_nhds.mp hc _ (half_pos hd)).and ((hr.eventually_gt_atTop 1).and
      (hflat.eventually (ge_mem_nhds
        (show ‖L‖ * (0 + 0) < δ / 2 by simpa using half_pos hd)))))).exists
  set m := φ n
  have dG : Differentiable ℂ (G m) := by unfold G a; fun_prop
  have hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L (G m z)‖ ≤ δ / 2 := fun z hz => by
    have hz' := mem_closedBall.mp hz
    have hmaps : MapsTo (G m) (ball 0 (m + 1 : ℝ)) (closedBall (G m 0) 3) := fun w hw =>
      (dist_le_norm_add_norm _ _).trans (by linarith [hG m, show ‖G m w‖ ≤ 2 from hb m w hw])
    have hc := Complex.dist_le_div_mul_dist_of_mapsTo_ball dG.differentiableOn hmaps
      (mem_ball.mpr (hz'.trans_lt hn1))
    have := L.le_opNorm (G m z - v)
    rw [map_sub, hl, sub_zero] at this
    refine this.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)) hsmall)
    rw [← dist_eq_norm]
    exact (dist_triangle _ (G m 0) _).trans (add_le_add_left
      (hc.trans (mul_le_of_le_one_right (by positivity) hz')) _)
  have cF : Continuous fun z => f (a m z) := cf.comp (by unfold a; fun_prop)
  have hP (z) (hz : f (a m z) ∈ U x) : HasDerivAt (fun z => P x (f (a m z))) (G m z) z :=
    (hp x _ hz).scomp z
      (by simpa [a] using ((hasDerivAt_id z).const_mul (t m)).const_add (p m))
  have hstay : ∀ z ∈ closedBall (0 : ℂ) 1, f (a m z) ∈ K := fun w hw' => by
    by_contra hwK
    obtain ⟨z, ⟨hz, hout⟩, hmin⟩ := ((isCompact_closedBall (0 : ℂ) 1).diff
      (isOpen_interior.preimage cF)).exists_isMinOn ⟨w, hw', fun h => hwK (interior_subset h)⟩
      continuous_norm.continuousOn
    rw [mem_closedBall_zero_iff] at hz
    have hin : closedBall 0 ‖z‖ ⊆ (fun z => f (a m z)) ⁻¹' K := by
      have hz0 : z ≠ 0 := by rintro rfl; exact hout h0
      rw [← closure_ball _ (norm_ne_zero_iff.mpr hz0),
        (hk.isClosed.preimage cF).closure_subset_iff]
      intro w hw
      rw [mem_ball_zero_iff] at hw
      refine interior_subset (s := K) (by_contra fun h => ?_)
      exact hw.not_ge (isMinOn_iff.mp hmin w ⟨mem_closedBall_zero_iff.mpr (hw.le.trans hz), h⟩)
    have hz' : z ∈ closedBall (0 : ℂ) ‖z‖ := by simp
    have heq := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (L.hasFDerivAt.comp_hasDerivAt w (hP w (hku (hin hw)))).hasDerivWithinAt)
      (fun w hw => hbound w (closedBall_subset_closedBall hz hw))
      (mem_closedBall_self (norm_nonneg _)) hz'
    simp only [Function.comp_apply, sub_zero, ← dist_eq_norm] at heq
    refine (hsep _ ⟨hin hz', hout⟩).not_gt ?_
    linarith [dist_triangle (L (P x (f (a m z)))) (L (P x (f (a m 0)))) (L (P x x)),
      mul_le_of_le_one_right (half_pos hd).le hz]
  have dg (z) (hz : z ∈ closedBall (0 : ℂ) 1) :=
    (hP z (hku (hstay z hz))).sub_const (P x x)
  have bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := 1/2)
    zero_lt_one (DifferentiableOn.diffContOnCl_ball
      (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) subset_rfl)
    fun z hz => (hw (hkw (hstay z (sphere_subset_closedBall hz)))).2.1
  rw [(dg 0 (mem_closedBall_self zero_le_one)).deriv, div_one] at bound
  linarith [hG m]

end MordellCurve

open MordellCurve

theorem OMA.solution : type_of% @OMA.S_mo_366807_c2.main := by
  intro X _ _ _ _ _ _ _ ⟨U, P, ho, hd, ht, hi⟩
  have hiso (L : ℂ × ℂ →L[ℂ] ℂ) (hl : L ≠ 0) (x : X) :
      ∀ᶠ y in 𝓝 x, L (P x y) = L (P x x) → y = x :=
    isolated (Q := fun a => L ∘ P a) ho
      (fun a => L.differentiable.mdifferentiable.comp_mdifferentiableOn (hd a))
      (fun a b hb => (ht a b b hb (ho b).2).mono fun c hc => by simpa using congrArg L hc)
      (hi L hl) x
  refine @Finite.of_subsingleton _ ⟨fun ⟨f, hf, hn⟩ => ?_⟩
  obtain ⟨H, dh, hp⟩ := pullback ho hd ht hf
  exact (impossible ho (fun x => (hd x).continuousOn) hiso hf.continuous hp dh
    (nonzero ho (fun x => (hiso (.fst ℂ ℂ ℂ) (fun h => by simpa using congr($h (1, 0))) x).mono
      fun _ h e => h (by rw [e])) hf.continuous hp hn)).elim

end
