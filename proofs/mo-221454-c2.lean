import OMAStatements.S_mo_221454_c2
import Mathlib

open scoped ContDiff InnerProductSpace

/- The radial length argument and angular rigidity calculation are adapted from
   open-math-agents, proofs/mo-221454.lean. -/
namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454_c2

theorem lower_bound {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (γ : ℝ → E n) (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = 0)
    (hmap : MapsTo γ (Icc 0 1) (Metric.ball 0 r)) :
    ‖γ 1‖ ≤ pathLength G γ := by
  unfold pathLength
  set I : ℝ → ℝ := fun s => Real.sqrt (G (γ s) (deriv γ s) (deriv γ s)) with hI
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hIc : ContinuousOn I (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => G (γ s)) (Icc 0 1) := hGc.comp hγc.continuousOn hmap
    have h2 := (h1.clm_apply hdc.continuousOn).clm_apply hdc.continuousOn
    exact h2.sqrt
  have hInn : ∀ s, 0 ≤ I s := fun s => Real.sqrt_nonneg _
  have hderiv : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    ((hγ.differentiable one_ne_zero) s).hasDerivAt
  -- the last zero of γ
  set Z := {s ∈ Icc (0:ℝ) 1 | γ s = 0} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_eq hγc continuous_const)
  have hZne : Z.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, h0⟩⟩
  have hZb : BddAbove Z := ⟨1, fun s hs => hs.1.2⟩
  set s0 := sSup Z with hs0
  have hs0Z : s0 ∈ Z := hZc.csSup_mem hZne hZb
  have hs0le : s0 ≤ 1 := hs0Z.1.2
  have hs0ge : 0 ≤ s0 := hs0Z.1.1
  have hafter : ∀ s, s0 < s → s ≤ 1 → γ s ≠ 0 := by
    intro s hs hs1 hγs
    have : s ≤ s0 := le_csSup hZb ⟨⟨le_trans hs0ge hs.le, hs1⟩, hγs⟩
    linarith
  have hint : IntervalIntegrable I MeasureTheory.volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have hint1 : IntervalIntegrable I MeasureTheory.volume 0 s0 :=
    hint.mono_set (by rw [uIcc_of_le hs0ge, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs0le)
  have hint2 : IntervalIntegrable I MeasureTheory.volume s0 1 :=
    hint.mono_set (by rw [uIcc_of_le hs0le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs0ge le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnn1 : 0 ≤ ∫ s in (0:ℝ)..s0, I s := intervalIntegral.integral_nonneg hs0ge (fun s _ => hInn s)
  have hmain : ‖γ 1‖ - ‖γ s0‖ ≤ ∫ s in s0..1, I s := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs0le
      (hγc.norm.continuousOn)
      (g' := fun s => inner ℝ (γ s) (deriv γ s) / ‖γ s‖)
    · intro s hs
      have hne := hafter s hs.1 hs.2.le
      have hpos : 0 < inner ℝ (γ s) (γ s) := real_inner_self_pos.mpr hne
      have h1 := (hderiv s).inner ℝ (hderiv s)
      have h2 := h1.sqrt hpos.ne'
      have h3 : (fun t => Real.sqrt (inner ℝ (γ t) (γ t))) = fun t => ‖γ t‖ := by
        funext t; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [h3] at h2
      have h4 : (inner ℝ (γ s) (deriv γ s) + inner ℝ (deriv γ s) (γ s)) /
          (2 * Real.sqrt (inner ℝ (γ s) (γ s))) = inner ℝ (γ s) (deriv γ s) / ‖γ s‖ := by
        rw [real_inner_comm (deriv γ s) (γ s), real_inner_self_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]
        have : ‖γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hne
        field_simp
        ring
      rw [h4] at h2
      exact h2.hasDerivWithinAt
    · exact (hIc.mono (Icc_subset_Icc hs0ge le_rfl)).integrableOn_Icc
    · intro s hs
      have hne := hafter s hs.1 hs.2.le
      have hsI : s ∈ Icc (0:ℝ) 1 := ⟨le_trans hs0ge hs.1.le, hs.2.le⟩
      have hl := hGlow (γ s) (hmap hsI) (deriv γ s) hne
      calc inner ℝ (γ s) (deriv γ s) / ‖γ s‖
          ≤ |inner ℝ (γ s) (deriv γ s) / ‖γ s‖| := le_abs_self _
        _ = Real.sqrt ((inner ℝ (γ s) (deriv γ s) / ‖γ s‖) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ I s := Real.sqrt_le_sqrt hl
  have hγs0 : γ s0 = 0 := hs0Z.2
  rw [hγs0, norm_zero, sub_zero] at hmain
  linarith

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454_c2

theorem cs_div {n : ℕ} (y w : E n) (hy : y ≠ 0) : (inner ℝ y w / ‖y‖) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h := abs_real_inner_le_norm y w
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : (inner ℝ y w) ^ 2 ≤ (‖y‖ * ‖w‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [this]

theorem radial {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (hGrad : ∀ x ∈ Metric.ball (0 : E n) r, ∀ s ∈ Icc (0:ℝ) 1, G (s • x) x x = ‖x‖ ^ 2) :
    ∀ x ∈ Metric.ball (0 : E n) r, IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧
      γ 1 = x ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧ d = pathLength G γ} ‖x‖ := by
  intro x hx
  constructor
  · refine ⟨fun s => s • x, ?_, by simp, by simp, ?_, ?_⟩
    · exact contDiff_id.smul contDiff_const
    · intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact hs.2
        _ < r := by simpa using hx
    · unfold pathLength
      have hd : ∀ s, deriv (fun s : ℝ => s • x) s = x := fun s => by
        simpa using ((hasDerivAt_id s).smul_const x).deriv
      simp only [hd]
      rw [intervalIntegral.integral_congr (g := fun _ => ‖x‖)]
      · simp
      · intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        simp only
        rw [hGrad x hx s hs, Real.sqrt_sq (norm_nonneg _)]
  · rintro d ⟨γ, hγ, h0, h1, hmap, rfl⟩
    rw [← h1]
    exact lower_bound G r hGc hGlow γ hγ h0 hmap

theorem inner_one (a b : E 0) : inner ℝ a b = a 0 * b 0 := by
  simp [PiLp.inner_apply]
  ring

theorem tip_zero (a : ℝ) (f : ℝ → ℝ) (g : E 0 → Form 0) : hasSmoothTip a f g := by
  refine ⟨id, id, fun _ => innerSL ℝ, ⟨contDiff_id, contDiff_id, fun x hx => hx,
    fun x hx => hx, fun x _ => rfl, fun x _ => rfl⟩, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm],
      fun u hu => by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hu⟩
  · intro x _ hx u v
    unfold polarForm angularPullback
    set θ := ‖x‖⁻¹ • x with hθ
    have hθn : ‖θ‖ = 1 := by
      rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hθ0 : θ 0 * θ 0 = 1 := by
      have := real_inner_self_eq_norm_sq θ
      rw [hθn, inner_one] at this; simpa using this
    have htp : ∀ w, tangentPart θ w = 0 := by
      intro w; ext i; fin_cases i
      simp [tangentPart, inner_one]
      linear_combination (-(w.ofLp 0)) * hθ0
    simp only [htp, map_zero, mul_zero, add_zero]
    rw [show ((innerSL ℝ) u) v = inner ℝ u v from rfl]
    rw [inner_one, inner_one, inner_one]
    linear_combination (-(u.ofLp 0 * v.ofLp 0)) * hθ0
  · apply radial
    · exact continuousOn_const
    · intro y _ w hy
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; exact cs_div y w hy
    · intro x _ s _
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

end OMA.Aux221454

namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454_c2

theorem mem_sphere_iff {n : ℕ} (θ : E n) : θ ∈ sphere n ↔ ‖θ‖ = 1 := by
  simp [sphere]

theorem tp_orth {n : ℕ} (θ u : E n) (h : inner ℝ θ u = 0) : tangentPart θ u = u := by
  simp [tangentPart, h]

theorem tp_self {n : ℕ} (θ : E n) (h : ‖θ‖ = 1) : tangentPart θ θ = 0 := by
  simp [tangentPart, h]

theorem pb_zero {n : ℕ} (g : E n → Form n) (φ : E n → E n) (θ : E n) :
    angularPullback g φ θ 0 0 = 0 := by
  simp [angularPullback]

theorem polar_pos {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n) (θ : E n)
    (hθ : ‖θ‖ = 1) (t : ℝ) (ht : 0 < t) (u v : E n) :
    polarForm f g φ (t • θ) u v = inner ℝ θ u * inner ℝ θ v +
      (f t / t) ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v) := by
  have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, Real.norm_eq_abs, abs_of_pos ht, mul_one]
  have hθ' : ‖t • θ‖⁻¹ • (t • θ) = θ := by
    rw [hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  simp only [polarForm]
  rw [hθ', hn]



open Filter Topology Set OMA.S_mo_221454_c2

noncomputable def innerF (n : ℕ) : Form n := innerSL ℝ

theorem innerF_apply {n : ℕ} (u v : E n) : innerF n u v = inner ℝ u v := rfl

noncomputable def B {n : ℕ} (x : E n) : Form n :=
  (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem B_apply {n : ℕ} (x u v : E n) : B x u v = inner ℝ x u * inner ℝ x v := by
  simp only [B, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rfl



noncomputable def model {n : ℕ} (f : ℝ → ℝ) (c : ℝ) (x : E n) : Form n :=
  innerF n + (((c * (f ‖x‖ / ‖x‖)) ^ 2 - 1) / ‖x‖ ^ 2) •
    (‖x‖ ^ 2 • innerF n - B x)

lemma model_app {n : ℕ} (f : ℝ → ℝ) (c : ℝ) (x u v : E n) :
    model f c x u v = inner ℝ u v + ((c * (f ‖x‖ / ‖x‖)) ^ 2 - 1) / ‖x‖ ^ 2 *
      (‖x‖ ^ 2 * inner ℝ u v - inner ℝ x u * inner ℝ x v) := by
  simp only [model, add_apply, sub_apply,
    smul_apply, smul_eq_mul, B_apply, innerF_apply]

lemma model_x {n : ℕ} (f : ℝ → ℝ) (c : ℝ) (x : E n) (hx : x ≠ 0) (u v : E n) :
    model f c x u v = (c * (f ‖x‖ / ‖x‖)) ^ 2 * inner ℝ u v +
      (1 - (c * (f ‖x‖ / ‖x‖)) ^ 2) * (inner ℝ x u / ‖x‖) * (inner ℝ x v / ‖x‖) := by
  rw [model_app]
  have hxn := norm_ne_zero_iff.mpr hx
  field_simp
  ring

lemma model_pol {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) (φ : E n → E n) (c : ℝ)
    (hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = c^2 * inner ℝ u v)
    (x : E n) (hx0 : x ≠ 0) (u v : E n) : model f c x u v = polarForm f g φ x u v := by
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    unfold polarForm
    simp only []
    set θ := ‖x‖⁻¹ • x with hθ
    have hθn : ‖θ‖ = 1 := by
      rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn]
    have hθs : θ ∈ sphere n := (mem_sphere_iff θ).mpr hθn
    have hθθ : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθn]; norm_num
    have htp : ∀ w, inner ℝ θ (tangentPart θ w) = 0 := by
      intro w; simp only [tangentPart, inner_sub_right, inner_smul_right, hθθ]; ring
    rw [hpb θ hθs _ _ (htp u) (htp v)]
    have htpi : inner ℝ (tangentPart θ u) (tangentPart θ v) =
        inner ℝ u v - inner ℝ θ u * inner ℝ θ v := by
      simp only [tangentPart, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hθθ, real_inner_comm θ u, RCLike.conj_to_real]
      ring
    have hθu : ∀ w, inner ℝ θ w = inner ℝ x w / ‖x‖ := by
      intro w; rw [hθ, inner_smul_left]; simp [div_eq_inv_mul]
    rw [htpi, hθu u, hθu v, model_x f c x hx0]
    ring

lemma smooth_model {n : ℕ} (f : ℝ → ℝ) (c r : ℝ)
    (ht : ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 r)) :
    ContDiffOn ℝ ∞ (model f c : E n → Form n) (Metric.ball 0 r) := by
  have diag : ∀ u : E n, ContDiffOn ℝ ∞ (fun x => model f c x u u) (Metric.ball 0 r) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, contDiffOn_const]
    let e : E n := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let R := (ℝ ∙ (u - ‖u‖ • e))ᗮ.reflection
    have hR : R u = ‖u‖ • e := Submodule.reflection_sub (by rw [norm_smul, he, norm_norm, mul_one])
    have hm : MapsTo R (Metric.ball 0 r) (Metric.ball 0 r) := by
      intro x hx
      simpa [Metric.mem_ball] using hx
    refine (contDiffOn_const (c := ‖u‖ ^ 2) |>.add
      ((ht.comp R.contDiff.contDiffOn hm).mul (contDiffOn_const (c := ‖u‖ ^ 2)))).congr ?_
    intro x _
    have hi : inner ℝ x u = ‖u‖ * inner ℝ (R x) e := by
      rw [← R.inner_map_map x u, hR, inner_smul_right]
    simp only [Function.comp_apply, model_app, axisTest, R.norm_map, real_inner_self_eq_norm_sq, hi]
    dsimp [e]
    ring
  rw [contDiffOn_clm_apply]; intro u
  rw [contDiffOn_clm_apply]; intro v
  refine ((((diag (u+v)).sub (diag u)).sub (diag v)).mul (contDiffOn_const (c := (2:ℝ)⁻¹))).congr ?_
  intro x _
  simp only [model_app, inner_add_left, inner_add_right, real_inner_comm v u]
  ring

theorem forward (n : ℕ) (hn : 0 < n) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n)
    (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f (Ico 0 a)) (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Ioo 0 a, 0 < f t)
    (hgsym : ∀ θ ∈ sphere n, ∀ u v, g θ u v = g θ v u)
    (hT : hasSmoothTip a f g) :
    ∃ (φ ψ : E n → E n) (c : ℝ), angularChange φ ψ ∧ 0 < c ∧ c * derivWithin f (Ico 0 a) 0 = 1 ∧
      ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 a) ∧
      ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
        angularPullback g φ θ u v = c^2 * inner ℝ u v := by
  let r := a
  have hr : 0 < r := ha
  obtain ⟨φ, ψ, G, hφψ, hGs, hGsp, hGpol, -⟩ := hT
  have hball : Metric.ball (0 : E n) r ∈ 𝓝 (0 : E n) := Metric.ball_mem_nhds 0 hr
  have hGc0 : ContinuousAt G 0 := hGs.continuousOn.continuousAt hball
  have hmemball : ∀ t : ℝ, |t| < r → ∀ θ : E n, ‖θ‖ = 1 → t • θ ∈ Metric.ball (0 : E n) r := by
    intro t ht θ hθ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs]; exact ht
  -- limit of G along a ray
  have hlim : ∀ θ : E n, ∀ u v : E n,
      Tendsto (fun t : ℝ => G (t • θ) u v) (𝓝[>] 0) (𝓝 (G 0 u v)) := by
    intro θ u v
    have h1 : Tendsto (fun t : ℝ => t • θ) (𝓝 0) (𝓝 (0 : E n)) := by
      have h := (tendsto_id (x := 𝓝 (0:ℝ))).smul_const θ
      rw [zero_smul] at h
      exact h
    have h2 := (hGc0.tendsto.comp h1)
    have h3 : Continuous (fun B : Form n => B u v) := by fun_prop
    exact ((h3.tendsto _).comp h2).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  -- G 0 is the Euclidean form on the diagonal
  have hG0 : ∀ w : E n, G 0 w w = ‖w‖ ^ 2 := by
    have hunit : ∀ θ : E n, ‖θ‖ = 1 → G 0 θ θ = 1 := by
      intro θ hθ
      refine tendsto_nhds_unique (hlim θ θ θ) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hpos_ev] with t ht
      rw [hGpol _ (hmemball t (by rw [abs_of_pos ht.1]; exact ht.2) θ hθ)
        (smul_ne_zero ht.1.ne' (by rw [← norm_ne_zero_iff, hθ]; norm_num)),
        polar_pos f g φ θ hθ t ht.1, tp_self θ hθ, pb_zero, real_inner_self_eq_norm_sq, hθ]
      ring
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hθ : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
      have h1 := hunit _ hθ
      set θ := ‖w‖⁻¹ • w with hθdef
      have hw' : ‖w‖ • θ = w := by rw [hθdef, smul_smul, mul_inv_cancel₀ hwn, one_smul]
      calc G 0 w w = G 0 (‖w‖ • θ) (‖w‖ • θ) := by rw [hw']
        _ = ‖w‖ * (‖w‖ * G 0 θ θ) := by
          rw [(G 0).map_smul, smul_apply, (G 0 θ).map_smul, smul_eq_mul,
            smul_eq_mul]
        _ = ‖w‖ ^ 2 := by rw [h1]; ring
  -- slope limit
  have hfd := (hf.differentiableOn (by simp) 0 ⟨le_rfl, ha⟩).hasDerivWithinAt
  have hslope_pos : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 (derivWithin f (Ico 0 a) 0)) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[Ico 0 a \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht
      exact ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hfd).comp hi).congr ?_
    intro t
    simp [slope_def_field, hf0]
  -- key identity on the sphere
  have hkey : ∀ θ : E n, ‖θ‖ = 1 → ∀ u : E n, inner ℝ θ u = 0 →
      derivWithin f (Ico 0 a) 0 ^ 2 * angularPullback g φ θ u u = ‖u‖ ^ 2 := by
    intro θ hθ u hu
    rw [← hG0 u]
    refine tendsto_nhds_unique ?_ (hlim θ u u)
    have h1 : Tendsto (fun t => (f t / t) ^ 2 * angularPullback g φ θ u u) (𝓝[>] 0)
        (𝓝 (derivWithin f (Ico 0 a) 0 ^ 2 * angularPullback g φ θ u u)) :=
      (hslope_pos.pow 2).mul tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [hpos_ev] with t ht
    rw [hGpol _ (hmemball t (by rw [abs_of_pos ht.1]; exact ht.2) θ hθ)
      (smul_ne_zero ht.1.ne' (by rw [← norm_ne_zero_iff, hθ]; norm_num)),
      polar_pos f g φ θ hθ t ht.1, tp_orth θ u hu, hu]
    ring
  -- a unit vector and an orthogonal unit vector
  set θ0 : E n := EuclideanSpace.single 0 1 with hθ0
  set u0 : E n := EuclideanSpace.single ⟨1, by omega⟩ 1 with hu0
  have hθ0n : ‖θ0‖ = 1 := by simp [hθ0]
  have hu0n : ‖u0‖ = 1 := by simp [hu0]
  have horth : inner ℝ θ0 u0 = 0 := by
    simp [hθ0, hu0, EuclideanSpace.inner_single_left]
  have horth' : inner ℝ (-θ0) u0 = 0 := by rw [inner_neg_left, horth, neg_zero]
  have hnθ0 : ‖-θ0‖ = 1 := by rw [norm_neg, hθ0n]
  have hk0 := hkey θ0 hθ0n u0 horth
  rw [hu0n, one_pow] at hk0
  have hd0 : derivWithin f (Ico 0 a) 0 ≠ 0 := by
    intro h; rw [h] at hk0; simp at hk0
  have hdnn : 0 ≤ derivWithin f (Ico 0 a) 0 := by
    refine ge_of_tendsto hslope_pos ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact (div_pos (hfpos t ht) ht.1).le
  have hdpos : 0 < derivWithin f (Ico 0 a) 0 := lt_of_le_of_ne hdnn (Ne.symm hd0)
  have hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = (derivWithin f (Ico 0 a) 0)⁻¹ ^ 2 * inner ℝ u v := by
    intro θ hθ u v hu hv
    rw [mem_sphere_iff] at hθ
    have hsymm : angularPullback g φ θ v u = angularPullback g φ θ u v := by
      unfold angularPullback
      exact hgsym _ (hφψ.2.2.1 ((mem_sphere_iff θ).mpr hθ)) _ _
    have huv := hkey θ hθ (u + v) (by rw [inner_add_right, hu, hv, add_zero])
    have huu := hkey θ hθ u hu
    have hvv := hkey θ hθ v hv
    have hexp : angularPullback g φ θ (u + v) (u + v) = angularPullback g φ θ u u +
        angularPullback g φ θ u v + angularPullback g φ θ v u + angularPullback g φ θ v v := by
      simp only [angularPullback, map_add, add_apply]; ring
    rw [hexp, hsymm] at huv
    have hn2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
    rw [hn2] at huv
    rw [inv_pow]
    field_simp
    linear_combination huv / 2 - huu / 2 - hvv / 2

  refine ⟨φ, ψ, (derivWithin f (Ico 0 a) 0)⁻¹, hφψ, inv_pos.mpr hdpos, inv_mul_cancel₀ hd0, ?_, hpb⟩
  rw [contDiffOn_clm_apply] at hGs
  have hh := hGs θ0
  rw [contDiffOn_clm_apply] at hh
  refine ((hh θ0).sub (contDiffOn_const (c := (1:ℝ)))).congr ?_
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0, hG0, hθ0n, axisTest]
  rw [hGpol x hx hx0, ← model_pol f g φ _ hpb x hx0, model_app, real_inner_self_eq_norm_sq, hθ0n]
  simp [axisTest, hθ0, pow_two]

theorem backward (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n)
    (hfpos : ∀ t ∈ Ioo 0 a, 0 < f t)
    (φ ψ : E n → E n) (c : ℝ) (hφψ : angularChange φ ψ) (hc : 0 < c)
    (ht : ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 a))
    (hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = c^2 * inner ℝ u v) :
    hasSmoothTip a f g := by
  have hcont := smooth_model f c a ht
  have hG0 : ∀ u v : E n, model f c (0 : E n) u v = inner ℝ u v := by intro u v; simp [model_app]
  have hGapp := @model_app n f c
  have hGx := @model_x n f c
  have hP : ∀ x ∈ Metric.ball (0:E n) a, x ≠ 0 → 0 < c * (f ‖x‖ / ‖x‖) := by
    intro x hx hx0
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hp := norm_pos_iff.mpr hx0
    exact mul_pos hc (div_pos (hfpos _ ⟨hp, hx⟩) hp)
  refine ⟨φ, ψ, model f c, hφψ, hcont, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun u v => by rw [hGapp, hGapp, real_inner_comm u v]; ring, fun u hu => ?_⟩
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    by_cases hx0 : x = 0
    · rw [hx0, hG0, real_inner_self_eq_norm_sq]; positivity
    · rw [hGx x hx0, real_inner_self_eq_norm_sq]
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hKp := hP x hx hx0
      set A := inner ℝ x u / ‖x‖ with hA
      have hcs : A ^ 2 ≤ ‖u‖ ^ 2 := cs_div x u hx0
      set k := c * (f ‖x‖ / ‖x‖) with hk
      rcases le_or_gt (k ^ 2) 1 with hk1 | hk1
      · nlinarith [sq_nonneg A, pow_pos hKp 2, pow_pos hu' 2]
      · nlinarith [sq_nonneg A, pow_pos hKp 2, pow_pos hu' 2]
  · intro x hx hx0 u v
    exact model_pol f g φ c hpb x hx0 u v
  · apply radial
    · exact hcont.continuousOn
    · intro y hy w hy0
      rw [hGx y hy0]
      have hcs := cs_div y w hy0
      have hKp := hP y hy hy0
      rw [real_inner_self_eq_norm_sq]
      set A := inner ℝ y w / ‖y‖
      nlinarith [pow_pos hKp 2]
    · intro x hx s hs
      by_cases hsx : s • x = 0
      · rw [hsx, hG0, real_inner_self_eq_norm_sq]
      · rw [hGx _ hsx, real_inner_self_eq_norm_sq, inner_smul_left, real_inner_self_eq_norm_sq]
        have hs0 : s ≠ 0 := by rintro rfl; simp at hsx
        have hx0 : x ≠ 0 := by rintro rfl; simp at hsx
        rw [norm_smul, Real.norm_eq_abs]
        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        have habs : |s| = s := abs_of_nonneg hs.1
        rw [habs]
        simp only [RCLike.conj_to_real]
        field_simp
        ring

end OMA.Aux221454

open OMA.Aux221454 in
theorem OMA.solution : type_of% @OMA.S_mo_221454_c2.main := by
  intro n a f g ha hf hf0 hfpos hg hgsym hgpos
  constructor
  · intro hT
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · exact Or.inr (forward n hn a f g ha hf hf0 hfpos hgsym hT)
  · rintro (rfl | ⟨φ, ψ, c, hφψ, hc, hcd, htest, hpb⟩)
    · exact tip_zero a f g
    · exact backward n a f g hfpos φ ψ c hφψ hc htest hpb
