import OMAStatements.S_mo_221454_c2
import Mathlib

/- The radial length argument and angular rigidity calculation are adapted from
   open-math-agents, proofs/mo-221454.lean. -/
namespace OMA.Aux221454

open Filter Topology Set OMA.S_mo_221454_c2
open scoped ContDiff InnerProductSpace

theorem lower_bound {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (γ : ℝ → E n) (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = 0)
    (hmap : MapsTo γ (Icc 0 1) (Metric.ball 0 r)) :
    ‖γ 1‖ ≤ pathLength G γ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hγc := hγ.continuous
  have hdc := (hγ.continuous_deriv le_rfl).continuousOn (s := Icc 0 1)
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
    (g := fun s => √(‖γ s‖ ^ 2 + ε ^ 2))
    (by fun_prop)
    (fun s _ => ((((hγ.differentiable one_ne_zero s).hasDerivAt.norm_sq.add_const (ε ^ 2)).sqrt
      (by positivity)).congr_deriv (mul_div_mul_left _ _ two_ne_zero)).hasDerivWithinAt)
    (((hGc.comp hγc.continuousOn hmap).clm_apply hdc).clm_apply hdc).sqrt.integrableOn_Icc
    (fun s hs => by
      rcases eq_or_ne (γ s) 0 with h | h
      · simp [h]
      have := norm_pos_iff.mpr h
      refine le_trans ?_ (Real.abs_le_sqrt (hGlow _ (hmap (Ioo_subset_Icc_self hs)) _ h))
      rw [abs_div, abs_norm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) this (Real.le_sqrt_of_sq_le (by nlinarith)))
  simp only [h0, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le] at h
  exact (Real.le_sqrt_of_sq_le (by nlinarith)).trans (sub_le_iff_le_add.mp h)

theorem cs_div {n : ℕ} (y w : E n) (hy : y ≠ 0) : (inner ℝ y w / ‖y‖) ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [sq_le_sq, abs_div, abs_norm, abs_norm, div_le_iff₀' (norm_pos_iff.mpr hy)]
  exact abs_real_inner_le_norm y w

theorem radial {n : ℕ} (G : E n → Form n) (r : ℝ)
    (hGc : ContinuousOn G (Metric.ball 0 r))
    (hGlow : ∀ y ∈ Metric.ball (0 : E n) r, ∀ w : E n, y ≠ 0 →
      (inner ℝ y w / ‖y‖) ^ 2 ≤ G y w w)
    (hGrad : ∀ x ∈ Metric.ball (0 : E n) r, ∀ s ∈ Icc (0:ℝ) 1, G (s • x) x x = ‖x‖ ^ 2) :
    ∀ x ∈ Metric.ball (0 : E n) r, IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧
      γ 1 = x ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧ d = pathLength G γ} ‖x‖ := by
  intro x hx
  refine ⟨⟨fun s => s • x, contDiff_id.smul contDiff_const, by simp, by simp, fun s hs => ?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt (mem_ball_zero_iff.mp hx)
  · have hd : ∀ s : ℝ, deriv (fun s : ℝ => s • x) s = x := fun s => by
      simpa using ((hasDerivAt_id s).smul_const x).deriv
    unfold pathLength
    rw [intervalIntegral.integral_congr (g := fun _ => ‖x‖) fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp only [hd, hGrad x hx s hs, Real.sqrt_sq (norm_nonneg _)]]
    simp
  · rintro d ⟨γ, hγ, h0, rfl, hmap, rfl⟩
    exact lower_bound G r hGc hGlow γ hγ h0 hmap

theorem inner_one (a b : E 0) : inner ℝ a b = a 0 * b 0 := by
  simp [PiLp.inner_apply, mul_comm]

theorem tip_zero (a : ℝ) (f : ℝ → ℝ) (g : E 0 → Form 0) : hasSmoothTip a f g := by
  refine ⟨id, id, fun _ => innerSL ℝ, ⟨contDiff_id, contDiff_id, mapsTo_id _, mapsTo_id _,
    fun _ _ => rfl, fun _ _ => rfl⟩, contDiffOn_const,
    fun _ _ => ⟨fun u v => real_inner_comm v u, fun u hu => real_inner_self_pos.mpr hu⟩,
    fun x _ hx u v => ?_,
    radial _ _ continuousOn_const
      (fun y _ w hy => (cs_div y w hy).trans_eq (real_inner_self_eq_norm_sq w).symm)
      fun x _ _ _ => real_inner_self_eq_norm_sq x⟩
  have hθn : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  simp only [polarForm]
  generalize ‖x‖⁻¹ • x = θ at hθn ⊢
  have hθ0 : θ 0 * θ 0 = 1 := by rw [← inner_one, real_inner_self_eq_norm_sq, hθn, one_pow]
  have htp : ∀ w, tangentPart θ w = 0 := fun w => by
    ext i; fin_cases i
    simp [tangentPart, inner_one]
    linear_combination -w 0 * hθ0
  change inner ℝ u v = _
  simp only [htp, angularPullback, map_zero, mul_zero, add_zero, inner_one]
  linear_combination -(u 0 * v 0) * hθ0

noncomputable def model {n : ℕ} (f : ℝ → ℝ) (c : ℝ) (x : E n) : Form n :=
  let I : Form n := innerSL ℝ
  I + (((c * (f ‖x‖ / ‖x‖)) ^ 2 - 1) / ‖x‖ ^ 2) •
    (‖x‖ ^ 2 • I - (innerSL ℝ x).smulRight (innerSL ℝ x))

lemma model_app {n : ℕ} (f : ℝ → ℝ) (c : ℝ) (x u v : E n) :
    model f c x u v = inner ℝ u v + ((c * (f ‖x‖ / ‖x‖)) ^ 2 - 1) / ‖x‖ ^ 2 *
      (‖x‖ ^ 2 * inner ℝ u v - inner ℝ x u * inner ℝ x v) := rfl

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
  have hθn : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx0
  have hθu : ∀ w, inner ℝ (‖x‖⁻¹ • x) w = inner ℝ x w / ‖x‖ := fun w => by
    rw [real_inner_smul_left, inv_mul_eq_div]
  rw [model_x f c x hx0, ← hθu, ← hθu]
  simp only [polarForm]
  generalize ‖x‖⁻¹ • x = θ at hθn ⊢
  have hθθ : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθn, one_pow]
  have htp : ∀ w, inner ℝ θ (tangentPart θ w) = 0 := fun w => by
    rw [tangentPart, inner_sub_right, real_inner_smul_right, hθθ, mul_one, sub_self]
  rw [hpb θ (mem_sphere_zero_iff_norm.mpr hθn) _ _ (htp u) (htp v)]
  simp only [tangentPart, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hθθ, real_inner_comm θ u]
  ring

lemma smooth_model {n : ℕ} (f : ℝ → ℝ) (c r : ℝ)
    (ht : ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 r)) :
    ContDiffOn ℝ ∞ (model f c : E n → Form n) (Metric.ball 0 r) := by
  have diag : ∀ u : E n, ContDiffOn ℝ ∞ (fun x => model f c x u u) (Metric.ball 0 r) := by
    intro u
    let e : E n := EuclideanSpace.single 0 1
    let R := (ℝ ∙ (u - ‖u‖ • e))ᗮ.reflection
    have hR : R u = ‖u‖ • e := Submodule.reflection_sub (by simp [e, norm_smul])
    refine (contDiffOn_const (c := ‖u‖ ^ 2) |>.add
      ((ht.comp R.contDiff.contDiffOn (s := Metric.ball 0 r) fun x hx => by simpa using hx).mul
        (contDiffOn_const (c := ‖u‖ ^ 2)))).congr fun x _ => ?_
    have hi : inner ℝ x u = ‖u‖ * inner ℝ (R x) e := by
      rw [← R.inner_map_map x u, hR, inner_smul_right]
    simp only [Function.comp_apply, model_app, axisTest, R.norm_map, real_inner_self_eq_norm_sq, hi]
    dsimp [e]
    ring
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v =>
    ((((diag (u+v)).sub (diag u)).sub (diag v)).div_const 2).congr fun x _ => ?_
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
  obtain ⟨φ, ψ, G, hφψ, hGs, -, hGpol, -⟩ := hT
  have hlim : ∀ θ u v : E n, Tendsto (fun t : ℝ => G (t • θ) u v) (𝓝[>] 0) (𝓝 (G 0 u v)) := by
    intro θ u v
    have h1 : ContinuousAt G ((0:ℝ) • θ) := by
      rw [zero_smul]; exact hGs.continuousOn.continuousAt (Metric.ball_mem_nhds 0 ha)
    have h2 : ContinuousAt (fun t : ℝ => G (t • θ) u v) 0 := by fun_prop
    simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
  have hray : ∀ θ : E n, ‖θ‖ = 1 → ∀ u v : E n, ∀ᶠ t in 𝓝[>] (0:ℝ), G (t • θ) u v =
      inner ℝ θ u * inner ℝ θ v +
        (f t / t) ^ 2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v) := by
    intro θ hθ u v
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, Real.norm_of_nonneg ht.1.le, mul_one]
    rw [hGpol _ (by rw [mem_ball_zero_iff, hn]; exact ht.2) (norm_pos_iff.mp (hn.symm ▸ ht.1))]
    simp only [polarForm, hn, inv_smul_smul₀ ht.1.ne']
  have hG0 : ∀ w : E n, G 0 w w = ‖w‖ ^ 2 := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hi : inner ℝ (‖w‖⁻¹ • w) w = ‖w‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have htp : tangentPart (‖w‖⁻¹ • w) w = 0 := by
      rw [tangentPart, hi, smul_inv_smul₀ hwn, sub_self]
    have hθ : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
    refine tendsto_nhds_unique (hlim (‖w‖⁻¹ • w) w w) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hray _ hθ w w] with t ht
    rw [ht, htp, hi]
    simp [angularPullback, sq]
  set d := derivWithin f (Ico 0 a) 0
  have hslope : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 d) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)).mp
      ((hf.differentiableOn (by simp) 0 ⟨le_rfl, ha⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGT ha))).congr fun t => by simp [slope_def_field, hf0]
  have hkey : ∀ θ : E n, ‖θ‖ = 1 → ∀ u : E n, inner ℝ θ u = 0 →
      d ^ 2 * angularPullback g φ θ u u = ‖u‖ ^ 2 := by
    intro θ hθ u hu
    rw [← hG0]
    refine tendsto_nhds_unique (((hslope.pow 2).mul_const _).congr' ?_) (hlim θ u u)
    filter_upwards [hray θ hθ u u] with t ht
    simp [ht, hu, tangentPart]
  set e : E n := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  have hd0 : d ≠ 0 := by
    intro h
    have := hkey e hen (EuclideanSpace.single ⟨1, by omega⟩ 1)
      (by simp [he, EuclideanSpace.inner_single_left, Fin.ext_iff])
    simp [h] at this
  have hdpos : 0 < d := by
    refine (ge_of_tendsto hslope ?_).lt_of_ne hd0.symm
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact (div_pos (hfpos t ht) ht.1).le
  have hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = d⁻¹ ^ 2 * inner ℝ u v := by
    intro θ hθ u v hu hv
    have hsymm : angularPullback g φ θ v u = angularPullback g φ θ u v :=
      hgsym _ (hφψ.2.2.1 hθ) _ _
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have huv := hkey θ hθ1 (u + v) (by rw [inner_add_right, hu, hv, add_zero])
    have hexp : angularPullback g φ θ (u + v) (u + v) = angularPullback g φ θ u u +
        angularPullback g φ θ u v + angularPullback g φ θ v u + angularPullback g φ θ v v := by
      simp only [angularPullback, map_add, add_apply]; ring
    rw [hexp, hsymm, norm_add_sq_real] at huv
    field_simp
    linear_combination huv / 2 - hkey θ hθ1 u hu / 2 - hkey θ hθ1 v hv / 2
  refine ⟨φ, ψ, d⁻¹, hφψ, inv_pos.mpr hdpos, inv_mul_cancel₀ hd0, ?_, hpb⟩
  refine (((hGs.clm_apply (contDiffOn_const (c := e))).clm_apply (contDiffOn_const (c := e))).sub
    (contDiffOn_const (c := (1:ℝ)))).congr fun x hx => ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hG0, hen, axisTest]
  rw [hGpol x hx hx0, ← model_pol f g φ _ hpb x hx0, model_app, real_inner_self_eq_norm_sq, hen]
  simp [axisTest, he, sq]

theorem backward (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n)
    (hfpos : ∀ t ∈ Ioo 0 a, 0 < f t)
    (φ ψ : E n → E n) (c : ℝ) (hφψ : angularChange φ ψ) (hc : 0 < c)
    (ht : ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 a))
    (hpb : ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      angularPullback g φ θ u v = c^2 * inner ℝ u v) :
    hasSmoothTip a f g := by
  have hcont := smooth_model f c a ht
  have hG0 : ∀ u v : E n, model f c (0 : E n) u v = inner ℝ u v := fun u v => by simp [model_app]
  refine ⟨φ, ψ, model f c, hφψ, hcont, fun x hx => ⟨fun u v => ?_, fun u hu => ?_⟩,
    fun x _ hx0 u v => model_pol f g φ c hpb x hx0 u v,
    radial _ _ hcont.continuousOn (fun y _ w hy => ?_) fun x _ s _ => ?_⟩
  · rw [model_app, model_app, real_inner_comm u v]; ring
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [hG0]; exact real_inner_self_pos.mpr hu
    have hp := norm_pos_iff.mpr hx0
    have hk := pow_pos (mul_pos hc (div_pos (hfpos _ ⟨hp, mem_ball_zero_iff.mp hx⟩) hp)) 2
    have hu' := pow_pos (norm_pos_iff.mpr hu) 2
    have hcs := cs_div x u hx0
    rw [model_x f c x hx0, real_inner_self_eq_norm_sq]
    generalize inner ℝ x u / ‖x‖ = A at hcs ⊢
    generalize (c * (f ‖x‖ / ‖x‖)) ^ 2 = k at hk ⊢
    rcases le_or_gt k 1 with h | h <;> nlinarith [sq_nonneg A]
  · rw [model_x f c y hy, real_inner_self_eq_norm_sq]
    nlinarith [mul_le_mul_of_nonneg_left (cs_div y w hy) (sq_nonneg (c * (f ‖y‖ / ‖y‖)))]
  · simp only [model_app, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring

end OMA.Aux221454

open OMA.Aux221454 in
theorem OMA.solution : type_of% @OMA.S_mo_221454_c2.main := by
  intro n a f g ha hf hf0 hfpos _ hgsym _
  refine ⟨fun hT => n.eq_zero_or_pos.imp_right fun hn => forward n hn a f g ha hf hf0 hfpos hgsym hT, ?_⟩
  rintro (rfl | ⟨φ, ψ, c, hφψ, hc, -, htest, hpb⟩)
  exacts [tip_zero a f g, backward n a f g hfpos φ ψ c hφψ hc htest hpb]
