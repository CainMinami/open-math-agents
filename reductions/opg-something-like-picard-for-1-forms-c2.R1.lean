import OMAStatements.S_opg_something_like_picard_for_1_forms_c2

-- Reduction opg-something-like-picard-for-1-forms-c2.R1 of Something like Picard for 1-forms
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_something_like_picard_for_1_forms_c2_R1

open Set Filter Metric Complex
open scoped Topology

private lemma picard_glue {n : ℕ} {U : Fin n → Set ℂ} {f : Fin n → ℂ → ℂ}
    (ho : ∀ j, IsOpen (U j)) (hf : ∀ j, DifferentiableOn ℂ (f j) (U j))
    (he : ∀ j k, ∀ z ∈ U j ∩ U k, deriv (f j) z = deriv (f k) z) :
    ∃ g : ℂ → ℂ, (∀ j, ∀ z ∈ U j, g z = deriv (f j) z) ∧
      DifferentiableOn ℂ g (⋃ j, U j) := by
  classical
  have aux : ∀ z : ℂ, ∃ w : ℂ, ∀ j, z ∈ U j → w = deriv (f j) z := by
    intro z
    by_cases h : ∃ j, z ∈ U j
    · obtain ⟨k, hk⟩ := h
      exact ⟨_, fun j hj => he k j z ⟨hk, hj⟩⟩
    · exact ⟨0, fun j hj => (h ⟨j, hj⟩).elim⟩
  choose g hg using aux
  refine ⟨g, fun j z hz => hg z j hz, ?_⟩
  intro z hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  have eq : g =ᶠ[𝓝 z] deriv (f j) :=
    ((ho j).eventually_mem hj).mono (fun x hx => hg x j hx)
  exact (((hf j).analyticOnNhd (ho j) z hj).deriv.differentiableAt.congr_of_eventuallyEq
    eq).differentiableWithinAt

private lemma inj_of_same_deriv {U : Set ℂ} {f F : ℂ → ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) (hF : ∀ z ∈ U, HasDerivAt F (deriv f z) z) :
    InjOn F U := by
  have hd : DifferentiableOn ℂ F U :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hz : ∀ z ∈ U, deriv (F - f) z = 0 := by
    intro z hu
    simpa using ((hF z hu).sub ((hf.differentiableAt (ho.mem_nhds hu)).hasDerivAt)).deriv
  obtain ⟨c, he⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected (hd.sub hf) hz
  intro x hx y hy h
  apply hi hx hy
  have e := (he x hx).trans (he y hy).symm
  simp only [Pi.sub_apply, h, sub_right_inj] at e
  exact e

/-- Shrink a nonempty open set of values once per chart. Local openness gives a smaller patch
whose preimages in that chart stay away from zero. -/
private lemma avoid_charts {ι : Type} {U : ι → Set ℂ} {F : ℂ → ℂ}
    (ho : ∀ j, IsOpen (U j)) (hz : ∀ j, (0 : ℂ) ∉ U j)
    (ha : ∀ j, ∀ z ∈ U j, AnalyticAt ℂ F z) (hi : ∀ j, InjOn F (U j))
    (t : Finset ι) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j ∈ t, z ∈ U j → F z ∉ V := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨univ, isOpen_univ, univ_nonempty, by simp⟩
  | @insert j t _ ih =>
    obtain ⟨V, hV, hne, ht⟩ := ih
    suffices ∃ W : Set ℂ, W ⊆ V ∧ IsOpen W ∧ W.Nonempty ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U j → F z ∉ W by
      obtain ⟨W, hWV, hW, hw, hj⟩ := this
      refine ⟨W, hW, hw, ?_⟩
      filter_upwards [ht, hj] with z hzt hzj k hk hu
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact hzj hu
      · exact fun he => hzt k h hu (hWV he)
    by_cases hb : ∃ x ∈ U j, F x ∈ V
    · obtain ⟨x, hx, hxV⟩ := hb
      have hx0 : x ≠ 0 := fun e => hz j (e ▸ hx)
      have hmap : 𝓝 (F x) ≤ map F (𝓝 x) := by
        rcases (ha j x hx).eventually_constant_or_nhds_le_map_nhds with h | h
        · exfalso
          obtain ⟨y, hy, hyu, hxy⟩ := ((eventually_mem_nhdsWithin :
            ∀ᶠ y in 𝓝[≠] x, y ∈ ({x} : Set ℂ)ᶜ).and
              (((ho j).eventually_mem hx).and h |>.filter_mono nhdsWithin_le_nhds)).exists
          exact hy (hi j hyu hx hxy)
        · exact h
      obtain ⟨A, B, hA, hB, hAx, hB0, hab⟩ := t2_separation hx0
      have hN : V ∩ F '' (A ∩ U j) ∈ 𝓝 (F x) :=
        inter_mem (hV.mem_nhds hxV) (hmap (image_mem_map
          (inter_mem (hA.mem_nhds hAx) ((ho j).mem_nhds hx))))
      obtain ⟨W, hw, hW, hxw⟩ := _root_.mem_nhds_iff.mp hN
      refine ⟨W, hw.trans inter_subset_left, hW, ⟨_, hxw⟩, ?_⟩
      filter_upwards [hB.mem_nhds hB0] with z hzB hzu hzw
      obtain ⟨y, ⟨hy, hyu⟩, he⟩ := (hw hzw).2
      exact disjoint_left.mp hab hy ((hi j hyu hzu he).symm ▸ hzB)
    · exact ⟨V, Subset.rfl, hV, hne, Eventually.of_forall (fun z hzu hzv => hb ⟨z, hzu, hzv⟩)⟩

/-- An omitted disk makes the reciprocal of the shifted function bounded. Inverting the
extension allows a pole. -/
private lemma chart_meromorphic {n : ℕ} {U : Fin n → Set ℂ} {F : ℂ → ℂ}
    (ho : ∀ j, IsOpen (U j)) (hu : (⋃ j, U j) = ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ {0}))
    (hi : ∀ j, InjOn F (U j)) : MeromorphicAt F 0 := by
  have sub (j) : U j ⊆ ball (0 : ℂ) 1 \ {0} := hu ▸ subset_iUnion U j
  obtain ⟨V, hv, ⟨a, ha⟩, ht⟩ := avoid_charts ho (fun j h => (sub j h).2 rfl)
    (fun j => (hd.mono (sub j)).analyticOnNhd (ho j)) hi Finset.univ
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds ha)
  obtain ⟨r, hr, ht'⟩ := Metric.eventually_nhds_iff.mp ht
  let B := ball (0 : ℂ) (min 1 r)
  have hB : B ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (lt_min one_pos hr)
  have subB : B \ {(0 : ℂ)} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have lb : ∀ z ∈ B \ {(0 : ℂ)}, ε ≤ ‖F z - a‖ := by
    intro z hz
    have hzu : z ∈ ⋃ i, U i := hu.symm ▸ subB hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzu
    refine le_of_not_gt (fun he' => ht' ((lt_min_iff.mp (mem_ball.mp hz.1)).2) j
      (Finset.mem_univ j) hj (he ?_))
    rwa [mem_ball, dist_eq_norm]
  let G := fun z => (F z - a)⁻¹
  have dg : DifferentiableOn ℂ G (B \ {0}) := by
    apply ((hd.mono subB).sub_const a).inv
    intro z hz
    exact norm_pos_iff.mp (hε.trans_le (lb z hz))
  have bg : BddAbove (norm ∘ G '' (B \ {0})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [Function.comp_apply, G, norm_inv] using inv_anti₀ hε (lb z hz)
  have dm := Complex.differentiableOn_update_limUnder_of_bddAbove hB dg bg
  have m : MeromorphicAt G 0 := by
    refine ((dm.analyticOnNhd isOpen_ball _ (mem_of_mem_nhds hB)).meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne (show z ≠ 0 from hz) _ G
  refine (m.inv.add (MeromorphicAt.const a 0)).congr ?_
  exact Eventually.of_forall fun z => by simp [G]

private lemma exact_case {n : ℕ} {U : Fin n → Set ℂ} {f : Fin n → ℂ → ℂ}
    {g : ℂ → ℂ} (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, IsConnected (U j))
    (hu : (⋃ j, U j) = ball (0 : ℂ) 1 \ {0})
    (hf : ∀ j, DifferentiableOn ℂ (f j) (U j)) (hi : ∀ j, InjOn (f j) (U j))
    (he : ∀ j, ∀ z ∈ U j, g z = deriv (f j) z)
    (hex : IsExactOn g (ball 0 1 \ {0})) : MeromorphicAt g 0 := by
  obtain ⟨F, hF⟩ := hex
  have inj (j) : InjOn F (U j) := by
    apply inj_of_same_deriv (ho j) (hc j) (hf j) (hi j)
    intro z hz
    rw [← he j z hz]
    exact hF z ((show U j ⊆ ball (0 : ℂ) 1 \ {0} from hu ▸ subset_iUnion U j) hz)
  have hd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ {0}) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  apply (chart_meromorphic ho hu hd inj).deriv.congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos),
    self_mem_nhdsWithin] with z hz hz'
  exact (hF z ⟨hz, hz'⟩).deriv

private lemma cayley_inv {w : ℂ} (hw : w ≠ 1) :
    ((w + 1) / (w - 1) + 1) / ((w + 1) / (w - 1) - 1) = w := by
  have hne := sub_ne_zero.mpr hw
  have ne : (w + 1) / (w - 1) - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_iff hne]
    intro h
    have : (2 : ℂ) = 0 := by linear_combination h
    norm_num at this
  apply (div_eq_iff ne).2
  field_simp
  ring

private lemma cayley_disk {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((z + 1) / (z - 1)).re < 0 := by
  rw [mem_ball, dist_zero_right] at hz
  have hne : z ≠ 1 := by intro h; simp [h] at hz
  rw [div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ (normSq_pos.mpr (sub_ne_zero.mpr hne))
  have hs : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, normSq_apply] at hs
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
  nlinarith

private lemma cayley_hp {w : ℂ} (hw : w.re < 0) :
    (w + 1) / (w - 1) ∈ ball (0 : ℂ) 1 := by
  have hne : w ≠ 1 := by intro h; norm_num [h] at hw
  rw [mem_ball, dist_zero_right, norm_div,
    div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  have hs : ‖w + 1‖ ^ 2 < ‖w - 1‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_add, normSq_sub, map_one, mul_one]
    linarith
  nlinarith [norm_nonneg (w + 1), norm_nonneg (w - 1)]

/-- Pull back to the unit disk using the involution above, integrate there, then pull back
again. -/
private lemma halfplane_exact {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {w | w.re < 0}) :
    IsExactOn g {w | w.re < 0} := by
  let T : ℂ → ℂ := fun w => (w + 1) / (w - 1)
  let D : ℂ → ℂ := fun w => -2 / (w - 1) ^ 2
  have dT (w : ℂ) (hw : w ≠ 1) : HasDerivAt T (D w) w := by
    have h := ((hasDerivAt_id' w).add_const 1).div ((hasDerivAt_id' w).sub_const 1)
      (sub_ne_zero.mpr hw)
    rw [show D w = (1 * (w - 1) - (w + 1) * 1) / (w - 1) ^ 2 by unfold D; ring]
    exact h
  have dk : DifferentiableOn ℂ (fun z => g (T z) * D z) (ball (0 : ℂ) 1) := by
    intro z hz
    have hne : z ≠ 1 := by intro h; simp [h] at hz
    have gd := hg.differentiableAt ((isOpen_re_lt 0).mem_nhds (cayley_disk hz))
    refine ((gd.comp z (dT z hne).differentiableAt).mul ?_).differentiableWithinAt
    exact (differentiableAt_const _).div (((hasDerivAt_id' z).differentiableAt.sub_const 1).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  obtain ⟨F, hF⟩ := dk.isExactOn_ball
  refine ⟨F ∘ T, ?_⟩
  intro w hw
  change w.re < 0 at hw
  have hne : w ≠ 1 := by intro h; norm_num [h] at hw
  have ht : T w ≠ 1 := by
    have hh := cayley_hp hw
    change T w ∈ ball (0 : ℂ) 1 at hh
    intro he
    simp [he] at hh
  have eq : T ∘ T =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_ne.mem_nhds hne] with v hv
    exact cayley_inv hv
  have dd : D (T w) * D w = 1 :=
    (((dT (T w) ht).comp w (dT w hne)).congr_of_eventuallyEq eq.symm).unique (hasDerivAt_id w)
  have h := (hF (T w) (cayley_hp hw)).comp w (dT w hne)
  rw [mul_assoc, dd, mul_one, show T (T w) = w from cayley_inv hne] at h
  exact h

private lemma exp_disk {w : ℂ} (hw : w.re < 0) :
    exp w ∈ ball (0 : ℂ) 1 \ {0} :=
  ⟨by rw [mem_ball, dist_zero_right, norm_exp, Real.exp_lt_one_iff]; exact hw, exp_ne_zero w⟩

private lemma log_hp {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : (log z).re < 0 := by
  rw [log_re]
  exact Real.log_neg (norm_pos_iff.mpr hz.2) (by simpa using hz.1)

private lemma lift_primitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0})) :
    ∃ (F : ℂ → ℂ) (a : ℂ),
    (∀ w : ℂ, w.re < 0 → HasDerivAt F (g (exp w) * exp w) w) ∧
    (∀ w : ℂ, w.re < 0 → F (w + 2 * Real.pi * I) = F w + a * (2 * Real.pi * I)) := by
  let P : ℂ := 2 * Real.pi * I
  have pn : P ≠ 0 := by unfold P; exact mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have shift (w : ℂ) (hw : w.re < 0) : (w + P).re < 0 := by
    simp [P, hw]
  have dh : DifferentiableOn ℂ (fun w => g (exp w) * exp w) {w : ℂ | w.re < 0} :=
    (hg.comp differentiable_exp.differentiableOn (fun _ hw => exp_disk hw)).mul
      differentiable_exp.differentiableOn
  obtain ⟨F, hF⟩ := halfplane_exact dh
  have hder (w : ℂ) (hw : w.re < 0) :
      HasDerivAt (fun v => F (v + P) - F v) 0 w := by
    have eq := (hF (w + P) (shift w hw)).comp w ((hasDerivAt_id' w).add_const P)
    have hv := eq.sub (hF w hw)
    simp only [Function.comp_def, P, exp_periodic w, mul_one, sub_self] at hv
    exact hv
  have hconv : Convex ℝ {w : ℂ | w.re < 0} :=
    convex_halfSpace_lt (.mk add_re smul_re) _
  obtain ⟨c, hc⟩ := (isOpen_re_lt 0).exists_is_const_of_deriv_eq_zero
    hconv.isPreconnected (f := fun v => F (v + P) - F v)
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hder w hw).deriv)
  refine ⟨F, c / P, hF, ?_⟩
  intro w hw
  change F (w + P) = F w + c / P * P
  rw [div_mul_cancel₀ _ pn, add_comm (F w)]
  exact sub_eq_iff_eq_add.mp (hc w hw)

/-- The lifted primitive changes by a constant under a period shift. Subtract a linear term and
descend using a logarithm local to each point. -/
private lemma primitive_decomposition {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0})) :
    ∃ (a : ℂ) (H : ℂ → ℂ), ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      HasDerivAt H (g z - a / z) z := by
  obtain ⟨F, a, hF, hp⟩ := lift_primitive hg
  let K (w : ℂ) := if w.re < 0 then F w - a * w else 0
  have hk : Function.Periodic K (2 * Real.pi * I) := by
    intro w
    have h : (w + 2 * Real.pi * I).re = w.re := by simp
    by_cases hw : w.re < 0
    · simp only [K, h, hw, if_true, hp w hw]
      ring
    · simp [K, h, hw]
  let H : ℂ → ℂ := K ∘ log
  have eq (w : ℂ) (hw : w.re < 0) : H (exp w) = F w - a * w := by
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    change K (log (exp w)) = _
    rw [hm, ← zsmul_eq_mul, hk.zsmul m w]
    exact if_pos hw
  refine ⟨a, H, ?_⟩
  intro z hz
  have zn : z ≠ 0 := hz.2
  let L : ℂ → ℂ := fun x => log (x / z) + log z
  have lz : L z = log z := by simp [L, div_self zn]
  have dL : HasDerivAt L (1 / z) z := by
    have hm : z / z ∈ slitPlane := by simp [div_self zn]
    have hx := ((hasDerivAt_log hm).comp (h := fun x => x / z) z ((hasDerivAt_id' z).div_const z)).add_const (log z)
    simpa only [Function.comp_def, div_self zn, inv_one, one_mul, L] using hx
  have he : exp (L z) = z := by rw [lz, exp_log zn]
  have hn : (L z).re < 0 := by rw [lz]; exact log_hp hz
  have heq : H =ᶠ[𝓝 z] (fun v => F v - a * v) ∘ L := by
    filter_upwards [dL.continuousAt.eventually ((isOpen_re_lt 0).eventually_mem hn),
      isOpen_ne.eventually_mem zn] with x hx hne
    have hxl : exp (L x) = x := by
      rw [show L x = log (x / z) + log z from rfl, exp_add,
        exp_log (div_ne_zero hne zn), exp_log zn, div_mul_cancel₀ _ zn]
    exact (congrArg H hxl).symm.trans (eq (L x) hx)
  have h := ((hF (L z) hn).sub ((hasDerivAt_id' (L z)).const_mul a)).comp z dL
  rw [he, mul_one, show (g z * z - a) * (1 / z) = g z - a / z by field_simp] at h
  exact h.congr_of_eventuallyEq heq

/-- Divide by the nonzero residue. Subtracting the single-valued part leaves a logarithm up to a
constant on each connected chart. -/
private lemma normalized_chart {U : Set ℂ} {f H : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0) (ho : IsOpen U) (hc : IsConnected U)
    (hz : ∀ z ∈ U, z ≠ 0)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U)
    (hH : ∀ z ∈ U, HasDerivAt H (deriv f z - a / z) z) :
    ∃ L : ℂ → ℂ, ContinuousOn L U ∧ (∀ z ∈ U, exp (L z) = z) ∧
      InjOn (fun z => H z / a + L z) U := by
  let B := fun z => (f z - H z) / a
  have db (z) (hu : z ∈ U) : HasDerivAt B (1 / z) z := by
    have h := (((hf.differentiableAt (ho.mem_nhds hu)).hasDerivAt).sub (hH z hu)).div_const a
    have h₀ := hz z hu
    rw [show (deriv f z - (deriv f z - a / z)) / a = 1 / z by field_simp; ring] at h
    exact h
  have dC (z) (hu : z ∈ U) : HasDerivAt (fun x => exp (B x) / x) 0 z := by
    have h := (db z hu).cexp.div (hasDerivAt_id' z) (hz z hu)
    have h₀ := hz z hu
    rw [show exp (B z) * (1 / z) * z - exp (B z) * 1 = 0 by field_simp; ring, zero_div] at h
    exact h
  obtain ⟨c, he⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (f := fun x => exp (B x) / x)
    (fun z hu => (dC z hu).differentiableAt.differentiableWithinAt)
    (fun z hu => (dC z hu).deriv)
  obtain ⟨x, hx⟩ := hc.nonempty
  have cn : c ≠ 0 := (he x hx) ▸ div_ne_zero (exp_ne_zero _) (hz x hx)
  refine ⟨fun z => B z - log c, ?_, ?_, ?_⟩
  · exact fun z hu => ((db z hu).sub_const _).continuousAt.continuousWithinAt
  · intro z hu
    rw [exp_sub, exp_log cn, div_eq_iff cn, mul_comm]
    exact (div_eq_iff (hz z hu)).mp (he z hu)
  · intro z hzu y hyu heq
    apply hi hzu hyu
    have eqn (w) : H w / a + (B w - log c) = f w / a - log c := by
      unfold B
      ring
    dsimp only at heq
    rw [eqn, eqn, sub_left_inj] at heq
    exact (div_left_inj' ha).mp heq

private lemma small_somewhere {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0})) (hm : ¬ MeromorphicAt g 0) :
    ∀ δ : ℝ, 0 < δ → ∃ z ∈ ball (0 : ℂ) 1 \ {0}, ‖z‖ < δ ∧ ‖g z‖ < δ := by
  intro δ hδ
  by_contra! hn
  let B := ball (0 : ℂ) (min 1 δ)
  have hB : B ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (lt_min one_pos hδ)
  have subB : B \ {(0 : ℂ)} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have lb (z) (hz : z ∈ B \ {0}) : δ ≤ ‖g z‖ :=
    hn z (subB hz) (lt_min_iff.mp (mem_ball_zero_iff.mp hz.1)).2
  have dg : DifferentiableOn ℂ g⁻¹ (B \ {0}) :=
    (hg.mono subB).inv fun z hz => norm_pos_iff.mp (hδ.trans_le (lb z hz))
  have bg : BddAbove (norm ∘ g⁻¹ '' (B \ {0})) := by
    refine ⟨δ⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [Function.comp_apply, Pi.inv_apply, norm_inv] using inv_anti₀ hδ (lb z hz)
  have dm := Complex.differentiableOn_update_limUnder_of_bddAbove hB dg bg
  have m : MeromorphicAt g⁻¹ 0 := by
    refine ((dm.analyticOnNhd isOpen_ball _ (mem_of_mem_nhds hB)).meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne (show z ≠ 0 from hz) _ g⁻¹
  exact hm (by simpa using m.inv)

private lemma normalized_case {n : ℕ} {U : Fin n → Set ℂ} {f : Fin n → ℂ → ℂ}
    {g : ℂ → ℂ} (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, IsConnected (U j))
    (hu : (⋃ j, U j) = ball (0 : ℂ) 1 \ {0})
    (hf : ∀ j, DifferentiableOn ℂ (f j) (U j)) (hi : ∀ j, InjOn (f j) (U j))
    (he : ∀ j, ∀ z ∈ U j, g z = deriv (f j) z)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0}))
    (hm : ∀ (H : ℂ → ℂ) (L : Fin n → ℂ → ℂ),
      DifferentiableOn ℂ H (ball (0 : ℂ) 1 \ {0}) →
      (∀ j, ContinuousOn (L j) (U j)) → (∀ j, ∀ z ∈ U j, exp (L j z) = z) →
      (∀ j, InjOn (fun z => H z + L j z) (U j)) →
      (¬ MeromorphicAt (fun z => exp (H z) * z) 0) →
      (∀ δ : ℝ, 0 < δ → ∃ z ∈ ball (0 : ℂ) 1 \ {0}, ‖z‖ < δ ∧
        ‖deriv H z + 1 / z‖ < δ) → False) :
    MeromorphicAt g 0 := by
  obtain ⟨a, H, hH⟩ := primitive_decomposition hg
  by_cases ha : a = 0
  · subst a
    exact exact_case ho hc hu hf hi he ⟨H, fun z hz => by simpa using hH z hz⟩
  have sub (j) : U j ⊆ ball (0 : ℂ) 1 \ {0} := hu ▸ subset_iUnion U j
  have aux (j) := normalized_chart (a := a) (H := H) ha (ho j) (hc j)
    (fun z hz => (sub j hz).2) (hf j) (hi j) (fun z hz => by
      rw [← he j z hz]
      exact hH z (sub j hz))
  choose L hL using aux
  by_contra hn
  apply hm (fun z => H z / a) L
    (fun z hz => ((hH z hz).div_const a).differentiableAt.differentiableWithinAt)
    (fun j => (hL j).1) (fun j => (hL j).2.1) (fun j => (hL j).2.2)
  · intro mq
    apply hn
    apply ((MeromorphicAt.const a 0).mul (mq.deriv.div mq)).congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos),
      self_mem_nhdsWithin] with z hz hz'
    have zn : z ≠ 0 := hz'
    have dn := (((hH z ⟨hz, hz'⟩).div_const a).cexp.mul (hasDerivAt_id' z)).deriv
    change a * (deriv (fun x => exp (H x / a) * x) z / (exp (H z / a) * z)) = g z
    change deriv (fun x => exp (H x / a) * x) z =
      exp (H z / a) * ((g z - a / z) / a) * z + exp (H z / a) * 1 at dn
    rw [dn]
    have en := exp_ne_zero (H z / a)
    field_simp
    ring
  intro δ hδ
  have hap := norm_pos_iff.mpr ha
  obtain ⟨z, hz, hzs, hgs⟩ := small_somewhere hg hn (min δ (δ * ‖a‖))
    (lt_min hδ (mul_pos hδ hap))
  refine ⟨z, hz, (lt_min_iff.mp hzs).1, ?_⟩
  have zn : z ≠ 0 := hz.2
  rw [((hH z hz).div_const a).deriv,
    show (g z - a / z) / a + 1 / z = g z / a by field_simp; ring, norm_div]
  exact (div_lt_iff₀ hap).mpr (lt_min_iff.mp hgs).2

/-- The isolated boundary exception is removed by applying the maximum principle to the
functions z G(z)^n. -/
private lemma punctured_max {S : Set ℂ} {G : ℂ → ℂ}
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ G S)
    (hc : ContinuousOn G (closure S \ {0}))
    (hb : ∃ B : ℝ, ∀ z ∈ closure S, ‖G z‖ ≤ B)
    (hf : ∀ z ∈ frontier S, z ≠ 0 → ‖G z‖ ≤ 1) :
    ∀ z ∈ S, ‖G z‖ ≤ 1 := by
  obtain ⟨B, hb⟩ := hb
  have hcl : closure S ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal ((hs.trans sdiff_subset).trans ball_subset_closedBall) isClosed_closedBall
  intro z hz
  have zn : z ≠ 0 := (hs hz).2
  by_contra! hl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z‖⁻¹ hl
  let T := fun w => w * G w ^ n
  have hT : DiffContOnCl ℂ T S := by
    refine ⟨differentiableOn_id.mul (hd.pow n), ?_⟩
    intro w hw
    by_cases hw₀ : w = 0
    · subst w
      have ht : Tendsto (fun w : ℂ => w) (𝓝[closure S] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hlim : Tendsto T (𝓝[closure S] 0) (𝓝 0) := by
        apply ht.zero_mul_isBoundedUnder_le (g := fun x => G x ^ n)
        apply isBoundedUnder_of_eventually_le (a := B ^ n)
        filter_upwards [self_mem_nhdsWithin] with x hx
        simpa only [Function.comp_apply, norm_pow] using
          pow_le_pow_left₀ (norm_nonneg (G x)) (hb x hx) n
      simpa [ContinuousWithinAt, show T 0 = 0 by simp [T]] using hlim
    · have hg : ContinuousWithinAt G (closure S) w := by
        have heq : 𝓝[closure S \ {0}] w = 𝓝[closure S] w := by
          change 𝓝[closure S ∩ {y | y ≠ (0 : ℂ)}] w = _
          rw [inter_comm]
          exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hw₀))
        have h := hc w ⟨hw, hw₀⟩
        rwa [ContinuousWithinAt, heq] at h
      exact continuousWithinAt_id.mul (hg.pow n)
  have hf' : ∀ w ∈ frontier S, ‖T w‖ ≤ 1 := by
    intro w hw
    by_cases h : w = 0
    · simp [T, h]
    have hw' : ‖w‖ ≤ 1 := by simpa using hcl (frontier_subset_closure hw)
    rw [show T w = w * G w ^ n from rfl, norm_mul, norm_pow]
    exact mul_le_one₀ hw' (by positivity) (pow_le_one₀ (norm_nonneg _) (hf w hw h))
  have bound := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (hs.trans sdiff_subset)) hT hf' (subset_closure hz)
  rw [show T z = z * G z ^ n from rfl, norm_mul, norm_pow] at bound
  have eq := inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr zn) |>.mp hn
  rw [mul_comm] at bound
  exact (not_lt_of_ge bound) eq

/-- The factor L/(C-L) suppresses bounded logarithm values on a truncating boundary and
approaches one as the logarithm grows. -/
private lemma logarithmic_barrier {S : Set ℂ} {G L : ℂ → ℂ}
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ G S) (hc : ContinuousOn G (closure S \ {0}))
    (hb : ∃ B : ℝ, ∀ z ∈ closure S, ‖G z‖ ≤ B)
    (hL : DifferentiableOn ℂ L S) (cL : ContinuousOn L (closure S \ {0}))
    (hneg : ∀ z ∈ closure S \ {0}, (L z).re ≤ 0)
    (hf : ∃ K : ℝ, ∀ z ∈ frontier S, z ≠ 0 → ‖G z‖ ≤ 1 ∨ ‖L z‖ ≤ K) :
    ∃ R : ℝ, ∀ z ∈ S, R < ‖L z‖ → ‖G z‖ ≤ 3 / 2 := by
  obtain ⟨B, hb⟩ := hb
  obtain ⟨K, hf⟩ := hf
  let C := |B| * |K| + 1
  have hp : 0 < C := by unfold C; positivity
  let T (z) := G z * (L z / (C - L z))
  have le (z) (hz : z ∈ closure S \ {0}) :
      C ≤ ‖(C : ℂ) - L z‖ ∧ ‖L z‖ ≤ ‖(C : ℂ) - L z‖ := by
    have h := hneg z hz
    constructor
    · apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [sub_re, ofReal_re]
      linarith
    · have sq : ‖L z‖ ^ 2 ≤ ‖(C : ℂ) - L z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply,
          sub_re, sub_im, ofReal_re, ofReal_im]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h, sq_nonneg C]
      nlinarith [norm_nonneg ((C : ℂ) - L z)]
  have den (z) (hz : z ∈ closure S \ {0}) : (C : ℂ) - L z ≠ 0 :=
    norm_pos_iff.mp (hp.trans_le (le z hz).1)
  have sub : S ⊆ closure S \ {0} := fun z hz => ⟨subset_closure hz, (hs hz).2⟩
  have dT : DifferentiableOn ℂ T S :=
    hd.mul (hL.div ((differentiableOn_const (C : ℂ)).sub hL) (fun z hz => den z (sub hz)))
  have cT : ContinuousOn T (closure S \ {0}) :=
    hc.mul (cL.div (continuousOn_const.sub cL) den)
  have small (z) (hz : z ∈ closure S \ {0}) : ‖T z‖ ≤ ‖G z‖ := by
    rw [show T z = G z * (L z / (C - L z)) from rfl, norm_mul, norm_div]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hp.trans_le (le z hz).1)).2
      (le z hz).2)
  have bT : ∃ A : ℝ, ∀ z ∈ closure S, ‖T z‖ ≤ A := by
    refine ⟨max ‖T 0‖ B, fun z hz => ?_⟩
    by_cases h : z = 0
    · rw [h]; exact le_max_left _ _
    · exact (small z ⟨hz, h⟩).trans ((hb z hz).trans (le_max_right _ _))
  have fT : ∀ z ∈ frontier S, z ≠ 0 → ‖T z‖ ≤ 1 := by
    intro z hz hn
    have hc' := frontier_subset_closure hz
    rcases hf z hz hn with h | h
    · exact (small z ⟨hc', hn⟩).trans h
    have lo := (le z ⟨hc', hn⟩).1
    rw [show T z = G z * (L z / (C - L z)) from rfl, norm_mul, norm_div,
      ← mul_div_assoc, div_le_one (hp.trans_le lo)]
    have hm := mul_le_mul ((hb z hc').trans (le_abs_self _)) (h.trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
    exact hm.trans ((le_add_of_nonneg_right zero_le_one).trans lo)
  refine ⟨2 * C, ?_⟩
  intro z hz hl
  have h := punctured_max hs dT cT bT fT z hz
  rw [show T z = G z * (L z / (C - L z)) from rfl, norm_mul, norm_div, ← mul_div_assoc,
    div_le_one (hp.trans_le (le z (sub hz)).1)] at h
  have up := norm_sub_le (C : ℂ) (L z)
  rw [norm_real, Real.norm_eq_abs, abs_of_pos hp] at up
  by_contra! hg
  nlinarith

/-- If a ball about b is missed, apply the barrier to 2P/(P-b). This ratio is small at bounded
boundary values but approaches two where P grows. -/
private lemma tail_image {S : Set ℂ} {P L : ℂ → ℂ} {M : ℝ}
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ P S)
    (hc : ContinuousOn P (closure S \ {0}))
    (hL : DifferentiableOn ℂ L S) (cL : ContinuousOn L (closure S \ {0}))
    (hneg : ∀ z ∈ closure S \ {0}, (L z).re ≤ 0)
    (hf : ∃ K : ℝ, ∀ z ∈ frontier S, z ≠ 0 → ‖P z‖ ≤ M ∨ ‖L z‖ ≤ K)
    (hu : ∀ R : ℝ, ∃ z ∈ S, R < ‖P z‖ ∧ R < ‖L z‖)
    (b : ℂ) (hb : 3 * M < ‖b‖) (ε : ℝ) (he : 0 < ε) :
    ∃ z ∈ S, P z ∈ ball b ε := by
  by_contra! hn
  let δ := ε
  have hδ : 0 < δ := he
  have lb (z) (hz : z ∈ closure S \ {0}) : δ ≤ ‖P z - b‖ := by
    have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
    apply ge_of_tendsto (f := fun w => ‖P w - b‖) (x := 𝓝[S] z)
    · exact ((hc z hz).mono (fun w hw => ⟨subset_closure hw, (hs hw).2⟩) |>.sub
        continuousWithinAt_const).norm
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa only [mem_ball, dist_eq_norm, not_lt] using hn w hw
  have den (z) (hz : z ∈ closure S \ {0}) : P z - b ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (lb z hz))
  let G := fun z => 2 * P z / (P z - b)
  have dg : DifferentiableOn ℂ G S :=
    ((differentiableOn_const 2).mul hd).div (hd.sub_const b)
      (fun z hz => den z ⟨subset_closure hz, (hs hz).2⟩)
  have cg : ContinuousOn G (closure S \ {0}) :=
    (continuousOn_const.mul hc).div (hc.sub continuousOn_const) den
  have ng (z) : ‖G z‖ = 2 * ‖P z‖ / ‖P z - b‖ := by
    simp [G]
  have bg : ∃ B : ℝ, ∀ z ∈ closure S, ‖G z‖ ≤ B := by
    refine ⟨max ‖G 0‖ (2 + 2 * ‖b‖ / δ), ?_⟩
    intro z hz
    by_cases h : z = 0
    · exact h.symm ▸ le_max_left _ _
    apply le_trans _ (le_max_right _ _)
    have hlow := lb z ⟨hz, h⟩
    rw [ng, div_le_iff₀ (hδ.trans_le hlow), add_mul]
    have hmul := mul_le_mul_of_nonneg_left hlow
      (show 0 ≤ 2 * ‖b‖ / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at hmul
    linarith [norm_sub_norm_le (P z) b]
  obtain ⟨K, hf⟩ := hf
  have fg : ∃ K : ℝ, ∀ z ∈ frontier S, z ≠ 0 → ‖G z‖ ≤ 1 ∨ ‖L z‖ ≤ K := by
    refine ⟨K, ?_⟩
    intro z hz h
    rcases hf z hz h with h' | h'
    · left
      rw [ng, div_le_one (norm_pos_iff.mpr (den z ⟨frontier_subset_closure hz, h⟩)), norm_sub_rev]
      linarith [norm_sub_norm_le b (P z)]
    · exact Or.inr h'
  obtain ⟨R, bound⟩ := logarithmic_barrier hs dg cg bg hL cL hneg fg
  obtain ⟨z, hz, hp, hl⟩ := hu (max (3 * ‖b‖) R)
  have h := bound z hz (lt_of_le_of_lt (le_max_right _ _) hl)
  have h' := lt_of_le_of_lt (le_max_left _ _) hp
  rw [ng, div_le_iff₀ (norm_pos_iff.mpr (den z ⟨subset_closure hz, (hs hz).2⟩))] at h
  linarith [norm_sub_le (P z) b]

private lemma hits_near_zero {S : Set ℂ} {P L : ℂ → ℂ} {M : ℝ}
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ P S)
    (hc : ContinuousOn P (closure S \ {0}))
    (hL : DifferentiableOn ℂ L S) (cL : ContinuousOn L (closure S \ {0}))
    (heL : ∀ z ∈ closure S \ {0}, exp (L z) = z)
    (hf : ∀ z ∈ frontier S, z ≠ 0 → ‖P z‖ ≤ M)
    (hu : ∀ R r : ℝ, 0 < r → ∃ z ∈ S, ‖z‖ < r ∧ R < ‖P z‖)
    (b : ℂ) (hb : 3 * M < ‖b‖) (ε r : ℝ) (he : 0 < ε) (hr : 0 < r) :
    ∃ z ∈ S ∩ ball 0 r, P z ∈ ball b ε := by
  let A := S ∩ ball (0 : ℂ) r
  have sub : A ⊆ S := inter_subset_left
  have sub' : closure A \ {0} ⊆ closure S \ {0} :=
    sdiff_subset_sdiff_left (closure_mono sub)
  apply tail_image (sub.trans hs) (hd.mono sub) (hc.mono sub')
    (hL.mono sub) (cL.mono sub') _ _ _ b hb ε he
  · intro z hz
    rw [← Real.exp_le_one_iff, ← norm_exp, heL z (sub' hz)]
    have hi := closure_ball_subset_closedBall (closure_mono (hs.trans sdiff_subset) (sub' hz).1)
    simpa only [mem_closedBall, dist_zero_right] using hi
  · have ck := (isCompact_sphere (0 : ℂ) r).inter_left (isClosed_closure (s := S))
    have sk : closure S ∩ sphere (0 : ℂ) r ⊆ closure S \ {0} := by
      rintro z ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      rw [mem_sphere, dist_zero_right] at h
      exact (norm_pos_iff.mp (h.symm ▸ hr : 0 < ‖z‖))
    obtain ⟨K, hK⟩ := (ck.image_of_continuousOn (cL.mono sk)).isBounded.exists_norm_le
    refine ⟨K, ?_⟩
    intro z hz hn
    rcases frontier_inter_subset S (ball 0 r) hz with hw | hw
    · exact Or.inl (hf z hw.1 hn)
    · exact Or.inr (hK _ ⟨z, ⟨hw.1, frontier_ball_subset_sphere hw.2⟩, rfl⟩)
  · intro R
    obtain ⟨z, hz, h, he'⟩ := hu R (min r (Real.exp (-R))) (lt_min hr (Real.exp_pos _))
    obtain ⟨hr', he''⟩ := lt_min_iff.mp h
    refine ⟨z, ⟨hz, mem_ball_zero_iff.mpr hr'⟩, he', ?_⟩
    have l : (L z).re < -R := by
      rw [← Real.exp_lt_exp, ← norm_exp, heL z ⟨subset_closure hz, (hs hz).2⟩]
      exact he''
    have hnr : R < -(L z).re := by linarith
    exact hnr.trans_le ((neg_le_abs _).trans (abs_re_le_norm _))

/-- Intersect the dense open conditions for each integer shift and each shrinking neighborhood
using Baire category. -/
private lemma full_rows {S : Set ℂ} {P : ℂ → ℂ} {M : ℝ}
    (ho : IsOpen S) (hd : DifferentiableOn ℂ P S)
    (hi : ∀ z ∈ S, ∃ V ∈ 𝓝 z, InjOn P V)
    (hh : ∀ b : ℂ, 3 * M < ‖b‖ → ∀ ε r : ℝ, 0 < ε → 0 < r →
      ∃ z ∈ S ∩ ball 0 r, P z ∈ ball b ε)
    (O : Set ℂ) (hO : IsOpen O) (hne : O.Nonempty)
    (he : ∀ y ∈ O, 3 * M < y.re) :
    ∃ b ∈ O, ∀ m : ℤ, ∀ r : ℝ, 0 < r →
      ∃ z ∈ S, ‖z‖ < r ∧ P z = b + m * (2 * Real.pi * I) := by
  let d (m : ℤ) : ℂ := m * (2 * Real.pi * I)
  let rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let A (i : ℤ × ℕ) : Set ℂ := {y | y.re < 3 * M} ∪
    (fun b => b + d i.1) ⁻¹' (P '' (S ∩ ball 0 (rad i.2)))
  have op (i) : IsOpen (A i) := by
    refine (isOpen_re_lt _).union (IsOpen.preimage (continuous_id.add continuous_const) ?_)
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, ⟨hz, hb⟩, rfl⟩
    rcases (hd.analyticOnNhd ho z hz).eventually_constant_or_nhds_le_map_nhds with h | h
    · obtain ⟨V, hv, hinj⟩ := hi z hz
      exfalso
      obtain ⟨y, hy, hyv, hyP⟩ := ((eventually_mem_nhdsWithin :
        ∀ᶠ y in 𝓝[≠] z, y ∈ ({z} : Set ℂ)ᶜ).and
          (((eventually_mem_set.mpr hv).and h).filter_mono nhdsWithin_le_nhds)).exists
      exact hy (hinj hyv (mem_of_mem_nhds hv) hyP)
    · exact h (image_mem_map (inter_mem (ho.mem_nhds hz) (isOpen_ball.mem_nhds hb)))
  have de (i) : Dense (A i) := by
    rw [dense_iff_inter_open]
    intro T ht hne'
    by_cases hx : ∃ y ∈ T, y.re < 3 * M
    · obtain ⟨y, hy, h⟩ := hx
      exact ⟨y, hy, Or.inl h⟩
    push Not at hx
    obtain ⟨x, hx'⟩ := hne'
    obtain ⟨ε, hε, he'⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds hx')
    let y := x + (ε / 2 : ℝ)
    have hy : y ∈ T := by
      apply he'
      rw [mem_ball, dist_eq_norm, show y - x = ((ε / 2 : ℝ) : ℂ) by dsimp [y]; ring,
        norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hy' : 3 * M < (y + d i.1).re := by
      have hre : (d i.1).re = 0 := by simp [d]
      rw [add_re, hre, add_zero, show y = x + ((ε / 2 : ℝ) : ℂ) from rfl, add_re, ofReal_re]
      linarith [hx x hx']
    obtain ⟨δ, hδ, hT⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds hy)
    obtain ⟨z, hz, hv⟩ := hh _ (hy'.trans_le (re_le_norm _)) δ (rad i.2) hδ
      (by unfold rad; positivity)
    refine ⟨P z - d i.1, hT ?_, Or.inr ⟨z, hz, (sub_add_cancel _ _).symm⟩⟩
    rw [mem_ball, dist_eq_norm, sub_sub]
    exact (by rw [mem_ball, dist_eq_norm, add_comm y] at hv; exact hv)
  obtain ⟨b, hb, hbo⟩ := (dense_iInter_of_isOpen op de).exists_mem_open hO hne
  refine ⟨b, hbo, ?_⟩
  intro m r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  rcases mem_iInter.mp hb (m, n) with h | ⟨z, ⟨hz, hz'⟩, e⟩
  · exact (lt_asymm (he b hbo) h).elim
  · exact ⟨z, hz, (mem_ball_zero_iff.mp hz').trans hn, e⟩

private lemma local_exp_inj (x : ℂ) : ∃ A ∈ 𝓝 x, InjOn exp A := by
  let l := (hasStrictDerivAt_exp x).localInverse _ _ _ (exp_ne_zero x)
  exact ⟨{z | l (exp z) = z}, (hasStrictDerivAt_exp x).eventually_left_inverse (exp_ne_zero x),
    fun y hy z hz he => (show l (exp y) = y from hy).symm.trans ((congrArg l he).trans hz)⟩

private lemma log_image_open {S : Set ℂ} {L : ℂ → ℂ}
    (ho : IsOpen S) (hc : ContinuousOn L S) (he : ∀ z ∈ S, exp (L z) = z) :
    IsOpen (L '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨A, ha, hi⟩ := local_exp_inj (L z)
  have hez := he z hz
  have ht : Tendsto exp (𝓝 (L z)) (𝓝 z) := by
    have e := (continuous_exp.continuousAt (x := L z)).tendsto
    rwa [hez] at e
  have ht' := (hc.continuousAt (ho.mem_nhds hz)).tendsto.comp ht
  filter_upwards [ha, ht (ho.mem_nhds hz), ht' ha] with w hw hws hwa
  exact ⟨exp w, hws, hi hwa hw (he _ hws)⟩

private lemma log_frontier {S : Set ℂ} {L : ℂ → ℂ}
    (ho : IsOpen S) (hc : ContinuousOn L (closure S \ {0}))
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0}) (he : ∀ z ∈ S, exp (L z) = z)
    (w : ℂ) (hw : w ∈ closure (L '' S)) :
    exp w ∈ closure S ∧ L (exp w) = w ∧
    (w ∈ frontier (L '' S) → exp w ∈ frontier S) := by
  have him : MapsTo exp (L '' S) S := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [he z hz]
  have hw' : exp w ∈ closure S :=
    closure_mono him.image_subset (image_closure_subset_closure_image continuous_exp ⟨w, hw, rfl⟩)
  have ht : Tendsto exp (𝓝[L '' S] w) (𝓝[closure S \ {0}] exp w) :=
    continuous_exp.continuousWithinAt.tendsto_nhdsWithin (fun x hx =>
      ⟨subset_closure (him hx), (hs (him hx)).2⟩)
  have ht' := (hc (exp w) ⟨hw', exp_ne_zero w⟩).tendsto.comp ht
  have : (𝓝[L '' S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hfix : L (exp w) = w := by
    apply tendsto_nhds_unique ht'
    apply (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    simp [he z hz]
  refine ⟨hw', hfix, ?_⟩
  intro hf
  rw [ho.frontier_eq]
  refine ⟨hw', fun hz => ?_⟩
  have op := log_image_open ho (hc.mono (fun z hz => ⟨subset_closure hz, (hs hz).2⟩)) he
  rw [op.frontier_eq] at hf
  exact hf.2 ⟨_, hz, hfix⟩

private lemma expH_local {n : ℕ} {U : Fin n → Set ℂ} {L : Fin n → ℂ → ℂ}
    {H : ℂ → ℂ} (ho : ∀ j, IsOpen (U j))
    (hu : (⋃ j, U j) = ball (0 : ℂ) 1 \ {0})
    (hd : DifferentiableOn ℂ H (ball (0 : ℂ) 1 \ {0}))
    (hc : ∀ j, ContinuousOn (L j) (U j)) (he : ∀ j, ∀ z ∈ U j, exp (L j z) = z)
    (hi : ∀ j, InjOn (fun z => H z + L j z) (U j)) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∃ V ∈ 𝓝 z, InjOn (fun x => exp (H x) * x) V := by
  intro z hz
  rw [← hu] at hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  have sub : U j ⊆ ball (0 : ℂ) 1 \ {0} := hu ▸ subset_iUnion U j
  let B x := H x + L j x
  have hb : ContinuousAt B z :=
    (((hd.mono sub).continuousOn).add (hc j)).continuousAt ((ho j).mem_nhds hj)
  obtain ⟨A, ha, ai⟩ := local_exp_inj (B z)
  refine ⟨U j ∩ B ⁻¹' A, inter_mem ((ho j).mem_nhds hj) (hb ha), ?_⟩
  intro x hx y hy hxy
  apply hi j hx.1 hy.1
  apply ai hx.2 hy.2
  simpa only [B, exp_add, he j x hx.1, he j y hy.1] using hxy

private lemma above_level {A : Set ℂ} {H J : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H (ball (0 : ℂ) 1 \ {0}))
    (hs : closure A ⊆ ball (0 : ℂ) 1) (hn : closure A ∈ 𝓝 (0 : ℂ))
    (he : ∀ z ∈ A, exp (J z) = z)
    (hm : ¬ MeromorphicAt (fun z => exp (H z) * z) 0) (M : ℝ) :
    ∃ z ∈ A, M < ‖H z + J z‖ := by
  by_contra! h
  let Q := fun z => exp (H z) * z
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hn
  have sub' : ball (0 : ℂ) r \ {0} ⊆ ball (0 : ℂ) 1 \ {0} :=
    sdiff_subset_sdiff_left (sub.trans hs)
  have dq : DifferentiableOn ℂ Q (ball (0 : ℂ) r \ {0}) :=
    (hd.mono sub').cexp.mul differentiableOn_id
  have bq : BddAbove (norm ∘ Q '' (ball (0 : ℂ) r \ {0})) := by
    refine ⟨Real.exp M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have : (𝓝[A] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (sub hz.1)
    have cq := dq.continuousOn.continuousAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
    apply le_of_tendsto (cq.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := A)))
    filter_upwards [self_mem_nhdsWithin] with w hw
    have heq : Q w = exp (H w + J w) := by rw [exp_add, he w hw]
    rw [heq, norm_exp, Real.exp_le_exp]
    exact (re_le_norm _).trans (h w hw)
  have hB := ball_mem_nhds (0 : ℂ) hr
  have d := Complex.differentiableOn_update_limUnder_of_bddAbove hB dq bq
  apply hm
  apply ((d.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)).meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Function.update_of_ne (show z ≠ 0 from hz) _ Q

/-- One component of the strict superlevel set avoids the cut locally at every nonzero boundary
point. -/
private lemma component_high {A : Set ℂ} {P : ℂ → ℂ} {M : ℝ}
    (ho : IsOpen A) (hc : ContinuousOn P A)
    (hx : ∃ z ∈ A, M < ‖P z‖)
    (hb : ∀ z ∈ frontier A, z ≠ 0 → ∀ᶠ w in 𝓝[A] z, ‖P w‖ ≤ M) :
    ∃ S : Set ℂ, IsOpen S ∧ IsConnected S ∧ S ⊆ A ∧ closure S \ {0} ⊆ A ∧
      (∀ z ∈ S, M < ‖P z‖) ∧ (∀ z ∈ frontier S, z ≠ 0 → ‖P z‖ = M) := by
  let D := A ∩ (fun z => ‖P z‖) ⁻¹' Ioi M
  have od : IsOpen D := hc.norm.isOpen_inter_preimage ho isOpen_Ioi
  obtain ⟨x, hx, h⟩ := hx
  let S := connectedComponentIn D x
  have xs : x ∈ S := mem_connectedComponentIn ⟨hx, h⟩
  have sp : IsPreconnected S := isPreconnected_connectedComponentIn
  have os : IsOpen S := od.connectedComponentIn
  have sub : S ⊆ D := connectedComponentIn_subset _ _
  have sa : S ⊆ A := sub.trans inter_subset_left
  have cls : closure S \ {0} ⊆ A := by
    intro z hz
    by_contra e
    have fr : z ∈ frontier A := by rw [ho.frontier_eq]; exact ⟨closure_mono sa hz.1, e⟩
    have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
    obtain ⟨w, hw, hle⟩ := (eventually_mem_nhdsWithin.and
      ((hb z fr hz.2).filter_mono (nhdsWithin_mono _ sa))).exists
    exact (not_lt_of_ge hle) (sub hw).2
  refine ⟨S, os, ⟨⟨x, xs⟩, sp⟩, sa, cls, fun z hz => (sub hz).2, ?_⟩
  intro z hz hn
  rw [os.frontier_eq] at hz
  have ha := cls ⟨hz.1, hn⟩
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have lo : M ≤ ‖P z‖ :=
    ge_of_tendsto ((hc z ha).mono sa).norm (eventually_mem_nhdsWithin.mono
      (fun w hw => le_of_lt (sub hw).2))
  apply le_antisymm _ lo
  by_contra! h
  have hd : z ∈ D := ⟨ha, h⟩
  have pc : IsPreconnected (insert z S) :=
    sp.subset_closure (subset_insert _ _) (insert_subset hz.1 subset_closure)
  exact hz.2 (pc.subset_connectedComponentIn (mem_insert_of_mem _ xs)
    (insert_subset hd sub) (mem_insert _ _))

private lemma unbounded_component {S : Set ℂ} {P : ℂ → ℂ} {M : ℝ}
    (hs : S ⊆ ball (0 : ℂ) 1 \ {0}) (hm : 0 < M)
    (hd : DifferentiableOn ℂ P S) (hc : ContinuousOn P (closure S \ {0}))
    (hb : ∀ z ∈ frontier S, z ≠ 0 → ‖P z‖ = M)
    (high : ∀ z ∈ S, M < ‖P z‖) (hne : S.Nonempty)
    (R r : ℝ) (hr : 0 < r) : ∃ z ∈ S, ‖z‖ < r ∧ R < ‖P z‖ := by
  by_contra! h
  have ck : IsCompact (closure S) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,
      (isBounded_ball.subset (hs.trans sdiff_subset)).closure⟩
  have sub : closure S \ ball 0 r ⊆ closure S \ {(0 : ℂ)} := by
    intro z hz
    exact ⟨hz.1, fun e => hz.2 ((show z = 0 from e).symm ▸ mem_ball_self hr)⟩
  obtain ⟨B, hB⟩ := ((ck.diff isOpen_ball).image_of_continuousOn
    (hc.mono sub)).isBounded.exists_norm_le
  let G := fun z => P z / (M : ℂ)
  have nd (z) : ‖G z‖ = ‖P z‖ / M := by
    rw [show G z = P z / (M : ℂ) from rfl, norm_div, norm_real,
      Real.norm_eq_abs, abs_of_pos hm]
  have b : ∃ C : ℝ, ∀ z ∈ closure S, ‖G z‖ ≤ C := by
    refine ⟨max (max R B) (max M ‖P 0‖) / M, fun z hz => ?_⟩
    rw [nd]
    apply div_le_div_of_nonneg_right _ hm.le
    by_cases e : z = 0
    · rw [e]; exact (le_max_right _ _).trans (le_max_right _ _)
    by_cases he : z ∈ S
    · apply le_trans _ (le_max_left _ _)
      by_cases hr' : ‖z‖ < r
      · exact (h z he hr').trans (le_max_left _ _)
      · exact (hB _ ⟨z, ⟨hz, fun hz' => hr' (mem_ball_zero_iff.mp hz')⟩, rfl⟩).trans
          (le_max_right _ _)
    have hf : z ∈ frontier S := ⟨hz, fun h => he (interior_subset h)⟩
    rw [hb z hf e]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have fg : ∀ z ∈ frontier S, z ≠ 0 → ‖G z‖ ≤ 1 := by
    intro z hz e
    rw [nd, hb z hz e, div_self hm.ne']
  obtain ⟨z, hz⟩ := hne
  have bound := punctured_max hs (hd.div_const (M : ℂ)) (hc.div_const (M : ℂ)) b fg z hz
  change ‖G z‖ ≤ 1 at bound
  rw [nd, div_le_one hm] at bound
  exact (not_le_of_gt (high z hz)) bound
/-- A fixed chart and a fixed translation can account for at most one occurrence of a fixed
value. Avoid any finite set of such pairs by going farther left. -/
private lemma escape_finite {n : ℕ} {V : Fin n → Set ℂ}
    {F : ℂ → ℂ} {W : Set ℂ} {b : ℂ}
    (hi : ∀ j, InjOn F (V j))
    (he : ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * Real.pi * I)) = F w + k * (2 * Real.pi * I))
    (hb : ∀ T : ℝ, ∃ w ∈ W, w.re < T ∧ F w = b)
    (T : ℝ) (K : Finset ℤ) :
    ∃ w ∈ W, w.re < T ∧ F w = b ∧
      ∀ j, ∀ k ∈ K, w + k * (2 * Real.pi * I) ∉ V j := by
  classical
  let shift (k : ℤ) : ℂ := k * (2 * Real.pi * I)
  have bd (j : Fin n) (k : ℤ) : ∃ R : ℝ, ∀ w : ℂ, F w = b →
      w + shift k ∈ V j → R ≤ w.re := by
    by_cases h : ∃ w, F w = b ∧ w + shift k ∈ V j
    · obtain ⟨v, hv, hj⟩ := h
      refine ⟨v.re, fun w hw h' => ?_⟩
      have e : F (v + shift k) = F (w + shift k) := by
        unfold shift
        rw [he, he, hv, hw]
      exact le_of_eq (congrArg Complex.re (add_right_cancel (hi j hj h' e)))
    · exact ⟨0, fun w hw h' => (h ⟨w, hw, h'⟩).elim⟩
  choose R hR using bd
  let s : Finset (Fin n × ℤ) := Finset.univ ×ˢ K
  obtain ⟨A, ha⟩ := (s.finite_toSet.image (fun p => R p.1 p.2)).bddBelow
  obtain ⟨w, hw, h, heq⟩ := hb (min T A)
  refine ⟨w, hw, (lt_min_iff.mp h).1, heq, ?_⟩
  intro j k hk hj
  have lb : A ≤ R j k := ha ⟨(j,k), Finset.mem_product.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  exact (not_le_of_gt (lt_min_iff.mp h).2) (lb.trans (hR j k w heq hj))

/-- A cut with bounded values on its sides. Look for a simple path to
zero by continuing a local inverse along a radius of its maximal disk.
Cauchy's estimate bounds the disk radius at points where the derivative
is small. The two continuations along the cut differ by one period. -/
def H1 : Prop :=
  ∀ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (0 : ℂ) 1 \ {0}) →
    (∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∃ V ∈ 𝓝 z, InjOn (fun x => exp (H x) * x) V) →
    (∀ δ : ℝ, 0 < δ → ∃ z ∈ ball (0 : ℂ) 1 \ {0},
      ‖z‖ < δ ∧ ‖deriv H z + 1 / z‖ < δ) →
    ∃ (A : Set ℂ) (J : ℂ → ℂ) (M : ℝ), IsOpen A ∧ closure A ⊆ ball (0 : ℂ) 1 ∧
      closure A ∈ 𝓝 (0 : ℂ) ∧ ContinuousOn J A ∧ (∀ z ∈ A, exp (J z) = z) ∧
      ∀ z ∈ frontier A, z ≠ 0 → ∀ᶠ w in 𝓝[A] z, ‖H w + J w‖ ≤ M

/-- A planar covering obstruction. On the left half-plane a vertical
period in the source gives the same translation in the image. The boundary of W
maps into a circle. In every open patch far to the right there
is a whole vertical sequence of values taken arbitrarily far to the left
even outside any fixed finite collection of translates of the V j. -/
def H2 : Prop :=
  ∀ (F : ℂ → ℂ) (W : Set ℂ) (M : ℝ) (n : ℕ) (V : Fin n → Set ℂ),
    DifferentiableOn ℂ F {w | w.re < 0} →
    (∀ w : ℂ, w.re < 0 → F (w + 2 * Real.pi * I) = F w + 2 * Real.pi * I) →
    IsOpen W → IsConnected W → closure W ⊆ {w | w.re < 0} → InjOn exp (closure W) →
    0 < M → (∀ w ∈ W, M < ‖F w‖) → (∀ w ∈ frontier W, ‖F w‖ = M) →
    (∀ j, IsOpen (V j)) → (∀ j, IsConnected (V j)) →
    (∀ j, InjOn exp (V j)) → (∀ j, InjOn F (V j)) →
    (∀ O : Set ℂ, IsOpen O → O.Nonempty → (∀ y ∈ O, 3 * M < y.re) →
      ∃ b ∈ O, ∀ m : ℤ, ∀ T : ℝ, ∀ K : Finset ℤ,
        ∃ w ∈ W, w.re < T ∧ F w = b + m * (2 * Real.pi * I) ∧
          ∀ j, ∀ k ∈ K, w + k * (2 * Real.pi * I) ∉ V j) →
    (⋃ j, exp '' V j) ≠ ball (0 : ℂ) 1 \ {0}

theorem main : H1 → H2 → type_of% @OMA.S_opg_something_like_picard_for_1_forms_c2.main := by
  intro h1 h2 n U f ho hc hu hdF hi he
  obtain ⟨g, hg, dg⟩ := picard_glue ho hdF he
  rw [hu] at dg
  refine ⟨g, hg, normalized_case ho hc hu hdF hi hg dg ?_⟩
  intro H L hd cl el inj nq sm
  have localQ := expH_local ho hu hd cl el inj
  obtain ⟨A, J, B, oa, ca, na, ja, ea, hb⟩ := h1 H hd localQ sm
  let M := max 1 B
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ad : A ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro z hz
    exact ⟨ca (subset_closure hz), (ea z hz) ▸ exp_ne_zero (J z)⟩
  have hbd (z) (hz : z ∈ frontier A) (e : z ≠ 0) :
      ∀ᶠ w in 𝓝[A] z, ‖H w + J w‖ ≤ M :=
    (hb z hz e).mono (fun _ h => h.trans (le_max_right 1 B))
  have djA : DifferentiableOn ℂ J A := by
    intro z hz
    have heq : exp ∘ J =ᶠ[𝓝 z] id := (oa.eventually_mem hz).mono (fun w hw => ea w hw)
    exact (HasDerivAt.of_comp_left (ja.continuousAt (oa.mem_nhds hz)) (hasDerivAt_exp _)
      (hasDerivAt_id z) (exp_ne_zero _) heq).differentiableAt.differentiableWithinAt
  obtain ⟨S, os, cs, sa, cls, large, edge⟩ := component_high oa
    ((hd.continuousOn.mono ad).add ja) (above_level hd ca na ea nq M) hbd
  have ss := (closure_mono sa).trans ca
  have zs : (0 : ℂ) ∉ S := fun h => (ad (sa h)).2 rfl
  have dj := djA.mono sa
  have cj := ja.mono cls
  have ej (z) (hz : z ∈ closure S \ {0}) := ea z (cls hz)
  let W := J '' S
  let V (j) := L j '' U j
  let F (w : ℂ) := H (exp w) + w
  let P := fun z => H z + J z
  have ssub : closure S \ {0} ⊆ ball (0 : ℂ) 1 \ {0} :=
    sdiff_subset_sdiff_left ss
  have scl : S ⊆ closure S \ {0} := by
    intro z hz
    exact ⟨subset_closure hz, fun h => zs ((show z = 0 from h) ▸ hz)⟩
  have sd := scl.trans ssub
  have eS (z) (h : z ∈ S) := ej z (scl h)
  have leS := log_frontier os cj sd eS
  have eV (j) : exp '' V j = U j := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [el j x hx]
    · intro hz
      exact ⟨_, ⟨z, hz, rfl⟩, el j z hz⟩
  have ie (j) : InjOn exp (V j) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [el j x hx, el j y hy] at e
    rw [e]
  have fi (j) : InjOn F (V j) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [F, el j x hx, el j y hy] at e
    rw [inj j hx hy e]
  have per (w : ℂ) (k : ℤ) :
      F (w + k * (2 * Real.pi * I)) = F w + k * (2 * Real.pi * I) := by
    simp only [F, exp_add, exp_int_mul_two_pi_mul_I, mul_one, add_assoc]
  have df : DifferentiableOn ℂ F {w | w.re < 0} :=
    (hd.comp differentiable_exp.differentiableOn (fun _ h => exp_disk h)).add differentiableOn_id
  have forw (w : ℂ) (hw : w ∈ closure W) : w.re < 0 := by
    rw [← Real.exp_lt_one_iff, ← norm_exp]
    exact mem_ball_zero_iff.mp (ss (leS w hw).1)
  have jfix (w : ℂ) (hw : w ∈ closure W) := (leS w hw).2.1
  have iew : InjOn exp (closure W) :=
    fun x hx y hy e => (jfix x hx).symm.trans ((congrArg J e).trans (jfix y hy))
  have edgeF (w) (hw : w ∈ frontier W) : ‖F w‖ = M := by
    have a := leS w (frontier_subset_closure hw)
    have h := edge (exp w) (a.2.2 hw) (exp_ne_zero _)
    rw [Pi.add_apply, a.2.1] at h
    exact h
  have fw (z) (hz : z ∈ S) : F (J z) = P z := by simp only [F, eS z hz, P]
  have big (w) (hw : w ∈ W) : M < ‖F w‖ := by
    obtain ⟨z, hz, rfl⟩ := hw
    rw [fw z hz]
    exact large z hz
  apply h2 F W M n V df (fun w _ => by simp only [F, exp_periodic w, add_assoc])
    (log_image_open os (cj.mono scl) eS) (cs.image _ (cj.mono scl))
    (fun w hw => forw w hw) iew hm big edgeF
    (fun j => log_image_open (ho j) (cl j) (el j)) (fun j => (hc j).image _ (cl j)) ie fi
    _ (by simpa only [eV] using hu)
  have dp : DifferentiableOn ℂ P S := (hd.mono sd).add dj
  have cp : ContinuousOn P (closure S \ {0}) := (hd.continuousOn.mono ssub).add cj
  have ip (z) (hz : z ∈ S) : ∃ A ∈ 𝓝 z, InjOn P A := by
    obtain ⟨A, ha, ia⟩ := localQ z (sd hz)
    refine ⟨A ∩ S, inter_mem ha (os.mem_nhds hz), ?_⟩
    intro x hx y hy e
    apply ia hx.1 hy.1
    simpa only [P, exp_add, eS x hx.2, eS y hy.2] using congrArg exp e
  have huge := unbounded_component sd hm dp cp edge large cs.nonempty
  have hit := hits_near_zero sd dp cp dj cj ej (fun z hz hn => (edge z hz hn).le) huge
  intro O hO hn he
  obtain ⟨b, hb, row⟩ := full_rows os dp ip hit O hO hn he
  refine ⟨b, hb, fun m T K => escape_finite fi per ?_ T K⟩
  intro D
  obtain ⟨z, hz, h, heq⟩ := row m (Real.exp D) (Real.exp_pos _)
  refine ⟨_, ⟨z, hz, rfl⟩, ?_, (fw z hz).trans heq⟩
  rw [← Real.exp_lt_exp, ← norm_exp, eS _ hz]
  exact h

end OMA.R_opg_something_like_picard_for_1_forms_c2_R1
