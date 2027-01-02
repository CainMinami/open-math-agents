import OMAStatements.S_mo_426457_c2
import Mathlib

namespace C2_426457
open Set Filter Topology OMA.S_mo_426457_c2

/-- A critical point left of the midpoint is impossible. -/
lemma no_crit_left (f u u' : ℝ → ℝ) (a b : ℝ) (hf : LocallyLipschitz f)
    (huc : ContinuousOn u (Icc a b)) (hua : u a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < u x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-f (u x)) x)
    (c : ℝ) (hc : c ∈ Ioo a b) (hcm : c < (a + b) / 2) : u' c ≠ 0 := by
  intro h0
  have hac := hc.1
  have hsub : ∀ t ∈ Ioo a (2 * c - a), t ∈ Ioo a b := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hrefl : ∀ t ∈ Ioo a (2 * c - a), 2 * c - t ∈ Ioo a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hK : IsCompact (u '' Icc a b) := isCompact_Icc.image_of_continuousOn huc
  obtain ⟨K, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK (hf.locallyLipschitzOn)
  let s : Set (ℝ × ℝ) := (u '' Icc a b) ×ˢ univ
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p => (p.2, -f p.1)
  have hv : ∀ t, LipschitzOnWith (max 1 K) (v t) s := by
    intro t
    apply LipschitzOnWith.prodMk
    · exact (LipschitzWith.prod_snd).lipschitzOnWith
    · have h1 : LipschitzOnWith (K * 1) (f ∘ Prod.fst) s :=
        hL.comp (LipschitzWith.prod_fst.lipschitzOnWith) (fun p hp => hp.1)
      rw [mul_one] at h1
      exact h1.neg
  have key := ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => s) (K := max 1 K) (t₀ := c)
    (f := fun t => (u t, u' t)) (g := fun t => (u (2 * c - t), -u' (2 * c - t)))
    (a := a) (b := 2 * c - a) (fun t _ => hv t) ⟨hac, by linarith⟩
    (fun t ht => ⟨(hd t (hsub t ht)).1.prodMk (hd t (hsub t ht)).2,
      ⟨mem_image_of_mem u (Ioo_subset_Icc_self (hsub t ht)), mem_univ _⟩⟩)
    (fun t ht => by
      refine ⟨?_, ⟨mem_image_of_mem u (Ioo_subset_Icc_self (hrefl t ht)), mem_univ _⟩⟩
      have hi : HasDerivAt (fun t : ℝ => 2 * c - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (2 * c)
      have h1 := (hd _ (hrefl t ht)).1.comp t hi
      have h2 := ((hd _ (hrefl t ht)).2.comp t hi).neg
      have h3 := h1.prodMk h2
      convert! h3 using 1
      simp [v])
    (by
      have : 2 * c - c = c := by ring
      simp only [this, h0, neg_zero])
  have hend : 2 * c - a ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hab : a < b := hc.1.trans hc.2
  have l1 : Tendsto u (𝓝[<] (2 * c - a)) (𝓝 (u (2 * c - a))) :=
    (hd _ hend).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun t => u (2 * c - t)) (𝓝[<] (2 * c - a)) (𝓝 (u a)) := by
    have h1 : Tendsto u (𝓝[Icc a b] a) (𝓝 (u a)) := huc a (left_mem_Icc.mpr hab.le)
    refine h1.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => 2 * c - t) (𝓝 (2 * c - a)) (𝓝 (2 * c - (2 * c - a))) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [sub_sub_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show a < 2 * c - a by linarith)] with t ht
      exact Ioo_subset_Icc_self (hrefl t ht)
  have l3 : Tendsto u (𝓝[<] (2 * c - a)) (𝓝 (u a)) := by
    refine l2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show a < 2 * c - a by linarith)] with t ht
    exact (congrArg Prod.fst (key ht)).symm
  have := tendsto_nhds_unique l1 l3
  have h4 := hpos _ hend
  rw [this, hua] at h4
  exact lt_irrefl _ h4

lemma mono_left (f u u' : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : LocallyLipschitz f)
    (huc : ContinuousOn u (Icc a b)) (hua : u a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < u x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-f (u x)) x) :
    StrictMonoOn u (Icc a ((a + b) / 2)) := by
  have hsub : ∀ x ∈ Ioo a ((a + b) / 2), x ∈ Ioo a b := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hcs : ContinuousOn u (Icc a ((a + b) / 2)) :=
    huc.mono (Icc_subset_Icc le_rfl (by linarith))
  have hne : ∀ x ∈ Ioo a ((a + b) / 2), u' x ≠ 0 := fun x hx =>
    no_crit_left f u u' a b hf huc hua hpos hd x (hsub x hx) hx.2
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo _ _)
    (fun x hx => (hd x (hsub x hx)).1.hasDerivWithinAt) hne with h | h
  · exfalso
    have : StrictAntiOn u (Icc a ((a + b) / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcs fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x (hsub x hx)).1.deriv]
      exact h x hx
    have h1 := this (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (show a < (a + b) / 2 by linarith)
    have h2 := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
    linarith
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcs fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x (hsub x hx)).1.deriv]
    exact h x hx

lemma part1 (f u : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : LocallyLipschitz f)
    (hu : IsPositiveSolution f u a b) :
    StrictMonoOn u (Icc a ((a + b) / 2)) ∧ StrictAntiOn u (Icc ((a + b) / 2) b) ∧
        ∀ c : ℝ, Convex ℝ {x ∈ Icc a b | c ≤ u x} := by
  obtain ⟨huc, hua, hub, hpos, u', hd⟩ := hu
  have m1 := mono_left f u u' a b hab hf huc hua hpos hd
  have m2 : StrictAntiOn u (Icc ((a + b) / 2) b) := by
    have hm : ∀ x ∈ Icc (-b) (-a), -x ∈ Icc a b := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hm' : ∀ x ∈ Ioo (-b) (-a), -x ∈ Ioo a b := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := mono_left f (fun x => u (-x)) (fun x => -u' (-x)) (-b) (-a) (by linarith) hf
      (huc.comp continuousOn_id.neg hm) (by simpa using hub) (fun x hx => hpos _ (hm' x hx))
      (fun x hx => by
        have h1 := (hd _ (hm' x hx)).1.comp x (hasDerivAt_neg x)
        have h2 := ((hd _ (hm' x hx)).2.comp x (hasDerivAt_neg x)).neg
        constructor
        · convert! h1 using 1
          ring
        · convert! h2 using 1
          ring)
    intro x hx y hy hxy
    have h3 := this (a := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (b := -x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    simpa using h3
  refine ⟨m1, m2, fun c => ?_⟩
  apply OrdConnected.convex
  refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
  rcases le_total z ((a + b) / 2) with h | h
  · exact hx.2.trans (m1.monotoneOn ⟨hx.1.1, hz.1.trans h⟩ ⟨hx.1.1.trans hz.1, h⟩ hz.1)
  · exact hy.2.trans (m2.antitoneOn ⟨h, hz.2.trans hy.1.2⟩ ⟨h.trans hz.2, hy.1.2⟩ hz.2)

lemma glue (F G F' G' : ℝ → ℝ) (p : ℝ) (hF : ∀ x, x ≤ p → HasDerivAt F (F' x) x)
    (hG : ∀ x, p ≤ x → HasDerivAt G (G' x) x) (h0 : F p = G p) (h1 : F' p = G' p) (x : ℝ) :
    HasDerivAt (fun x => if x ≤ p then F x else G x) (if x ≤ p then F' x else G' x) x := by
  rcases lt_trichotomy x p with h | h | h
  · rw [if_pos h.le]
    refine (hF x h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_pos (le_of_lt hy)
  · subst h
    rw [if_pos le_rfl]
    have l : HasDerivWithinAt (fun y => if y ≤ x then F y else G y) (F' x) (Iic x) x :=
      (hF x le_rfl).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have r : HasDerivWithinAt (fun y => if y ≤ x then F y else G y) (F' x) (Ici x) x := by
      rw [h1]
      refine (hG x le_rfl).hasDerivWithinAt.congr (fun y hy => ?_) (by simp [h0])
      rcases eq_or_lt_of_le (show x ≤ y from hy) with h | h
      · subst h; simp [h0]
      · exact if_neg (not_le.mpr h)
    have := l.union r
    rw [Iic_union_Ici] at this
    exact hasDerivWithinAt_univ.mp this
  · rw [if_neg (not_le.mpr h)]
    refine (hG x h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)

noncomputable def U (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 - x ^ 4 else
    if x ≤ 2 * Real.pi then 1 + Real.sin x ^ 4 else 1 - (x - 2 * Real.pi) ^ 4

noncomputable def U1 (x : ℝ) : ℝ :=
  if x ≤ 0 then -4 * x ^ 3 else
    if x ≤ 2 * Real.pi then 4 * Real.sin x ^ 3 * Real.cos x else -4 * (x - 2 * Real.pi) ^ 3

noncomputable def U2 (x : ℝ) : ℝ :=
  if x ≤ 0 then -12 * x ^ 2 else
    if x ≤ 2 * Real.pi then 12 * Real.sin x ^ 2 * Real.cos x ^ 2 - 4 * Real.sin x ^ 4
      else -12 * (x - 2 * Real.pi) ^ 2

lemma dUa (x : ℝ) : HasDerivAt (fun x => if x ≤ 2 * Real.pi then 1 + Real.sin x ^ 4
      else 1 - (x - 2 * Real.pi) ^ 4)
    (if x ≤ 2 * Real.pi then 4 * Real.sin x ^ 3 * Real.cos x else -4 * (x - 2 * Real.pi) ^ 3) x := by
  apply glue (fun x => 1 + Real.sin x ^ 4) (fun x => 1 - (x - 2 * Real.pi) ^ 4)
    (fun x => 4 * Real.sin x ^ 3 * Real.cos x) (fun x => -4 * (x - 2 * Real.pi) ^ 3)
  · intro x _
    convert! ((Real.hasDerivAt_sin x).pow 4).const_add 1 using 1
  · intro x _
    convert! (((hasDerivAt_id x).sub_const (2 * Real.pi)).pow 4).const_sub 1 using 1
    simp
  · simp
  · simp

lemma dU (x : ℝ) : HasDerivAt U (U1 x) x := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine glue (fun x => 1 - x ^ 4) _ (fun x => -4 * x ^ 3) _ 0 (fun x _ => ?_)
    (fun x _ => dUa x) ?_ ?_ x
  · convert! (hasDerivAt_pow 4 x).const_sub 1 using 1
    push_cast; ring
  · simp [hp]
  · simp [hp]

lemma dUb (x : ℝ) : HasDerivAt (fun x => if x ≤ 2 * Real.pi then 4 * Real.sin x ^ 3 * Real.cos x
      else -4 * (x - 2 * Real.pi) ^ 3)
    (if x ≤ 2 * Real.pi then 12 * Real.sin x ^ 2 * Real.cos x ^ 2 - 4 * Real.sin x ^ 4
      else -12 * (x - 2 * Real.pi) ^ 2) x := by
  apply glue (fun x => 4 * Real.sin x ^ 3 * Real.cos x) (fun x => -4 * (x - 2 * Real.pi) ^ 3)
    (fun x => 12 * Real.sin x ^ 2 * Real.cos x ^ 2 - 4 * Real.sin x ^ 4)
    (fun x => -12 * (x - 2 * Real.pi) ^ 2)
  · intro x _
    convert! (((Real.hasDerivAt_sin x).pow 3).const_mul 4).mul (Real.hasDerivAt_cos x) using 1
    simp only [Pi.pow_apply]
    push_cast; ring
  · intro x _
    convert! (((hasDerivAt_id x).sub_const (2 * Real.pi)).pow 3).const_mul (-4) using 1
    simp
    ring
  · simp
  · simp

lemma dU1 (x : ℝ) : HasDerivAt U1 (U2 x) x := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine glue (fun x => -4 * x ^ 3) _ (fun x => -12 * x ^ 2) _ 0 (fun x _ => ?_)
    (fun x _ => dUb x) ?_ ?_ x
  · convert! (hasDerivAt_pow 3 x).const_mul (-4) using 1
    push_cast; ring
  · simp [hp]
  · simp [hp]

lemma fbad_low (y : ℝ) : fbad (1 - y ^ 4) = 12 * y ^ 2 := by
  have h : (0 : ℝ) ≤ y ^ 4 := by positivity
  rw [fbad, if_pos (by linarith), show 1 - (1 - y ^ 4) = (y ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

lemma fbad_high (y : ℝ) : fbad (1 + y ^ 4) = 16 * y ^ 4 - 12 * y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [fbad]
  have h : (0 : ℝ) < y ^ 4 := by positivity
  rw [fbad, if_neg (by linarith), show 1 + y ^ 4 - 1 = (y ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

lemma ode (x : ℝ) : U2 x = -fbad (U x) := by
  unfold U U2
  split_ifs
  · rw [fbad_low]; ring
  · rw [fbad_high, Real.cos_sq']; ring
  · rw [fbad_low]; ring

lemma part2 : Continuous fbad ∧ ∃ (u : ℝ → ℝ) (a b : ℝ), a < b ∧ IsPositiveSolution fbad u a b ∧
      ∃ c : ℝ, ¬ Convex ℝ {x ∈ Icc a b | c ≤ u x} := by
  have hp := Real.pi_pos
  refine ⟨?_, U, -1, 2 * Real.pi + 1, by linarith, ⟨?_, ?_, ?_, ?_, U1, fun x _ =>
    ⟨dU x, ode x ▸ dU1 x⟩⟩, 2, ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    rintro x rfl
    simp
  · exact fun x _ => (dU x).continuousAt.continuousWithinAt
  · norm_num [U]
  · have h1 : ¬ (2 * Real.pi + 1 ≤ 0) := by linarith
    simp [U, h1]
  · intro x hx
    unfold U
    split_ifs with h1 h2
    · have : x ^ 2 < 1 := by nlinarith [hx.1]
      nlinarith [sq_nonneg x]
    · positivity
    · have h3 := hx.2
      have : (x - 2 * Real.pi) ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (x - 2 * Real.pi)]
  · intro hc
    have v1 : U (Real.pi / 2) = 2 := by
      rw [U, if_neg (by linarith), if_pos (by linarith), Real.sin_pi_div_two]; norm_num
    have v2 : U (Real.pi / 2 + Real.pi) = 2 := by
      rw [U, if_neg (by linarith), if_pos (by linarith), Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
    have v3 : U Real.pi = 1 := by
      rw [U, if_neg (by linarith), if_pos (by linarith), Real.sin_pi]; norm_num
    have := hc (x := Real.pi / 2) ⟨⟨by linarith, by linarith⟩, v1.ge⟩
      (y := Real.pi / 2 + Real.pi) ⟨⟨by linarith, by linarith⟩, v2.ge⟩
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h4 := this.2
    rw [show (1 / 2 : ℝ) • (Real.pi / 2) + (1 / 2 : ℝ) • (Real.pi / 2 + Real.pi) = Real.pi by
      simp only [smul_eq_mul]; ring, v3] at h4
    norm_num at h4

end C2_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457_c2.main :=
  ⟨C2_426457.part1, C2_426457.part2⟩
