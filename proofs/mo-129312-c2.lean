import OMAStatements.S_mo_129312_c2

open OMA.S_mo_129312_c2 Filter Set
open scoped Topology
variable {n : ℕ}

private lemma path_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A H : E) (ha : ‖A‖ = 1) :
    HasDerivWithinAt (fun t : ℝ => ‖A + t • H‖⁻¹ • (A + t • H))
      (H - sInf ((fun t : ℝ => (‖A + t • H‖ - 1) / t) '' Ioi 0) • A) (Ioi 0) 0 := by
  have hc : ConvexOn ℝ univ (fun t : ℝ => ‖A + t • H‖) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha' hb hab
    have he : A + (a • x + b • y) • H = a • (A + x • H) + b • (A + y • H) := by
      simp only [smul_add, smul_smul, add_smul, smul_eq_mul]
      have h : a • A + b • A = A := by rw [← add_smul, hab, one_smul]
      conv_lhs => lhs; rw [← h]
      abel
    dsimp only
    rw [he]
    exact convexOn_univ_norm.2 (mem_univ _) (mem_univ _) ha' hb hab
  have hd := hc.hasDerivWithinAt_sInf_slope_of_mem_interior (x := 0) (by simp)
  have he : slope (fun t : ℝ => ‖A + t • H‖) 0 = fun t => (‖A + t • H‖ - 1) / t := by
    funext t
    simp [slope_def_field, ha]
  rw [he, show {y : ℝ | y ∈ univ ∧ 0 < y} = Ioi 0 by ext; simp] at hd
  have hl : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add A
  simpa only [Pi.inv_apply, zero_smul, add_zero, ha, inv_one, one_smul, one_pow, div_one, neg_smul, sub_eq_add_neg] using!
    (hd.inv (by simp [ha])).smul hl.hasDerivWithinAt

private lemma pos_near {f : ℝ → Vec n} (hf : ContinuousWithinAt f (Ioi 0) 0)
    (hp : ∀ i, 0 < f 0 i) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < f t i := by
  apply eventually_all.mpr
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.tendsto.comp
    hf).eventually (lt_mem_nhds (hp i))

private lemma singular (lam : ℝ) (w : Vec n) (A : Op n) (r : Vec n)
    (hr : feasible lam w A r) (hu : ¬ IsUnit (system lam A)) :
    ∃ s, feasible lam w A s ∧ cost w s ≠ cost w r := by
  let B := system lam A
  have hi : ¬ Function.Injective B := by
    intro h
    exact hu (ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨h, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp h⟩)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x, y, he, hn⟩ := hi
  let v := x - y
  have hv : B v = 0 := by simp [v, he]
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (r + t • v) i :=
    pos_near (f := fun t => r + t • v) (by fun_prop) (by simpa using hr.2.2)
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (r - t • v) i :=
    pos_near (f := fun t => r - t • v) (by fun_prop) (by simpa using hr.2.2)
  obtain ⟨t, ⟨htp, htm⟩, ht⟩ := ((hp.and hm).and self_mem_nhdsWithin).exists
  let d := t • v
  have hd : B d = 0 := by simp [d, hv]
  have hd' : d ≠ 0 := smul_ne_zero (ne_of_gt (show 0 < t from ht)) (sub_ne_zero.mpr hn)
  have hbr : B r = w := hr.2.1
  by_contra! h
  have h1 := h (r + d) ⟨hr.1, show B (r + d) = w by rw [map_add, hd, add_zero, hbr], htp⟩
  have h2 := h (r - d) ⟨hr.1, show B (r - d) = w by rw [map_sub, hd, sub_zero, hbr], htm⟩
  simp only [cost, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h1 h2
  have hpos : 0 < inner ℝ d d := real_inner_self_pos.mpr hd'
  linarith

private lemma descent {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivWithinAt f a (Ioi 0) 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)).mp hf
  filter_upwards [h.eventually (gt_mem_nhds ha), self_mem_nhdsWithin] with t ht hpos
  rw [slope_def_field, sub_zero] at ht
  exact sub_neg.mp (by simpa using (div_lt_iff₀ (show 0 < t from hpos)).mp ht)

theorem OMA.solution : type_of% @OMA.S_mo_129312_c2.main := by
  intro n lam w A r hr
  refine ⟨singular lam w A r hr, fun hu => ?_⟩
  have ha : ‖A‖ = 1 := by nlinarith [hr.1, norm_nonneg A]
  have hs : state lam w A = r := by
    unfold state
    exact (congrArg (fun x => Ring.inverse (system lam A) x) hr.2.1.symm).trans
      (show (Ring.inverse (system lam A) * system lam A) r = r by
        rw [Ring.inverse_mul_cancel _ hu]; rfl)
  refine ⟨hs, fun H => ?_⟩
  let p := step A H
  have hp : HasDerivWithinAt p (velocity A H) (Ioi 0) 0 := path_deriv A H ha
  have h0 : p 0 = A := by
    have hz : (0 : ℝ) • H = 0 := zero_smul ℝ H
    simp [p, step, hz, ha]
  have hb : HasDerivWithinAt (fun t => system lam (p t)) (velocity A H) (Ioi 0) 0 :=
    hp.add_const _
  have hu0 : IsUnit (system lam (p 0)) := h0.symm ▸ hu
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu0.unit).comp_hasDerivWithinAt 0 hb
  let u := fun t => state lam w (p t)
  have hu' : u 0 = r := by simp [u, h0, hs]
  let z := Ring.inverse (system lam A) (velocity A H r)
  have hd : HasDerivWithinAt u (-z) (Ioi 0) 0 := by
    have hh := hi.clm_apply (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) w)
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      mul_apply_eq_comp, map_zero, add_zero] at hh
    rw [← Ring.inverse_of_isUnit hu0, h0] at hh
    unfold state at hs
    simpa only [hs] using! hh
  let f := fun t => cost w (u t)
  have hf : HasDerivWithinAt f (rate lam w r A H) (Ioi 0) 0 := by
    have hh := (hd.inner ℝ hd).sub ((hasDerivWithinAt_const (0 : ℝ) (Ioi 0) w).inner ℝ hd)
    simp only [hu', inner_neg_left, inner_neg_right, inner_zero_left, add_zero,
      real_inner_comm r z] at hh
    change HasDerivWithinAt f (inner ℝ (w - (2 : ℝ) • r) z) _ _
    rw [inner_sub_left, real_inner_smul_left]
    convert! hh using 1 <;> ring
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (system lam (p t)) :=
    hb.continuousWithinAt (Units.isOpen.mem_nhds hu0)
  have hpos := pos_near hd.continuousWithinAt (by rw [hu']; exact hr.2.2)
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A + t • H‖ ≠ 0 := by
    have hc : Continuous (fun t : ℝ => ‖A + t • H‖) := by fun_prop
    apply hc.continuousWithinAt.eventually_ne
    have hz : (0 : ℝ) • H = 0 := zero_smul ℝ H
    simp [hz, ha]
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), feasible lam w (p t) (u t) := by
    filter_upwards [he, hpos, hn] with t ht ht' hne
    refine ⟨?_, ?_, ht'⟩
    · unfold p step
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne, one_pow]
    · change (system lam (p t) * Ring.inverse (system lam (p t))) w = w
      rw [Ring.mul_inverse_cancel _ ht]
      rfl
  have hf0 : f 0 = cost w r := by simp [f, hu']
  have hdec : ∀ᶠ t in 𝓝[>] (0 : ℝ), rate lam w r A H < 0 → f t < cost w r := by
    by_cases h : rate lam w r A H < 0
    · filter_upwards [descent hf h] with t ht using fun _ => ht.trans_eq hf0
    · exact Eventually.of_forall fun _ h' => (h h').elim
  refine ⟨hf, he.and (hfeas.and hdec), ?_⟩
  intro hmin
  by_contra! hneg
  have ht : Tendsto p (𝓝[>] 0) (𝓝 A) := h0 ▸ hp.continuousWithinAt
  have hm := ht.eventually (eventually_nhdsWithin_iff.mp hmin)
  obtain ⟨t, h1, h2, h3⟩ := (hm.and (hfeas.and hdec)).exists
  have hle : cost w (state lam w A) ≤ f t := h1 h2
  rw [hs] at hle
  exact (h3 hneg).not_ge hle
