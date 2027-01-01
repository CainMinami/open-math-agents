import OMAStatements.S_mo_98753_c2

open OMA.S_mo_98753_c2 Set

private theorem stripBound {X : Type} [NormedAddCommGroup X]
    {P T : ℝ} (hp : 0 < P) (w : ℝ × ℝ → X) (hc : Continuous w)
    (hw : ∀ s, Function.Periodic (fun t => w (t, s)) P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t s : ℝ, s ∈ Icc 0 T → ‖w (t, s)‖ ≤ B := by
  obtain ⟨B, hb⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t s hs => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hp t 0
  rw [zero_add] at hn
  have he : w (t - n • P, s) = w (t, s) := (hw s).sub_zsmul_eq n
  rw [← he]
  exact (hb _ ⟨mem_Icc_of_Ico hn, hs⟩).trans (le_max_right _ _)

theorem OMA.solution : type_of% @OMA.S_mo_98753_c2.main := by
  intro X _ _ _ P T L F y hp _ hL hc hper hlip hy hw
  let w := corrector P F y
  let D := fderiv ℝ w
  let q := fun p : ℝ × ℝ => D p (0, 1)
  have hd (p) : HasFDerivAt w (D p) p :=
    (hw.differentiable one_ne_zero p).hasFDerivAt
  have pw (s : ℝ) : Function.Periodic (fun t => w (t, s)) P := by
    let f := fun r => F r (y s) - meanField P F (y s)
    have cf : Continuous f := (hc _).sub continuous_const
    have pf : Function.Periodic f P := fun t => congrArg
      (fun x => x - meanField P F (y s)) (hper (y s) t)
    have hz : (∫ r in (0 : ℝ)..P, f r) = 0 := by
      unfold f
      rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const, sub_zero]
      simp [meanField, smul_smul, hp.ne']
    intro t
    change (∫ r in (0 : ℝ)..t + P, f r) = ∫ r in (0 : ℝ)..t, f r
    rw [pf.intervalIntegral_add_eq_add 0 t cf.intervalIntegrable, zero_add, hz, add_zero]
  have ds (t s : ℝ) : HasDerivAt (fun z => w (t, z)) (q (t, s)) s := by
    have a : HasDerivAt (fun z : ℝ => (t, z)) (0, 1) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    exact (hd (t, s)).comp_hasDerivAt s a
  have pq (s : ℝ) : Function.Periodic (fun t => q (t, s)) P := by
    intro t
    have a := ds (t + P) s
    rw [show (fun z => w (t + P, z)) = (fun z => w (t, z)) from funext fun z => pw z t] at a
    exact a.unique (ds t s)
  have fast (t s : ℝ) : D (t, s) (1, 0) = F t (y s) - meanField P F (y s) := by
    have a : HasDerivAt (fun z : ℝ => (z, s)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    have cf : Continuous (fun r => F r (y s) - meanField P F (y s)) :=
      (hc _).sub continuous_const
    have df := (hd (t, s)).comp_hasDerivAt_of_eq t a rfl
    exact df.unique
      (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
        (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt)
  obtain ⟨A, ha, ba⟩ := stripBound (T := T) hp w hw.continuous pw
  obtain ⟨B, hb, bb⟩ := stripBound (T := T) hp q
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const) pq
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  let R := B + (L : ℝ) * A
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R / L * Real.exp (L * T) + A, by positivity, ?_⟩
  intro ε he u hu hcu hdu
  let z := fun t : ℝ => y (ε * t)
  let v := fun t : ℝ => z t + ε • w (t, ε * t)
  let V := fun (t : ℝ) (x : X) => ε • F t x
  let dv := fun t => V t (z t) + ε • ε • q (t, ε * t)
  have slow (t : ℝ) (ht : t ∈ Icc 0 (T / ε)) : ε * t ∈ Icc 0 T :=
    ⟨mul_nonneg he.le ht.1, by rw [mul_comm]; exact (le_div_iff₀ he).mp ht.2⟩
  have derivV (t : ℝ) (ht : t ∈ Icc 0 (T / ε)) : HasDerivAt v (dv t) t := by
    have a : HasDerivAt (fun r : ℝ => ε * r) ε t := by
      simpa using (hasDerivAt_id' t).const_mul ε
    have b : HasDerivAt (fun r : ℝ => (r, ε * r)) (1, ε) t :=
      (hasDerivAt_id t).prodMk a
    have d := ((hy _ (slow t ht)).scomp t a).add
      (((hd (t, ε * t)).comp_hasDerivAt t b).const_smul ε)
    have eq : ((1, ε) : ℝ × ℝ) = (1, 0) + ε • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [eq, map_add, map_smul, fast, smul_add, smul_sub, ← add_assoc,
      add_sub_cancel] at d
    exact d
  let K : NNReal := ⟨ε * L, by positivity⟩
  have hk : (K : ℝ) = ε * L := rfl
  have lip (t : ℝ) : LipschitzWith K (V t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold V
    rw [dist_smul₀, Real.norm_of_nonneg he.le, hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hlip t).dist_le_mul x y) he.le
  have small (t : ℝ) (ht : t ∈ Icc 0 (T / ε)) : dist (v t) (z t) ≤ ε * A := by
    rw [dist_eq_norm, show v t = z t + ε • w (t, ε * t) from rfl,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left (ba _ _ (slow t ht)) he.le
  have residual (t : ℝ) (ht : t ∈ Ico 0 (T / ε)) :
      dist (dv t) (V t (v t)) ≤ ε ^ 2 * R := by
    have hm := mem_Icc_of_Ico ht
    calc
      _ ≤ dist (dv t) (V t (z t)) + dist (V t (z t)) (V t (v t)) := dist_triangle _ _ _
      _ ≤ ε * (ε * B) + (K : ℝ) * (ε * A) := by
        apply add_le_add
        · unfold dv
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
            Real.norm_of_nonneg he.le]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bb _ _ (slow t hm)) he.le) he.le
        · rw [dist_comm]
          exact (lip t).dist_le_mul_of_le (small t hm)
      _ = _ := by rw [hk]; unfold R; ring
  have init : dist (u 0) (v 0) ≤ 0 := by
    simp [hu, v, z, w, corrector]
  intro t ht
  have est := dist_le_of_approx_trajectories_ODE
    (f' := fun r => V r (u r)) (g := v) (εf := 0) lip hcu hdu
    (fun _ _ => le_of_eq (dist_self _))
    (fun r h => (derivV r h).continuousAt.continuousWithinAt)
    (fun r h => (derivV r (mem_Icc_of_Ico h)).hasDerivWithinAt)
    residual init t ht
  have hkt : ε * (L : ℝ) * t ≤ L * T := by
    rw [show ε * (L : ℝ) * t = L * (ε * t) by ring]
    exact mul_le_mul_of_nonneg_left (slow t ht).2 hl.le
  simp only [hk, gronwallBound_of_K_ne_0 (mul_pos he hl).ne', sub_zero,
    zero_mul, zero_add] at est
  rw [← dist_eq_norm]
  calc
    dist (u t) (z t) ≤ dist (u t) (v t) + dist (v t) (z t) := dist_triangle _ _ _
    _ ≤ ε ^ 2 * R / (ε * L) * Real.exp (L * T) + ε * A := by
      refine add_le_add (est.trans ?_) (small t ht)
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr hkt)) (by positivity)
    _ = _ := by field_simp
