import OMAStatements.S_arxiv_2404_00479_c2
import Mathlib

/-!
Proof of arxiv-2404.00479-c2. Source of the problem: M. Bonforte and A. Salort, https://arxiv.org/abs/2404.00479
(the conjecture on the optimal order of spatial regularity). The example and the argument below are our own.

Idea. Choose the kernel so that the operator is a mean field operator: constant on the differences of points of a
bounded Ω, or with integer translates summing to one on the whole space with periodic data. Then u(x,t) = v(u₀(x),t)
for a scalar flow v. If u₀ vanishes on a set of positive measure m and crosses zero linearly at x₀, the differences
d(z,t) = v(z,t) - v(0,t) satisfy d' = -b(t) d - c(z,t) with c of exact order m |d|^(p-2) d, hence
d(z,t) = a z (1 - C z^(p-2) + ...) with C > 0, which is incompatible with C^{1,α} for α > p-2.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
open OMA.S_arxiv_2404_00479_c2


lemma ode_global {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (G : X → X) (K L : ℝ≥0) (hK : LipschitzWith K G) (hL : ∀ x, ‖G x‖ ≤ L) (x0 : X) :
    ∃ c : ℝ → X, c 0 = x0 ∧ ∀ t, HasDerivAt c (G (c t)) t := by
  have h1 : ∀ n : ℕ, ∃ α : ℝ → X, α 0 = x0 ∧
      ∀ t ∈ Ioo (-((n:ℝ) + 1)) ((n:ℝ) + 1), HasDerivAt α (G (α t)) t := by
    intro n
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    have h0 : (0:ℝ) ∈ Icc (-((n:ℝ) + 1)) ((n:ℝ) + 1) := ⟨by linarith, by linarith⟩
    have hp : IsPicardLindelof (fun _ : ℝ => G) (⟨0, h0⟩ : Icc (-((n:ℝ) + 1)) ((n:ℝ) + 1)) x0
        (L * ((n:ℝ≥0) + 1)) 0 L K :=
      { lipschitzOnWith := fun t _ => hK.lipschitzOnWith
        continuousOn := fun x _ => continuousOn_const
        norm_le := fun t _ x _ => hL x
        mul_max_le := by simp }
    obtain ⟨α, hα0, hα⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using h1
  have huniq : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Ioo (-((m:ℝ) + 1)) ((m:ℝ) + 1), α m t = α n t := by
    intro m n hmn t ht
    have hm : (0:ℝ) ≤ m := m.cast_nonneg
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => G) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun t _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun s hs => ⟨hα m s hs, mem_univ _⟩)
      (fun s hs => ⟨hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩)
      (by rw [hα0, hα0]) ht
  have hmem : ∀ (s : ℝ) (n : ℕ), |s| ≤ n → s ∈ Ioo (-((n:ℝ) + 1)) ((n:ℝ) + 1) := by
    intro s n hs
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [hα0], fun t => ?_⟩
  have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α (⌈|t|⌉₊ + 1) := by
    have : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 := continuous_abs.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [this] with s hs
    apply huniq _ _ _ s (hmem s _ (Nat.le_ceil _))
    apply Nat.ceil_le.2
    push_cast
    linarith [Nat.le_ceil |t|]
  have h2 := hα (⌈|t|⌉₊ + 1) t (hmem t _ (by push_cast; linarith [Nat.le_ceil |t|]))
  have h3 := h2.congr_of_eventuallyEq hev
  have h4 := hev.self_of_nhds
  rw [← h4] at h3
  exact h3

lemma ode_ineq {D D' : ℝ → ℝ} {C : ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt D (D' t) t)
    (h1 : ∀ t, 0 ≤ t → |D' t| ≤ C * |D t|) (h2 : ∀ t, 0 ≤ t → 0 ≤ D t → D' t ≤ 0) (h0 : 0 < D 0) :
    ∀ t, 0 ≤ t → D 0 * Real.exp (-(C * t)) ≤ D t ∧ D t ≤ D 0 := by
  have hcont : ContinuousOn D (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hE : ∀ (k : ℝ) t, HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
    intro k t
    have := ((hasDerivAt_id t).const_mul k).exp
    simpa [mul_comm] using this
  have hpos : ∀ t, 0 ≤ t → 0 < D t := by
    have hmono : MonotoneOn (fun t => D t ^ 2 * Real.exp (2 * C * t)) (Ici 0) := by
      have hder : ∀ t, 0 ≤ t → HasDerivAt (fun t => D t ^ 2 * Real.exp (2 * C * t))
          ((2 * D t * D' t + 2 * C * D t ^ 2) * Real.exp (2 * C * t)) t := by
        intro t ht
        refine (((hd t ht).pow 2).mul (hE (2 * C) t)).congr_deriv ?_
        simp; ring
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      · intro t ht
        rw [interior_Ici] at ht
        exact (hder t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hder t (le_of_lt ht)).deriv]
        have h3 := h1 t (le_of_lt ht)
        have h4 : -(D t * D' t) ≤ C * D t ^ 2 := by
          calc -(D t * D' t) ≤ |D t * D' t| := neg_le_abs _
            _ = |D' t| * |D t| := by rw [abs_mul, mul_comm]
            _ ≤ C * |D t| * |D t| := by gcongr
            _ = C * D t ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
        have := Real.exp_pos (2 * C * t)
        apply mul_nonneg _ this.le
        nlinarith
    have hne : ∀ t, 0 ≤ t → D t ≠ 0 := by
      intro t ht h
      have := hmono (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) ht ht
      simp [h] at this
      nlinarith [pow_pos h0 2]
    intro t ht
    by_contra hcon
    push Not at hcon
    have := intermediate_value_Icc' ht (hcont.mono Icc_subset_Ici_self) ⟨hcon, h0.le⟩
    obtain ⟨s, hs, hs0⟩ := this
    exact hne s hs.1 hs0
  intro t ht
  constructor
  · have hmono : MonotoneOn (fun t => D t * Real.exp (C * t)) (Ici 0) := by
      have hder : ∀ t, 0 ≤ t → HasDerivAt (fun t => D t * Real.exp (C * t))
          ((D' t + C * D t) * Real.exp (C * t)) t := by
        intro t ht
        refine ((hd t ht).mul (hE C t)).congr_deriv ?_
        ring
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      · intro t ht
        rw [interior_Ici] at ht
        exact (hder t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hder t (le_of_lt ht)).deriv]
        have h3 := h1 t (le_of_lt ht)
        rw [abs_of_pos (hpos t (le_of_lt ht))] at h3
        have := (abs_le.1 h3).1
        have h5 := Real.exp_pos (C * t)
        apply mul_nonneg _ h5.le
        linarith
    have := hmono (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) ht ht
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact this
  · have hanti : AntitoneOn D (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      · intro t ht
        rw [interior_Ici] at ht
        exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hd t (le_of_lt ht)).deriv]
        exact h2 t (le_of_lt ht) (hpos t (le_of_lt ht)).le
    exact hanti (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) ht ht

lemma flow_exists {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f0 : Y → ℝ) (hf0 : Measurable f0) (M : ℝ) (hM : 0 < M) (hfM : ∀ y, |f0 y| ≤ M)
    (κ : ℝ) (hκ : 0 ≤ κ) (ψ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L ψ) (B : ℝ) (hB : ∀ x, |ψ x| ≤ B) :
    ∃ v : ℝ → ℝ → ℝ, Continuous (Function.uncurry v) ∧ (∀ z ∈ Icc (-M) M, v z 0 = z) ∧
      ∀ z, ∀ t, HasDerivAt (v z) (κ * ∫ y, ψ (v (f0 y) t - v z t) ∂μ) t := by
  classical
  have hMM : -M ≤ M := by linarith
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let Z := Icc (-M) M
  let q : Y → Z := fun y => ⟨f0 y, abs_le.1 (hfM y)⟩
  have hq : Measurable q := hf0.subtype_mk
  have hint : ∀ (w : C(Z, ℝ)) (r : ℝ), Integrable (fun y => ψ (w (q y) - r)) μ := by
    intro w r
    refine Integrable.of_bound (C := B) ?_ (Eventually.of_forall fun y => ?_)
    · exact (hL.continuous.measurable.comp ((w.continuous.measurable.comp hq).sub_const r)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hB _
  have hLip : ∀ (w w' : C(Z, ℝ)) (r r' : ℝ) (D : ℝ), (∀ z, |w z - w' z| ≤ D) → |r - r'| ≤ D →
      |κ * ∫ y, ψ (w (q y) - r) ∂μ - κ * ∫ y, ψ (w' (q y) - r') ∂μ| ≤ κ * (L * (2 * D) * μ.real univ) := by
    intro w w' r r' D hD hr
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ, ← integral_sub (hint _ _) (hint _ _)]
    apply mul_le_mul_of_nonneg_left _ hκ
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)
    have h1 := hL.dist_le_mul (w (q y) - r) (w' (q y) - r')
    rw [Real.dist_eq, Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    have h2 : w (q y) - r - (w' (q y) - r') = (w (q y) - w' (q y)) - (r - r') := by ring
    rw [h2]
    calc _ ≤ |w (q y) - w' (q y)| + |r - r'| := abs_sub _ _
      _ ≤ 2 * D := by linarith [hD (q y)]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K:ℝ) = κ * (L * 2 * μ.real univ) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : ℝ≥0, (K:ℝ) = κ * (B * μ.real univ) := ⟨⟨_, by positivity⟩, rfl⟩
  let G : C(Z, ℝ) → C(Z, ℝ) := fun w =>
    ⟨fun z => κ * ∫ y, ψ (w (q y) - w z) ∂μ, by
      have : Continuous (fun r : ℝ => κ * ∫ y, ψ (w (q y) - r) ∂μ) := by
        refine (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
        intro r r'
        have := hLip w w r r' |r - r'| (by simp) le_rfl
        rw [Real.dist_eq, Real.dist_eq]
        refine this.trans (le_of_eq ?_)
        rw [hK]; ring
      exact this.comp w.continuous⟩
  have hG : ∀ w z, G w z = κ * ∫ y, ψ (w (q y) - w z) ∂μ := fun _ _ => rfl
  have hGL : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro z
    rw [Real.dist_eq, hG, hG]
    have hz : ∀ z, |w z - w' z| ≤ dist w w' := fun z => by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist z
    refine (hLip w w' (w z) (w' z) (dist w w') hz (hz z)).trans (le_of_eq ?_)
    rw [hK]; ring
  have hGb : ∀ w, ‖G w‖ ≤ K2 := by
    intro w
    rw [ContinuousMap.norm_le _ (NNReal.coe_nonneg _)]
    intro z
    rw [hG, norm_mul, Real.norm_eq_abs κ, abs_of_nonneg hκ, hK2]
    apply mul_le_mul_of_nonneg_left _ hκ
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => hB _)
  obtain ⟨c, hc0, hc⟩ := ode_global G _ _ hGL hGb (⟨fun z => (z:ℝ), continuous_subtype_val⟩ : C(Z, ℝ))
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  refine ⟨fun z t => c t (projIcc (-M) M hMM z), ?_, ?_, ?_⟩
  · have h1 : Continuous (fun p : ℝ × ℝ => (c p.2, projIcc (-M) M hMM p.1)) :=
      (hcc.comp continuous_snd).prodMk (continuous_projIcc.comp continuous_fst)
    exact (ContinuousEval.continuous_eval (F := C(Z, ℝ)) (X := Z) (Y := ℝ)).comp h1
  · intro z hz
    simp only [hc0, projIcc_of_mem hMM hz]; rfl
  · intro z t
    have h1 := ((ContinuousMap.evalCLM ℝ (projIcc (-M) M hMM z) : C(Z, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hc t))
    have h2 : ∀ y, projIcc (-M) M hMM (f0 y) = q y := fun y => projIcc_of_mem hMM (abs_le.1 (hfM y))
    simp only [h2]
    exact h1

/-- ordering and bounds -/
lemma flow_bounds {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f0 : Y → ℝ) (hf0 : Measurable f0) (M : ℝ) (hM : 0 < M) (hfM : ∀ y, |f0 y| ≤ M)
    (κ : ℝ) (hκ : 0 ≤ κ) (ψ : ℝ → ℝ) (hmono : Monotone ψ) (hψ0 : ψ 0 = 0)
    (L : ℝ≥0) (hL : LipschitzWith L ψ) (B : ℝ) (hB : ∀ x, |ψ x| ≤ B)
    (v : ℝ → ℝ → ℝ) (hv : Continuous (Function.uncurry v)) (hv0 : ∀ z ∈ Icc (-M) M, v z 0 = z)
    (hvd : ∀ z, ∀ t, HasDerivAt (v z) (κ * ∫ y, ψ (v (f0 y) t - v z t) ∂μ) t) :
    (∀ z1 ∈ Icc (-M) M, ∀ z2 ∈ Icc (-M) M, z1 < z2 → ∀ t, 0 ≤ t →
      (z2 - z1) * Real.exp (-((κ * (L * μ.real univ)) * t)) ≤ v z2 t - v z1 t ∧ v z2 t - v z1 t ≤ z2 - z1) ∧
    (∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t → |v z t| ≤ M) := by
  have hint : ∀ t r, Integrable (fun y => ψ (v (f0 y) t - r)) μ := by
    intro t r
    refine Integrable.of_bound (C := B) ?_ (Eventually.of_forall fun y => ?_)
    · have : Continuous (fun z => v z t) := hv.comp (continuous_id.prodMk continuous_const)
      exact (hL.continuous.measurable.comp ((this.measurable.comp hf0).sub_const r)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hB _
  have main : ∀ z1 ∈ Icc (-M) M, ∀ z2 ∈ Icc (-M) M, z1 < z2 → ∀ t, 0 ≤ t →
      (z2 - z1) * Real.exp (-((κ * (L * μ.real univ)) * t)) ≤ v z2 t - v z1 t ∧ v z2 t - v z1 t ≤ z2 - z1 := by
    intro z1 h1 z2 h2 h12 t ht
    have := ode_ineq (D := fun t => v z2 t - v z1 t)
      (D' := fun t => κ * ∫ y, ψ (v (f0 y) t - v z2 t) ∂μ - κ * ∫ y, ψ (v (f0 y) t - v z1 t) ∂μ)
      (C := κ * (L * μ.real univ)) (fun t _ => (hvd z2 t).sub (hvd z1 t)) ?_ ?_ ?_ t ht
    · simpa only [hv0 _ h1, hv0 _ h2] using this
    · intro t _
      rw [← mul_sub, abs_mul, abs_of_nonneg hκ, ← integral_sub (hint _ _) (hint _ _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hκ
      rw [← Real.norm_eq_abs, mul_right_comm]
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)
      have h1 := hL.dist_le_mul (v (f0 y) t - v z2 t) (v (f0 y) t - v z1 t)
      rw [Real.dist_eq, Real.dist_eq] at h1
      rw [Real.norm_eq_abs]
      refine h1.trans (le_of_eq ?_)
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    · intro t _ h
      rw [← mul_sub, ← integral_sub (hint _ _) (hint _ _)]
      apply mul_nonpos_of_nonneg_of_nonpos hκ
      apply integral_nonpos
      intro y
      have : ψ (v (f0 y) t - v z2 t) ≤ ψ (v (f0 y) t - v z1 t) := hmono (by linarith)
      simpa using this
    · rw [hv0 _ h1, hv0 _ h2]; linarith
  refine ⟨main, ?_⟩
  have hMm : M ∈ Icc (-M) M := ⟨by linarith, le_rfl⟩
  have hMm' : -M ∈ Icc (-M) M := ⟨le_rfl, by linarith⟩
  have hle : ∀ z1 ∈ Icc (-M) M, ∀ z2 ∈ Icc (-M) M, z1 ≤ z2 → ∀ t, 0 ≤ t → v z1 t ≤ v z2 t := by
    intro z1 h1 z2 h2 h12 t ht
    rcases h12.eq_or_lt with rfl | h
    · exact le_rfl
    · have := (main z1 h1 z2 h2 h t ht).1
      have h3 : 0 < (z2 - z1) * Real.exp (-((κ * (L * μ.real univ)) * t)) :=
        mul_pos (by linarith) (Real.exp_pos _)
      linarith
  have hup : AntitoneOn (v M) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hvd M t).continuousAt.continuousWithinAt)
      (fun t _ => (hvd M t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hvd M t).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos hκ
    apply integral_nonpos
    intro y
    have h1 := hle (f0 y) (abs_le.1 (hfM y)) M hMm (abs_le.1 (hfM y)).2 t (le_of_lt ht)
    have : ψ (v (f0 y) t - v M t) ≤ ψ 0 := hmono (by linarith)
    simpa [hψ0] using this
  have hdn : MonotoneOn (v (-M)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hvd (-M) t).continuousAt.continuousWithinAt)
      (fun t _ => (hvd (-M) t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hvd (-M) t).deriv]
    apply mul_nonneg hκ
    apply integral_nonneg
    intro y
    have h1 := hle (-M) hMm' (f0 y) (abs_le.1 (hfM y)) (abs_le.1 (hfM y)).1 t (le_of_lt ht)
    have : ψ 0 ≤ ψ (v (f0 y) t - v (-M) t) := hmono (by linarith)
    simpa [hψ0] using this
  intro z hz t ht
  have e1 := hup (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) ht ht
  have e2 := hdn (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) ht ht
  rw [hv0 _ hMm] at e1
  rw [hv0 _ hMm'] at e2
  rw [abs_le]
  exact ⟨e2.trans (hle _ hMm' _ hz hz.1 t ht), (hle _ hz _ hMm hz.2 t ht).trans e1⟩

lemma phi_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (fun r : ℝ => |r| ^ θ * r) ((θ + 1) * |x| ^ θ) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : HasDerivAt (fun r : ℝ => -((-r) ^ (θ + 1))) (-((-1) * (θ + 1) * (-x) ^ (θ + 1 - 1))) x :=
      ((hasDerivAt_id x).neg.rpow_const (Or.inl (by simpa using hx.ne))).neg
    have h2 : (fun r : ℝ => |r| ^ θ * r) =ᶠ[𝓝 x] (fun r : ℝ => -((-r) ^ (θ + 1))) := by
      filter_upwards [Iio_mem_nhds hx] with r hr
      have hr' : r < 0 := hr
      rw [abs_of_neg hr', Real.rpow_add_one (by linarith)]
      ring
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [abs_of_neg hx, add_sub_cancel_right]; ring
  · subst hx
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun t : ℝ => |t| ^ θ) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => |t| ^ θ) := continuous_abs.rpow_const (fun _ => Or.inr hθ.le)
      have h := this.tendsto 0
      simp only [abs_zero, Real.zero_rpow hθ.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    simp only [abs_zero, Real.zero_rpow hθ.ne', mul_zero]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp
    field_simp
  · have h1 : HasDerivAt (fun r : ℝ => r ^ (θ + 1)) (1 * (θ + 1) * x ^ (θ + 1 - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    have h2 : (fun r : ℝ => |r| ^ θ * r) =ᶠ[𝓝 x] (fun r : ℝ => r ^ (θ + 1)) := by
      filter_upwards [Ioi_mem_nhds hx] with r hr
      have hr' : 0 < r := hr
      rw [abs_of_pos hr', Real.rpow_add_one hr'.ne']
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [abs_of_pos hx, add_sub_cancel_right]; ring

lemma phi_mvt {θ : ℝ} (hθ : 0 < θ) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ξ, |ξ - a| ≤ d ∧ |a| ^ θ * a - |a - d| ^ θ * (a - d) = (θ + 1) * |ξ| ^ θ * d := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => |r| ^ θ * r)
    (fun x => (θ + 1) * |x| ^ θ) (show a - d < a by linarith)
    (fun x _ => (phi_hasDerivAt hθ x).continuousAt.continuousWithinAt)
    (fun x _ => phi_hasDerivAt hθ x)
  refine ⟨ξ, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  · rw [h, sub_sub_cancel, div_mul_cancel₀ _ hd.ne']

lemma abs_rpow_holder {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (x y : ℝ) :
    |x| ^ θ ≤ |y| ^ θ + |x - y| ^ θ := by
  have h1 : |x| ≤ |y| + |x - y| := by
    have := abs_add_le y (x - y); simpa using this
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 hθ.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hθ.le hθ1.le)

lemma phi_upper {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    |a| ^ θ * a - |a - d| ^ θ * (a - d) ≤ ((θ + 1) * |a| ^ θ + (θ + 1) * d ^ θ) * d := by
  obtain ⟨ξ, hξ, h⟩ := phi_mvt hθ a hd
  rw [h]
  have h1 := abs_rpow_holder hθ hθ1 ξ a
  have h2 := Real.rpow_le_rpow (abs_nonneg _) hξ hθ.le
  have : |ξ| ^ θ ≤ |a| ^ θ + d ^ θ := by linarith
  apply mul_le_mul_of_nonneg_right _ hd.le
  nlinarith

lemma phi_lower {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ((θ + 1) * |a| ^ θ - (θ + 1) * d ^ θ) * d ≤ |a| ^ θ * a - |a - d| ^ θ * (a - d) := by
  obtain ⟨ξ, hξ, h⟩ := phi_mvt hθ a hd
  rw [h]
  have h1 := abs_rpow_holder hθ hθ1 a ξ
  rw [abs_sub_comm] at hξ
  have h2 := Real.rpow_le_rpow (abs_nonneg _) hξ hθ.le
  have : |a| ^ θ ≤ |ξ| ^ θ + d ^ θ := by linarith
  apply mul_le_mul_of_nonneg_right _ hd.le
  nlinarith

lemma phi_lower_far {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (a : ℝ) {d N : ℝ} (hd : 0 < d) (hN : 0 < N)
    (ha : (N + 1) * d ≤ |a|) :
    ((θ + 1) * |a| ^ θ - (θ + 1) * N ^ (θ - 1) * d ^ θ) * d
      ≤ |a| ^ θ * a - |a - d| ^ θ * (a - d) := by
  obtain ⟨ξ, hξ, h⟩ := phi_mvt hθ a hd
  rw [h]
  have h1 : |a| ≤ |ξ| + d := by
    have := abs_sub_abs_le_abs_sub a ξ
    rw [abs_sub_comm] at hξ
    linarith
  have hNd : 0 < N * d := by positivity
  have hy : N * d ≤ |ξ| := by nlinarith
  have hy0 : 0 < |ξ| := by linarith
  have key : |a| ^ θ ≤ |ξ| ^ θ + N ^ (θ - 1) * d ^ θ := by
    have e1 : |a| ^ θ ≤ (|ξ| * (1 + d / |ξ|)) ^ θ := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ hθ.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hy0.ne']; exact h1
    have hq : 0 ≤ d / |ξ| := by positivity
    rw [Real.mul_rpow hy0.le (by linarith)] at e1
    have e2 : (1 + d / |ξ|) ^ θ ≤ 1 + θ * (d / |ξ|) :=
      rpow_one_add_le_one_add_mul_self (by linarith) hθ.le hθ1.le
    have e3 : |ξ| ^ θ * (1 + d / |ξ|) ^ θ ≤ |ξ| ^ θ * (1 + d / |ξ|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have e4 : |ξ| ^ θ * (1 + d / |ξ|) = |ξ| ^ θ + |ξ| ^ (θ - 1) * d := by
      rw [Real.rpow_sub_one hy0.ne']; field_simp
    have e5 : |ξ| ^ (θ - 1) ≤ (N * d) ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos hNd hy (by linarith)
    have e6 : (N * d) ^ (θ - 1) * d = N ^ (θ - 1) * d ^ θ := by
      rw [Real.mul_rpow hN.le hd.le, Real.rpow_sub_one hd.ne']; field_simp
    nlinarith
  apply mul_le_mul_of_nonneg_right _ hd.le
  nlinarith

lemma final_contra {θ α a c1 C δ : ℝ} (hαθ : θ < α) (hθ : 0 < θ) (ha : 0 < a) (hc : 0 < c1) (hδ : 0 < δ)
    (h : ∀ z, 0 < z → z < δ → a - C * z ^ α ≤ a * Real.exp (-(c1 * z ^ θ))) : False := by
  have key : ∀ z, 0 < z → z < min δ 1 → a * c1 ≤ |C| * (1 + c1) * z ^ (α - θ) := by
    intro z hz hz1
    have h1 := h z hz (lt_of_lt_of_le hz1 (min_le_left _ _))
    have hz2 : z ≤ 1 := (lt_of_lt_of_le hz1 (min_le_right _ _)).le
    have hzθ : 0 < z ^ θ := Real.rpow_pos_of_pos hz _
    have hzθ1 : z ^ θ ≤ 1 := Real.rpow_le_one hz.le hz2 hθ.le
    have hzα : 0 < z ^ α := Real.rpow_pos_of_pos hz _
    have hx : 0 < c1 * z ^ θ := by positivity
    have h2 : Real.exp (-(c1 * z ^ θ)) * (1 + c1 * z ^ θ) ≤ 1 := by
      have := Real.add_one_le_exp (c1 * z ^ θ)
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    have h3 : (a - C * z ^ α) * (1 + c1 * z ^ θ) ≤ a := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + c1 * z ^ θ by linarith)
      nlinarith
    have h4 : a * c1 * z ^ θ ≤ |C| * z ^ α * (1 + c1 * z ^ θ) := by
      have : C * z ^ α * (1 + c1 * z ^ θ) ≤ |C| * z ^ α * (1 + c1 * z ^ θ) := by
        gcongr; exact le_abs_self C
      nlinarith
    have h5 : |C| * z ^ α * (1 + c1 * z ^ θ) ≤ |C| * z ^ α * (1 + c1) := by
      gcongr; nlinarith
    have h6 : z ^ α = z ^ (α - θ) * z ^ θ := by rw [← Real.rpow_add hz]; ring_nf
    rw [h6] at h4 h5
    have h7 : a * c1 * z ^ θ ≤ (|C| * (1 + c1) * z ^ (α - θ)) * z ^ θ := by rw [h6] at *; linarith
    exact le_of_mul_le_mul_right h7 hzθ
  have hlim : Tendsto (fun z : ℝ => |C| * (1 + c1) * z ^ (α - θ)) (𝓝[>] 0) (𝓝 0) := by
    have hc' : ContinuousAt (fun z : ℝ => |C| * (1 + c1) * z ^ (α - θ)) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).const_mul _
    have := hc'.tendsto
    simp only [Real.zero_rpow (show α - θ ≠ 0 by linarith), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hge : a * c1 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min δ 1 by positivity)] with z hz
    exact key z hz.1 hz.2
  nlinarith [mul_pos ha hc]

lemma E_int {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (a : Y → ℝ) (ha : Measurable a) (A : ℝ) (hA : ∀ y, |a y| ≤ A) :
    Integrable (fun y => |a y| ^ θ * a y) μ ∧ Integrable (fun y => |a y| ^ θ) μ := by
  have h1 : ∀ y, |a y| ^ θ ≤ A ^ θ := fun y => Real.rpow_le_rpow (abs_nonneg _) (hA y) hθ.le
  have hc : Continuous (fun t : ℝ => |t| ^ θ) := continuous_abs.rpow_const (fun _ => Or.inr hθ.le)
  constructor
  · refine Integrable.of_bound (C := A ^ θ * A) ((hc.measurable.comp ha).mul ha).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul (h1 y) (hA y) (abs_nonneg _) ((Real.rpow_nonneg (abs_nonneg _) _).trans (h1 y))
  · refine Integrable.of_bound (C := A ^ θ) (hc.measurable.comp ha).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact h1 y

lemma E_upper {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (a : Y → ℝ) (ha : Measurable a) (A : ℝ) (hA : ∀ y, |a y| ≤ A) {d : ℝ} (hd : 0 < d) :
    ∫ y, (|a y| ^ θ * a y - |a y - d| ^ θ * (a y - d)) ∂μ ≤
      ((θ + 1) * ∫ y, |a y| ^ θ ∂μ + (θ + 1) * μ.real univ * d ^ θ) * d := by
  have h1 := E_int μ hθ a ha A hA
  have h2 := E_int μ hθ (fun y => a y - d) (ha.sub_const d) (A + d)
    (fun y => (abs_sub _ _).trans (by rw [abs_of_pos hd]; linarith [hA y]))
  have h3 : ∫ y, (|a y| ^ θ * a y - |a y - d| ^ θ * (a y - d)) ∂μ ≤
      ∫ y, ((θ + 1) * |a y| ^ θ + (θ + 1) * d ^ θ) * d ∂μ :=
    integral_mono (h1.1.sub h2.1) (((h1.2.const_mul _).add (integrable_const _)).mul_const _)
      (fun y => phi_upper hθ hθ1 (a y) hd)
  refine h3.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_add (h1.2.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul]
  ring

lemma E_lower {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (a : Y → ℝ) (ha : Measurable a) (A : ℝ) (hA : ∀ y, |a y| ≤ A) {d : ℝ} (hd : 0 < d)
    (P S : Set Y) (hP : MeasurableSet P) (hS : MeasurableSet S) (N m : ℝ) (hN : 0 < N)
    (hPa : ∀ y ∈ P, a y = 0) (hPm : m ≤ μ.real P) (hSm : (θ + 1) * μ.real S ≤ m / 4)
    (hNm : (θ + 1) * N ^ (θ - 1) * μ.real univ ≤ m / 4)
    (hfar : ∀ y, y ∉ P → y ∉ S → (N + 1) * d ≤ |a y|) :
    ((θ + 1) * ∫ y, |a y| ^ θ ∂μ + m / 2 * d ^ θ) * d ≤
    ∫ y, (|a y| ^ θ * a y - |a y - d| ^ θ * (a y - d)) ∂μ := by
  have h1 := E_int μ hθ a ha A hA
  have h2 := E_int μ hθ (fun y => a y - d) (ha.sub_const d) (A + d)
    (fun y => (abs_sub _ _).trans (by rw [abs_of_pos hd]; linarith [hA y]))
  have hdθ : 0 < d ^ θ := Real.rpow_pos_of_pos hd _
  have hε : 0 < (θ + 1) * N ^ (θ - 1) := by positivity
  have iP : Integrable (P.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hP
  have iS : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hS
  have i3 : Integrable (fun y => (θ + 1) * |a y| ^ θ) μ := h1.2.const_mul _
  have i5 : Integrable (fun y => P.indicator (fun _ => (1:ℝ)) y - (θ + 1) * S.indicator (fun _ => (1:ℝ)) y) μ :=
    iP.sub (iS.const_mul _)
  have i4 : Integrable (fun y => (P.indicator (fun _ => (1:ℝ)) y - (θ + 1) * S.indicator (fun _ => (1:ℝ)) y
        - (θ + 1) * N ^ (θ - 1)) * d ^ θ) μ :=
    ((iP.sub (iS.const_mul _)).sub (integrable_const _)).mul_const _
  have h3 : ∫ y, ((θ + 1) * |a y| ^ θ + (P.indicator (fun _ => (1:ℝ)) y - (θ + 1) * S.indicator (fun _ => (1:ℝ)) y
        - (θ + 1) * N ^ (θ - 1)) * d ^ θ) * d ∂μ ≤
      ∫ y, (|a y| ^ θ * a y - |a y - d| ^ θ * (a y - d)) ∂μ := by
    refine integral_mono ((i3.add i4).mul_const _) (h1.1.sub h2.1) (fun y => ?_)
    have hS0 : 0 ≤ S.indicator (fun _ => (1:ℝ)) y := indicator_nonneg (fun _ _ => zero_le_one) y
    by_cases hyP : y ∈ P
    · simp only [hPa y hyP, indicator_of_mem hyP, abs_zero, Real.zero_rpow hθ.ne', zero_mul, mul_zero,
        zero_sub, abs_neg, abs_of_pos hd, zero_add]
      have : (1 - (θ + 1) * S.indicator (fun _ => (1:ℝ)) y - (θ + 1) * N ^ (θ - 1)) * d ^ θ ≤ 1 * d ^ θ := by
        apply mul_le_mul_of_nonneg_right _ hdθ.le
        have : 0 ≤ (θ + 1) * S.indicator (fun _ => (1:ℝ)) y := by positivity
        linarith
      nlinarith
    · by_cases hyS : y ∈ S
      · refine le_trans ?_ (phi_lower hθ hθ1 (a y) hd)
        simp only [indicator_of_notMem hyP, indicator_of_mem hyS]
        apply mul_le_mul_of_nonneg_right _ hd.le
        nlinarith
      · refine le_trans ?_ (phi_lower_far hθ hθ1 (a y) hd hN (hfar y hyP hyS))
        simp only [indicator_of_notMem hyP, indicator_of_notMem hyS]
        apply mul_le_mul_of_nonneg_right _ hd.le
        nlinarith
  refine le_trans ?_ h3
  rw [integral_mul_const, integral_add i3 i4, integral_const_mul, integral_mul_const,
    integral_sub i5 (integrable_const _), integral_sub iP (iS.const_mul _),
    integral_const_mul, integral_indicator_const _ hP, integral_indicator_const _ hS,
    integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hd.le
  have : m / 2 * d ^ θ ≤ (μ.real P * 1 - (θ + 1) * (μ.real S * 1) - μ.real univ * ((θ + 1) * N ^ (θ - 1))) * d ^ θ := by
    apply mul_le_mul_of_nonneg_right _ hdθ.le
    linarith
  linarith

lemma small_meas {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f0 : Y → ℝ) (hf0 : Measurable f0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, μ.real {y | 0 < |f0 y| ∧ |f0 y| < δ} ≤ ε := by
  have hmeas : ∀ δ : ℝ, MeasurableSet {y | 0 < |f0 y| ∧ |f0 y| < δ} := fun δ =>
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf0)).inter
      (measurableSet_lt (continuous_abs.measurable.comp hf0) measurable_const)
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {y | 0 < |f0 y| ∧ |f0 y| < 1 / ((n:ℝ) + 1)})
    (fun n => (hmeas _).nullMeasurableSet)
    (fun m n hmn y hy => ⟨hy.1, hy.2.trans_le (by
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      apply one_div_le_one_div_of_le <;> [positivity; linarith])⟩)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ n : ℕ, {y | 0 < |f0 y| ∧ |f0 y| < 1 / ((n:ℝ) + 1)}) = ∅ := by
    ext y
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
    by_cases hy : 0 < |f0 y|
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, fun h => by linarith [h.2]⟩
    · exact ⟨0, fun h => hy h.1⟩
  rw [he, measure_empty] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h3 := (h2.eventually (gt_mem_nhds (show (ENNReal.toReal 0) < ε by simpa using hε))).exists
  obtain ⟨n, hn⟩ := h3
  exact ⟨1 / ((n:ℝ) + 1), by positivity, le_of_lt hn⟩

lemma key_irreg {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (f0 : Y → ℝ) (hf0 : Measurable f0) (M : ℝ) (hM : 0 < M) (hfM : ∀ y, |f0 y| ≤ M)
    (hm : 0 < μ.real {y | f0 y = 0}) (κ : ℝ) (hκ : 0 < κ)
    (v : ℝ → ℝ → ℝ) (hv : Continuous (Function.uncurry v)) (hv0 : ∀ z ∈ Icc (-M) M, v z 0 = z)
    (hvd : ∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t →
      HasDerivAt (v z) (κ * ∫ y, |v (f0 y) t - v z t| ^ θ * (v (f0 y) t - v z t) ∂μ) t)
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hbd : ∀ z1 ∈ Icc (-M) M, ∀ z2 ∈ Icc (-M) M, z1 < z2 → ∀ t, 0 ≤ t →
      (z2 - z1) * Real.exp (-(C0 * t)) ≤ v z2 t - v z1 t ∧ v z2 t - v z1 t ≤ z2 - z1)
    (hvM : ∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t → |v z t| ≤ M)
    (t : ℝ) (ht : 0 < t) (α : ℝ) (hα : θ < α) (a C δ0 : ℝ) (hδ0 : 0 < δ0)
    (hreg : ∀ h, 0 < h → h < δ0 → |v h t - v 0 t - a * h| ≤ C * h ^ (1 + α)) : False := by
  set m := μ.real {y | f0 y = 0} with hmdef
  have h0M : (0:ℝ) ∈ Icc (-M) M := ⟨by linarith, hM.le⟩
  have hfm : ∀ y, f0 y ∈ Icc (-M) M := fun y => abs_le.1 (hfM y)
  set c := Real.exp (-(C0 * t)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  -- choose N
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ (θ + 1) * N ^ (θ - 1) * μ.real univ ≤ m / 4 := by
    have h1 : Tendsto (fun N : ℝ => (θ + 1) * N ^ (-(1 - θ)) * μ.real univ) atTop
        (𝓝 ((θ + 1) * 0 * μ.real univ)) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at h1
    obtain ⟨N, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by positivity : 0 < m / 4))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨N, h3, ?_⟩
    rw [show θ - 1 = -(1 - θ) by ring]; exact h2.le
  obtain ⟨δ1, hδ1, hS⟩ := small_meas μ f0 hf0 (m / 4 / (θ + 1)) (by positivity)
  set P := {y | f0 y = 0} with hPdef
  set S := {y | 0 < |f0 y| ∧ |f0 y| < δ1} with hSdef
  have hPmeas : MeasurableSet P := hf0 (measurableSet_singleton 0)
  have hSmeas : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf0)).inter
      (measurableSet_lt (continuous_abs.measurable.comp hf0) measurable_const)
  have hS' : (θ + 1) * μ.real S ≤ m / 4 := by
    rw [le_div_iff₀ (by linarith)] at hS; linarith
  set δ := min (min δ0 M) (c * δ1 / (N + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hlow : ∀ s ∈ Icc 0 t, c ≤ Real.exp (-(C0 * s)) := by
    intro s hs
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hs.2 hC0
    linarith
  -- bounds for d
  have hdb : ∀ z, 0 < z → z ≤ M → ∀ s ∈ Icc 0 t, c * z ≤ v z s - v 0 s ∧ v z s - v 0 s ≤ z := by
    intro z hz hzM s hs
    have h1 := hbd 0 h0M z ⟨by linarith, hzM⟩ hz s hs.1
    rw [sub_zero] at h1
    refine ⟨le_trans ?_ h1.1, h1.2⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlow s hs) hz.le
  have habs : ∀ y, ∀ s ∈ Icc 0 t, c * |f0 y| ≤ |v (f0 y) s - v 0 s| := by
    intro y s hs
    rcases lt_trichotomy (f0 y) 0 with h | h | h
    · have h1 := (hbd (f0 y) (hfm y) 0 h0M h s hs.1).1
      rw [abs_of_neg h, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ h1
      rw [zero_sub, mul_comm]
      exact mul_le_mul_of_nonneg_left (hlow s hs) (by linarith)
    · simp [h]
    · rw [abs_of_pos h]
      exact (hdb _ h (hfm y).2 s hs).1.trans (le_abs_self _)
  have hameas : ∀ s, Measurable (fun y => v (f0 y) s - v 0 s) := by
    intro s
    have : Continuous (fun z => v z s) := hv.comp (continuous_id.prodMk continuous_const)
    exact (this.measurable.comp hf0).sub_const _
  have habd : ∀ s, 0 ≤ s → ∀ y, |v (f0 y) s - v 0 s| ≤ 2 * M := by
    intro s hs y
    refine (abs_sub _ _).trans ?_
    linarith [hvM _ (hfm y) s hs, hvM _ h0M s hs]
  -- derivative of d
  set I : ℝ → ℝ → ℝ := fun z s => ∫ y, (|v (f0 y) s - v 0 s| ^ θ * (v (f0 y) s - v 0 s)
      - |v (f0 y) s - v 0 s - (v z s - v 0 s)| ^ θ * (v (f0 y) s - v 0 s - (v z s - v 0 s))) ∂μ with hI
  have hder : ∀ z, 0 < z → z ≤ M → ∀ s ∈ Icc 0 t, HasDerivAt (fun s => v z s - v 0 s) (-(κ * I z s)) s := by
    intro z hz hzM s hs
    have hzM' : z ∈ Icc (-M) M := ⟨by linarith, hzM⟩
    refine ((hvd z hzM' s hs.1).sub (hvd 0 h0M s hs.1)).congr_deriv ?_
    have i1 := (E_int μ hθ (fun y => v (f0 y) s - v 0 s) (hameas s) (2 * M) (habd s hs.1)).1
    have i2 := (E_int μ hθ (fun y => v (f0 y) s - v 0 s - (v z s - v 0 s)) ((hameas s).sub_const _) (4 * M) 
      (fun y => by
        refine (abs_sub _ _).trans ?_
        have h3 := (abs_sub (v z s) (v 0 s))
        linarith [habd s hs.1 y, hvM _ hzM' s hs.1, hvM _ h0M s hs.1])).1
    have e1 : I z s = _ := integral_sub i1 i2
    rw [e1]
    simp only [sub_sub_sub_cancel_right]
    ring
  set b : ℝ → ℝ := fun s => (θ + 1) * ∫ y, |v (f0 y) s - v 0 s| ^ θ ∂μ with hb
  have hIup : ∀ z, 0 < z → z ≤ M → ∀ s ∈ Icc 0 t,
      I z s ≤ (b s + (θ + 1) * μ.real univ * (v z s - v 0 s) ^ θ) * (v z s - v 0 s) := by
    intro z hz hzM s hs
    have hd : 0 < v z s - v 0 s := lt_of_lt_of_le (by positivity) (hdb z hz hzM s hs).1
    exact E_upper μ hθ hθ1 _ (hameas s) (2 * M) (habd s hs.1) hd
  have hIlo : ∀ z, 0 < z → z < δ → ∀ s ∈ Icc 0 t,
      (b s + m / 2 * (v z s - v 0 s) ^ θ) * (v z s - v 0 s) ≤ I z s := by
    intro z hz hzδ s hs
    have hzM : z ≤ M := (hzδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hz2 : z ≤ c * δ1 / (N + 1) := (hzδ.trans_le (min_le_right _ _)).le
    have hd : 0 < v z s - v 0 s := lt_of_lt_of_le (by positivity) (hdb z hz hzM s hs).1
    refine E_lower μ hθ hθ1 _ (hameas s) (2 * M) (habd s hs.1) hd P S hPmeas hSmeas N m hN0 ?_ le_rfl hS' hN ?_
    · intro y hy
      have : f0 y = 0 := hy
      rw [this, sub_self]
    · intro y hyP hyS
      have h1 : 0 < |f0 y| := abs_pos.2 hyP
      have h2 : δ1 ≤ |f0 y| := by
        by_contra h
        exact hyS ⟨h1, not_le.1 h⟩
      rw [le_div_iff₀ (by linarith)] at hz2
      calc (N + 1) * (v z s - v 0 s) ≤ (N + 1) * z := by
            apply mul_le_mul_of_nonneg_left (hdb z hz hzM s hs).2 (by linarith)
        _ ≤ c * δ1 := by linarith
        _ ≤ c * |f0 y| := by gcongr
        _ ≤ _ := habs y s hs
  -- ratio inequality
  set c1 := κ * (m / 2) * c ^ θ with hc1
  set c2 := κ * ((θ + 1) * μ.real univ) with hc2
  have hc1pos : 0 < c1 := by positivity
  have hratio : ∀ z, 0 < z → z < δ → ∀ w, 0 < w → w < δ →
      (v z t - v 0 t) / z ≤ (v w t - v 0 t) / w * Real.exp (-(c1 * z ^ θ - c2 * w ^ θ) * t) := by
    intro z hz hzδ w hw hwδ
    have hzM : z ≤ M := (hzδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hwM : w ≤ M := (hwδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hpz : ∀ s ∈ Icc 0 t, 0 < v z s - v 0 s := fun s hs =>
      lt_of_lt_of_le (by positivity) (hdb z hz hzM s hs).1
    have hpw : ∀ s ∈ Icc 0 t, 0 < v w s - v 0 s := fun s hs =>
      lt_of_lt_of_le (by positivity) (hdb w hw hwM s hs).1
    have hH : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => Real.log (v z s - v 0 s) - Real.log (v w s - v 0 s))
        (-(κ * I z s) / (v z s - v 0 s) - -(κ * I w s) / (v w s - v 0 s)) s := fun s hs =>
      ((hder z hz hzM s hs).log (hpz s hs).ne').sub ((hder w hw hwM s hs).log (hpw s hs).ne')
    have hle := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t)
      (f := fun s => Real.log (v z s - v 0 s) - Real.log (v w s - v 0 s))
      (fun s hs => (hH s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hH s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (C := -(c1 * z ^ θ - c2 * w ^ θ)) (by
        intro s hs
        have hs' := interior_subset hs
        rw [(hH s hs').deriv]
        have p1 := hpz s hs'
        have p2 := hpw s hs'
        have q1 : b s + m / 2 * (v z s - v 0 s) ^ θ ≤ I z s / (v z s - v 0 s) := by
          rw [le_div_iff₀ p1]; exact hIlo z hz hzδ s hs'
        have q2 : I w s / (v w s - v 0 s) ≤ b s + (θ + 1) * μ.real univ * (v w s - v 0 s) ^ θ := by
          rw [div_le_iff₀ p2]; exact hIup w hw hwM s hs'
        have q3 : c ^ θ * z ^ θ ≤ (v z s - v 0 s) ^ θ := by
          rw [← Real.mul_rpow hc0.le hz.le]
          exact Real.rpow_le_rpow (by positivity) (hdb z hz hzM s hs').1 hθ.le
        have q4 : (v w s - v 0 s) ^ θ ≤ w ^ θ :=
          Real.rpow_le_rpow p2.le (hdb w hw hwM s hs').2 hθ.le
        have q5 : m / 2 * (c ^ θ * z ^ θ) ≤ m / 2 * (v z s - v 0 s) ^ θ := by gcongr
        have q6 : (θ + 1) * μ.real univ * (v w s - v 0 s) ^ θ ≤ (θ + 1) * μ.real univ * w ^ θ := by gcongr
        have q7 : I w s / (v w s - v 0 s) - I z s / (v z s - v 0 s) ≤
            (θ + 1) * μ.real univ * w ^ θ - m / 2 * (c ^ θ * z ^ θ) := by linarith
        have q8 := mul_le_mul_of_nonneg_left q7 hκ.le
        have q9 : -(κ * I z s) / (v z s - v 0 s) - -(κ * I w s) / (v w s - v 0 s) =
          κ * (I w s / (v w s - v 0 s) - I z s / (v z s - v 0 s)) := by ring
        rw [q9]
        refine q8.trans (le_of_eq ?_)
        rw [hc1, hc2]; ring)
      0 ⟨le_rfl, ht.le⟩ t ⟨ht.le, le_rfl⟩ ht.le
    have tt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
    rw [hv0 z ⟨by linarith, hzM⟩, hv0 w ⟨by linarith, hwM⟩, hv0 0 h0M, sub_zero, sub_zero, sub_zero] at hle
    have g1 := hpz t tt
    have g2 := hpw t tt
    have h5 : Real.log ((v z t - v 0 t) / z) ≤
        Real.log ((v w t - v 0 t) / w * Real.exp (-(c1 * z ^ θ - c2 * w ^ θ) * t)) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_div g1.ne' hz.ne',
        Real.log_div g2.ne' hw.ne']
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 h5
  -- the limit
  have hα0 : 0 < α := hθ.trans hα
  have hq : ∀ h, 0 < h → h < δ0 → |(v h t - v 0 t) / h - a| ≤ C * h ^ α := by
    intro h hh hhδ
    have h1 := hreg h hh hhδ
    have h2 : (v h t - v 0 t) / h - a = (v h t - v 0 t - a * h) / h := by field_simp
    rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    rw [Real.rpow_add hh, Real.rpow_one] at h1
    linarith
  have hpow0 : ∀ β : ℝ, 0 < β → Tendsto (fun z : ℝ => z ^ β) (𝓝[>] 0) (𝓝 0) := by
    intro β hβ
    have := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto
    rw [Real.zero_rpow hβ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h => (v h t - v 0 t) / h) (𝓝[>] 0) (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (hpow0 α hα0).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [Ioo_mem_nhdsGT hδ0] with h hh
    exact hq h hh.1 hh.2
  have hapos : 0 < a := by
    refine lt_of_lt_of_le hc0 (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT hM] with h hh
    rw [le_div_iff₀ hh.1]
    exact (hdb h hh.1 hh.2.le t ⟨ht.le, le_rfl⟩).1
  refine final_contra (θ := θ) (α := α) (a := a) (c1 := c1 * t) (C := C) (δ := δ) hα hθ hapos
    (by positivity) hδ ?_
  intro z hz hzδ
  have hz0 : z < δ0 := hzδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h1 := (abs_le.1 (hq z hz hz0)).1
  have h2 : (v z t - v 0 t) / z ≤ a * Real.exp (-(c1 * z ^ θ - c2 * 0) * t) := by
    refine ge_of_tendsto (hlim.mul ((Real.continuous_exp.tendsto _).comp
      ((((hpow0 θ hθ).const_mul c2).const_sub (c1 * z ^ θ)).neg.mul_const t))) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with w hw
    exact hratio z hz hzδ w hw.1 hw.2
  have h3 : -(c1 * z ^ θ - c2 * 0) * t = -(c1 * t * z ^ θ) := by ring
  rw [h3] at h2
  linarith

lemma phi_mono {θ : ℝ} (hθ : 0 < θ) : Monotone (fun r : ℝ => |r| ^ θ * r) := by
  apply monotone_of_deriv_nonneg (fun x => (phi_hasDerivAt hθ x).differentiableAt)
  intro x
  rw [(phi_hasDerivAt hθ x).deriv]
  positivity

lemma core {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (f0 : Y → ℝ) (hf0 : Measurable f0) (M : ℝ) (hM : 0 < M) (hfM : ∀ y, |f0 y| ≤ M)
    (hm : 0 < μ {y | f0 y = 0}) (κ : ℝ) (hκ : 0 < κ) :
    ∃ v : ℝ → ℝ → ℝ, Continuous (Function.uncurry v) ∧ (∀ z ∈ Icc (-M) M, v z 0 = z) ∧
      (∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t → |v z t| ≤ M) ∧
      (∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t →
        HasDerivAt (v z) (κ * ∫ y, |v (f0 y) t - v z t| ^ θ * (v (f0 y) t - v z t) ∂μ) t) ∧
      ∀ t, 0 < t → ∀ α, θ < α → ∀ a C δ0 : ℝ, 0 < δ0 →
        (∀ h, 0 < h → h < δ0 → |v h t - v 0 t - a * h| ≤ C * h ^ (1 + α)) → False := by
  set R := 2 * M with hR
  have hR0 : 0 < R := by positivity
  let cl : ℝ → ℝ := fun r => max (-R) (min R r)
  have hclmem : ∀ r, cl r ∈ Icc (-R) R := fun r =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclid : ∀ r, |r| ≤ R → cl r = r := by
    intro r hr
    rw [abs_le] at hr
    simp only [cl]
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hclmono : Monotone cl := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have hclL : LipschitzWith 1 cl := (LipschitzWith.id.const_min R).const_max (-R)
  let ψ : ℝ → ℝ := fun r => |cl r| ^ θ * cl r
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ≥0, (L:ℝ) = (θ + 1) * R ^ θ := ⟨⟨_, by positivity⟩, rfl⟩
  have hψL : LipschitzWith L ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => |r| ^ θ * r) (f' := fun x => (θ + 1) * |x| ^ θ) (C := L)
      (fun x _ => (phi_hasDerivAt hθ x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hLdef]
        have := Real.rpow_le_rpow (abs_nonneg x) (abs_le.2 hx) hθ.le
        gcongr) (hclmem y) (hclmem x)
    have h2 := hclL.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h2
    rw [dist_eq_norm]
    rw [dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  have hψB : ∀ x, |ψ x| ≤ R ^ θ * R := by
    intro x
    have h1 : |cl x| ≤ R := abs_le.2 (hclmem x)
    simp only [ψ]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h1 hθ.le) h1 (abs_nonneg _) (by positivity)
  have hψm : Monotone ψ := (phi_mono hθ).comp hclmono
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ]; rw [hclid 0 (by simpa using hR0.le)]; simp
  obtain ⟨v, hv, hv0, hvd⟩ := flow_exists μ f0 hf0 M hM hfM κ hκ.le ψ L hψL _ hψB
  obtain ⟨hb1, hb2⟩ := flow_bounds μ f0 hf0 M hM hfM κ hκ.le ψ hψm hψ0 L hψL _ hψB v hv hv0 hvd
  have hvd' : ∀ z ∈ Icc (-M) M, ∀ t, 0 ≤ t →
        HasDerivAt (v z) (κ * ∫ y, |v (f0 y) t - v z t| ^ θ * (v (f0 y) t - v z t) ∂μ) t := by
    intro z hz t ht
    refine (hvd z t).congr_deriv ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : |v (f0 y) t - v z t| ≤ R := by
      refine (abs_sub _ _).trans ?_
      have := hb2 _ (abs_le.1 (hfM y)) t ht
      have := hb2 _ hz t ht
      linarith
    simp only [ψ]
    rw [hclid _ this]
  refine ⟨v, hv, hv0, hb2, hvd', ?_⟩
  intro t ht α hα a C δ0 hδ0 hreg
  exact key_irreg μ hθ hθ1 f0 hf0 M hM hfM (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)) κ hκ v hv hv0 hvd'
    (κ * (L * μ.real univ)) (by positivity) hb1 hb2 t ht α hα a C δ0 hδ0 hreg

lemma holder_line {n : ℕ} {α : ℝ≥0} {f : Space n → ℝ} {U : Set (Space n)} (hU : IsOpen U) {x₀ e : Space n}
    (hx : x₀ ∈ U) (he : ‖e‖ = 1) (h : IsC1Holder α f U) :
    ∃ a C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ → |f (x₀ + h • e) - f x₀ - a * h| ≤ C * h ^ (1 + (α:ℝ)) := by
  obtain ⟨hd, C, hC⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx
  refine ⟨fderiv ℝ f x₀ e, C, δ, hδ, fun h hh hhδ => ?_⟩
  have hmem : ∀ s ∈ Icc 0 h, x₀ + s • e ∈ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    linarith [hs.2]
  have hder : ∀ s ∈ Icc 0 h, HasDerivAt (fun s : ℝ => f (x₀ + s • e) - fderiv ℝ f x₀ e * s)
      (fderiv ℝ f (x₀ + s • e) e - fderiv ℝ f x₀ e) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => x₀ + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x₀
    have h2 := ((hd _ (hmem s hs)).differentiableAt (hU.mem_nhds (hmem s hs))).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := (hasDerivAt_id s).const_mul (fderiv ℝ f x₀ e)
    rw [mul_one] at h3
    exact h2.sub h3
  have hb := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (x₀ + s • e) - fderiv ℝ f x₀ e * s)
    (f' := fun s => fderiv ℝ f (x₀ + s • e) e - fderiv ℝ f x₀ e) (C := C * h ^ (α:ℝ))
    (fun s hs => (hder s hs).hasDerivWithinAt) (fun s hs => by
      have h1 := hC.dist_le (hmem s hs) hx
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hs.1] at h1
      have h2 := (fderiv ℝ f (x₀ + s • e) - fderiv ℝ f x₀).le_opNorm e
      rw [he, mul_one] at h2
      refine h2.trans (h1.trans ?_)
      have := Real.rpow_le_rpow hs.1 hs.2 α.2
      exact mul_le_mul_of_nonneg_left this C.2)
    (show (0:ℝ) ∈ Icc 0 h from ⟨le_rfl, hh.le⟩) (show h ∈ Icc 0 h from ⟨hh.le, le_rfl⟩)
  simp only [zero_smul, add_zero, mul_zero, sub_zero] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh] at hb
  rw [Real.rpow_add hh, Real.rpow_one]
  have e1 : f (x₀ + h • e) - f x₀ - fderiv ℝ f x₀ e * h = f (x₀ + h • e) - fderiv ℝ f x₀ e * h - f x₀ := by ring
  rw [e1]
  linarith

/-- Assembly: if the operator is a mean field operator, we are done. -/
lemma assemble {n : ℕ} {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {J u₀ : Space n → ℝ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f0 : Y → ℝ) (hf0 : Measurable f0) (M : ℝ) (hM : 0 < M) (hfM : ∀ y, |f0 y| ≤ M)
    (hm : 0 < μ {y | f0 y = 0}) (κ : ℝ) (hκ : 0 < κ) (hu₀ : Continuous u₀) (hu₀M : ∀ x, |u₀ x| ≤ M)
    (hop : ∀ ψ : ℝ → ℝ, Continuous ψ → ∀ x ∈ Ω, ∫ y in Ω, J (x - y) * ψ (u₀ y) = κ * ∫ y, ψ (f0 y) ∂μ)
    {x₀ e : Space n} (hx₀ : x₀ ∈ Ω) (he : ‖e‖ = 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hlin : ∀ h, 0 ≤ h → h < r₀ → u₀ (x₀ + h • e) = h) :
    ∃ u : Space n → ℝ → ℝ, IsSolution p J Ω u₀ u ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ Ω) := by
  obtain ⟨v, hv, hv0, hvM, hvd, hirr⟩ := core μ (θ := p - 2) (by linarith) (by linarith) f0 hf0 M hM hfM hm κ hκ
  have hmem : ∀ x, u₀ x ∈ Icc (-M) M := fun x => abs_le.1 (hu₀M x)
  refine ⟨fun x t => v (u₀ x) t, ⟨?_, ⟨M, fun x _ t ht => hvM _ (hmem x) t ht⟩, fun x _ => hv0 _ (hmem x), ?_⟩, ?_⟩
  · exact (hv.comp ((hu₀.comp continuous_fst).prodMk continuous_snd)).continuousOn
  · intro x hx t ht
    refine (hvd _ (hmem x) t ht.le).congr_deriv ?_
    have hc : Continuous (fun z => |v z t - v (u₀ x) t| ^ (p - 2) * (v z t - v (u₀ x) t)) := by
      have h1 : Continuous (fun z => v z t - v (u₀ x) t) :=
        (hv.comp (continuous_id.prodMk continuous_const)).sub continuous_const
      exact (h1.abs.rpow_const (fun _ => Or.inr (by linarith))).mul h1
    exact (hop _ hc x hx).symm
  · intro t ht r hr α hα hC
    obtain ⟨a, C, δ, hδ, hh⟩ := holder_line (Metric.isOpen_ball.inter hΩ) ⟨Metric.mem_ball_self hr, hx₀⟩ he hC
    refine hirr t ht α hα a C (min δ r₀) (by positivity) (fun h h0 h1 => ?_)
    have h2 := hh h h0 (h1.trans_le (min_le_left _ _))
    have h3 := hlin 0 le_rfl hr₀
    rw [zero_smul, add_zero] at h3
    simp only [hlin h h0.le (h1.trans_le (min_le_right _ _)), h3] at h2
    exact h2

lemma compact_bdd {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M :=
  (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv k)

lemma neumann_case (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp2 : 2 < p) (hp3 : p < 3) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (J u₀ : Space n → ℝ) (u : Space n → ℝ → ℝ) (x₀ : Space n),
      IsKernel J ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Ω, κ ≤ ∫ y in Ω, J (x - y)) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ M) ∧
      IsSolution p J Ω u₀ u ∧
      x₀ ∈ Ω ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ Ω) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r1, hr1, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set r := r1 / 4 with hr
  have hr0 : 0 < r := by positivity
  let i0 : Fin n := ⟨0, hn⟩
  let e : Space n := EuclideanSpace.single i0 1
  have he : ‖e‖ = 1 := by simp [e]
  -- the kernel
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
    refine ⟨max D 1, by positivity, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]; exact (hD hx hy).trans (le_max_left _ _)
  let j : ContDiffBump (0 : Space n) := ⟨D, 2 * D, hD0, by linarith⟩
  have hjint : 0 < ∫ x, j x := j.integral_pos
  have hJval : ∀ x ∈ Ω, ∀ y ∈ Ω, j.normed volume (x - y) = (∫ x, j x)⁻¹ := by
    intro x hx y hy
    rw [j.normed_def, j.one_of_mem_closedBall, one_div]
    rw [mem_closedBall_zero_iff]; exact hD x hx y hy
  -- the datum
  let χ : ContDiffBump x₀ := ⟨r, 2 * r, hr0, by linarith⟩
  let u₀ : Space n → ℝ := fun x => χ x * (x i0 - x₀ i0)
  have hu₀s : ContDiff ℝ ∞ u₀ := by
    have h1 : ContDiff ℝ ∞ (fun x : Space n => x i0) := (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff
    exact χ.contDiff.mul (h1.sub contDiff_const)
  have hu₀c : HasCompactSupport u₀ := χ.hasCompactSupport.mul_right
  have hu₀M : ∀ x, |u₀ x| ≤ 2 * r := by
    intro x
    by_cases hx : dist x x₀ < 2 * r
    · have h1 : |x i0 - x₀ i0| ≤ dist x x₀ := by
        rw [dist_eq_norm]
        have := EuclideanSpace.norm_eq (x - x₀)
        have h2 := PiLp.norm_apply_le (x - x₀) i0
        simpa using h2
      simp only [u₀]
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      have h3 : χ x ≤ 1 := χ.le_one
      calc χ x * |x i0 - x₀ i0| ≤ 1 * (2 * r) :=
            mul_le_mul h3 (h1.trans hx.le) (abs_nonneg _) zero_le_one
        _ = 2 * r := one_mul _
    · simp only [u₀]
      rw [χ.zero_of_le_dist (not_lt.1 hx)]; simp; linarith
  have hvolfin : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hvolfin.lt_top⟩
  have hnorm : ∀ h : ℝ, 0 ≤ h → dist (x₀ + h • e) x₀ = h := by
    intro h hh
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hh]
  have hm : 0 < (volume.restrict Ω) {y | u₀ y = 0} := by
    have hsub : Metric.ball (x₀ + (3 * r) • e) r ⊆ {y | u₀ y = 0} ∩ Ω := by
      intro y hy
      rw [Metric.mem_ball] at hy
      have h1 := hnorm (3 * r) (by positivity)
      have h2 := dist_triangle (x₀ + (3 * r) • e) y x₀
      have h3 := dist_triangle y (x₀ + (3 * r) • e) x₀
      rw [dist_comm] at hy
      constructor
      · simp only [mem_setOf_eq, u₀]
        rw [χ.zero_of_le_dist (by change 2 * r ≤ _; linarith), zero_mul]
      · apply hball
        rw [Metric.mem_ball]
        rw [dist_comm] at hy
        linarith
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume _ hr0) ((measure_mono hsub).trans ?_)
    exact (Measure.restrict_apply (hu₀s.continuous.measurable (measurableSet_singleton 0))).ge
  obtain ⟨u, hu1, hu2⟩ := assemble hp2 hp3 hΩ (J := j.normed volume) (u₀ := u₀) (volume.restrict Ω) u₀
    hu₀s.continuous.measurable (2 * r) (by positivity) hu₀M hm (∫ x, j x)⁻¹ (by positivity)
    hu₀s.continuous hu₀M (by
      intro ψ _ x hx
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ.measurableSet (fun y hy => ?_)
      simp only [hJval x hx y hy]) hx₀ he r hr0 (by
      intro h h0 h1
      have h2 : χ (x₀ + h • e) = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, hnorm h h0]; exact h1.le)
      simp only [u₀]
      rw [h2]
      simp [e])
  refine ⟨j.normed volume, u₀, u, x₀, ⟨j.contDiff_normed, j.hasCompactSupport_normed, j.nonneg_normed, ?_,
    j.integral_normed⟩, ?_, hu₀s, compact_bdd hu₀s hu₀c, hu1, hx₀, hu2⟩
  · have := hJval x₀ hx₀ x₀ hx₀
    rw [sub_self] at this
    rw [this]; positivity
  · have hvpos : 0 < (volume Ω).toReal :=
      ENNReal.toReal_pos (hΩ.measure_pos volume ⟨x₀, hx₀⟩).ne' hvolfin
    refine ⟨(volume Ω).toReal * (∫ x, j x)⁻¹, by positivity, fun x hx => le_of_eq ?_⟩
    rw [setIntegral_congr_fun hΩ.measurableSet (fun y hy => hJval x hx y hy), setIntegral_const, smul_eq_mul]
    rfl

/-- A smooth one-dimensional kernel whose integer translates sum to one, in integrated form. -/
lemma exists_eta : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x) ∧ 0 < η 0 ∧
    ∫ x, η x = 1 ∧
    ∀ ψ : ℝ → ℝ, Continuous ψ → Function.Periodic ψ 1 → ∀ x, ∫ s, η (x - s) * ψ s = ∫ s in Ioc (0:ℝ) 1, ψ s := by
  let j : ContDiffBump (0:ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := j.normed volume
  have hρs : ContDiff ℝ ∞ ρ := j.contDiff_normed
  have hρc : Continuous ρ := hρs.continuous
  have hρ0 : ∀ x, 0 ≤ ρ x := j.nonneg_normed
  have hρ1 : ∫ x, ρ x = 1 := j.integral_normed
  have hρint : Integrable ρ := j.integrable_normed
  have hρz : ∀ x, 1/4 ≤ |x| → ρ x = 0 := by
    intro x hx
    have : x ∉ Function.support ρ := by
      rw [show Function.support ρ = Metric.ball 0 (1/4) from j.support_normed_eq, Metric.mem_ball,
        dist_zero_right, Real.norm_eq_abs]
      exact not_lt.2 hx
    simpa using this
  let P : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..x, ρ r
  have hPd : ∀ x, HasDerivAt P (ρ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hρc.intervalIntegrable _ _)
      (hρc.stronglyMeasurableAtFilter _ _) hρc.continuousAt
  have hPs : ContDiff ℝ ∞ P := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hPd x).differentiableAt, ?_⟩
    have : deriv P = ρ := funext fun x => (hPd x).deriv
    rw [this]; exact hρs
  let η : ℝ → ℝ := fun x => P (x + 1/2) - P (x - 1/2)
  have hη : ∀ x, η x = ∫ r in Ioc (x - 1/2) (x + 1/2), ρ r := by
    intro x
    rw [← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_interval_sub_left (hρc.intervalIntegrable _ _) (hρc.intervalIntegrable _ _)
  have hηs : ContDiff ℝ ∞ η :=
    (hPs.comp (contDiff_id.add contDiff_const)).sub (hPs.comp (contDiff_id.sub contDiff_const))
  have hη0 : ∀ x, 0 ≤ η x := fun x => by rw [hη]; exact integral_nonneg fun r => hρ0 r
  have hηz : ∀ x, 1 ≤ |x| → η x = 0 := by
    intro x hx
    rw [hη]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    apply hρz
    rcases le_abs.1 hx with h | h
    · exact le_trans (by linarith [hr.1]) (le_abs_self r)
    · exact le_trans (by linarith [hr.2]) (neg_le_abs r)
  have hηc : HasCompactSupport η := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) fun x hx => hηz x ?_
    by_contra h
    exact hx (abs_le.1 (not_le.1 h).le)
  have hη00 : η 0 = 1 := by
    rw [hη, ← hρ1]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    apply hρz
    by_contra h
    have := abs_lt.1 (not_le.1 h)
    exact hr ⟨by linarith [this.1], by linarith [this.2]⟩
  have hper : ∀ ψ : ℝ → ℝ, Continuous ψ → Function.Periodic ψ 1 → ∀ x,
      ∫ s, η (x - s) * ψ s = ∫ s in Ioc (0:ℝ) 1, ψ s := by
    intro ψ hψ hψp x
    -- bounded
    obtain ⟨B, hB⟩ : ∃ B, ∀ s, |ψ s| ≤ B := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hψ.continuousOn
      refine ⟨B, fun s => ?_⟩
      obtain ⟨y, hy, hys⟩ := hψp.exists_mem_Ico₀ one_pos s
      rw [hys]; exact hB y (Ico_subset_Icc_self hy)
    let T : Set (ℝ × ℝ) := {q | |q.2 - q.1| ≤ 1/2}
    have hT : MeasurableSet T := measurableSet_le ((measurable_snd.sub measurable_fst).abs) measurable_const
    let Φ : ℝ × ℝ → ℝ := T.indicator (fun q => ρ q.2 * ψ (x - q.1))
    have h1 : ∀ s, η s * ψ (x - s) = ∫ r, Φ (s, r) := by
      intro s
      have : ∀ r, Φ (s, r) = (Icc (s - 1/2) (s + 1/2)).indicator (fun r => ρ r * ψ (x - s)) r := by
        intro r
        simp only [Φ, indicator, T, mem_setOf_eq, mem_Icc, abs_le]
        congr 1
        apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [this]
      rw [integral_indicator measurableSet_Icc, integral_mul_const, hη, integral_Icc_eq_integral_Ioc]
    have h2 : ∀ r, ∫ s, Φ (s, r) = ρ r * ∫ s in Ioc (0:ℝ) 1, ψ s := by
      intro r
      have : ∀ s, Φ (s, r) = (Icc (r - 1/2) (r + 1/2)).indicator (fun s => ρ r * ψ (x - s)) s := by
        intro s
        simp only [Φ, indicator, T, mem_setOf_eq, mem_Icc, abs_le]
        congr 1
        apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [this]
      rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_comp_sub_left (fun s => ψ s) x]
      have := hψp.intervalIntegral_add_eq (x - (r + 1/2)) 0
      rw [zero_add] at this
      rw [← this]
      congr 2; ring
    have hΦ : Integrable Φ (volume.prod volume) := by
      have hg : Integrable (fun q : ℝ × ℝ => (Icc (-1:ℝ) 1).indicator (fun _ => B) q.1 * ρ q.2)
          (volume.prod volume) :=
        Integrable.mul_prod (f := (Icc (-1:ℝ) 1).indicator (fun _ => B)) (g := ρ)
          ((integrable_indicator_iff measurableSet_Icc).2 (by
            rw [integrableOn_const_iff]; right; simp)) hρint
      refine hg.mono' ?_ (Eventually.of_forall fun q => ?_)
      · have hcc : Continuous (fun q : ℝ × ℝ => ρ q.2 * ψ (x - q.1)) :=
          (hρc.comp continuous_snd).mul (hψ.comp (continuous_const.sub continuous_fst))
        exact (hcc.measurable.indicator hT).aestronglyMeasurable
      · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
        have hnn : 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ => B) q.1 * ρ q.2 :=
          mul_nonneg (indicator_nonneg (fun _ _ => hB0) _) (hρ0 _)
        by_cases hq : q ∈ T
        · simp only [Φ, indicator_of_mem hq]
          by_cases hq2 : 1/4 ≤ |q.2|
          · rw [hρz _ hq2]; simp
          · have h3 : |q.2 - q.1| ≤ 1/2 := hq
            rw [not_le, abs_lt] at hq2
            rw [abs_le] at h3
            rw [indicator_of_mem (show q.1 ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hq2.1, h3.2], by linarith [hq2.2, h3.1]⟩),
              norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hB _) (hρ0 _)
        · simp only [Φ, indicator_of_notMem hq, norm_zero]; exact hnn
    calc ∫ s, η (x - s) * ψ s = ∫ s, η s * ψ (x - s) := by
          rw [← integral_sub_left_eq_self (fun s => η s * ψ (x - s)) volume x]
          simp
      _ = ∫ s, ∫ r, Φ (s, r) := by simp only [h1]
      _ = ∫ r, ∫ s, Φ (s, r) := integral_integral_swap hΦ
      _ = ∫ r, ρ r * ∫ s in Ioc (0:ℝ) 1, ψ s := by simp only [h2]
      _ = ∫ s in Ioc (0:ℝ) 1, ψ s := by rw [integral_mul_const, hρ1, one_mul]
  refine ⟨η, hηs, hηc, hη0, by rw [hη00]; exact one_pos, ?_, hper⟩
  have := hper (fun _ => 1) continuous_const (fun _ => rfl) 0
  simp only [mul_one, zero_sub] at this
  rw [integral_neg_eq_self (fun s => η s) volume] at this
  rw [this]; simp

/-- A smooth periodic profile with a plateau at level zero and a transversal zero. -/
lemma exists_profile : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧ (∀ x, |g x| ≤ 1) ∧
    (∀ s ∈ Ioo (0:ℝ) (1/4), g s = 0) ∧ (∀ h, 0 ≤ h → h < 1/8 → g (1/2 + h) = h) := by
  let χ : ContDiffBump (1/2:ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := fun s => χ s * (s - 1/2)
  have hks : ContDiff ℝ ∞ k := χ.contDiff.mul (contDiff_id.sub contDiff_const)
  have hkz : ∀ s, 1/4 ≤ |s - 1/2| → k s = 0 := by
    intro s hs
    simp only [k]
    rw [χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hs), zero_mul]
  have hfr : ∀ m : ℤ, ∀ y ∈ Ioo ((m:ℝ) - 1/4) (m + 1), k (Int.fract y) = k (y - m) := by
    intro m y hy
    rcases le_or_gt (m:ℝ) y with h | h
    · have : ⌊y⌋ = m := Int.floor_eq_iff.2 ⟨h, hy.2⟩
      rw [Int.fract, this]
    · have h1 : ⌊y⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
      rw [Int.fract, h1]
      push_cast
      rw [hkz _ (le_trans (by linarith [hy.1]) (le_abs_self _)),
        hkz _ (le_trans (by linarith) (neg_le_abs _))]
  refine ⟨fun s => k (Int.fract s), ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    have h1 : ContDiffAt ℝ ∞ (fun y => k (y - (⌊y⌋ : ℤ))) y → ContDiffAt ℝ ∞ (fun s => k (Int.fract s)) y := by
      intro _
      have h2 : ContDiffAt ℝ ∞ (fun z => k (z - ((⌊y⌋ : ℤ) : ℝ))) y :=
        (hks.comp (contDiff_id.sub contDiff_const)).contDiffAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show ((⌊y⌋ : ℤ) : ℝ) - 1/4 < y by linarith [Int.floor_le y])
        (Int.lt_floor_add_one y)] with z hz
      exact hfr _ z hz
    have h2 : ContDiffAt ℝ ∞ (fun z => k (z - ((⌊y⌋ : ℤ) : ℝ))) y :=
        (hks.comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show ((⌊y⌋ : ℤ) : ℝ) - 1/4 < y by linarith [Int.floor_le y])
      (Int.lt_floor_add_one y)] with z hz
    exact hfr _ z hz
  · intro s
    simp
  · intro s
    simp only [k]
    have h1 := Int.fract_nonneg s
    have h2 := Int.fract_lt_one s
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    have h3 : χ (Int.fract s) ≤ 1 := χ.le_one
    have h4 : |Int.fract s - 1/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * 1 := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro s hs
    have : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.1.le, by linarith [hs.2]⟩
    simp only [this]
    exact hkz s (le_trans (by linarith [hs.2]) (neg_le_abs _))
  · intro h h0 h1
    have : Int.fract (1/2 + h) = 1/2 + h := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    simp only [this, k]
    rw [χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg h0]; exact h1.le)]
    ring

lemma periodic_bdd {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M := by
  have hper : Function.Periodic (iteratedFDeriv ℝ k g) 1 := by
    intro x
    rw [← iteratedFDeriv_comp_add_right k (1:ℝ) x]
    congr 1
    exact funext hp
  have hc : Continuous (iteratedFDeriv ℝ k g) := hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  obtain ⟨y, hy, hys⟩ := hper.exists_mem_Ico₀ one_pos s
  rw [hys]; exact (hB y (Ico_subset_Icc_self hy)).trans (le_max_left _ _)

lemma cauchy_case (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp2 : 2 < p) (hp3 : p < 3) :
    ∃ (J u₀ : Space n → ℝ) (u : Space n → ℝ → ℝ) (x₀ : Space n),
      IsKernel J ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ (univ : Set (Space n)), κ ≤ ∫ y in (univ : Set (Space n)), J (x - y)) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ M) ∧
      IsSolution p J univ u₀ u ∧
      x₀ ∈ (univ : Set (Space n)) ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ univ) := by
  obtain ⟨η, hηs, hηc, hη0, hη00, hη1, hηper⟩ := exists_eta
  obtain ⟨g, hgs, hgp, hgb, hgz, hgl⟩ := exists_profile
  let i0 : Fin n := ⟨0, hn⟩
  let e : Space n := EuclideanSpace.single i0 1
  have he : ‖e‖ = 1 := by simp [e]
  let J : Space n → ℝ := fun x => ∏ i, η (x i)
  let pr : Space n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i0
  have hpr : ∀ x, pr x = x i0 := fun _ => rfl
  let u₀ : Space n → ℝ := g ∘ pr
  have hcoord : ∀ i : Fin n, ContDiff ℝ ∞ (fun x : Space n => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hJs : ContDiff ℝ ∞ J := contDiff_prod fun i _ => hηs.comp (hcoord i)
  have hu₀s : ContDiff ℝ ∞ u₀ := hgs.comp pr.contDiff
  have hconv : ∀ ψ : ℝ → ℝ, Continuous ψ → Function.Periodic ψ 1 → ∀ x : Space n,
      ∫ y, J (x - y) * ψ (y i0) = ∫ s in Ioc (0:ℝ) 1, ψ s := by
    intro ψ hψ hψp x
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp
      (MeasurableEquiv.measurableEmbedding _)]
    have h1 : ∀ y : Fin n → ℝ, J (x - (MeasurableEquiv.toLp 2 (Fin n → ℝ)) y) *
        ψ ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) y i0) =
        ∏ i, (fun (i : Fin n) (s : ℝ) => η (x i - s) * (if i = i0 then ψ s else 1)) i (y i) := by
      intro y
      simp only [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∫ y : Fin n → ℝ, J (x - (MeasurableEquiv.toLp 2 (Fin n → ℝ)) y) *
        ψ ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) y i0) = ∫ s in Ioc (0:ℝ) 1, ψ s := by
      simp only [h1]
      rw [integral_fintype_prod_volume_eq_prod
        (fun (i : Fin n) (s : ℝ) => η (x i - s) * (if i = i0 then ψ s else 1))]
      rw [Finset.prod_eq_single i0]
      · simp only [if_true]; exact hηper ψ hψ hψp _
      · intro b _ hb
        simp only [hb, if_false]
        rw [hηper (fun _ => 1) continuous_const (fun _ => rfl)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    exact h2
  have hJ1 : ∀ x : Space n, ∫ y, J (x - y) = 1 := by
    intro x
    have := hconv (fun _ => 1) continuous_const (fun _ => rfl) x
    simpa using this
  have hJ1' : ∫ x, J x = 1 := by
    have := hJ1 0
    simp only [zero_sub] at this
    rwa [integral_neg_eq_self (fun s => J s) volume] at this
  have hJc : HasCompactSupport J := by
    obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.subset_closedBall 0
    have hz : ∀ s, R < |s| → η s = 0 := by
      intro s hs
      by_contra h
      have := hR (subset_tsupport _ h)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith
    have hcp : IsCompact ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) '' (Set.pi univ fun _ => Icc (-R) R)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    refine HasCompactSupport.intro hcp fun x hx => ?_
    by_contra h
    apply hx
    refine ⟨WithLp.ofLp x, fun i _ => ?_, rfl⟩
    have h1 : η (x i) ≠ 0 := (Finset.prod_ne_zero_iff.1 h) i (Finset.mem_univ _)
    by_contra h2
    exact h1 (hz _ (by
      by_contra h3
      exact h2 (abs_le.1 (not_lt.1 h3))))
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hm : 0 < (volume.restrict (Ioc (0:ℝ) 1)) {s | g s = 0} := by
    have hsub : Ioo (0:ℝ) (1/4) ⊆ {s | g s = 0} ∩ Ioc 0 1 := fun s hs =>
      ⟨hgz s hs, hs.1, by linarith [hs.2]⟩
    refine lt_of_lt_of_le ?_ ((measure_mono hsub).trans
      (Measure.restrict_apply (hgs.continuous.measurable (measurableSet_singleton 0))).ge)
    rw [Real.volume_Ioo]; simp
  let x₀ : Space n := (1/2:ℝ) • e
  obtain ⟨u, hu1, hu2⟩ := assemble hp2 hp3 isOpen_univ (J := J) (u₀ := u₀) (volume.restrict (Ioc (0:ℝ) 1)) g
    hgs.continuous.measurable 1 one_pos hgb hm 1 one_pos hu₀s.continuous (fun x => hgb _) (by
      intro ψ hψ x _
      rw [one_mul, Measure.restrict_univ]
      exact hconv (fun s => ψ (g s)) (hψ.comp hgs.continuous) (fun s => by simp only [hgp s]) x)
    (mem_univ x₀) he (1/8) (by norm_num) (by
      intro h h0 h1
      have : pr (x₀ + h • e) = 1/2 + h := by rw [hpr]; simp [x₀, e]
      simp only [u₀, Function.comp_apply, this]
      exact hgl h h0 h1)
  refine ⟨J, u₀, u, x₀, ⟨hJs, hJc, fun x => Finset.prod_nonneg fun i _ => hη0 _, ?_, hJ1'⟩,
    ⟨1, one_pos, fun x _ => by rw [Measure.restrict_univ, hJ1]⟩, hu₀s, ?_, hu1, mem_univ _, hu2⟩
  · exact Finset.prod_pos fun i _ => by simpa using hη00
  · intro k
    obtain ⟨M, hM0, hM⟩ := periodic_bdd hgs hgp k
    refine ⟨M * ‖pr‖ ^ k, fun x => ?_⟩
    have h1 := pr.iteratedFDeriv_comp_right hgs x (i := k) (by exact_mod_cast le_top)
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479_c2.main := by
  intro n hn p hp2 hp3 Ω hΩ
  rcases hΩ with rfl | ⟨h1, h2, h3⟩
  · exact cauchy_case n hn p hp2 hp3
  · exact neumann_case n hn p hp2 hp3 Ω h1 h2 h3
