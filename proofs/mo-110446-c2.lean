import OMAStatements.S_mo_110446_c2
import Mathlib

namespace MO110446c2

open Set MeasureTheory Filter Topology OMA.S_mo_110446_c2

/-- Gronwall's inequality in integral form on `[a, b]`, for a function that is only continuous on
`[a, b]`. -/
theorem gronI {K c a b : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hd0 : ∀ t ∈ Icc a b, 0 ≤ d t)
    (h : ∀ t ∈ Icc a b, d t ≤ (∫ s in a..t, K * d s) + c) :
    ∀ t ∈ Icc a b, d t ≤ c * Real.exp (K * (b - a)) := by
  intro t ht
  have hT : a ≤ b := ht.1.trans ht.2
  let p : ℝ → ℝ := fun s => max a (min b s)
  have hp : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hpm : ∀ s, p s ∈ Icc a b := fun s => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hpe : ∀ s ∈ Icc a b, p s = s := by
    intro s hs
    simp [p, hs.1, hs.2]
  let A : ℝ → ℝ := fun s => K * d (p s)
  have hA : Continuous A := continuous_const.mul (hd.comp_continuous hp hpm)
  let F : ℝ → ℝ := fun s => (∫ r in a..s, A r) + c
  have hF_deriv (s : ℝ) : HasDerivAt F (A s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a s)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
    simpa [F] using hi.add_const c
  have hF_major (s : ℝ) (hs : s ∈ Icc a b) : d s ≤ F s := by
    have e : ∫ r in a..s, A r = ∫ r in a..s, K * d r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      simp only [A]
      rw [hpe r ⟨hr.1, hr.2.trans hs.2⟩]
    simp only [F]
    rw [e]
    exact h s hs
  have hF_nonneg (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ F s := (hd0 s hs).trans (hF_major s hs)
  have hF_le := norm_le_gronwallBound_of_norm_deriv_right_le (δ := c) (K := K) (ε := 0)
      (a := a) (b := b) (f := F) (f' := A)
      (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hF_deriv s).hasDerivWithinAt) (by simp [F, abs_of_nonneg hc]) (by
        intro s hs
        have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
        have hAs : A s = K * d s := by
          simp only [A]
          rw [hpe s hs']
        rw [Real.norm_of_nonneg (hF_nonneg s hs'), add_zero, hAs,
          Real.norm_of_nonneg (mul_nonneg hK (hd0 s hs'))]
        exact mul_le_mul_of_nonneg_left (hF_major s hs') hK) t ht
  rw [gronwallBound_ε0, Real.norm_of_nonneg (hF_nonneg t ht)] at hF_le
  calc d t ≤ F t := hF_major t ht
    _ ≤ c * Real.exp (K * (t - a)) := hF_le
    _ ≤ c * Real.exp (K * (b - a)) := by
      have : K * (t - a) ≤ K * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hc

/-- The same on `[0, T]`. -/
theorem gron {K c T : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 T)) (hd0 : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (h : ∀ t ∈ Icc 0 T, d t ≤ (∫ s in 0..t, K * d s) + c) :
    ∀ t ∈ Icc 0 T, d t ≤ c * Real.exp (K * T) := by
  intro t ht
  have h1 := gronI hK hc hd hd0 h t ht
  rwa [sub_zero] at h1

/-- The pathwise estimate: localization to a compact set plus Gronwall. -/
theorem path {f : ℝ → ℝ} (hf : LocallyLipschitz f) {T x₀ : ℝ} (hT : 0 ≤ T) {w x : ℝ → ℝ}
    (hx : IsSol T x₀ f w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ε * C < 1 → ∀ (g y : ℝ → ℝ), (∀ z, |1 - g z| ≤ ε) →
      IsSol T x₀ (fun z => f z * g z) w y → ∀ t ∈ Icc 0 T, |x t - y t| ≤ ε * C := by
  obtain ⟨hxc, hxi, hxe⟩ := hx
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  have hBc : IsCompact (Icc (-(R + 1)) (R + 1)) := isCompact_Icc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hBc hf.locallyLipschitzOn
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' : ∀ z ∈ Icc (-(R + 1)) (R + 1), |f z| ≤ |M| := fun z hz =>
    (hM z hz).trans (le_abs_self M)
  refine ⟨T * |M| * Real.exp (K * T), by positivity, ?_⟩
  intro ε hε hsmall g y hg ⟨hyc, hyi, hye⟩
  set d : ℝ → ℝ := fun t => |x t - y t| with hd
  have hdc : ContinuousOn d (Icc 0 T) := (hxc.sub hyc).abs
  have step : ∀ t0 ∈ Icc 0 T, (∀ s ∈ Icc 0 t0, d s ≤ 1) →
      ∀ s ∈ Icc 0 t0, d s ≤ ε * (T * |M| * Real.exp (K * T)) := by
    intro t0 ht0 h1
    have hg' := gron (K := K) (c := T * (ε * |M|)) (T := t0) K.coe_nonneg (by positivity)
      (hdc.mono (Icc_subset_Icc_right ht0.2)) (fun t _ => abs_nonneg _) ?_
    · intro s hs
      calc d s ≤ T * (ε * |M|) * Real.exp (K * t0) := hg' s hs
        _ ≤ T * (ε * |M|) * Real.exp (K * T) := by
          have : (K : ℝ) * t0 ≤ K * T := mul_le_mul_of_nonneg_left ht0.2 K.coe_nonneg
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by positivity)
        _ = _ := by ring
    · intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht0.2⟩
      have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc_right htT.2
      have hfx : IntervalIntegrable (fun r => f (x r)) volume 0 t := hxi.mono_set hsub
      have hfy : IntervalIntegrable (fun r => f (y r) * g (y r)) volume 0 t := hyi.mono_set hsub
      have hdiff : x t - y t = ∫ r in 0..t, (f (x r) - f (y r) * g (y r)) := by
        rw [hxe t htT, hye t htT, intervalIntegral.integral_sub hfx hfy]
        ring
      have hKd : IntervalIntegrable (fun r => (K : ℝ) * d r) volume 0 t := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        exact continuousOn_const.mul (hdc.mono (Icc_subset_Icc_right htT.2))
      have hdi : IntervalIntegrable (fun r => (K : ℝ) * d r + ε * |M|) volume 0 t :=
        hKd.add intervalIntegrable_const
      calc d t = ‖∫ r in 0..t, (f (x r) - f (y r) * g (y r))‖ := by
            simp only [d]
            rw [hdiff, Real.norm_eq_abs]
        _ ≤ ∫ r in 0..t, ‖f (x r) - f (y r) * g (y r)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ r in 0..t, ((K : ℝ) * d r + ε * |M|) := by
            refine intervalIntegral.integral_mono_on ht.1 (hfx.sub hfy).norm hdi ?_
            intro r hr
            have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans htT.2⟩
            have hr0 : r ∈ Icc 0 t0 := ⟨hr.1, hr.2.trans ht.2⟩
            have h2 := hR r hrT
            rw [Real.norm_eq_abs] at h2
            have h2' := abs_le.1 h2
            have h3 := h1 r hr0
            simp only [d] at h3
            have h3' := abs_le.1 h3
            have hxr : x r ∈ Icc (-(R + 1)) (R + 1) := by
              constructor <;> linarith [h2'.1, h2'.2]
            have hyr : y r ∈ Icc (-(R + 1)) (R + 1) := by
              constructor <;> linarith [h2'.1, h2'.2, h3'.1, h3'.2]
            have e1 : |f (x r) - f (y r)| ≤ K * d r := by
              have := hK.dist_le_mul (x r) hxr (y r) hyr
              simpa [Real.dist_eq, d] using this
            have e2 : |f (y r) * (1 - g (y r))| ≤ ε * |M| := by
              rw [abs_mul, mul_comm]
              exact mul_le_mul (hg _) (hM' _ hyr) (abs_nonneg _) hε.le
            have hsplit : f (x r) - f (y r) * g (y r) =
                (f (x r) - f (y r)) + f (y r) * (1 - g (y r)) := by ring
            rw [Real.norm_eq_abs, hsplit]
            exact (abs_add_le _ _).trans (add_le_add e1 e2)
        _ = (∫ r in 0..t, (K : ℝ) * d r) + t * (ε * |M|) := by
            rw [intervalIntegral.integral_add hKd intervalIntegrable_const]
            simp
            ring
        _ ≤ (∫ r in 0..t, (K : ℝ) * d r) + T * (ε * |M|) := by
            have : t * (ε * |M|) ≤ T * (ε * |M|) :=
              mul_le_mul_of_nonneg_right htT.2 (by positivity)
            linarith
  have hlt : ∀ t ∈ Icc 0 T, d t < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t1, ht1, h1t1⟩ := hcon
    have hSc : IsCompact (Icc 0 T ∩ d ⁻¹' Ici 1) :=
      isCompact_Icc.of_isClosed_subset
        (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨τ, ⟨hτT, hτ1⟩, hτmin⟩ := hSc.exists_isLeast ⟨t1, ht1, h1t1⟩
    have hτ1' : 1 ≤ d τ := hτ1
    have hd0 : d 0 = 0 := by
      simp [d, hxe 0 ⟨le_rfl, hT⟩, hye 0 ⟨le_rfl, hT⟩]
    have hτ0 : (0 : ℝ) ≠ τ := by
      rintro rfl
      rw [hd0] at hτ1'
      exact absurd hτ1' (by norm_num)
    have hbefore : ∀ s ∈ Ico 0 τ, d s ≤ ε * (T * |M| * Real.exp (K * T)) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτT.2⟩
      refine step s hsT (fun u hu => ?_) s ⟨hs.1, le_rfl⟩
      by_contra hcon2
      push Not at hcon2
      have : τ ≤ u := hτmin ⟨⟨hu.1, hu.2.trans hsT.2⟩, hcon2.le⟩
      linarith [hu.2, hs.2]
    have hcl : d τ ≤ ε * (T * |M| * Real.exp (K * T)) := by
      refine le_on_closure (f := d) (g := fun _ => ε * (T * |M| * Real.exp (K * T)))
        (s := Ico 0 τ) hbefore ?_ continuousOn_const ?_
      · rw [closure_Ico hτ0]
        exact hdc.mono (Icc_subset_Icc_right hτT.2)
      · rw [closure_Ico hτ0]
        exact ⟨hτT.1, le_rfl⟩
    linarith
  exact fun t ht => step T ⟨hT, le_rfl⟩ (fun s hs => (hlt s hs).le) t ht

theorem supDist_nonneg (T : ℝ) (x y : ℝ → ℝ) : 0 ≤ supDist T x y :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- One-sided comparison: if `u' = β` (integral form) and `β ≤ K u + L` whenever `u ≥ A`, then
`u ≤ (A + L T) e^{K T}`. Last exit from `{u ≤ A}` plus Gronwall. -/
theorem upper {β u : ℝ → ℝ} {T x₀ A K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hx0 : x₀ ≤ A) (huc : ContinuousOn u (Icc 0 T))
    (hbi : IntervalIntegrable β volume 0 T)
    (hue : ∀ t ∈ Icc 0 T, u t = x₀ + ∫ s in 0..t, β s)
    (hb : ∀ s ∈ Icc 0 T, A ≤ u s → β s ≤ K * u s + L) :
    ∀ t ∈ Icc 0 T, u t ≤ (A + L * T) * Real.exp (K * T) := by
  intro t ht
  have hLT : 0 ≤ L * T := mul_nonneg hL hT
  have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp (mul_nonneg hK hT)
  by_cases hle : u t ≤ A
  · nlinarith
  · have hSc : IsCompact (Icc 0 t ∩ u ⁻¹' Iic A) :=
      isCompact_Icc.of_isClosed_subset
        ((huc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Iic) inter_subset_left
    have hu0 : u 0 = x₀ := by
      rw [hue 0 ⟨le_rfl, hT⟩]
      simp
    have hmem0 : (0 : ℝ) ∈ Icc 0 t ∩ u ⁻¹' Iic A := by
      refine ⟨⟨le_rfl, ht.1⟩, ?_⟩
      show u 0 ≤ A
      rw [hu0]
      exact hx0
    obtain ⟨s0, ⟨hs0, hs0A⟩, hs0max⟩ := hSc.exists_isGreatest ⟨0, hmem0⟩
    have hs0A' : u s0 ≤ A := hs0A
    have hs0t : s0 ≠ t := by
      rintro rfl
      exact hle hs0A'
    have hafter : ∀ r ∈ Ioc s0 t, A ≤ u r := by
      intro r hr
      by_contra hcon
      have : r ≤ s0 := hs0max ⟨⟨hs0.1.trans hr.1.le, hr.2⟩, (not_le.1 hcon).le⟩
      linarith [hr.1]
    have hall : ∀ r ∈ Icc s0 t, A ≤ u r := by
      intro r hr
      refine le_on_closure (f := fun _ => A) (g := u) (s := Ioc s0 t) hafter continuousOn_const
        ?_ ?_
      · rw [closure_Ioc hs0t]
        exact huc.mono (Icc_subset_Icc hs0.1 ht.2)
      · rw [closure_Ioc hs0t]
        exact hr
    have hg := gronI (K := K) (c := A + L * T) (a := s0) (b := t) hK (by positivity)
      (huc.mono (Icc_subset_Icc hs0.1 ht.2)) (fun r hr => hA.trans (hall r hr)) ?_ t
      ⟨hs0.2, le_rfl⟩
    · calc u t ≤ (A + L * T) * Real.exp (K * (t - s0)) := hg
        _ ≤ (A + L * T) * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (by linarith [hs0.1, ht.2]) hK)) (by positivity)
    · intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hs0.1.trans hr.1, hr.2.trans ht.2⟩
      have hs0T : s0 ∈ Icc 0 T := ⟨hs0.1, hs0.2.trans ht.2⟩
      have hi1 : IntervalIntegrable β volume 0 s0 := hbi.mono_set (by
        rw [uIcc_of_le hs0.1, uIcc_of_le hT]
        exact Icc_subset_Icc_right hs0T.2)
      have hi2 : IntervalIntegrable β volume s0 r := hbi.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hT]
        exact Icc_subset_Icc hs0.1 hrT.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hKu : IntervalIntegrable (fun s => K * u s) volume s0 r := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hr.1]
        exact continuousOn_const.mul (huc.mono (Icc_subset_Icc hs0.1 hrT.2))
      have hmono : ∫ s in s0..r, β s ≤ ∫ s in s0..r, (K * u s + L) :=
        intervalIntegral.integral_mono_on hr.1 hi2 (hKu.add intervalIntegrable_const)
          (fun s hs => hb s ⟨hs0.1.trans hs.1, hs.2.trans hrT.2⟩
            (hall s ⟨hs.1, hs.2.trans hr.2⟩))
      have hsplit : ∫ s in s0..r, (K * u s + L) = (∫ s in s0..r, K * u s) + L * (r - s0) := by
        rw [intervalIntegral.integral_add hKu intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      have h1 : L * (r - s0) ≤ L * T :=
        mul_le_mul_of_nonneg_left (by linarith [hs0.1, hrT.2]) hL
      have e1 := hue r hrT
      have e2 := hue s0 hs0T
      linarith

/-- A priori bound for `y = x₀ + w + ∫ β` when the drift `β` points inwards up to linear growth
outside `[-1, 1]` (one-sided growth), with `|w| ≤ W`. -/
theorem apriori {β w y : ℝ → ℝ} {T x₀ K W : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hbi : IntervalIntegrable β volume 0 T)
    (hye : ∀ t ∈ Icc 0 T, y t = x₀ + w t + ∫ s in 0..t, β s)
    (hw : ∀ t ∈ Icc 0 T, |w t| ≤ W)
    (hpos : ∀ s ∈ Icc 0 T, 1 ≤ y s → β s ≤ K * (1 + y s))
    (hneg : ∀ s ∈ Icc 0 T, y s ≤ -1 → -β s ≤ K * (1 - y s)) :
    ∀ t ∈ Icc 0 T,
      |y t| ≤ (|x₀| + W + 1 + K * (1 + W) * T) * Real.exp (K * T) + W := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw 0 ⟨le_rfl, hT⟩)
  have hcont : ContinuousOn (fun t => ∫ s in 0..t, β s) (Icc 0 T) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval' (a := 0) hbi left_mem_uIcc
    rwa [uIcc_of_le hT] at h0
  let u : ℝ → ℝ := fun t => x₀ + ∫ s in 0..t, β s
  have huc : ContinuousOn u (Icc 0 T) := continuousOn_const.add hcont
  have hyu : ∀ t ∈ Icc 0 T, y t = u t + w t := fun t ht => by
    rw [hye t ht]
    simp only [u]
    ring
  have hcp : ∀ s ∈ Icc 0 T, |x₀| + W + 1 ≤ u s → β s ≤ K * u s + K * (1 + W) := by
    intro s hs hA
    have h3 := abs_le.1 (hw s hs)
    have hy := hyu s hs
    have h4 := hpos s hs (by linarith [abs_nonneg x₀])
    rw [hy] at h4
    nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ W - w s)]
  have hcn : ∀ s ∈ Icc 0 T, |x₀| + W + 1 ≤ -u s → -β s ≤ K * (-u s) + K * (1 + W) := by
    intro s hs hA
    have h3 := abs_le.1 (hw s hs)
    have hy := hyu s hs
    have h4 := hneg s hs (by linarith [abs_nonneg x₀])
    rw [hy] at h4
    nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ W + w s)]
  have hup := upper (β := β) (u := u) (x₀ := x₀) (A := |x₀| + W + 1) (K := K)
    (L := K * (1 + W)) hK (by positivity) hT (by positivity) (by linarith [le_abs_self x₀])
    huc hbi (fun t _ => rfl) hcp
  have hlo := upper (β := fun s => -β s) (u := fun t => -u t) (x₀ := -x₀)
    (A := |x₀| + W + 1) (K := K) (L := K * (1 + W)) hK (by positivity) hT (by positivity)
    (by linarith [neg_abs_le x₀]) huc.neg hbi.neg (fun t _ => by
      simp only [u]
      rw [intervalIntegral.integral_neg]
      ring) hcn
  intro t ht
  have h1 := hup t ht
  have h2 := hlo t ht
  have h3 := abs_le.1 (hw t ht)
  rw [hyu t ht, abs_le]
  constructor <;> linarith

/-- The supremum over `[0, T]` of `|x - y|` for paths continuous on `[0, T]` is a supremum over a fixed
countable set of times. -/
theorem supDist_countable {T : ℝ} (hT : 0 ≤ T) :
    ∃ D : Set (Icc (0 : ℝ) T), D.Countable ∧ ∀ x y : ℝ → ℝ, ContinuousOn x (Icc 0 T) →
      ContinuousOn y (Icc 0 T) →
      supDist T x y = ⨆ t : D, |x (t : Icc (0 : ℝ) T) - y (t : Icc (0 : ℝ) T)| := by
  have hne : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hDne : Nonempty D := hDd.nonempty.to_subtype
  refine ⟨D, hDc, fun x y hx hy => ?_⟩
  let h : Icc (0 : ℝ) T → ℝ := fun t => |x t - y t|
  have hc : Continuous h := continuousOn_iff_continuous_domRestrict.1 (hx.sub hy).abs
  have hb : BddAbove (range h) := (isCompact_range hc).bddAbove
  have hbD : BddAbove (range fun s : D => h s) :=
    hb.mono (range_comp_subset_range (fun s : D => (s : Icc (0 : ℝ) T)) h)
  show (⨆ t : Icc (0 : ℝ) T, h t) = ⨆ t : D, h t
  apply le_antisymm
  · apply ciSup_le
    intro t
    have hcl : IsClosed {t | h t ≤ ⨆ s : D, h s} := isClosed_le hc continuous_const
    have hsub : closure D ⊆ {t | h t ≤ ⨆ s : D, h s} :=
      closure_minimal (fun s hs => le_ciSup hbD (⟨s, hs⟩ : D)) hcl
    exact hsub (hDd t)
  · apply ciSup_le
    intro s
    exact le_ciSup hb (s : Icc (0 : ℝ) T)

end MO110446c2

open Set MeasureTheory Filter Topology OMA.S_mo_110446_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_110446_c2.main := by
  intro Ω _ P _ f g T x₀ w X Y hf hT hg
  have key : ∀ ω, IsSol T x₀ f (w ω) (X ω) →
      (∀ ε > 0, IsSol T x₀ (fun z => f z * g ε z) (w ω) (Y ε ω)) →
      Tendsto (fun ε => supDist T (X ω) (Y ε ω)) (𝓝[>] 0) (𝓝 0) := by
    intro ω hX hY
    obtain ⟨C, hC, hpath⟩ := MO110446c2.path hf hT.le hX
    have hlim : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * C) (𝓝 0) (𝓝 (0 * C)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * C < 1 := hlim.eventually (gt_mem_nhds zero_lt_one)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun ε => MO110446c2.supDist_nonneg _ _ _
    · filter_upwards [hev, self_mem_nhdsWithin] with ε hε1 hε0
      have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
      exact ciSup_le fun t => hpath ε hε0 hε1 (g ε) (Y ε ω) (hg ε hε0) (hY ε hε0) t t.2
  refine ⟨key, fun hsol mX mY => ?_⟩
  obtain ⟨D, hDc, hD⟩ := MO110446c2.supDist_countable hT.le
  have hcD : Countable D := hDc.to_subtype
  have hmeas : ∀ ε > 0, AEStronglyMeasurable (fun ω => supDist T (X ω) (Y ε ω)) P := by
    intro ε hε
    have hm : Measurable fun ω =>
        ⨆ t : D, |X ω (t : Icc (0 : ℝ) T) - Y ε ω (t : Icc (0 : ℝ) T)| :=
      Measurable.iSup fun t =>
        continuous_abs.measurable.comp ((mX _ t.1.2).sub (mY ε hε _ t.1.2))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hsol] with ω hω
    exact (hD (X ω) (Y ε ω) hω.1.1 (hω.2 ε hε).1).symm
  have part2 : (∃ Z : Ω → ℝ, Integrable Z P ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ ω ∂P, supDist T (X ω) (Y ε ω) ≤ Z ω) →
      (∀ᶠ ε in 𝓝[>] 0, Integrable (fun ω => supDist T (X ω) (Y ε ω)) P) ∧
      Tendsto (fun ε => ∫ ω, supDist T (X ω) (Y ε ω) ∂P) (𝓝[>] 0) (𝓝 0) := by
    rintro ⟨Z, hZ, ε₀, hε₀, hdom⟩
    have hnorm : ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ ω ∂P, ‖supDist T (X ω) (Y ε ω)‖ ≤ Z ω := by
      intro ε hε
      filter_upwards [hdom ε hε] with ω hω
      rw [Real.norm_of_nonneg (MO110446c2.supDist_nonneg _ _ _)]
      exact hω
    refine ⟨?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact Integrable.mono' hZ (hmeas ε hε.1) (hnorm ε hε)
    have hmain := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε ω => supDist T (X ω) (Y ε ω)) (f := fun _ => (0 : ℝ)) Z ?_ ?_ hZ ?_
    · simpa using hmain
    · filter_upwards [self_mem_nhdsWithin] with ε hε using hmeas ε hε
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hnorm ε hε
    · filter_upwards [hsol] with ω hω using key ω hω.1 hω.2
  refine ⟨part2, ?_⟩
  rintro ⟨K, hKf⟩ ⟨W, hW, hwW⟩
  have hK0 : 0 ≤ K := by
    have h0 := hKf 0
    simpa using h0
  have hfpos : ∀ z : ℝ, 1 ≤ z → f z ≤ K * (1 + z) := by
    intro z hz
    by_contra hcon
    have h1 := mul_lt_mul_of_pos_left (not_le.1 hcon) (by linarith : (0 : ℝ) < z)
    nlinarith [hKf z, mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ z - 1)]
  have hfneg : ∀ z : ℝ, z ≤ -1 → -f z ≤ K * (1 - z) := by
    intro z hz
    by_contra hcon
    have h1 := mul_lt_mul_of_pos_left (not_le.1 hcon) (by linarith : (0 : ℝ) < -z)
    nlinarith [hKf z, mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ -z - 1)]
  apply part2
  refine ⟨fun ω => 2 * ((|x₀| + W ω + 1 + 2 * K * (1 + W ω) * T) * Real.exp (2 * K * T) + W ω),
    ?_, 1, one_pos, ?_⟩
  · have h1 : Integrable (fun ω => |x₀| + W ω + 1) P :=
      ((integrable_const _).add hW).add (integrable_const _)
    have h2 : Integrable (fun ω => 2 * K * (1 + W ω) * T) P :=
      (((integrable_const (1 : ℝ)).add hW).const_mul (2 * K)).mul_const T
    exact (((h1.add h2).mul_const _).add hW).const_mul 2
  · intro ε hε
    filter_upwards [hwW, hsol] with ω hω hsω
    have hbX : ∀ t ∈ Icc 0 T, |X ω t| ≤
        (|x₀| + W ω + 1 + 2 * K * (1 + W ω) * T) * Real.exp (2 * K * T) + W ω := by
      refine MO110446c2.apriori (β := fun s => f (X ω s)) (K := 2 * K) (by positivity) hT.le
        hsω.1.2.1 hsω.1.2.2 hω (fun s _ h1 => ?_) (fun s _ h1 => ?_)
      · have h2 := hfpos _ h1
        nlinarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 + X ω s)]
      · have h2 := hfneg _ h1
        nlinarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 - X ω s)]
    have hbY : ∀ t ∈ Icc 0 T, |Y ε ω t| ≤
        (|x₀| + W ω + 1 + 2 * K * (1 + W ω) * T) * Real.exp (2 * K * T) + W ω := by
      have hsY := hsω.2 ε hε.1
      have hg2 : ∀ z, 0 ≤ g ε z ∧ g ε z ≤ 2 := by
        intro z
        have h3 := abs_le.1 (hg ε hε.1 z)
        constructor <;> linarith [h3.1, h3.2, hε.2]
      refine MO110446c2.apriori (β := fun s => f (Y ε ω s) * g ε (Y ε ω s)) (K := 2 * K)
        (by positivity) hT.le hsY.2.1 hsY.2.2 hω (fun s _ h1 => ?_) (fun s _ h1 => ?_)
      · have h2 := hfpos _ h1
        have h3 := hg2 (Y ε ω s)
        have h4 := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 + Y ε ω s)
        rcases le_total 0 (f (Y ε ω s)) with h | h
        · nlinarith [mul_le_mul_of_nonneg_left h3.2 h]
        · nlinarith [mul_nonneg (neg_nonneg.2 h) h3.1]
      · have h2 := hfneg _ h1
        have h3 := hg2 (Y ε ω s)
        have h4 := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 - Y ε ω s)
        rcases le_total 0 (f (Y ε ω s)) with h | h
        · nlinarith [mul_nonneg h h3.1]
        · nlinarith [mul_le_mul_of_nonneg_left h3.2 (neg_nonneg.2 h)]
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    refine ciSup_le fun t => ?_
    have h1 := hbX t t.2
    have h2 := hbY t t.2
    have h3 := abs_sub (X ω t) (Y ε ω t)
    linarith
