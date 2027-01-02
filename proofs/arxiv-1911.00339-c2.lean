import OMAStatements.S_arxiv_1911_00339_c2
import Mathlib

namespace GW1911

open Filter Set Topology OMA.S_arxiv_1911_00339_c2

/-- a function with zero derivative on the half line is constant there -/
theorem const_of_deriv {f : ℝ → ℝ} (h : ∀ r > 0, HasDerivAt f 0 r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f a = f b := by
  have hd : DifferentiableOn ℝ f (Ioi 0) := fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hd (fun x hx => (h x hx).deriv) ha hb

/-- the mass balance: if the density tends to `0` at infinity, it vanishes -/
theorem density_zero (n : ℕ) (P U P' U' : ℝ → ℝ) (hP : ∀ r > 0, HasDerivAt P (P' r) r)
    (hU : ∀ r > 0, HasDerivAt U (U' r) r) (hpos : ∀ r > 0, 0 ≤ P r)
    (heq : ∀ r > 0, 1 / 2 * r * P' r + P' r * U r + P r * (U' r + n / r * U r) = 0)
    (hB : ∃ B, ∀ᶠ r in 𝓝[>] 0, P r ≤ B) (hU0 : Tendsto U (𝓝[>] 0) (𝓝 0))
    (hPinf : Tendsto P atTop (𝓝 0)) {Uinf : ℝ} (hUinf : Tendsto (fun r => r * U r) atTop (𝓝 Uinf)) :
    ∀ r > 0, P r = 0 := by
  set m : ℝ → ℝ := fun r => r ^ n * (P r * (r / 2 + U r)) with hm
  have hmd : ∀ r > 0, HasDerivAt m ((n + 1) / 2 * (r ^ n * P r)) r := by
    intro r hr
    have h1 := (hasDerivAt_pow n r).fun_mul ((hP r hr).fun_mul (((hasDerivAt_id' r).div_const 2).fun_add (hU r hr)))
    refine h1.congr_deriv ?_
    have h2 := heq r hr
    have h3 : P' r * (r / 2 + U r) = -(P r * (U' r + n / r * U r)) := by linarith
    beta_reduce
    have h4 : (n : ℝ) * r ^ (n - 1) = n / r * r ^ n := by
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    rw [h4, show P' r * (r / 2 + U r) + P r * (1 / 2 + U' r) =
      -(P r * (U' r + n / r * U r)) + P r * (1 / 2 + U' r) by rw [h3]]
    have h5 : (n : ℝ) / r * r = n := div_mul_cancel₀ _ hr.ne'
    linear_combination (r ^ n * P r / 2) * h5
  have hmono : MonotoneOn m (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr => (hmd r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun r hr => (hmd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro r hr
      rw [(hmd r hr).deriv]
      have := hpos r hr
      have hr' : (0 : ℝ) < r := hr
      positivity
  -- no mass flux at the origin
  have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨B, hB⟩ := hB
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 : Tendsto (fun r : ℝ => |r / 2 + U r| * B) (𝓝[>] 0) (𝓝 0) := by
      have := (((hid.div_const 2).add hU0).abs).mul_const B
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hB, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with r h2 h3 h4
    have h3' : (0 : ℝ) < r := h3
    have h5 : r ^ n ≤ 1 := pow_le_one₀ h3'.le h4.2.le
    have h6 : 0 ≤ r ^ n := by positivity
    rw [hm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h6, abs_of_nonneg (hpos r h3')]
    have h7 : P r * |r / 2 + U r| ≤ |r / 2 + U r| * B := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h8 : 0 ≤ P r * |r / 2 + U r| := mul_nonneg (hpos r h3') (abs_nonneg _)
    nlinarith
  have hmnn : ∀ r > 0, 0 ≤ m r := by
    intro r hr
    refine le_of_tendsto hm0 ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hmono hs.1 hr hs.2.le
  -- bounds near infinity
  obtain ⟨r₁, hr₁, hK⟩ : ∃ r₁ : ℝ, 1 ≤ r₁ ∧ ∀ r ≥ r₁, r * U r ≤ |Uinf| + 1 := by
    have h1 : ∀ᶠ r in atTop, r * U r < |Uinf| + 1 :=
      hUinf.eventually (gt_mem_nhds (by linarith [le_abs_self Uinf]))
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    exact ⟨max a 1, le_max_right _ _, fun r hr => (ha r ((le_max_left _ _).trans hr)).le⟩
  set K : ℝ := |Uinf| + 1 with hKdef
  have hK0 : 0 < K := by positivity
  -- the normalized square of the mass increases
  set v : ℝ → ℝ := fun r => (r ^ 2 + 2 * K) ^ (n + 1) with hv
  have hvpos : ∀ r, 0 < v r := fun r => by simp only [hv]; positivity
  have hvd : ∀ r, HasDerivAt v ((n + 1) * (r ^ 2 + 2 * K) ^ n * (2 * r)) r := by
    intro r
    have := ((hasDerivAt_pow 2 r).add_const (2 * K)).pow (n + 1)
    refine this.congr_deriv ?_
    push_cast
    simp
  have hqd : ∀ r > 0, HasDerivAt (fun r => m r ^ 2 / v r)
      ((2 * m r * ((n + 1) / 2 * (r ^ n * P r)) * v r
        - m r ^ 2 * ((n + 1) * (r ^ 2 + 2 * K) ^ n * (2 * r))) / v r ^ 2) r := by
    intro r hr
    have := ((hmd r hr).pow 2).div (hvd r) (hvpos r).ne'
    refine this.congr_deriv ?_
    simp
  have hqmono : MonotoneOn (fun r => m r ^ 2 / v r) (Ici r₁) := by
    have hp : ∀ r ∈ Ici r₁, 0 < r := fun r hr => by
      have : r₁ ≤ r := hr
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Ici r₁)
      (fun r hr => (hqd r (hp r hr)).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun r hr => (hqd r (hp r (interior_subset hr))).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr1 := interior_subset hr
      have hr0 := hp r hr1
      rw [(hqd r hr0).deriv]
      refine div_nonneg ?_ (by positivity)
      have h1 : 2 * m r * ((n + 1) / 2 * (r ^ n * P r)) * v r
          - m r ^ 2 * ((n + 1) * (r ^ 2 + 2 * K) ^ n * (2 * r)) =
          m r * (n + 1) * (r ^ 2 + 2 * K) ^ n * (r ^ n * P r) * (2 * (K - r * U r)) := by
        simp only [hv, hm]; ring
      rw [h1]
      have h2 := hK r hr1
      have h3 := hmnn r hr0
      have h4 := hpos r hr0
      have h5 : 0 ≤ K - r * U r := by linarith
      positivity
  have hqlim : ∀ r ≥ r₁, m r ^ 2 / v r ≤ (P r * (1 / 2 + K)) ^ 2 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    rw [div_le_iff₀ (hvpos r)]
    have h1 : m r ≤ r ^ (n + 1) * (P r * (1 / 2 + K)) := by
      have h2 : r / 2 + U r ≤ r * (1 / 2 + K) := by
        have h3 := hK r hr
        have h4 : U r ≤ r * K := by
          have h5 : r * U r ≤ r * (r * K) := by nlinarith [mul_pos hr0 hK0]
          exact le_of_mul_le_mul_left h5 hr0
        linarith
      calc m r ≤ r ^ n * (P r * (r * (1 / 2 + K))) := by
            simp only [hm]
            have := hpos r hr0
            gcongr
        _ = _ := by ring
    have h2 : m r ^ 2 ≤ (r ^ (n + 1) * (P r * (1 / 2 + K))) ^ 2 :=
      pow_le_pow_left₀ (hmnn r hr0) h1 2
    have h3 : (r ^ 2) ^ (n + 1) ≤ v r := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc m r ^ 2 ≤ _ := h2
      _ = (P r * (1 / 2 + K)) ^ 2 * (r ^ 2) ^ (n + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlarge : ∀ r ≥ r₁, m r = 0 := by
    intro r hr
    have h1 : Tendsto (fun s => (P s * (1 / 2 + K)) ^ 2) atTop (𝓝 0) := by
      have := (hPinf.mul_const (1 / 2 + K)).pow 2
      simpa using this
    have h2 : m r ^ 2 / v r ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop r] with s hs
      exact (hqmono hr (le_trans hr hs) hs).trans (hqlim s (le_trans hr hs))
    have h3 : m r ^ 2 ≤ 0 := by
      rw [div_le_iff₀ (hvpos r), zero_mul] at h2; exact h2
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  have hall : ∀ r > 0, m r = 0 := by
    intro r hr
    have h1 : m r ≤ m (max r r₁) := hmono hr (lt_of_lt_of_le hr (le_max_left _ _)) (le_max_left _ _)
    rw [hlarge _ (le_max_right _ _)] at h1
    exact le_antisymm h1 (hmnn r hr)
  intro r hr
  have h1 : HasDerivAt m 0 r := by
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact hall s hs
  have h2 := (hmd r hr).unique h1
  have h3 : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  have h4 : r ^ n ≠ 0 := by have : (0 : ℝ) < r := hr
                            positivity
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)).resolve_left h4

/-- the velocity of a vacuum profile vanishes -/
theorem velocity_zero (n : ℕ) (U U' U'' : ℝ → ℝ) (hU : ∀ r > 0, HasDerivAt U (U' r) r)
    (hU' : ∀ r > 0, HasDerivAt U' (U'' r) r)
    (heq : ∀ r > 0, U'' r + n / r * U' r - n / r ^ 2 * U r = 0) (hU0 : Tendsto U (𝓝[>] 0) (𝓝 0))
    {Uinf : ℝ} (hUinf : Tendsto (fun r => r * U r) atTop (𝓝 Uinf)) : ∀ r > 0, U r = 0 := by
  have hq : ∀ r > 0, HasDerivAt (fun r => U' r + n * (U r / r)) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h1 := (hU' r hr).add (((hU r hr).div (hasDerivAt_id r) hr0).const_mul (n : ℝ))
    refine h1.congr_deriv ?_
    rw [← heq r hr]; simp only [id]; field_simp; ring
  set a := U' 1 + n * (U 1 / 1) with ha
  have hqa : ∀ r > 0, U' r + n * (U r / r) = a := fun r hr => const_of_deriv hq hr one_pos
  have hs : ∀ r > 0, HasDerivAt (fun r => r ^ n * U r - a / (n + 1) * r ^ (n + 1)) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h1 := ((hasDerivAt_pow n r).mul (hU r hr)).sub
      ((hasDerivAt_pow (n + 1) r).const_mul (a / (n + 1)))
    refine h1.congr_deriv ?_
    have h4 : (n : ℝ) * r ^ (n - 1) = n / r * r ^ n := by
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    have h5 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [h4, ← hqa r hr, Nat.add_sub_cancel]; push_cast; field_simp; ring
  have hlim : Tendsto (fun r => r ^ n * U r - a / (n + 1) * r ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := ((hid.pow n).mul hU0).sub ((hid.pow (n + 1)).const_mul (a / (n + 1)))
    simpa using this
  have hzero : ∀ r > 0, r ^ n * U r - a / (n + 1) * r ^ (n + 1) = 0 := by
    intro r hr
    refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) hlim
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact const_of_deriv hs hr hs'
  have hUa : ∀ r > 0, U r = a / (n + 1) * r := by
    intro r hr
    have h1 := hzero r hr
    have h2 : r ^ n ≠ 0 := by have : (0 : ℝ) < r := hr
                              positivity
    have h3 : r ^ n * (U r - a / (n + 1) * r) = 0 := by rw [← h1]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2)
  have ha0 : a / (n + 1) = 0 := by
    have h1 : Tendsto (fun r : ℝ => r * U r * (r⁻¹ * r⁻¹)) atTop (𝓝 (Uinf * (0 * 0))) :=
      hUinf.mul (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
    rw [mul_zero, mul_zero] at h1
    refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) h1
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hUa r hr]; field_simp
  intro r hr
  rw [hUa r hr, ha0, zero_mul]

/-- the temperature of a vacuum profile at rest vanishes -/
theorem temperature_zero (n : ℕ) (T T' T'' : ℝ → ℝ) (hT : ∀ r > 0, HasDerivAt T (T' r) r)
    (hT' : ∀ r > 0, HasDerivAt T' (T'' r) r) (heq : ∀ r > 0, T'' r + n / r * T' r = 0)
    (hT0 : Tendsto T' (𝓝[>] 0) (𝓝 0)) {Tinf : ℝ}
    (hTinf : Tendsto (fun r => r ^ 2 * T r) atTop (𝓝 Tinf)) : ∀ r > 0, T r = 0 := by
  have hs : ∀ r > 0, HasDerivAt (fun r => r ^ n * T' r) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    refine ((hasDerivAt_pow n r).mul (hT' r hr)).congr_deriv ?_
    have h4 : (n : ℝ) * r ^ (n - 1) = n / r * r ^ n := by
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    have h5 := heq r hr
    rw [h4]; linear_combination r ^ n * h5
  have hlim : Tendsto (fun r => r ^ n * T' r) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := (hid.pow n).mul hT0
    simpa using this
  have hzero : ∀ r > 0, T' r = 0 := by
    intro r hr
    have h1 : r ^ n * T' r = 0 := by
      refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) hlim
      filter_upwards [self_mem_nhdsWithin] with s hs'
      exact const_of_deriv hs hr hs'
    have h2 : r ^ n ≠ 0 := by have : (0 : ℝ) < r := hr
                              positivity
    exact (mul_eq_zero.1 h1).resolve_left h2
  intro r hr
  have h1 : Tendsto (fun r : ℝ => r ^ 2 * T r * (r⁻¹ * r⁻¹)) atTop (𝓝 (Tinf * (0 * 0))) :=
    hTinf.mul (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
  rw [mul_zero, mul_zero] at h1
  refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) h1
  filter_upwards [eventually_gt_atTop 0] with s hs'
  have h2 : T r = T s := const_of_deriv (fun r hr => by have := hT r hr; rwa [hzero r hr] at this) hr hs'
  rw [h2]; field_simp

/-- finite mass forces the far-field density to vanish -/
theorem limit_zero (n : ℕ) (P : ℝ → ℝ) (hpos : ∀ r > 0, 0 ≤ P r) {Pinf : ℝ}
    (h : Tendsto P atTop (𝓝 Pinf))
    (hint : MeasureTheory.IntegrableOn (fun r => r ^ n * P r) (Ioi 0)) : Pinf = 0 := by
  by_contra hne
  have h0 : 0 ≤ Pinf := ge_of_tendsto h ((eventually_gt_atTop 0).mono fun r hr => hpos r hr)
  have h1 : 0 < Pinf := lt_of_le_of_ne h0 (Ne.symm hne)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self h1)))
  have h2 : MeasureTheory.IntegrableOn (fun _ : ℝ => Pinf / 2) (Ioi (max a 1)) := by
    refine MeasureTheory.Integrable.mono' (hint.mono_set (Ioi_subset_Ioi (by positivity)))
      (by fun_prop) ?_
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hr' : max a 1 < r := hr
    have h3 := ha r ((le_max_left _ _).trans hr'.le)
    have h4 : 1 ≤ r ^ n := one_le_pow₀ ((le_max_right a 1).trans hr'.le)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith
  rw [MeasureTheory.integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2; exact hne h2
  · simp at h2

end GW1911

open GW1911 Filter Set Topology OMA.S_arxiv_1911_00339_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00339_c2.main := by
  intro p P U Θ Pinf Uinf Tinf hP hU hT hpos hsys ⟨hB, hU0, hT0⟩ hPinf hUinf hTinf hcase
  obtain ⟨n, hn⟩ : ∃ n, p.d = n + 1 := ⟨p.d - 1, by have := p.d_pos; omega⟩
  have hn' : ((p.d : ℝ) - 1) = n := by rw [hn]; push_cast; ring
  rw [show p.d - 1 = n by omega] at hcase
  have hP0 : Pinf = 0 := hcase.elim id (limit_zero n P (fun r hr => (hpos r hr).1) hPinf)
  subst hP0
  have dP : ∀ r > 0, HasDerivAt P (deriv P r) r := fun r hr =>
    ((hP.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have d1 : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioi 0) → ∀ r > 0, HasDerivAt f (deriv f r) r :=
    fun f hf r hr =>
      ((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have d2 : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioi 0) → ∀ r > 0,
      HasDerivAt (deriv f) (deriv (deriv f) r) r := fun f hf r hr =>
    (((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have zP : ∀ r > 0, P r = 0 := by
    refine density_zero n P U _ _ dP (d1 U hU) (fun r hr => (hpos r hr).1) (fun r hr => ?_) hB hU0
      hPinf hUinf
    have := (hsys r hr).1
    rw [hn'] at this; exact this
  have dz : ∀ g : ℝ → ℝ, (∀ s > 0, g s = 0) → ∀ r > 0, deriv g r = 0 := by
    intro g hg r hr
    have : g =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hg s hs
    rw [this.deriv_eq, deriv_const]
  have zU : ∀ r > 0, U r = 0 := by
    refine velocity_zero n U _ _ (d1 U hU) (d2 U hU) (fun r hr => ?_) hU0 hUinf
    have h := (hsys r hr).2.1
    rw [dz (fun s => P s * U s) (fun s hs => by simp [zP s hs]) r hr,
      dz (fun s => P s * U s ^ 2) (fun s hs => by simp [zP s hs]) r hr,
      dz (fun s => P s * p.R * Θ s) (fun s hs => by simp [zP s hs]) r hr, zP r hr, hn'] at h
    simp only [mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left p.visc_pos.ne'
  have zT : ∀ r > 0, Θ r = 0 := by
    refine temperature_zero n Θ _ _ (d1 Θ hT) (d2 Θ hT) (fun r hr => ?_) hT0 hTinf
    have h := (hsys r hr).2.2
    simp only at h
    rw [dz (fun s => P s * (U s ^ 2 / 2 + p.CV * Θ s)) (fun s hs => by simp [zP s hs]) r hr,
      dz (fun s => U s * P s * (U s ^ 2 / 2 + p.CV * Θ s) + U s * P s * p.R * Θ s)
        (fun s hs => by simp [zP s hs]) r hr, zP r hr, zU r hr, dz U zU r hr, hn'] at h
    have h2 : p.κ * (deriv (deriv Θ) r + n / r * deriv Θ r) = 0 := by
      ring_nf at h ⊢; linarith
    exact (mul_eq_zero.1 h2).resolve_left p.κ_pos.ne'
  exact fun r hr => ⟨zP r hr, zU r hr, zT r hr⟩
