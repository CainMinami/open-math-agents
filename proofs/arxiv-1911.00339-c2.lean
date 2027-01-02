import OMAStatements.S_arxiv_1911_00339_c2
import Mathlib

namespace GW1911

open Filter Set Topology OMA.S_arxiv_1911_00339_c2

theorem hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem pow_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) : HasDerivAt (fun x => x ^ n) (n / r * r ^ n) r := by
  refine (hasDerivAt_pow n r).congr_deriv ?_
  have := hr.ne'
  cases n <;> simp [pow_succ]
  field_simp

/-- a function with zero derivative on the half line is constant there -/
theorem const_of_deriv {f : ℝ → ℝ} (h : ∀ r > 0, HasDerivAt f 0 r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f a = f b :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h x hx).deriv) ha hb

/-- such a function vanishes if it tends to `0` at the origin -/
theorem zero_of_deriv {f : ℝ → ℝ} (h : ∀ r > 0, HasDerivAt f 0 r) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) : f r = 0 :=
  (tendsto_nhds_unique h0 (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun _ hs => const_of_deriv h hr hs))).symm

/-- a multiple of `r ^ 2` with a finite limit at infinity is zero -/
theorem coef_zero {f : ℝ → ℝ} {L c : ℝ} (h : Tendsto f atTop (𝓝 L)) (e : ∀ r > 0, f r = c * r ^ 2) :
    c = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr => by
    simp [e r hr, hr.ne'])) (h.div_atTop (tendsto_pow_atTop two_ne_zero))

/-- the mass balance: if the density tends to `0` at infinity, it vanishes -/
theorem density_zero (n : ℕ) (P U P' U' : ℝ → ℝ) (hP : ∀ r > 0, HasDerivAt P (P' r) r)
    (hU : ∀ r > 0, HasDerivAt U (U' r) r) (hpos : ∀ r > 0, 0 ≤ P r)
    (heq : ∀ r > 0, 1 / 2 * r * P' r + P' r * U r + P r * (U' r + n / r * U r) = 0)
    (hB : ∃ B, ∀ᶠ r in 𝓝[>] 0, P r ≤ B) (hU0 : Tendsto U (𝓝[>] 0) (𝓝 0))
    (hPinf : Tendsto P atTop (𝓝 0)) {Uinf : ℝ} (hUinf : Tendsto (fun r => r * U r) atTop (𝓝 Uinf)) :
    ∀ r > 0, P r = 0 := by
  set m : ℝ → ℝ := fun r => r ^ n * P r * (r / 2 + U r) with hm
  have hmd : ∀ r > 0, HasDerivAt m ((n + 1) / 2 * (r ^ n * P r)) r := by
    intro r hr
    refine (((pow_deriv n hr).fun_mul (hP r hr)).fun_mul
      (((hasDerivAt_id' r).div_const 2).fun_add (hU r hr))).congr_deriv ?_
    linear_combination r ^ n * heq r hr + r ^ n * P r / 2 * div_mul_cancel₀ (n : ℝ) hr.ne'
  have hmono : MonotoneOn m (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun r hr => (hmd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hmd r (interior_subset hr)).hasDerivWithinAt) fun r hr => by
        replace hr : 0 < r := interior_subset hr
        have := hpos r hr
        positivity
  have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨B, hB⟩ := hB
    refine bdd_le_mul_tendsto_zero (b := 0) (B := B) ?_ ?_ (by simpa using (hid.div_const 2).add hU0)
    all_goals filter_upwards [hB, Ioo_mem_nhdsGT one_pos] with r h2 h4
    · exact mul_nonneg (pow_nonneg h4.1.le _) (hpos r h4.1)
    · exact (mul_le_of_le_one_left (hpos r h4.1) (pow_le_one₀ h4.1.le h4.2.le)).trans h2
  have hmnn : ∀ r > 0, 0 ≤ m r := fun r hr =>
    le_of_tendsto hm0 (eventually_of_mem (Ioo_mem_nhdsGT hr) fun s hs => hmono hs.1 hr hs.2.le)
  obtain ⟨K, hK⟩ := exists_gt |Uinf|
  have hK0 : 0 < K := (abs_nonneg _).trans_lt hK
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1
    ((hUinf.eventually_le_const ((le_abs_self _).trans_lt hK)).and (eventually_ge_atTop 1))
  have hp : ∀ r ≥ r₁, 0 < r := fun r hr => one_pos.trans_le (hr₁ r hr).2
  set q : ℝ → ℝ := fun r => m r ^ 2 / (r ^ 2 + 2 * K) ^ (n + 1) with hq
  have hqd : ∀ r > 0, HasDerivAt q (m r * (n + 1) * (r ^ 2 + 2 * K) ^ n * (r ^ n * P r) * (2 * (K - r * U r))
      / ((r ^ 2 + 2 * K) ^ (n + 1)) ^ 2) r := fun r hr => by
    refine (((hmd r hr).fun_pow 2).fun_div (((hasDerivAt_pow 2 r).add_const _).fun_pow (n + 1))
      (by positivity)).congr_deriv ?_
    congr 1
    simp [hm]
    ring
  have hqmono : MonotoneOn q (Ici r₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r₁)
      (fun r hr => (hqd r (hp r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (hqd r (hp r (interior_subset hr))).hasDerivWithinAt) fun r hr => by
        replace hr : r₁ ≤ r := interior_subset hr
        have := hp r hr
        have := hmnn r this
        have := hpos r (hp r hr)
        have : 0 ≤ K - r * U r := sub_nonneg.2 (hr₁ r hr).1
        positivity
  have hqlim : ∀ r ≥ r₁, q r ≤ (P r * (1 + K)) ^ 2 := by
    intro r hr
    have hr0 := hp r hr
    have := hpos r hr0
    have h0 := le_mul_of_one_le_left hK0.le (hr₁ r hr).2
    have h1 : r / 2 + U r ≤ r * (1 + K) := by
      linarith [le_of_mul_le_mul_left ((hr₁ r hr).1.trans h0) hr0]
    have h2 : m r ≤ r ^ n * P r * (r * (1 + K)) := by simp only [hm]; gcongr
    refine div_le_of_le_mul₀ (by positivity) (sq_nonneg _) ?_
    calc m r ^ 2 ≤ (r ^ n * P r * (r * (1 + K))) ^ 2 := pow_le_pow_left₀ (hmnn r hr0) h2 2
      _ = (P r * (1 + K)) ^ 2 * (r ^ 2) ^ (n + 1) := by ring
      _ ≤ _ := by gcongr; linarith
  have hlarge : ∀ r ≥ r₁, m r = 0 := by
    intro r hr
    have h : q r ≤ 0 := by
      refine ge_of_tendsto (by simpa using (hPinf.mul_const (1 + K)).pow 2) ?_
      filter_upwards [eventually_ge_atTop r] with s hs
      exact (hqmono hr (hr.trans hs) hs).trans (hqlim s (hr.trans hs))
    have := hp r hr
    simpa using (div_le_iff₀ (by positivity)).1 h
  have hall : ∀ r > 0, m r = 0 := fun r hr => le_antisymm
    ((hmono hr (hr.trans_le (le_max_left _ _)) (le_max_left r r₁)).trans_eq (hlarge _ (le_max_right _ _)))
    (hmnn r hr)
  intro r hr
  have h := (hmd r hr).unique
    ((hasDerivAt_const r 0).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hr) hall))
  simpa [hr.ne', Nat.cast_add_one_ne_zero] using h

/-- the velocity of a vacuum profile vanishes -/
theorem velocity_zero (n : ℕ) (U U' U'' : ℝ → ℝ) (hU : ∀ r > 0, HasDerivAt U (U' r) r)
    (hU' : ∀ r > 0, HasDerivAt U' (U'' r) r)
    (heq : ∀ r > 0, U'' r + n / r * U' r - n / r ^ 2 * U r = 0) (hU0 : Tendsto U (𝓝[>] 0) (𝓝 0))
    {Uinf : ℝ} (hUinf : Tendsto (fun r => r * U r) atTop (𝓝 Uinf)) : ∀ r > 0, U r = 0 := by
  have hq : ∀ r > 0, HasDerivAt (fun r => U' r + n * (U r / r)) 0 r := by
    intro r hr
    have := hr.ne'
    refine ((hU' r hr).fun_add (((hU r hr).fun_div (hasDerivAt_id' r) this).const_mul _)).congr_deriv ?_
    rw [← heq r hr]; field_simp; ring
  obtain ⟨a, hqa⟩ : ∃ a, ∀ r > 0, U' r + n * (U r / r) = a := ⟨_, fun r hr => const_of_deriv hq hr one_pos⟩
  have hUa : ∀ r > 0, U r = a / (n + 1) * r := by
    intro r hr
    have h := zero_of_deriv (f := fun r => r ^ n * (U r - a / (n + 1) * r)) (fun r hr => by
      have := hr.ne'
      refine ((pow_deriv n hr).fun_mul ((hU r hr).fun_sub ((hasDerivAt_id' r).const_mul _))).congr_deriv ?_
      rw [← hqa r hr]; field_simp; ring)
      (by simpa using (hid.pow n).mul (hU0.sub (hid.const_mul (a / (n + 1))))) hr
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero n hr.ne'))
  have ha0 : a / (n + 1) = 0 := coef_zero hUinf fun r hr => by rw [hUa r hr]; ring
  exact fun r hr => by rw [hUa r hr, ha0, zero_mul]

/-- the temperature of a vacuum profile at rest vanishes -/
theorem temperature_zero (n : ℕ) (T T' T'' : ℝ → ℝ) (hT : ∀ r > 0, HasDerivAt T (T' r) r)
    (hT' : ∀ r > 0, HasDerivAt T' (T'' r) r) (heq : ∀ r > 0, T'' r + n / r * T' r = 0)
    (hT0 : Tendsto T' (𝓝[>] 0) (𝓝 0)) {Tinf : ℝ}
    (hTinf : Tendsto (fun r => r ^ 2 * T r) atTop (𝓝 Tinf)) : ∀ r > 0, T r = 0 := by
  have hzero : ∀ r > 0, HasDerivAt T 0 r := by
    intro r hr
    have h := zero_of_deriv (f := fun r => r ^ n * T' r) (fun r hr => by
      refine ((pow_deriv n hr).fun_mul (hT' r hr)).congr_deriv ?_
      linear_combination r ^ n * heq r hr) (by simpa using (hid.pow n).mul hT0) hr
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero n hr.ne') ▸ hT r hr
  exact fun r hr => coef_zero hTinf fun s hs => by rw [const_of_deriv hzero hs hr, mul_comm]

/-- finite mass forces the far-field density to vanish -/
theorem limit_zero (n : ℕ) (P : ℝ → ℝ) (hpos : ∀ r > 0, 0 ≤ P r) {Pinf : ℝ}
    (h : Tendsto P atTop (𝓝 Pinf))
    (hint : MeasureTheory.IntegrableOn (fun r => r ^ n * P r) (Ioi 0)) : Pinf = 0 := by
  by_contra hne
  have h1 : 0 < Pinf := (ge_of_tendsto h ((eventually_gt_atTop 0).mono hpos)).lt_of_ne' hne
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually_const_lt (half_lt_self h1))
  have h2 : MeasureTheory.IntegrableOn (fun _ : ℝ => Pinf / 2) (Ioi (max a 1)) := by
    refine MeasureTheory.Integrable.mono' (hint.mono_set (Ioi_subset_Ioi (by positivity))) (by fun_prop) ?_
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun r (hr : max a 1 < r) => ?_
    have := ha r ((le_max_left _ _).trans hr.le)
    have : 1 ≤ r ^ n := one_le_pow₀ ((le_max_right a 1).trans hr.le)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith
  simp [MeasureTheory.integrableOn_const_iff, hne] at h2

end GW1911

open GW1911 Filter Set Topology OMA.S_arxiv_1911_00339_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00339_c2.main := by
  intro p P U Θ Pinf Uinf Tinf hP hU hT hpos hsys ⟨hB, hU0, hT0⟩ hPinf hUinf hTinf hcase
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' p.d_pos
  have hn' : (p.d : ℝ) - 1 = n := by simp [hn]
  rw [hn, Nat.add_sub_cancel] at hcase
  obtain rfl : Pinf = 0 := hcase.elim id (limit_zero n P (fun r hr => (hpos r hr).1) hPinf)
  have d1 : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) → ∀ r > 0, HasDerivAt f (deriv f r) r :=
    fun f hf r hr => ((hf.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  have d2 : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioi 0) → ∀ r > 0, HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    fun f hf => d1 _ (hf.deriv_of_isOpen isOpen_Ioi (by norm_num))
  have dU := d1 U (hU.of_le one_le_two)
  have zP : ∀ r > 0, P r = 0 :=
    density_zero n P U _ _ (d1 P hP) dU (fun r hr => (hpos r hr).1) (fun r hr => hn' ▸ (hsys r hr).1) hB hU0
      hPinf hUinf
  have dz : ∀ g : ℝ → ℝ, (∀ s > 0, g s = 0) → ∀ r > 0, deriv g r = 0 := fun g hg r hr => by
    rw [EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hr) hg : g =ᶠ[𝓝 r] fun _ => 0), deriv_const]
  have zU : ∀ r > 0, U r = 0 :=
    velocity_zero n U _ _ dU (d2 U hU) (fun r hr => by
      simpa +contextual [dz, zP, hr, hn', p.visc_pos.ne'] using (hsys r hr).2.1) hU0 hUinf
  have zT : ∀ r > 0, Θ r = 0 :=
    temperature_zero n Θ _ _ (d1 Θ (hT.of_le one_le_two)) (d2 Θ hT) (fun r hr => by
      simpa +contextual [dz, zP, zU, hr, hn', p.κ_pos.ne'] using (hsys r hr).2.2) hT0 hTinf
  exact fun r hr => ⟨zP r hr, zU r hr, zT r hr⟩
