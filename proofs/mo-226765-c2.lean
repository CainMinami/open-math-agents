import OMAStatements.S_mo_226765_c2

open Filter MeasureTheory Topology OMA.S_mo_226765_c2

private theorem panel (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a b : ℝ) (hab : b = a + 1) :
    |(u a + u b) / 2 - (∫ t in a..b, u t) - (deriv u b - deriv u a) / 16| ≤
      (1 / 16 : ℝ) * ∫ t in a..b, |iteratedDeriv 2 u t| := by
  let K : ℝ → ℝ := fun t => (t - a - 1/2)^2 / 2 - 1/16
  let L : ℝ → ℝ := fun t => t - a - 1/2
  have hK : ∀ t, HasDerivAt K (L t) t := by
    intro t
    unfold K L
    have h := (((((hasDerivAt_id' t).sub_const a).sub_const (1/2)).pow 2).div_const 2).sub_const (1/16)
    norm_num at h
    exact h.sub_const (1/16)
  have hL : ∀ t, HasDerivAt L 1 t := fun t =>
    ((hasDerivAt_id' t).sub_const a).sub_const (1/2)
  have cK : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun t => (hL t).continuousAt
  have cu := hu.continuous
  have du := hu.differentiable (by simp)
  have ddu : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hu.differentiable_iteratedDeriv 1 (by simp)
  have c2 := hu.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have h2 (t : ℝ) : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (ddu t).hasDerivAt
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hK t) (fun t _ => h2 t) (cL.intervalIntegrable a b)
    (c2.intervalIntegrable a b)
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => (1 : ℝ)) (fun t _ => hL t) (fun t _ => (du t).hasDerivAt)
    (continuous_const.intervalIntegrable a b) (ddu.continuous.intervalIntegrable a b)
  simp only [one_mul] at e2
  have eq : (u a + u b) / 2 - (∫ t in a..b, u t) - (deriv u b - deriv u a) / 16 =
      -(∫ t in a..b, K t * iteratedDeriv 2 u t) := by
    rw [e1, e2, show K b = 1/16 by unfold K; rw [hab]; ring,
      show K a = 1/16 by unfold K; ring, show L b = 1/2 by unfold L; rw [hab]; ring,
      show L a = -1/2 by unfold L; ring]
    ring
  have ab : a ≤ b := by linarith
  rw [eq, abs_neg, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ab).trans ?_
  refine intervalIntegral.integral_mono_on ab ((cK.mul c2).abs.intervalIntegrable a b)
    ((continuous_const.mul c2.abs).intervalIntegrable a b) ?_
  intro t ht
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold K
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (t - a - 1/2)]
  · have h := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    rw [hab] at h
    nlinarith

private theorem finiteEstimate (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (N : ℕ) :
    |partialSum u N - (∫ t in -(N : ℝ)..N, u t) - (u (-N) + u N) / 2 -
      (deriv u N - deriv u (-N)) / 16| ≤
      (1 / 16 : ℝ) * ∫ t in -(N : ℝ)..N, |iteratedDeriv 2 u t| := by
  induction N with
  | zero => simp [partialSum]
  | succ n ih =>
    have left := panel u hu (-(↑n + 1)) (-n) (by ring)
    have right := panel u hu n (↑n + 1) rfl
    have split (v : ℝ → ℝ) (cv : Continuous v) :
        (∫ t in -(↑n + 1)..(↑n + 1 : ℝ), v t) =
        (∫ t in -(↑n + 1)..-(n : ℝ), v t) + (∫ t in -(n : ℝ)..n, v t) +
          (∫ t in (n : ℝ)..↑n + 1, v t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (cv.intervalIntegrable _ _)
        (cv.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (cv.intervalIntegrable _ _) (cv.intervalIntegrable _ _)]
    have c2 := hu.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    rw [Nat.cast_succ, split u hu.continuous, split _ c2.abs]
    simp only [partialSum, Finset.sum_range_succ] at ih ⊢
    rw [abs_le] at left right ih ⊢
    constructor <;> linarith only [left.1, left.2, right.1, right.2, ih.1, ih.2]

theorem OMA.solution : type_of% @OMA.S_mo_226765_c2.main := by
  intro f S I smooth _bounded decay sums integrals x
  let u : ℝ → ℝ := fun z => f z x
  have hp : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hp
  have h0 : Tendsto u atTop (𝓝 0) ∧ Tendsto u atBot (𝓝 0) := by
    simpa only [iteratedDeriv_zero] using decay 0 x
  have h1 : Tendsto (deriv u) atTop (𝓝 0) ∧ Tendsto (deriv u) atBot (𝓝 0) := by
    simpa only [iteratedDeriv_one] using decay 1 x
  have lim := (((sums x).sub ((integrals x).comp hp)).sub
    (((h0.2.comp hm).add (h0.1.comp hp)).div_const 2)).sub
      (((h1.1.comp hp).sub (h1.2.comp hm)).div_const 16)
  simp only [zero_add, zero_div, sub_zero] at lim
  apply le_of_tendsto (ENNReal.tendsto_ofReal lim.abs)
  filter_upwards with n
  exact (ENNReal.ofReal_le_ofReal (finiteEstimate u (smooth x) n)).trans
    (le_iSup (fun T : ℝ => ENNReal.ofReal ((1 / 16 : ℝ) *
        ∫ z in -T..T, |iteratedDeriv 2 u z|)) (n : ℝ))
