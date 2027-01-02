import OMAStatements.S_mo_135954_c2

open OMA.S_mo_135954_c2 Filter Topology

private theorem exactSteps (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (h : ∀ (s : ℝ) (x : E), ∃! y, Sol F y ∧ y s = x)
    (τ : ℕ → ℝ) :
    ∃ G : ℕ → E → E, Dual F τ (fun u => ∀ n, u (n+1) - u n = G n (u n)) := by
  choose flow hf using fun s x => (h s x).exists
  refine ⟨fun n x => flow (τ n) x (τ (n+1)) - x, ?_, ?_, ?_⟩
  · intro y hy n
    have e := (h (τ n) (y (τ n))).unique (hf _ _) ⟨hy, rfl⟩
    simp only [Function.comp_apply, e]
  · intro y hy z hz he
    exact (h (τ 0) (z (τ 0))).unique ⟨hy, congrFun he 0⟩ ⟨hz, rfl⟩
  · intro u hu
    let y := flow (τ 0) (u 0)
    have hy : Sol F y := (hf _ _).1
    refine ⟨y, hy, ?_⟩
    funext n
    change y (τ n) = u n
    induction n with
    | zero => exact (hf _ _).2
    | succ n ih =>
      have e := (h (τ n) (u n)).unique (hf _ _) ⟨hy, ih⟩
      have step : u (n+1) = flow (τ n) (u n) (τ (n+1)) := sub_left_inj.mp (hu n)
      rw [step, e]

private theorem ramp (x : ℝ) :
    HasDerivAt (fun r : ℝ => max r 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with r hr
    simp [max_eq_right (le_of_lt hr)]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul,
      mul_zero]
    have ht : Tendsto (fun r : ℝ => max r 0) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hc : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds
      simpa only [max_self] using h0.max hc
    apply ht.congr'
    filter_upwards with r
    rcases le_or_gt r 0 with hr | hr
    · simp [max_eq_right hr]
    · rw [max_eq_left hr.le, sq, inv_mul_cancel_left₀ hr.ne']
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with r hr
    simp [max_eq_left (le_of_lt hr)]

private noncomputable def fieldODE (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (0, 4 * (p.1 - t) * Real.sqrt p.2)

private noncomputable def pulse (a b t : ℝ) : ℝ × ℝ :=
  ((a + b) / 2, max ((t - a) * (b - t)) 0 ^ 2)

private theorem pulseSol (a b : ℝ) : Sol fieldODE (pulse a b) := by
  intro t
  have hd := ((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).const_sub b)
  have hp := (ramp _).comp t hd
  unfold pulse fieldODE
  rw [Real.sqrt_sq (le_max_right _ _)]
  apply (hasDerivAt_const t ((a + b) / 2)).prodMk
  rw [show 4 * ((a + b) / 2 - t) * max ((t - a) * (b - t)) 0 =
      2 * max ((t - a) * (b - t)) 0 * (1 * (b - t) + (t - a) * -1) by ring]
  exact hp

theorem OMA.solution : type_of% @OMA.S_mo_135954_c2.main := by
  refine ⟨fun E _ _ F h τ _ => exactSteps E F h τ, fieldODE, ?_, ?_⟩
  · unfold Function.uncurry fieldODE
    fun_prop
  intro τ hτ
  let a := τ 0
  let b := τ 1
  let c := (a + b) / 2
  let y := pulse a b
  let z := fun _ : ℝ => (c, (0 : ℝ))
  have hab : a < b := hτ (by decide : 0 < 1)
  have hy : Sol fieldODE y := pulseSol a b
  have hz : Sol fieldODE z := by
    intro t
    simpa [fieldODE, z] using
      (hasDerivAt_const t c).prodMk (hasDerivAt_const t (0 : ℝ))
  have outside (t : ℝ) (h : t ≤ a ∨ b ≤ t) : y t = z t := by
    have hn : (t - a) * (b - t) ≤ 0 := by
      rcases h with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    simp [y, z, pulse, c, max_eq_right hn]
  have same : y ∘ τ = z ∘ τ := by
    funext n
    apply outside
    cases n with
    | zero => exact Or.inl le_rfl
    | succ n => exact Or.inr (hτ.monotone (Nat.succ_le_succ (Nat.zero_le n)))
  have diff : y c ≠ z c := by
    have hp : 0 < (c - a) * (b - c) :=
      mul_pos (by unfold c; linarith) (by unfold c; linarith)
    intro e
    have he := congrArg Prod.snd e
    change max ((c - a) * (b - c)) 0 ^ 2 = 0 at he
    rw [max_eq_left hp.le] at he
    exact (pow_pos hp 2).ne' he
  refine ⟨?_, y, z, hy, hz, same, diff, ?_⟩
  · intro D hD
    exact diff (congrFun (hD.2.1 hy hz same) c)
  · intro ha
    have he : y =ᶠ[𝓝 (a - 1)] z := by
      filter_upwards [gt_mem_nhds (show a - 1 < a by linarith)] with t ht
      exact outside t (.inl (le_of_lt ht))
    have hz' : AnalyticOnNhd ℝ z Set.univ := analyticOnNhd_const
    exact diff (ha.eqOn_of_preconnected_of_eventuallyEq hz' isPreconnected_univ
      (Set.mem_univ _) he (Set.mem_univ c))
