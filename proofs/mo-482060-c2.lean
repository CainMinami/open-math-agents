import OMAStatements.S_mo_482060_c2
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_482060_c2
open scoped NNReal ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private def K := variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1)

private lemma moments {Y : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P) :
    MemLp (fun ω => Y ω ^ 2) 2 P ∧ (∫ ω, Y ω ^ 2 ∂P) = v ∧
    variance (fun ω => Y ω ^ 2) P = (v : ℝ)^2 * K := by
  have hm := h.aemeasurable
  constructor
  · rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hp : MemLp Y (↑(4 : ℕ) : ℝ≥0∞) P := by
      have hp := memLp_id_gaussianReal' (μ := 0) (v := v) (↑(4 : ℕ)) (by simp)
      rw [← h.map_eq, memLp_map_measure_iff (by fun_prop) hm] at hp
      exact hp
    convert hp.integrable_norm_pow (by decide) using 1
    ext ω
    rw [Real.norm_eq_abs, ← pow_mul, show 2 * 2 = 4 by decide, Even.pow_abs (by decide : Even 4)]
  constructor
  · have hv := h.variance_eq
    rw [variance_id_gaussianReal, variance_eq_integral hm, h.integral_eq,
      integral_id_gaussianReal] at hv
    simpa using hv
  · change variance ((fun x : ℝ => x^2) ∘ Y) P = _
    rw [← variance_map (by fun_prop) hm, h.map_eq]
    have he : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
    rw [← he, variance_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_pow, Real.sq_sqrt v.coe_nonneg]
    exact variance_const_mul _ _ _

private lemma telescope (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (w (i+1) - w i) * w i) =
      (w n ^ 2 - w 0 ^ 2 - ∑ i ∈ Finset.range n, (w (i+1) - w i)^2) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul,
    ← Finset.sum_range_sub (fun i => w i ^ 2) n, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

variable [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}

private lemma mse (h : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    let err := itoError W (fun s ω => F s (W s ω)) t n
    Integrable err P ∧ (∫ ω, err ω ∂P) = ((t : ℝ)^2 * K / 4) / n := by
  let v : ℝ≥0 := t / n
  let g := grid t n
  let D := fun (i : ℕ) (ω : Ω) => W (g (i+1)) ω - W (g i) ω
  let Y := fun i ω => D i ω ^ 2
  let Q := ∑ i ∈ Finset.range n, Y i
  have law (i : ℕ) : HasLaw (D i) (gaussianReal 0 v) P := by
    have hd : nndist (g (i+1) : ℝ) (g i : ℝ) = v := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      change |(↑(v * ↑(i+1)) : ℝ) - ↑(v * ↑i)| = _
      push_cast
      rw [show (v : ℝ) * (i + 1) - v * i = v by ring, abs_of_nonneg v.coe_nonneg]
    rw [← hd]
    exact h.hasLaw_sub _ _
  have lp (i : ℕ) : MemLp (Y i) 2 P := (moments (law i)).1
  have qlp : MemLp Q 2 P := memLp_finsetSum' _ (fun i _ => lp i)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have mean : (∫ ω, Q ω ∂P) = (t : ℝ) := by
    simp only [Q, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (lp i).integrable (by norm_num))]
    have hy (i : ℕ) : (∫ ω, Y i ω ∂P) = (v : ℝ) := (moments (law i)).2.1
    simp [hy, v]
    <;> field_simp
  have ind : iIndepFun D P := h.hasIndepIncrements.nat (t := g) (by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (zero_le : 0 ≤ v))
  have var : variance Q P = n * ((v : ℝ)^2 * K) := by
    unfold Q
    rw [IndepFun.variance_sum (fun i _ => lp i)]
    · have hy (i : ℕ) : variance (Y i) P = (v : ℝ)^2 * K := (moments (law i)).2.2
      simp [hy]
    · intro i _ j _ hij
      exact (ind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have g0 : g 0 = 0 := by simp [g, grid]
  have gn : g n = t := by
    exact div_mul_cancel₀ t (by positivity : (n : ℝ≥0) ≠ 0)
  have he : itoError W (fun s ω => F s (W s ω)) t n =
      fun ω => (1 / 4 : ℝ) * (Q ω - (t : ℝ)) ^ 2 := by
    funext ω
    simp only [itoError, F, V, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      NNReal.coe_zero, Q, Finset.sum_apply, Y, D]
    rw [Finset.sum_range_sub (fun i => W (g i) ω), telescope (fun i => W (g i) ω), gn, g0]
    ring
  dsimp only
  rw [he]
  constructor
  · exact ((qlp.sub (memLp_const (t : ℝ))).integrable_sq).const_mul _
  · rw [variance_eq_integral qlp.aemeasurable, mean] at var
    rw [integral_const_mul, var]
    simp only [v, NNReal.coe_div, NNReal.coe_natCast]
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_482060_c2.main := by
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop
  refine ⟨?_, by simp [curve], ?_, hc, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [V, Prod.dist_eq, dist_nonneg]
  · intro s
    have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
      convert! ((hasDerivAt_id' s).pow 2).div_const 2 using 1 <;> norm_num <;> ring
    exact (hasDerivAt_id' s).prodMk hd
  · intro Ω m P p W h
    refine ⟨?_, fun t => ?_⟩
    · filter_upwards [h.cont, h.eval_zero_ae_eq_zero] with ω hw hz
      refine ⟨hc.comp (continuous_id.prodMk hw), by simp [F, curve, hz], ?_⟩
      intro t ht hm
      obtain ⟨s, hs⟩ := hm
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      simp only [curve, F] at h1 h2
      rw [h1] at h2
      linarith [show (0 : ℝ) < t by exact_mod_cast ht]
    · constructor
      · filter_upwards [eventually_gt_atTop 0] with n hn using (mse h t n hn).1
      · apply (tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ)^2 * K / 4)).congr'
        filter_upwards [eventually_gt_atTop 0] with n hn using (mse h t n hn).2.symm
end
