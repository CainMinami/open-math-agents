import OMAStatements.S_mo_202502_c2
open MeasureTheory ProbabilityTheory Set OMA.S_mo_202502_c2

private theorem sharp (x y p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ μ ν : Measure ℝ, MGFOrder μ ν ∧ μ.real (Ioi x) = 1 ∧ ν.real (Ioi y) = p := by
  let a := max x y + 1
  let z := y + (a - y) / p
  have hx : x < a := by unfold a; linarith [le_max_left x y]
  have hy : y < a := by unfold a; linarith [le_max_right x y]
  have hz : y < z := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hy) hp)
  have hq : 0 ≤ 1 - p := by linarith
  let ν := ENNReal.ofReal (1-p) • Measure.dirac y + ENNReal.ofReal p • Measure.dirac z
  refine ⟨Measure.dirac a, ν, ⟨inferInstance, ⟨?_⟩, ?_⟩, ?_, ?_⟩
  · simp [ν, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add hq hp.le]
  · intro t ht
    let f := fun w : ℝ => Real.exp (t * w)
    have hi (w r : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac w) :=
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_dirac (by finiteness), (hi y (1-p)).add_measure (hi z p), ?_⟩
    change (∫ w, f w ∂Measure.dirac a) ≤ ∫ w, f w ∂ν
    unfold ν
    rw [integral_add_measure (hi y (1-p)) (hi z p), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp.le]
    have he : (1-p) * (t*y) + p * (t*z) = t*a := by
      unfold z
      field_simp
      ring
    have hc := convexOn_exp.2 (mem_univ (t*y)) (mem_univ (t*z)) hq hp.le (by ring)
    simp only [smul_eq_mul, he] at hc
    exact hc
  · simp [Measure.real, hx]
  · simp [ν, Measure.real, Measure.add_apply, Measure.smul_apply, hz, hp.le]

theorem OMA.solution : type_of% @OMA.S_mo_202502_c2.main := by
  refine ⟨?_, sharp⟩
  intro μ ν h b d hd
  obtain ⟨hμ,hν,hm⟩ := h
  constructor
  · let u := Real.log 4 / d
    have hu : 0 < u := div_pos (Real.log_pos (by norm_num)) hd
    have hj := (hm u hu).2.1
    have hn : 0 ≤ mgf id ν u := integral_nonneg (fun _ => (Real.exp_pos _).le)
    refine ⟨Real.exp (-u*b) * mgf id ν u, mul_nonneg (Real.exp_pos _).le hn, ?_⟩
    intro n
    refine (measureReal_mono (μ := ν) (show Ioi (b+n*d) ⊆ {z : ℝ | b+n*d ≤ id z} from
      fun z hz => show b+n*d ≤ z from (show b+n*d < z from hz).le)).trans
      ((measure_ge_le_exp_mul_mgf (X := id) (b+n*d) hu.le hj).trans_eq ?_)
    have he : -u * (b+n*d) = -u*b - n * Real.log 4 := by
      unfold u
      field_simp
      ring
    rw [he, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    ring
  intro p hp H x
  let t := Real.log 2 / d
  have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) hd
  obtain ⟨hi,hj,ho⟩ := hm t ht
  let F := fun n : ℕ => (Ioi (b + n*d)).indicator (fun _ : ℝ => (2:ℝ)^n)
  have pos (n : ℕ) (z : ℝ) : 0 ≤ F n z := indicator_nonneg (fun _ _ => by positivity) _
  have fi (n : ℕ) : Integrable (F n) ν :=
    (integrable_const _).indicator measurableSet_Ioi
  have val (n : ℕ) : (∫ z, F n z ∂ν) ≤ p * (1/2:ℝ)^n := by
    unfold F
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (H n) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul, div_pow, one_pow]
    field_simp
  have geo : HasSum (fun n : ℕ => p * (1/2:ℝ)^n) (2*p) := by
    rw [show 2*p = p * (1 - (1/2:ℝ))⁻¹ by ring]
    exact (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left p
  let G := fun n : ℕ => fun z : ℝ => min (Real.exp (t*z)) (Real.exp (t*b) * 2^n)
  have grid (n : ℕ) : Real.exp (t*(b+n*d)) = Real.exp (t*b) * 2^n := by
    rw [mul_add, Real.exp_add, show t * (n*d) = n * Real.log 2 by
      unfold t
      field_simp, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have bound (z : ℝ) (n : ℕ) :
      G n z ≤ Real.exp (t*b) * (1 + ∑ i ∈ Finset.range n, F i z) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one]
      exact (min_le_right _ _).trans (by simp)
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, mul_add (Real.exp _) (1 + _)]
      refine le_trans ?_ (add_le_add ih (le_refl _))
      by_cases hn : z ≤ b + n*d
      · have hl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ht.le)
        rw [grid] at hl
        unfold G
        rw [min_eq_left hl]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (Real.exp_pos _).le (pos n z)))
      · have hl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lt_of_not_ge hn).le ht.le)
        rw [grid] at hl
        have hf : F n z = 2^n := indicator_of_mem (show z ∈ Ioi (b+n*d) from lt_of_not_ge hn) _
        unfold G
        rw [min_eq_right hl, hf]
        exact (min_le_right _ _).trans_eq (by ring)
  have gi (n : ℕ) : Integrable (G n) ν := hj.inf (integrable_const _)
  have lim : Filter.Tendsto (fun n => ∫ z, G n z ∂ν) Filter.atTop
      (nhds (mgf id ν t)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => Real.exp (t*z))
      (fun n => (gi n).aestronglyMeasurable) hj _
    · filter_upwards with z
      obtain ⟨N,hN⟩ := exists_nat_gt ((z-b)/d)
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hzn : z ≤ b + n*d := by
        have hlt := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn : (N:ℝ) ≤ n))
        linarith
      unfold G
      rw [← grid, min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzn ht.le))]
      rfl
    · intro n
      filter_upwards with z
      unfold G
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_left _ _
  have hm' : mgf id ν t ≤ Real.exp (t*b) * (1 + 2*p) := by
    apply le_of_tendsto lim
    filter_upwards with n
    have si := integrable_finsetSum (Finset.range n) (fun i _ => fi i)
    refine (integral_mono (gi n) (((integrable_const (1:ℝ)).add si).const_mul (Real.exp (t*b)))
      (fun z => bound z n)).trans ?_
    simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_const _) si]
    rw [integral_finsetSum _ (fun i _ => fi i)]
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
    exact (Finset.sum_le_sum (fun i _ => val i)).trans
      ((geo.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq geo.tsum_eq)
  refine (measureReal_mono (μ := μ) (show Ioi x ⊆ {z : ℝ | x ≤ id z} from
    fun z hz => show x ≤ z from (show x < z from hz).le)).trans ((measure_ge_le_exp_mul_mgf (X := id) x ht.le hi).trans ?_)
  refine (mul_le_mul_of_nonneg_left (ho.trans hm') (Real.exp_pos _).le).trans_eq ?_
  change _ = _ * Real.exp (t*(b-x))
  rw [show t*(b-x) = -t*x + t*b by ring, Real.exp_add]
  ring
