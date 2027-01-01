import OMAStatements.S_mo_229786_c2

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_229786_c2
open scoped NNReal

private lemma variation (f : ℕ → ℝ) {a b i j : ℕ}
    (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) (h : i ≤ j) :
    |f j - f i| ≤ ∑ k ∈ Ico a b, |f (k+1) - f k| := by
  have he : ∑ k ∈ Ico i j, (f (k+1) - f k) = f j - f i := by
    rw [sum_Ico_eq_sub _ h, sum_range_sub, sum_range_sub]
    ring
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (by
    intros; exact abs_nonneg _))
  exact Ico_subset_Ico (mem_Icc.mp hi).1 (mem_Icc.mp hj).2

private lemma exp_bound (s : Finset ℕ) (hs : s.card = 10) (d : ℕ → ℝ)
    {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ ∑ i ∈ s, |d i|) :
    10 * Real.exp (t*r/10) ≤
      ∑ i ∈ s, (Real.exp (t*d i) + Real.exp (-t*d i)) := by
  have h := convexOn_exp.map_sum_le (t := s) (w := fun _ => (1/10 : ℝ))
    (p := fun i => t * |d i|) (by intros; norm_num) (by norm_num [hs])
    (by intros; exact Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  have h' : Real.exp (t*r/10) ≤ Real.exp (1/10 * (t * ∑ i ∈ s, |d i|)) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hr ht])
  refine le_trans (b := ∑ i ∈ s, Real.exp (t * |d i|)) (by linarith [h'.trans h]) ?_
  refine sum_le_sum fun i _ => ?_
  rcases le_total 0 (d i) with hi | hi
  · rw [abs_of_nonneg hi]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hi, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem OMA.solution : type_of% @OMA.S_mo_229786_c2.main := by
  intro Ω m μ _ F X hX n hn a v V hV hD r hr
  let s := Ico (n-10) n
  let D := fun (i : ℕ) (ω : Ω) => X (i+1) ω - X i ω
  have hs : s.card = 10 := by unfold s; rw [Nat.card_Ico]; omega
  have hm (i : ℕ) : AEMeasurable (D i) μ :=
    ((hX.integrable (i+1)).sub (hX.integrable i)).aemeasurable
  have law (i : ℕ) (hi : i ∈ s) : μ.map (D i) = gaussianReal 0 (v i) := by
    have he := hX.setIntegral_eq (Nat.le_succ i) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at he
    have ha : a i = 0 := by
      calc
        a i = ∫ x, x ∂(μ.map (D i)) := by
          rw [show μ.map (D i) = _ from (hD i hi).1, integral_id_gaussianReal]
        _ = ∫ ω, D i ω ∂μ := integral_map (hm i) measurable_id.aestronglyMeasurable
        _ = 0 := by
          dsimp [D]
          rw [integral_sub (hX.integrable _) (hX.integrable _), he, sub_self]
    exact (hD i hi).1.trans (by rw [ha])
  constructor
  · intro i hi
    rw [← law i hi, measureReal_def, Measure.map_apply_of_aemeasurable (hm i)
      (show MeasurableSet {x : ℝ | r ≤ |x|} from measurableSet_le measurable_const measurable_id.abs)]
    refine measureReal_mono (μ := μ) (s₁ := D i ⁻¹' {x | r ≤ |x|}) ?_
    intro ω hω
    have h₀ : i ∈ Icc (n-10) n := by simp only [mem_Ico, mem_Icc] at hi ⊢; omega
    have h₁ : i+1 ∈ Icc (n-10) n := by simp only [mem_Ico, mem_Icc] at hi ⊢; omega
    change r ≤ |X (i+1) ω - X i ω| at hω
    refine hω.trans (abs_le.mpr ?_)
    dsimp [windowRange]
    constructor <;> linarith [le_sup' (fun k => X k ω) h₀, le_sup' (fun k => X k ω) h₁,
      inf'_le (fun k => X k ω) h₀, inf'_le (fun k => X k ω) h₁]
  let t := r / (10 * V)
  have ht : 0 ≤ t := by unfold t; positivity
  let Y := fun i ω => Real.exp (t * D i ω) + Real.exp (-t * D i ω)
  have hint (i : ℕ) (hi : i ∈ s) (u : ℝ) :
      Integrable (fun ω => Real.exp (u * D i ω)) μ := by
    rw [← mgf_pos_iff, mgf_gaussianReal (law i hi)]
    exact Real.exp_pos _
  have hY (i : ℕ) (hi : i ∈ s) : Integrable (Y i) μ :=
    (hint i hi t).add (hint i hi (-t))
  have hsum : (∫ ω, ∑ i ∈ s, Y i ω ∂μ) ≤ 10 * (2 * Real.exp (V*t^2/2)) := by
    rw [integral_finsetSum s hY]
    calc
      _ ≤ ∑ _i ∈ s, 2 * Real.exp (V*t^2/2) := by
        refine sum_le_sum fun i hi => ?_
        unfold Y
        rw [integral_add (hint i hi t) (hint i hi (-t))]
        change mgf (D i) μ t + mgf (D i) μ (-t) ≤ _
        rw [mgf_gaussianReal (law i hi), mgf_gaussianReal (law i hi), neg_sq,
          zero_mul, zero_mul, zero_add, ← two_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hD i hi).2
            (sq_nonneg t)) (by norm_num))) (by norm_num)
      _ = _ := by simp [hs]
  have hinc : {ω | r ≤ windowRange X n ω} ⊆
      {ω | 10 * Real.exp (t*r/10) ≤ ∑ i ∈ s, Y i ω} := by
    intro ω hω
    apply exp_bound s hs (fun i => D i ω) ht
    refine (show r ≤ windowRange X n ω from hω).trans ?_
    have hne := nonempty_Icc.mpr (Nat.sub_le n 10)
    obtain ⟨i, hi, ei⟩ := exists_mem_eq_sup' hne (fun k => X k ω)
    obtain ⟨j, hj, ej⟩ := exists_mem_eq_inf' hne (fun k => X k ω)
    dsimp [windowRange]
    rw [ei, ej]
    refine (le_abs_self _).trans ?_
    rcases le_total j i with h | h
    · exact variation (fun k => X k ω) hj hi h
    · rw [abs_sub_comm]
      exact variation (fun k => X k ω) hi hj h
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => ∑ i ∈ s, Y i ω)
    (Filter.Eventually.of_forall fun ω => sum_nonneg fun i _ =>
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (integrable_finsetSum s hY) (10 * Real.exp (t*r/10))
  apply le_of_mul_le_mul_left _ (show 0 < 10 * Real.exp (t*r/10) by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hinc) (by positivity)).trans
    ((hmark.trans hsum).trans_eq ?_)
  have he : V*t^2/2 = t*r/10 + -(r^2)/(200*V) := by
    unfold t
    field_simp
    ring
  rw [he, Real.exp_add]
  ring
