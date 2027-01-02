import OMAStatements.S_mo_357570_c2

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace unitInterval

namespace OMA.S_mo_357570_c2

noncomputable section

variable {k : ℕ} {ρ : Measure (Vec k)} {F : Vec k → ℂ} {g : Vec k → ℝ}

def wave (u x : Vec k) : ℂ := Complex.exp (⟪x, u⟫ * Complex.I)

def point (w x : Vec k) : I :=
  ⟨(1 + Real.sin ⟪x, w⟫) / 2, by
    constructor
    · linarith [Real.neg_one_le_sin ⟪x, w⟫]
    · linarith [Real.sin_le_one ⟪x, w⟫]⟩

lemma point_cont (w : Vec k) : Continuous (point w) := by
  unfold point
  fun_prop

def Represents (ρ : Measure (Vec k)) (F : Vec k → ℂ) (g : Vec k → ℝ) : Prop :=
  Integrable g ρ ∧ ∀ u, F u = ∫ x, wave u x * (g x : ℂ) ∂ρ

lemma phase_int (hg : Integrable g ρ) (u : Vec k) :
    Integrable (fun x => wave u x * (g x : ℂ)) ρ := by
  refine hg.ofReal.bdd_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
  · unfold wave
    fun_prop
  · simp [wave]

lemma Represents.shifted (h : Represents ρ F g) (w : Vec k) :
    Represents ρ (shift w F) (fun x => (point w x : ℝ) * g x) := by
  constructor
  · refine h.1.bdd_mul (c := 1) (continuous_subtype_val.comp (point_cont w)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (point w x).property.1]
    exact (point w x).property.2
  intro u
  have hi := phase_int h.1
  have hs : Integrable (fun x => wave (u - w) x * (g x : ℂ) -
      wave (u + w) x * (g x : ℂ)) ρ := (hi (u - w)).sub (hi (u + w))
  rw [shift, h.2, h.2, h.2, ← integral_sub (hi _) (hi _), ← integral_mul_const,
    ← integral_div, ← integral_add (hi u) ((hs.mul_const Complex.I).div_const 2), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave, point, inner_neg_right, inner_add_right, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, add_mul,
    sub_eq_add_neg, Complex.exp_add, neg_mul]
  ring

lemma Represents.iter (h : Represents ρ F g) (w : Vec k) (d : ℕ) :
    Represents ρ ((shift w)^[d] F) (fun x => (point w x : ℝ) ^ d * g x) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simpa only [pow_succ', mul_assoc] using ih.shifted w

lemma linear_comb {α : Type} [Fintype α] (A : α → Vec k → ℂ) (b : α → Vec k → ℝ)
    (c : α → ℝ) (h : ∀ j, Represents ρ (A j) (b j)) :
    Represents ρ (fun u => ∑ j, (c j : ℂ) * A j u) (fun x => ∑ j, c j * b j x) := by
  constructor
  · exact integrable_finsetSum _ fun j _ => (h j).1.const_mul _
  intro u
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => phase_int ((h j).1.const_mul (c j)) u)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h j).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.ofReal_mul]
  ring

def payoff (m a : ℝ) (ha : 0 < a) : C(I, ℝ) :=
  ⟨fun y => |m * (2 * (y : ℝ) - 1)| ^ a,
    (Real.continuous_rpow_const ha.le).comp (by fun_prop : Continuous
      (fun y : I => |m * (2 * (y : ℝ) - 1)|))⟩

lemma Represents.mixed (h : Represents ρ F g) (n : ℕ) (m a : ℝ) (ha : 0 < a) (w : Vec k) :
    Represents ρ (mix n m a w F)
      (fun x => bernsteinApproximation n (payoff m a ha) (point w x) * g x) := by
  have hn (x : Vec k) : (point (-w) x : ℝ) = 1 - (point w x : ℝ) := by
    simp only [point, inner_neg_right, Real.sin_neg]
    ring
  have he (x : Vec k) :
      bernsteinApproximation n (payoff m a ha) (point w x) * g x =
      ∑ j : Fin (n+1), ((n.choose j : ℝ) * |m * (2 * (j.val : ℝ) / n - 1)| ^ a) *
        ((point w x : ℝ) ^ j.val * ((point (-w) x : ℝ) ^ (n - j.val) * g x)) := by
    rw [bernsteinApproximation.apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, bernstein_apply, hn, payoff, ContinuousMap.coe_mk, bernstein.z,
      ← mul_div_assoc]
    ring
  simp_rw [he]
  exact linear_comb _ _ _ (fun j => (h.iter (-w) (n - j.val)).iter w j.val)

def freq (m : ℕ) (i : Fin k) : Vec k := EuclideanSpace.single i (m : ℝ)⁻¹

variable {μ : Vec k} {S : Matrix (Fin k) (Fin k) ℝ} {ν : Fin k → ℝ}

def approx (ν : Fin k → ℝ) (hν : ∀ i, 0 < ν i) (m n : ℕ) (i : Fin k) (x : Vec k) : ℝ :=
  bernsteinApproximation n (payoff m (ν i) (hν i)) (point (freq m i) x)

lemma sample_eq (hS : S.PosSemidef) (hν : ∀ i, 0 < ν i) (m n : ℕ) :
    samples μ S ν m n =
      ∫ x, ∏ i, approx ν hν m n i x ∂multivariateGaussian μ S := by
  have aux (l : List (Fin k)) :
      Represents (multivariateGaussian μ S)
        (l.foldr (fun i => mix n m (ν i) (freq m i))
          (fun u : Vec k => Complex.exp (⟪u, μ⟫ * Complex.I - u ⬝ᵥ S *ᵥ u / 2)))
        (fun x => (l.map (fun i => approx ν hν m n i x)).prod) := by
    induction l with
    | nil =>
      constructor
      · simp
      intro u
      simpa [wave, charFun_apply] using
        (charFun_multivariateGaussian (μ := μ) hS u).symm
    | cons i l ih =>
      simpa only [List.foldr_cons, List.map_cons, List.prod_cons, approx] using
        ih.mixed n m (ν i) (hν i) (freq m i)
  have h := (aux (List.finRange k)).2 0
  simpa only [samples, freq, wave, inner_zero_right, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, integral_complex_ofReal, Complex.ofReal_re, Fin.prod_univ_def]
    using congrArg Complex.re h

lemma bern_bound (n : ℕ) (f : C(I, ℝ)) (z : I) :
    |bernsteinApproximation n f z| ≤ ‖f‖ := by
  rw [bernsteinApproximation.apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin (n+1), bernstein n j z * ‖f‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [smul_eq_mul, abs_mul, abs_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (bernstein.z j)) bernstein_nonneg
    _ = ‖f‖ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]

def truncMoment (ν : Fin k → ℝ) (m : ℕ) (x : Vec k) : ℝ :=
  ∏ i, |(m : ℝ) * Real.sin (x i / m)| ^ ν i

lemma inner_limit (hS : S.PosSemidef) (hν : ∀ i, 0 < ν i) (m : ℕ) :
    Tendsto (samples μ S ν m) atTop
      (𝓝 (∫ x, truncMoment ν m x ∂multivariateGaussian μ S)) := by
  have he : samples μ S ν m = (fun n => ∫ x, ∏ i, approx ν hν m n i x
      ∂multivariateGaussian μ S) := funext (sample_eq hS hν m)
  rw [he]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => ∏ i, ‖payoff m (ν i) (hν i)‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    apply Continuous.aestronglyMeasurable
    exact continuous_finsetProd _ fun i _ =>
      (bernsteinApproximation n _).continuous.comp (point_cont _)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => bern_bound _ _ _
  filter_upwards with x
  unfold truncMoment
  refine tendsto_finsetProd _ fun i _ => ?_
  have ht := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (bernsteinApproximation_uniform (payoff m (ν i) (hν i)))).tendsto_at (point (freq m i) x)
  have hp : payoff m (ν i) (hν i) (point (freq m i) x) =
      |(m : ℝ) * Real.sin (x i / m)| ^ ν i := by
    simp only [payoff, ContinuousMap.coe_mk, point, freq, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, div_eq_mul_inv]
    ring_nf
  rw [hp] at ht
  exact ht

lemma scaled_eq {m : ℕ} (hm : m ≠ 0) (y : ℝ) :
    (m : ℝ) * Real.sin (y / m) = y * Real.sinc (y / m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.sinc_of_ne_zero (div_ne_zero hy hm')]
  field_simp

lemma scaled_bound (m : ℕ) (y : ℝ) : |(m : ℝ) * Real.sin (y / m)| ≤ |y| := by
  by_cases hm : m = 0
  · simp [hm]
  rw [scaled_eq hm, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

lemma scaled_limit (y : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * Real.sin (y / m)) atTop (𝓝 y) := by
  have h := (Real.continuous_sinc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat y)
  have h' := h.const_mul y
  rw [Real.sinc_zero, mul_one] at h'
  exact h'.congr' ((eventually_ne_atTop 0).mono fun m hm => (scaled_eq hm y).symm)

lemma moment_int [IsGaussian ρ] (hν : ∀ i, 0 < ν i) :
    Integrable (fun x : Vec k => ∏ i, |x i| ^ ν i) ρ := by
  have hn : 0 ≤ ∑ i, ν i := Finset.sum_nonneg fun i _ => (hν i).le
  have hb : Integrable (fun x : Vec k => ‖x‖ ^ (∑ i, ν i)) ρ := by
    simpa only [id_eq, ENNReal.toReal_ofReal hn] using
      (IsGaussian.memLp_id ρ (ENNReal.ofReal (∑ i, ν i)) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  refine hb.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · refine continuous_finsetProd _ fun i _ => (Real.continuous_rpow_const (hν i).le).comp ?_
    exact (show Continuous (fun x : Vec k => |x i|) by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, Finset.abs_prod,
    Real.rpow_sum_of_nonneg (norm_nonneg x) (fun i _ => (hν i).le)]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le x i) (hν i).le

lemma outer_limit [IsGaussian ρ] (hν : ∀ i, 0 < ν i) :
    Tendsto (fun m => ∫ x, truncMoment ν m x ∂ρ) atTop
      (𝓝 (∫ x : Vec k, ∏ i, |x i| ^ ν i ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence _ ?_ (moment_int hν) ?_ ?_
  · intro m
    apply Continuous.aestronglyMeasurable
    unfold truncMoment
    refine continuous_finsetProd _ fun i _ => (Real.continuous_rpow_const (hν i).le).comp ?_
    exact (show Continuous (fun x : Vec k => |(m : ℝ) * Real.sin (x i / m)|) by fun_prop)
  · intro m
    filter_upwards with x
    rw [truncMoment, Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (scaled_bound m (x i)) (hν i).le
  filter_upwards with x
  unfold truncMoment
  exact tendsto_finsetProd _ fun i _ => (scaled_limit (x i)).abs.rpow_const (Or.inr (hν i).le)

end

end OMA.S_mo_357570_c2

open OMA.S_mo_357570_c2

theorem OMA.solution : type_of% @OMA.S_mo_357570_c2.main := by
  intro k μ S ν hS hν
  exact ⟨moment_int hν, fun m => ∫ x, truncMoment ν m x ∂multivariateGaussian μ S,
    inner_limit hS hν, outer_limit hν⟩

