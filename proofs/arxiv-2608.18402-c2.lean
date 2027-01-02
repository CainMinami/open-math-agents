import OMAStatements.S_arxiv_2608_18402_c2
import Mathlib

/-!
Proof of arxiv-2608.18402-c2. Source of the argument: Spencer Compton and Tselil Schramm, Algorithms
for adaptive and heteroskedastic linear regression at the computational threshold,
https://arxiv.org/abs/2608.18402 (the remark after the definition of planted linear regression, and
the proof of the theorem with label thm:no-m-est).

Outline. Everything is done for a fixed set S of noiseless samples and then averaged.
Part (1): d rows of the design are almost surely linearly independent. If b fits the d + 1 samples
of T and u = b - beta, then <X_i, u> = eps_i on T. If T has a noisy index j, then X_j is a linear
combination of the other d rows, so eps_j would be a fixed linear combination of the other eps_i,
which has probability zero. So T lies in S, and u is orthogonal to d independent rows: u = 0.
Part (2): with g_i = rho'(eps_i) for i outside S, g_i = 0 on S and Z = sum g_i X_i, the first order
condition at beta in the direction Z gives |Z|^2 <= R sum_(i in S) |<X_i, Z>|, where R is the largest
one-sided slope of rho at 0 in absolute value. Chernoff bounds give |Z|^2 >= a d |g|^2,
|g|^2 >= R^2 a (n - m) and sum_(i in S) |<X_i, Z>| <= t m |Z| up to the stated probability, which is
absurd for R > 0 and small m. For R = 0 one gets g = 0, and then a small shift of beta is also a
minimizer.
-/

namespace PlantedLR

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2608_18402_c2
open scoped ENNReal

/-- Chernoff bound on a product space. -/
lemma chern {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (φ : E → ℝ) (hφ : Measurable φ) (A B : ℝ)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ENNReal.ofReal (Real.exp (-A))) :
    (Measure.pi fun _ : ι => μ) {x | -B * Fintype.card ι ≤ ∑ i, φ (x i)} ≤
      ENNReal.ofReal (Real.exp (-(A - B) * Fintype.card ι)) := by
  have hind : iIndepFun (fun (i : ι) (x : ι → E) => ENNReal.ofReal (Real.exp (φ (x i))))
      (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ y => ENNReal.ofReal (Real.exp (φ y)))
      (fun _ => (by fun_prop : Measurable fun y => ENNReal.ofReal (Real.exp (φ y))).aemeasurable)
  have h1 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind (by fun_prop)
  have h2 : ∀ i : ι, ∫⁻ x : ι → E, ENNReal.ofReal (Real.exp (φ (x i))) ∂(Measure.pi fun _ : ι => μ)
      ≤ ENNReal.ofReal (Real.exp (-A)) := by
    intro i
    have := (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp
      (f := fun y => ENNReal.ofReal (Real.exp (φ y))) (by fun_prop)
    simp only [Function.eval] at this
    rw [this]; exact h
  have h3 : ∫⁻ x : ι → E, ENNReal.ofReal (Real.exp (∑ i, φ (x i))) ∂(Measure.pi fun _ : ι => μ)
      ≤ ENNReal.ofReal (Real.exp (-A * Fintype.card ι)) := by
    calc _ = ∫⁻ x : ι → E, ∏ i, ENNReal.ofReal (Real.exp (φ (x i)))
          ∂(Measure.pi fun _ : ι => μ) := by
          congr 1; ext x
          rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      _ ≤ ∏ i : ι, ENNReal.ofReal (Real.exp (-A)) := by
          rw [h1]; exact Finset.prod_le_prod' fun i _ => h2 i
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_nat_mul]
          congr 2; ring
  have h4 := mul_meas_ge_le_lintegral₀ (μ := Measure.pi fun _ : ι => μ)
    (f := fun x : ι → E => ENNReal.ofReal (Real.exp (∑ i, φ (x i))))
    (by fun_prop : Measurable fun x : ι → E =>
      ENNReal.ofReal (Real.exp (∑ i, φ (x i)))).aemeasurable (ENNReal.ofReal (Real.exp (-B * Fintype.card ι)))
  have h5 : {x : ι → E | -B * Fintype.card ι ≤ ∑ i, φ (x i)} ⊆
      {x | ENNReal.ofReal (Real.exp (-B * Fintype.card ι)) ≤
        ENNReal.ofReal (Real.exp (∑ i, φ (x i)))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)
  have h6 := (mul_le_mul_right (measure_mono h5 (μ := Measure.pi fun _ : ι => μ))
    (ENNReal.ofReal (Real.exp (-B * Fintype.card ι)))).trans (h4.trans h3)
  have hpos : ENNReal.ofReal (Real.exp (-B * Fintype.card ι)) ≠ 0 := by
    simp [Real.exp_pos]
  calc _ = (ENNReal.ofReal (Real.exp (-B * Fintype.card ι)))⁻¹ *
        (ENNReal.ofReal (Real.exp (-B * Fintype.card ι)) *
        (Measure.pi fun _ : ι => μ) {x | -B * Fintype.card ι ≤ ∑ i, φ (x i)}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (-B * Fintype.card ι)))⁻¹ *
        ENNReal.ofReal (Real.exp (-A * Fintype.card ι)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

/-- If all slices over the coordinates in `S` are small, the set is small. -/
lemma slice {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι)
    (s : Set (∀ i, E i)) (hs : MeasurableSet s) (B : ℝ≥0∞)
    (h : ∀ x, (Measure.pi fun i : S => μ i) {y | Function.updateFinset x S y ∈ s} ≤ B) :
    Measure.pi μ s ≤ B := by
  have h1 := lintegral_le_of_lmarginal_le (μ := μ) S (f := s.indicator 1) (g := fun _ => B)
    (measurable_one.indicator hs) measurable_const ?_
  · simpa [lintegral_indicator_one hs] using h1
  · intro x
    have hm : MeasurableSet {y : ∀ i : S, E i | Function.updateFinset x S y ∈ s} :=
      measurable_updateFinset hs
    have e : (fun y : ∀ i : S, E i => s.indicator (1 : (∀ i, E i) → ℝ≥0∞)
        (Function.updateFinset x S y)) =
        {y : ∀ i : S, E i | Function.updateFinset x S y ∈ s}.indicator 1 := by
      ext y; simp [Set.indicator]
    simp only [lmarginal]
    rw [e, lintegral_indicator_one hm, lintegral_const, measure_univ, mul_one]
    exact h x

/-- If all slices over one coordinate are null, the set is null. -/
lemma slice1 {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (a : ι)
    (s : Set (∀ i, E i)) (hs : MeasurableSet s)
    (h : ∀ x, μ a {y | Function.update x a y ∈ s} = 0) :
    Measure.pi μ s = 0 := by
  have h1 := lintegral_le_of_lmarginal_le (μ := μ) {a} (f := s.indicator 1) (g := fun _ => 0)
    (measurable_one.indicator hs) measurable_const ?_
  · simpa [lintegral_indicator_one hs] using h1
  · intro x
    have hm : MeasurableSet {y : E a | Function.update x a y ∈ s} :=
      measurable_update x hs
    have e : (fun y : E a => s.indicator (1 : (∀ i, E i) → ℝ≥0∞)
        (Function.update x a y)) =
        {y : E a | Function.update x a y ∈ s}.indicator 1 := by
      ext y; simp [Set.indicator]
    rw [lmarginal_singleton]
    simp only [e, lintegral_indicator_one hm, h x]
    simp

/-- A linear functional with unit coefficient vector of a standard Gaussian vector is `N(0,1)`. -/
lemma lin_law {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => ∑ i, v i * x i) =
      gaussianReal 0 1 := by
  have hl : ∀ i : ι, HasLaw (fun x : ι → ℝ => x i) (gaussianReal 0 1)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    fun i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw
  have hg : ∀ i : ι, HasGaussianLaw (fun x : ι → ℝ => v i * x i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro i
    exact (gaussianReal_const_mul (hl i) (v i)).hasGaussianLaw
  have hi : iIndepFun (fun (i : ι) (x : ι → ℝ) => v i * x i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun i y => v i * y) (fun i => (by fun_prop : Measurable fun y => v i * y).aemeasurable)
  have h := iIndepFun.hasGaussianLaw_fun_sum hg hi
  rw [h.map_eq_gaussianReal]
  have hm : ∀ i : ι, ∫ x : ι → ℝ, v i * x i ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
    intro i
    rw [integral_const_mul, (hl i).integral_eq]
    simp
  have hvar : Var[fun x : ι → ℝ => ∑ i, v i * x i; Measure.pi fun _ : ι => gaussianReal 0 1] = 1 := by
    have : (fun x : ι → ℝ => ∑ i, v i * x i) = ∑ i, fun x : ι → ℝ => v i * x i := by
      ext x; simp
    rw [this, IndepFun.variance_sum (fun i _ => (hg i).memLp_two)
      (fun i _ j _ hij => hi.indepFun hij), ← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_const_mul, (hl i).variance_eq]
    simp
  rw [hvar, integral_finsetSum _ (fun i _ => (hg i).integrable)]
  simp [hm]

/-- Exponential moments of a nonnegative function, strictly below one. -/
lemma small_mgf (φ : ℝ → ℝ) (_hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x)
    (hp : volume {x | 0 < φ x} ≠ 0) :
    ∃ a > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (-(2 * a))) := by
  have hlt : ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂(gaussianReal 0 1) < 1 := by
    have h1 : ∫⁻ _x : ℝ, (1 : ℝ≥0∞) ∂(gaussianReal 0 1) = 1 := by simp
    rw [← h1]
    have hle : ∀ x, ENNReal.ofReal (Real.exp (-φ x)) ≤ 1 := by
      intro x
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith [h0 x]))
    refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt (by fun_prop) ?_
      (Filter.Eventually.of_forall hle) ?_
    · exact ne_top_of_le_ne_top (by simp) (lintegral_mono hle)
    · intro hcon
      apply hp
      apply gaussianReal_absolutelyContinuous' 0 one_ne_zero
      refine measure_mono_null ?_ hcon
      intro x hx
      show ¬ ¬ ENNReal.ofReal (Real.exp (-φ x)) ≠ 1
      rw [not_not, ← ENNReal.ofReal_one]
      refine ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_).ne
      have hx' : 0 < φ x := hx
      exact Real.exp_lt_one_iff.2 (by linarith)
  set I := ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂(gaussianReal 0 1)
  set k := max I.toReal (1/2) with hk
  have hIt : I ≠ ⊤ := hlt.ne_top
  have hI1 : I.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hIt (by simp)).2 hlt
  have hk1 : k < 1 := max_lt hI1 (by norm_num)
  have hk0 : 0 < k := lt_max_of_lt_right (by norm_num)
  refine ⟨-Real.log k / 2, by have := Real.log_neg hk0 hk1; linarith, ?_⟩
  have : -(2 * (-Real.log k / 2)) = Real.log k := by ring
  rw [this, Real.exp_log hk0, ← ENNReal.ofReal_toReal hIt]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Exponential moment of the absolute value. -/
lemma abs_mgf : ∃ A : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp |x|) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (-A)) := by
  have hi : Integrable (fun x => Real.exp |x|) (gaussianReal 0 1) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
    refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := Real.exp_pos (-1 * x); simp only [one_mul]; linarith
    · have := Real.exp_pos (1 * x); simp only [neg_mul, one_mul] at *; linarith
  refine ⟨-Real.log (max (∫ x, Real.exp |x| ∂(gaussianReal 0 1)) 1), ?_⟩
  rw [neg_neg, Real.exp_log (lt_max_of_lt_right one_pos),
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

instance noise_prob {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    IsProbabilityMeasure (if i ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1) := by
  split <;> infer_instance

instance (n d : ℕ) : IsProbabilityMeasure (designLaw n d) := by
  unfold designLaw; infer_instance

instance (n : ℕ) (S : Finset (Fin n)) : IsProbabilityMeasure (noiseLaw n S) := by
  unfold noiseLaw; infer_instance

lemma design_transpose (n d : ℕ) :
    (designLaw n d).map (fun X j i => X i j) = designLaw d n := by
  have e : ∀ a b : ℕ, designLaw a b = (Measure.infinitePi fun _ : Fin a × Fin b =>
      gaussianReal 0 1).map (MeasurableEquiv.curry (Fin a) (Fin b) ℝ) := by
    intro a b
    have := Measure.infinitePi_map_curry (ι := Fin a) (κ := Fin b) (X := ℝ)
      (fun _ _ => gaussianReal 0 1)
    rw [this]
    simp only [Measure.infinitePi_eq_pi]
    rfl
  rw [e n d, e d n]
  have h2 := Measure.map_infinitePi_infinitePi_of_inj (ι := Fin n × Fin d)
    (α := Fin d × Fin n) (Ω := fun _ => ℝ) (P := fun _ => gaussianReal 0 1)
    (f := Prod.swap) Prod.swap_injective
  rw [← h2, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma ev2 : ∃ a > (0:ℝ), ∀ (n d : ℕ) (g : Fin n → ℝ),
    designLaw n d {X | ∑ j, (∑ i, g i * X i j) ^ 2 < a * d * ∑ i, g i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-a * d)) := by
  obtain ⟨a, ha, h⟩ := small_mgf (fun x => x ^ 2) (by fun_prop) (fun x => sq_nonneg x) (by
    have : (Set.Ioo (0:ℝ) 1) ⊆ {x : ℝ | 0 < x ^ 2} := fun x hx => by
      have := hx.1; show 0 < x ^ 2; positivity
    intro hc
    have := measure_mono_null this hc
    simp at this)
  refine ⟨a, ha, fun n d g => ?_⟩
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (g i) : 0 ≤ ∑ i, g i ^ 2).eq_or_lt with hq | hq
  · have : {X : Fin n → Fin d → ℝ | ∑ j, (∑ i, g i * X i j) ^ 2 < a * d * ∑ i, g i ^ 2} = ∅ := by
      rw [← hq]
      ext X
      simp only [mul_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [this]; simp
  · set q := ∑ i, g i ^ 2 with hqd
    set v : Fin n → ℝ := fun i => g i / √q with hvd
    have hv : ∑ i, v i ^ 2 = 1 := by
      simp only [hvd, div_pow, Real.sq_sqrt hq.le, ← Finset.sum_div]
      exact div_self hq.ne'
    have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ i, v i * x i) ^ 2))
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (-(2 * a))) := by
      rw [← lin_law v hv, lintegral_map (by fun_prop) (by fun_prop)] at h
      exact h
    have h4 := chern (ι := Fin d) (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun x => -(∑ i, v i * x i) ^ 2) (by fun_prop) (2 * a) a h3
    rw [Fintype.card_fin] at h4
    have hm : MeasurableSet {Y : Fin d → Fin n → ℝ | ∑ j, (∑ i, g i * Y j i) ^ 2 < a * d * q} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have h5 : designLaw n d {X | ∑ j, (∑ i, g i * X i j) ^ 2 < a * d * q} =
        designLaw d n {Y | ∑ j, (∑ i, g i * Y j i) ^ 2 < a * d * q} := by
      rw [← design_transpose n d, Measure.map_apply (by fun_prop) hm]
      rfl
    rw [h5]
    refine (measure_mono ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith))))
    intro Y hY
    have hY' : ∑ j, (∑ i, g i * Y j i) ^ 2 < a * d * q := hY
    show -a * d ≤ ∑ j, -(∑ i, v i * Y j i) ^ 2
    have h6 : ∀ j, (∑ i, v i * Y j i) ^ 2 = (∑ i, g i * Y j i) ^ 2 / q := by
      intro j
      have : ∑ i, v i * Y j i = (∑ i, g i * Y j i) / √q := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [hvd]; ring
      rw [this, div_pow, Real.sq_sqrt hq.le]
    simp only [h6, Finset.sum_neg_distrib, ← Finset.sum_div]
    have : (∑ j, (∑ i, g i * Y j i) ^ 2) / q ≤ a * d := by
      rw [div_le_iff₀ hq]; exact hY'.le
    linarith

lemma ev3 : ∃ t > (0:ℝ), ∀ (n d : ℕ) (S : Finset (Fin n)) (g : Fin n → ℝ), (∀ i ∈ S, g i = 0) →
    designLaw n d {X | t * S.card * √(∑ j, (∑ i, g i * X i j) ^ 2) <
      ∑ i ∈ S, |∑ j, X i j * ∑ k, g k * X k j|} ≤ ENNReal.ofReal (Real.exp (-(S.card : ℝ))) := by
  obtain ⟨A, hA⟩ := abs_mgf
  refine ⟨1 + |A|, by positivity, fun n d S g hg => ?_⟩
  refine slice (fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1) S _
    (measurableSet_lt (by fun_prop) (by fun_prop)) _ ?_
  intro x
  have hz : ∀ (y : ∀ _ : S, Fin d → ℝ) (j : Fin d),
      ∑ i, g i * Function.updateFinset x S y i j = ∑ i, g i * x i j := by
    intro y j
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hg i hi]
    · simp [Function.updateFinset, hi]
  set z : Fin d → ℝ := fun j => ∑ i, g i * x i j with hzd
  have hset : {y : ∀ _ : S, Fin d → ℝ | Function.updateFinset x S y ∈
      {X : Fin n → Fin d → ℝ | (1 + |A|) * S.card * √(∑ j, (∑ i, g i * X i j) ^ 2) <
      ∑ i ∈ S, |∑ j, X i j * ∑ k, g k * X k j|}} =
      {y | (1 + |A|) * S.card * √(∑ j, z j ^ 2) < ∑ i : S, |∑ j, y i j * z j|} := by
    ext y
    simp only [Set.mem_ofPred_eq, hz]
    rw [← Finset.sum_coe_sort S]
    have : ∀ i : S, Function.updateFinset x S y i = y i := by
      intro i; simp [Function.updateFinset]
    simp only [this, hzd]
  rw [hset]
  rcases (Finset.sum_nonneg fun j _ => sq_nonneg (z j) : 0 ≤ ∑ j, z j ^ 2).eq_or_lt with hq | hq
  · have hz0 : ∀ j, z j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).1 hq.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    simp [hz0]
  · set q := ∑ j, z j ^ 2 with hqd
    have hsq : 0 < √q := Real.sqrt_pos.2 hq
    set v : Fin d → ℝ := fun i => z i / √q with hvd
    have hv : ∑ i, v i ^ 2 = 1 := by
      simp only [hvd, div_pow, Real.sq_sqrt hq.le, ← Finset.sum_div]
      exact div_self hq.ne'
    have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp |∑ i, v i * x i|)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (-A)) := by
      rw [← lin_law v hv, lintegral_map (by fun_prop) (by fun_prop)] at hA
      exact hA
    have h4 := chern (ι := S) (Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (fun x => |∑ i, v i * x i|) (by fun_prop) A (-(1 + |A|)) h3
    rw [Fintype.card_coe] at h4
    refine (measure_mono ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 ?_)))
    · intro y hy
      have hy' : (1 + |A|) * S.card * √q < ∑ i : S, |∑ j, y i j * z j| := hy
      show -(-(1 + |A|)) * S.card ≤ ∑ i : S, |∑ j, v j * y i j|
      have h6 : ∀ i : S, |∑ j, v j * y i j| = |∑ j, y i j * z j| / √q := by
        intro i
        have : ∑ j, v j * y i j = (∑ j, y i j * z j) / √q := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [hvd]; ring
        rw [this, abs_div, abs_of_pos hsq]
      simp only [h6, ← Finset.sum_div, neg_neg]
      rw [le_div_iff₀ hsq]; exact hy'.le
    · have h7 : 1 ≤ A - -(1 + |A|) := by have := neg_abs_le A; linarith
      have h8 : (0:ℝ) ≤ S.card := by positivity
      nlinarith

lemma ev1 (p : ℝ → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x})
    (hv : volume {x | p x} ≠ 0) : ∃ a > (0:ℝ), ∀ (n : ℕ) (S : Finset (Fin n)),
    noiseLaw n S {ε | ∑ i ∈ Sᶜ, (if p (ε i) then (1:ℝ) else 0) ≤ a * (Sᶜ).card} ≤
      ENNReal.ofReal (Real.exp (-a * (Sᶜ).card)) := by
  have hm : Measurable fun x => if p x then (1:ℝ) else 0 :=
    Measurable.ite hp measurable_const measurable_const
  obtain ⟨a, ha, h⟩ := small_mgf (fun x => if p x then (1:ℝ) else 0) hm
    (fun x => by split <;> norm_num) (by
      have : {x : ℝ | 0 < (if p x then (1:ℝ) else 0)} = {x | p x} := by
        ext x
        by_cases h : p x <;> simp [h]
      rw [this]; exact hv)
  refine ⟨a, ha, fun n S => ?_⟩
  refine slice (fun i : Fin n => if i ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1) Sᶜ _
    (measurableSet_le (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i))
      (by fun_prop)) _ ?_
  intro x
  have hmu : (Measure.pi fun i : (Sᶜ : Finset (Fin n)) =>
      if (i : Fin n) ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1) =
      Measure.pi fun _ : (Sᶜ : Finset (Fin n)) => gaussianReal 0 1 := by
    congr 1; ext1 i
    rw [if_neg (Finset.mem_compl.1 i.2)]
  rw [hmu]
  have h4 := chern (ι := (Sᶜ : Finset (Fin n))) (gaussianReal 0 1)
      (fun x => -(if p x then (1:ℝ) else 0)) hm.neg (2 * a) a h
  rw [Fintype.card_coe] at h4
  refine (measure_mono ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith))))
  intro y hy
  have hy' : ∑ i ∈ Sᶜ, (if p (Function.updateFinset x Sᶜ y i) then (1:ℝ) else 0) ≤
    a * (Sᶜ).card := hy
  rw [← Finset.sum_coe_sort (Sᶜ)] at hy'
  have : ∀ i : (Sᶜ : Finset (Fin n)), Function.updateFinset x Sᶜ y i = y i := by
      intro i; simp only [Function.updateFinset]; rw [dif_pos i.2]
  simp only [this] at hy'
  show -a * (Sᶜ).card ≤ ∑ i : (Sᶜ : Finset (Fin n)), -(if p (y i) then (1:ℝ) else 0)
  rw [Finset.sum_neg_distrib]; linarith

lemma hinge (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ) (s : ℝ) :
    ∃ D, HasDerivWithinAt (fun t : ℝ => ρ (0 - t * s)) D (Set.Ioi 0) 0 ∧
      D ≤ max (derivWithin ρ (Set.Ioi 0) 0) (-derivWithin ρ (Set.Iio 0) 0) * |s| := by
  have hr := hρ.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp)
  have hl := hρ.hasDerivWithinAt_leftDeriv_of_mem_interior (x := 0) (by simp)
  set r := derivWithin ρ (Set.Ioi 0) 0
  set l := derivWithin ρ (Set.Iio 0) 0
  have hlin : HasDerivWithinAt (fun t : ℝ => 0 - t * s) (-s) (Set.Ioi 0) 0 := by
    have : HasDerivAt (fun t : ℝ => 0 - t * s) (0 - 1 * s) 0 :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id (0:ℝ)).mul_const s)
    simpa using this.hasDerivWithinAt
  rcases lt_trichotomy s 0 with hs | hs | hs
  · refine ⟨r * (-s), ?_, ?_⟩
    · have hr' : HasDerivWithinAt ρ r (Set.Ioi 0) (0 - 0 * s) := by simpa using hr
      exact HasDerivWithinAt.comp (0:ℝ) hr' hlin (fun t ht => by
        have : 0 < t := ht
        show 0 < 0 - t * s
        nlinarith)
    · rw [abs_of_neg hs]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · refine ⟨0, ?_, by simp [hs]⟩
    subst hs
    simpa using hasDerivWithinAt_const (0:ℝ) (Set.Ioi 0) (ρ 0)
  · refine ⟨l * (-s), ?_, ?_⟩
    · have hl' : HasDerivWithinAt ρ l (Set.Iio 0) (0 - 0 * s) := by simpa using hl
      exact HasDerivWithinAt.comp (0:ℝ) hl' hlin (fun t ht => by
        have : 0 < t := ht
        show 0 - t * s < 0
        nlinarith)
    · rw [abs_of_pos hs]
      have := mul_le_mul_of_nonneg_right (le_max_right r (-l)) hs.le
      linarith

lemma resid_line {n d : ℕ} (β z : Fin d → ℝ) (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ) (t : ℝ)
    (i : Fin n) : labels β X ε i - X i ⬝ᵥ (β + t • z) = ε i - t * (X i ⬝ᵥ z) := by
  simp only [labels, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

lemma first_order {n d : ℕ} (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ) (S : Finset (Fin n))
    (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ) (β z : Fin d → ℝ)
    (h0 : ∀ i ∈ S, ε i = 0) (h1 : ∀ i ∉ S, DifferentiableAt ℝ ρ (ε i))
    (hmin : β ∈ argminSet ρ X (labels β X ε)) :
    ∑ i, (if i ∈ S then 0 else deriv ρ (ε i)) * (X i ⬝ᵥ z) ≤
      max (derivWithin ρ (Set.Ioi 0) 0) (-derivWithin ρ (Set.Iio 0) 0) *
        ∑ i ∈ S, |X i ⬝ᵥ z| := by
  set R := max (derivWithin ρ (Set.Ioi 0) 0) (-derivWithin ρ (Set.Iio 0) 0)
  have hD : ∀ i, ∃ D, HasDerivWithinAt (fun t : ℝ => ρ (ε i - t * (X i ⬝ᵥ z))) D (Set.Ioi 0) 0 ∧
      D ≤ (if i ∈ S then R * |X i ⬝ᵥ z| else 0) -
        (if i ∈ S then 0 else deriv ρ (ε i)) * (X i ⬝ᵥ z) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨D, hD, hD'⟩ := hinge ρ hρ (X i ⬝ᵥ z)
      refine ⟨D, ?_, by simpa [hi] using hD'⟩
      rw [h0 i hi]; exact hD
    · refine ⟨deriv ρ (ε i) * (-(X i ⬝ᵥ z)), ?_, by simp [hi]⟩
      have hlin : HasDerivAt (fun t : ℝ => ε i - t * (X i ⬝ᵥ z)) (-(X i ⬝ᵥ z)) 0 := by
        have : HasDerivAt (fun t : ℝ => ε i - t * (X i ⬝ᵥ z)) (0 - 1 * (X i ⬝ᵥ z)) 0 :=
          (hasDerivAt_const _ _).sub ((hasDerivAt_id (0:ℝ)).mul_const _)
        simpa using this
      have hd : HasDerivAt ρ (deriv ρ (ε i)) (ε i - 0 * (X i ⬝ᵥ z)) := by
        simpa using (h1 i hi).hasDerivAt
      exact (HasDerivAt.comp (0:ℝ) hd hlin).hasDerivWithinAt
  choose D hD hD' using hD
  have hsum : HasDerivWithinAt (fun t : ℝ => ∑ i, ρ (ε i - t * (X i ⬝ᵥ z))) (∑ i, D i)
      (Set.Ioi 0) 0 := HasDerivWithinAt.fun_sum fun i _ => hD i
  have hnn : 0 ≤ ∑ i, D i := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hsum
    refine ge_of_tendsto hsum ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have := hmin (β + t • z)
    simp only [objective, resid_line] at this
    have h00 : ∀ i, labels β X ε i - X i ⬝ᵥ β = ε i := by intro i; simp [labels]
    simp only [h00] at this
    rw [slope_def_field]
    apply div_nonneg _ (by linarith)
    simpa using this
  have := hnn.trans (Finset.sum_le_sum fun i _ => hD' i)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum] at this
  linarith

lemma convex_argmin (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ) :
    Convex ℝ {t | ∀ s, ρ t ≤ ρ s} := by
  intro x hx y hy a b ha hb hab s
  have h := hρ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have h1 := mul_le_mul_of_nonneg_left (hx s) ha
  have h2 := mul_le_mul_of_nonneg_left (hy s) hb
  have h3 : a * ρ s + b * ρ s = ρ s := by rw [← add_mul, hab, one_mul]
  linarith

lemma flat_case {n d : ℕ} (hd : 0 < d) (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ)
    (S : Finset (Fin n)) (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ) (β : Fin d → ℝ)
    (h0 : ∀ i ∈ S, ε i = 0) (h1 : ∀ i ∉ S, DifferentiableAt ℝ ρ (ε i))
    (h2 : ∀ i ∉ S, ε i ∉ frontier {t | ∀ s, ρ t ≤ ρ s})
    (hp : ∃ i ∉ S, 0 < ε i) (hn : ∃ i ∉ S, ε i < 0)
    (hg : ∀ i ∉ S, deriv ρ (ε i) = 0)
    (hmin : argminSet ρ X (labels β X ε) = {β}) : False := by
  set M := {t | ∀ s, ρ t ≤ ρ s} with hM
  have hMc : Convex ℝ M := convex_argmin ρ hρ
  have hmem : ∀ i ∉ S, ε i ∈ M := by
    intro i hi s
    have hd' : HasDerivAt ρ 0 (ε i) := hg i hi ▸ (h1 i hi).hasDerivAt
    have := hρ.isMinOn_of_rightDeriv_eq_zero (x := ε i) (by simp)
      (hd'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
    exact this (Set.mem_univ s)
  have hint : ∀ i ∉ S, ε i ∈ interior M := by
    intro i hi
    by_contra hcon
    exact h2 i hi ⟨subset_closure (hmem i hi), hcon⟩
  have hzero : (0:ℝ) ∈ interior M := by
    obtain ⟨i, hi, hi'⟩ := hp
    obtain ⟨k, hk, hk'⟩ := hn
    exact hMc.interior.ordConnected.out (hint k hk) (hint i hi) ⟨hk'.le, hi'.le⟩
  have hall : ∀ i, ε i ∈ interior M := by
    intro i
    by_cases hi : i ∈ S
    · rw [h0 i hi]; exact hzero
    · exact hint i hi
  set e : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1 with he
  have hev : ∀ᶠ t in nhds (0:ℝ), ∀ i, ε i - t * (X i ⬝ᵥ e) ∈ interior M := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun t : ℝ => ε i - t * (X i ⬝ᵥ e)) 0 := by fun_prop
    apply hc.eventually_mem
    apply isOpen_interior.mem_nhds
    simpa using hall i
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hb : β + t • e ∈ argminSet ρ X (labels β X ε) := by
    intro b'
    refine Finset.sum_le_sum fun i _ => ?_
    rw [resid_line]
    exact interior_subset (ht i) _
  rw [hmin] at hb
  have hb' : β + t • e = β := hb
  have := congrFun hb' ⟨0, hd⟩
  simp [he] at this
  exact ht0 this

/-- On the good event, `β` is not the unique minimizer. -/
lemma deterministic {n d m : ℕ} (hd : 0 < d) (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ)
    (S : Finset (Fin n)) (hS : S.card = m) (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ)
    (β : Fin d → ℝ) (a t : ℝ) (ha : 0 < a) (ht : 0 < t)
    (h0 : ∀ i ∈ S, ε i = 0) (h1 : ∀ i ∉ S, DifferentiableAt ℝ ρ (ε i))
    (h2 : ∀ i ∉ S, ε i ∉ frontier {t | ∀ s, ρ t ≤ ρ s})
    (hp : a * (Sᶜ).card < ∑ i ∈ Sᶜ, (if 0 < ε i then (1:ℝ) else 0))
    (hn : a * (Sᶜ).card < ∑ i ∈ Sᶜ, (if ε i < 0 then (1:ℝ) else 0))
    (h3 : a * d * ∑ i, (if i ∈ S then 0 else deriv ρ (ε i)) ^ 2 ≤
      ∑ j, (∑ i, (if i ∈ S then 0 else deriv ρ (ε i)) * X i j) ^ 2)
    (h4 : ∑ i ∈ S, |∑ j, X i j * ∑ k, (if k ∈ S then 0 else deriv ρ (ε k)) * X k j| ≤
      t * S.card * √(∑ j, (∑ i, (if i ∈ S then 0 else deriv ρ (ε i)) * X i j) ^ 2))
    (hn0 : 0 < n) (hmn : (m:ℝ) ≤ n / 2) (hm : (m:ℝ) ≤ a / (2 * t) * √(n * d))
    (hmin : argminSet ρ X (labels β X ε) = {β}) : False := by
  set g : Fin n → ℝ := fun i => if i ∈ S then 0 else deriv ρ (ε i) with hgd
  set z : Fin d → ℝ := fun j => ∑ i, g i * X i j with hzd
  have hfo := first_order ρ hρ S X ε β z h0 h1 (by rw [hmin]; rfl)
  have hl : ∀ i, ∑ j, X i j * z j = X i ⬝ᵥ z := fun i => rfl
  have hzz : ∑ i, g i * (X i ⬝ᵥ z) = ∑ j, z j ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_two]
    nth_rewrite 2 [hzd]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  set r := derivWithin ρ (Set.Ioi 0) 0 with hrd
  set l := derivWithin ρ (Set.Iio 0) 0 with hld
  set R := max r (-l) with hR
  have hlr : l ≤ r := hρ.leftDeriv_le_rightDeriv_of_mem_interior (x := 0) (by simp)
  have hR0 : 0 ≤ R := by
    rcases le_total 0 r with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by linarith : 0 ≤ -l).trans (le_max_right _ _)
  have hfo' : ∑ j, z j ^ 2 ≤ R * (t * m * √(∑ j, z j ^ 2)) := by
    rw [← hzz]
    refine hfo.trans ?_
    rw [← hS, hzz]
    exact mul_le_mul_of_nonneg_left h4 hR0
  have hcard : ((Sᶜ).card : ℝ) = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub, hS]
    exact (Finset.card_le_univ S).trans (by simp)
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hcpos : 0 ≤ a * (Sᶜ).card := by positivity
  set q := ∑ i, g i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hqS : ∀ p : Fin n → Prop, ∀ [DecidablePred p], (∀ i ∉ S, p i → R ^ 2 ≤ g i ^ 2) →
      R ^ 2 * ∑ i ∈ Sᶜ, (if p i then (1:ℝ) else 0) ≤ q := by
    intro p _ h
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ Sᶜ, g i ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases hpi : p i
          · simpa [hpi] using h i (Finset.mem_compl.1 hi) hpi
          · simp [hpi, sq_nonneg]
      _ ≤ q := Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have hmono := hρ.monotoneOn_rightDeriv
  have hmono' := hρ.monotoneOn_leftDeriv
  have hgr : ∀ i ∉ S, 0 < ε i → r ≤ g i := by
    intro i hi hpos
    have h5 := hmono (by simp : (0:ℝ) ∈ interior Set.univ) (by simp : ε i ∈ interior Set.univ)
      hpos.le
    have h6 := (h1 i hi).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (ε i))
    simp only [hgd, if_neg hi, ← h6]
    exact h5
  have hgl : ∀ i ∉ S, ε i < 0 → g i ≤ l := by
    intro i hi hpos
    have h5 := hmono' (by simp : ε i ∈ interior Set.univ) (by simp : (0:ℝ) ∈ interior Set.univ)
      hpos.le
    have h6 := (h1 i hi).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (ε i))
    simp only [hgd, if_neg hi, ← h6]
    exact h5
  have hqR : R ^ 2 * (a * (Sᶜ).card) ≤ q := by
    rcases le_total (-l) r with h | h
    · have hRr : R = r := max_eq_left h
      refine (mul_le_mul_of_nonneg_left hp.le (sq_nonneg R)).trans (hqS _ fun i hi hpi => ?_)
      have := hgr i hi hpi
      rw [hRr] at hR0 ⊢
      exact pow_le_pow_left₀ hR0 this 2
    · have hRl : R = -l := max_eq_right h
      refine (mul_le_mul_of_nonneg_left hn.le (sq_nonneg R)).trans (hqS _ fun i hi hpi => ?_)
      have := hgl i hi hpi
      rw [hRl] at hR0 ⊢
      rw [← neg_sq (g i)]
      exact pow_le_pow_left₀ hR0 (by linarith) 2
  set Q := ∑ j, z j ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hR0.eq_or_lt with hRz | hRpos
  · rw [← hRz, zero_mul] at hfo'
    have hQz : Q = 0 := le_antisymm hfo' hQ0
    have hqz : q = 0 := by
      refine le_antisymm ?_ hq0
      by_contra hcon
      push Not at hcon
      have : 0 < a * d * q := by positivity
      linarith
    have hex : ∀ p : Fin n → Prop, ∀ [DecidablePred p],
        a * (Sᶜ).card < ∑ i ∈ Sᶜ, (if p i then (1:ℝ) else 0) → ∃ i ∉ S, p i := by
      intro p _ h
      by_contra hcon
      push Not at hcon
      have : ∑ i ∈ Sᶜ, (if p i then (1:ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hcon i (Finset.mem_compl.1 hi)]
      linarith
    refine flat_case hd ρ hρ S X ε β h0 h1 h2 (hex _ hp) (hex _ hn) ?_ hmin
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).1 hqz i
        (Finset.mem_univ i)
    have h7 : g i = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    simpa [hgd, hi] using h7
  · have hQl : R ^ 2 * (a ^ 2 * (n * d) / 2) ≤ Q := by
      refine le_trans ?_ h3
      calc R ^ 2 * (a ^ 2 * (n * d) / 2) = a * d * (R ^ 2 * (a * (n / 2))) := by ring
        _ ≤ a * d * (R ^ 2 * (a * (Sᶜ).card)) := by
            rw [hcard]; gcongr; linarith
        _ ≤ a * d * q := by gcongr
    have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQl
    have hs : 0 < √Q := Real.sqrt_pos.2 hQpos
    have hsq : √Q * √Q = Q := Real.mul_self_sqrt hQ0
    have h8 : √Q ≤ R * (t * m) := by
      refine le_of_mul_le_mul_right ?_ hs
      rw [hsq]; linarith
    have h9 : √Q ≤ R * (a / 2 * √(n * d)) := by
      refine h8.trans (mul_le_mul_of_nonneg_left ?_ hR0)
      calc t * m ≤ t * (a / (2 * t) * √(n * d)) := by gcongr
        _ = _ := by field_simp
    have h10 : Q ≤ R ^ 2 * (a ^ 2 * (n * d) / 4) := by
      calc Q = √Q * √Q := hsq.symm
        _ ≤ (R * (a / 2 * √(n * d))) * (R * (a / 2 * √(n * d))) :=
            mul_self_le_mul_self hs.le h9
        _ = R ^ 2 * (a ^ 2 * (√(n * d) * √(n * d)) / 4) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have h11 : 0 < R ^ 2 * (a ^ 2 * (n * d) / 4) := by positivity
    linarith

lemma convex_ae_diff (ρ : ℝ → ℝ) (hρ : ConvexOn ℝ Set.univ ρ) :
    ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ ρ x := by
  have hc : Continuous ρ := by
    rw [← continuousOn_univ]; exact hρ.continuousOn isOpen_univ
  have h : ∀ N : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Metric.ball (0:ℝ) N →
      DifferentiableWithinAt ℝ ρ (Metric.ball (0:ℝ) N) x := by
    intro N
    obtain ⟨K, hK⟩ := ConvexOn.exists_lipschitzOnWith_of_isBounded (x₀ := (0:ℝ)) (r := (N:ℝ) + 1)
      (r' := N) (f := ρ) (hρ.subset (Set.subset_univ _) (convex_ball _ _)) (by linarith)
      (((isCompact_closedBall (0:ℝ) ((N:ℝ) + 1)).image hc).isBounded.subset
        (Set.image_mono Metric.ball_subset_closedBall))
    exact hK.ae_differentiableWithinAt_of_mem_real
  rw [← ae_all_iff] at h
  filter_upwards [h] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  have hmem : x ∈ Metric.ball (0:ℝ) N := by simpa using hN
  exact (hx N hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)

lemma noise_ae {n : ℕ} (S : Finset (Fin n)) (p : ℝ → Prop) (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ ε ∂noiseLaw n S, ∀ i, (i ∈ S → ε i = 0) ∧ (i ∉ S → p (ε i)) := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(if i ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1),
      (i ∈ S → x = 0) ∧ (i ∉ S → p x) := by
    by_cases hi : i ∈ S
    · simp only [hi, if_true, not_true_eq_false, false_imp_iff, and_true, true_imp_iff]
      rw [ae_dirac_eq]; rfl
    · simp only [hi, if_false, false_imp_iff, true_and, not_false_eq_true, true_imp_iff]
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hp
  exact (Measure.quasiMeasurePreserving_eval
    (fun i => if i ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1) i).ae h

lemma fub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set (X × Y)) (hs : MeasurableSet s)
    (B : ℝ≥0∞) (h : ∀ y, μ {x | (x, y) ∈ s} ≤ B) : μ.prod ν s ≤ B := by
  rw [Measure.prod_apply_symm hs]
  calc _ ≤ ∫⁻ _y, B ∂ν := lintegral_mono fun y => h y
    _ = B := by simp

lemma planted_le {n d m : ℕ} (A : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ))) (B : ℝ≥0∞)
    (h : ∀ S : Finset (Fin n), S.card = m → (designLaw n d).prod (noiseLaw n S) A ≤ B) :
    plantedLaw n d m A ≤ B := by
  unfold plantedLaw
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  calc _ ≤ ((n.choose m : ENNReal))⁻¹ * ∑ S ∈ Finset.powersetCard m
        (Finset.univ : Finset (Fin n)), B := by
        gcongr with S hS
        exact h S (Finset.mem_powersetCard.1 hS).2
    _ = (((n.choose m : ENNReal))⁻¹ * (n.choose m)) * B := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * B := by gcongr; exact ENNReal.inv_mul_le_one _
    _ = B := one_mul _

lemma barrier : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n d m : ℕ) (β : Fin d → ℝ) (ρ : ℝ → ℝ),
      ConvexOn ℝ Set.univ ρ →
      (m : ℝ) ≤ min (c * Real.sqrt (n * d)) (n / 2) →
      plantedLaw n d m {ω | argminSet ρ ω.1 (labels β ω.1 ω.2) = {β}} ≤
        ENNReal.ofReal (C * (Real.exp (-c * d) + Real.exp (-c * m))) := by
  obtain ⟨a1, ha1, e1⟩ := ev1 (fun x => 0 < x) measurableSet_Ioi (by
    show volume (Set.Ioi (0:ℝ)) ≠ 0; simp)
  obtain ⟨a2, ha2, e2⟩ := ev1 (fun x => x < 0) measurableSet_Iio (by
    show volume (Set.Iio (0:ℝ)) ≠ 0; simp)
  obtain ⟨a3, ha3, e3⟩ := ev2
  obtain ⟨t, ht, e4⟩ := ev3
  obtain ⟨a, ha, h1, h2, h3⟩ : ∃ a > (0:ℝ), a ≤ a1 ∧ a ≤ a2 ∧ a ≤ a3 :=
    ⟨min a1 (min a2 a3), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨c, hc, c1, c2, c3⟩ : ∃ c > (0:ℝ), c ≤ a ∧ c ≤ 1 ∧ c ≤ a / (2 * t) :=
    ⟨min a (min 1 (a / (2 * t))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨c, hc, 3, by norm_num, fun n d m β ρ hρ hm => planted_le _ _ fun S hS => ?_⟩
  have hm1 := hm.trans (min_le_left _ _)
  have hm2 := hm.trans (min_le_right _ _)
  by_cases hd : d = 0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have := Real.exp_pos (-c * m)
    subst hd
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; linarith
  by_cases hm0 : m = 0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have := Real.exp_pos (-c * d)
    rw [hm0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; linarith
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hn' : 0 < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have hcard : ((Sᶜ).card : ℝ) = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub, hS]
    exact (Finset.card_le_univ S).trans (by simp)
  have hcm : (m:ℝ) ≤ (Sᶜ).card := by rw [hcard]; linarith
  set P := (designLaw n d).prod (noiseLaw n S) with hP
  set g : (Fin n → ℝ) → Fin n → ℝ := fun ε i => if i ∈ S then 0 else deriv ρ (ε i) with hg
  have hgm : ∀ i, Measurable fun ε : Fin n → ℝ => g ε i := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hg, hi, if_true]; exact measurable_const
    · simp only [hg, hi, if_false]; exact (measurable_deriv ρ).comp (measurable_pi_apply i)
  have hgm' : ∀ i, Measurable fun ω : (Fin n → Fin d → ℝ) × (Fin n → ℝ) => g ω.2 i :=
    fun i => (hgm i).comp measurable_snd
  set q : ℝ → Prop := fun x => DifferentiableAt ℝ ρ x ∧ x ∉ frontier {t | ∀ s, ρ t ≤ ρ s} with hq
  have hqae : ∀ᵐ x ∂(volume : Measure ℝ), q x := by
    refine (convex_ae_diff ρ hρ).and ?_
    rw [ae_iff]
    simpa using (convex_argmin ρ hρ).addHaar_frontier volume
  set B0 : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) := Set.univ ×ˢ
    {ε | ¬ ∀ i, (i ∈ S → ε i = 0) ∧ (i ∉ S → q (ε i))} with hB0
  set B1 : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) := Set.univ ×ˢ
    {ε | ∑ i ∈ Sᶜ, (if 0 < ε i then (1:ℝ) else 0) ≤ a1 * (Sᶜ).card} with hB1
  set B2 : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) := Set.univ ×ˢ
    {ε | ∑ i ∈ Sᶜ, (if ε i < 0 then (1:ℝ) else 0) ≤ a2 * (Sᶜ).card} with hB2
  set B3 : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) :=
    {ω | ∑ j, (∑ i, g ω.2 i * ω.1 i j) ^ 2 < a3 * d * ∑ i, g ω.2 i ^ 2} with hB3
  set B4 : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) :=
    {ω | t * S.card * √(∑ j, (∑ i, g ω.2 i * ω.1 i j) ^ 2) <
      ∑ i ∈ S, |∑ j, ω.1 i j * ∑ k, g ω.2 k * ω.1 k j|} with hB4
  have p0 : P B0 = 0 := by
    rw [hP, hB0, Measure.prod_prod]
    have := noise_ae S q hqae
    rw [ae_iff] at this
    rw [this, mul_zero]
  have p1 : P B1 ≤ ENNReal.ofReal (Real.exp (-c * m)) := by
    rw [hP, hB1, Measure.prod_prod, measure_univ, one_mul]
    refine (e1 n S).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : c * m ≤ a1 * (Sᶜ).card := mul_le_mul (c1.trans h1) hcm hm'.le ha1.le
    linarith
  have p2 : P B2 ≤ ENNReal.ofReal (Real.exp (-c * m)) := by
    rw [hP, hB2, Measure.prod_prod, measure_univ, one_mul]
    refine (e2 n S).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : c * m ≤ a2 * (Sᶜ).card := mul_le_mul (c1.trans h2) hcm hm'.le ha2.le
    linarith
  have p3 : P B3 ≤ ENNReal.ofReal (Real.exp (-c * d)) := by
    refine fub _ _ _ (measurableSet_lt (by fun_prop) (by fun_prop)) _ fun ε => ?_
    refine (e3 n d (g ε)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : c * d ≤ a3 * d := mul_le_mul_of_nonneg_right (c1.trans h3) (by positivity)
    linarith
  have p4 : P B4 ≤ ENNReal.ofReal (Real.exp (-c * m)) := by
    refine fub _ _ _ (measurableSet_lt (by fun_prop) (by fun_prop)) _ fun ε => ?_
    refine (e4 n d S (g ε) (fun i hi => by simp [hg, hi])).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [hS]
    nlinarith
  have hsub : {ω : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
      argminSet ρ ω.1 (labels β ω.1 ω.2) = {β}} ⊆ B0 ∪ (B1 ∪ (B2 ∪ (B3 ∪ B4))) := by
    rintro ⟨X, ε⟩ hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨n0, n1, n2, n3, n4⟩ := hcon
    have n0' : ∀ i, (i ∈ S → ε i = 0) ∧ (i ∉ S → q (ε i)) := by
      by_contra h; exact n0 ⟨trivial, h⟩
    have n1' : a1 * (Sᶜ).card < ∑ i ∈ Sᶜ, (if 0 < ε i then (1:ℝ) else 0) := by
      by_contra h; exact n1 ⟨trivial, not_lt.1 h⟩
    have n2' : a2 * (Sᶜ).card < ∑ i ∈ Sᶜ, (if ε i < 0 then (1:ℝ) else 0) := by
      by_contra h; exact n2 ⟨trivial, not_lt.1 h⟩
    have n3' : a3 * d * ∑ i, g ε i ^ 2 ≤ ∑ j, (∑ i, g ε i * X i j) ^ 2 := not_lt.1 n3
    have n4' : ∑ i ∈ S, |∑ j, X i j * ∑ k, g ε k * X k j| ≤
      t * S.card * √(∑ j, (∑ i, g ε i * X i j) ^ 2) := not_lt.1 n4
    refine deterministic hd' ρ hρ S hS X ε β a t ha ht (fun i hi => (n0' i).1 hi)
      (fun i hi => ((n0' i).2 hi).1) (fun i hi => ((n0' i).2 hi).2)
      (lt_of_le_of_lt (by gcongr) n1') (lt_of_le_of_lt (by gcongr) n2')
      (le_trans ?_ n3') n4' hn' hm2 (hm1.trans (by gcongr)) hω
    have : 0 ≤ ∑ i, g ε i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by gcongr) this
  calc P {ω | argminSet ρ ω.1 (labels β ω.1 ω.2) = {β}}
      ≤ P B0 + (P B1 + (P B2 + (P B3 + P B4))) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ 0 + (ENNReal.ofReal (Real.exp (-c * m)) + (ENNReal.ofReal (Real.exp (-c * m)) +
        (ENNReal.ofReal (Real.exp (-c * d)) + ENNReal.ofReal (Real.exp (-c * m))))) := by
        rw [p0]; gcongr
    _ = ENNReal.ofReal (Real.exp (-c * m) + (Real.exp (-c * m) + (Real.exp (-c * d) +
        Real.exp (-c * m)))) := by
        have := (Real.exp_pos (-c * m)).le
        have := (Real.exp_pos (-c * d)).le
        rw [zero_add, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.exp_pos (-c * d)
        linarith

lemma gauss_subsingleton (s : Set ℝ) (hs : s.Subsingleton) : gaussianReal 0 1 s = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact hs.measure_zero _

lemma subspace_null {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) (hW : W ≠ ⊤) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) (W : Set (Fin d → ℝ)) = 0 := by
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  have hj : ∃ j, f (Pi.single j 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf0
    refine LinearMap.pi_ext' fun j => ?_
    ext
    simpa using hcon j
  obtain ⟨j, hj⟩ := hj
  have hsub : (W : Set (Fin d → ℝ)) ⊆ {x | f x = 0} := fun x hx => hf hx
  refine measure_mono_null hsub ?_
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  refine slice1 (fun _ : Fin d => gaussianReal 0 1) j _
    (isClosed_eq hfc continuous_const).measurableSet fun x => ?_
  apply gauss_subsingleton
  intro y hy y' hy'
  have hy1 : f (Function.update x j y) = 0 := hy
  have hy2 : f (Function.update x j y') = 0 := hy'
  have : Function.update x j y - Function.update x j y' = (y - y') • Pi.single j (1:ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h3 : (y - y') * f (Pi.single j 1) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← this, map_sub, hy1, hy2, sub_zero]
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h hj

lemma meas_li {n d : ℕ} (T : Finset (Fin n)) :
    MeasurableSet {X : Fin n → Fin d → ℝ | LinearIndepOn ℝ X (T : Set (Fin n))} := by
  have hc : Continuous fun (X : Fin n → Fin d → ℝ) (i : (T : Set (Fin n))) => X i := by fun_prop
  have h := isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin d → ℝ) (ι := (T : Set (Fin n)))
  exact (h.preimage hc).measurableSet

lemma li_ae {n d : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ d) :
    ∀ᵐ X ∂designLaw n d, LinearIndepOn ℝ X (T : Set (Fin n)) := by
  induction T using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun X => by simp
  | insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hT
    have h1 := ih (by omega)
    have h2 : designLaw n d ({X | LinearIndepOn ℝ X (T : Set (Fin n))} ∩
        {X | LinearIndepOn ℝ X ((insert a T : Finset (Fin n)) : Set (Fin n))}ᶜ) = 0 := by
      refine slice1 (fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1) a _
        ((meas_li T).inter (meas_li (insert a T)).compl) fun X => ?_
      refine measure_mono_null (t := (Submodule.span ℝ (X '' (T : Set (Fin n))) :
        Set (Fin d → ℝ))) ?_ (subspace_null _ ?_)
      · rintro y ⟨hy1, hy2⟩
        have hy1' : LinearIndepOn ℝ (Function.update X a y) (T : Set (Fin n)) := hy1
        have hy2' : ¬ LinearIndepOn ℝ (Function.update X a y)
          ((insert a T : Finset (Fin n)) : Set (Fin n)) := hy2
        rw [Finset.coe_insert, linearIndepOn_insert (by simpa using ha)] at hy2'
        have h3 : Function.update X a y a ∈
            Submodule.span ℝ (Function.update X a y '' (T : Set (Fin n))) := by
          by_contra hcon; exact hy2' ⟨hy1', hcon⟩
        have h4 : Function.update X a y '' (T : Set (Fin n)) = X '' (T : Set (Fin n)) := by
          refine Set.image_congr fun i hi => ?_
          rw [Function.update_of_ne]
          rintro rfl
          exact ha hi
        rw [h4, Function.update_self] at h3
        exact h3
      · intro htop
        have h5 := finrank_span_finset_le_card (R := ℝ) (T.image X)
        rw [Finset.coe_image, Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h5
        have := Finset.card_image_le (s := T) (f := X)
        omega
    have h3 : ∀ᵐ X ∂designLaw n d, X ∉ ({X | LinearIndepOn ℝ X (T : Set (Fin n))} ∩
        {X | LinearIndepOn ℝ X ((insert a T : Finset (Fin n)) : Set (Fin n))}ᶜ) :=
      measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [h1, h3] with X hX1 hX3
    by_contra hcon
    exact hX3 ⟨hX1, hcon⟩

lemma span_top {n d : ℕ} (T : Finset (Fin n)) (hT : T.card = d) (X : Fin n → Fin d → ℝ)
    (h : LinearIndepOn ℝ X (T : Set (Fin n))) :
    Submodule.span ℝ (X '' (T : Set (Fin n))) = ⊤ := by
  have h1 : LinearIndependent ℝ fun i : (T : Set (Fin n)) => X i := h
  have h2 := h1.span_eq_top_of_card_eq_finrank' (by simp [hT])
  rw [← h2]
  congr 1
  ext x; simp

lemma meas_fit {n d : ℕ} (T : Finset (Fin n)) :
    MeasurableSet {ω : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
      ∃ u : Fin d → ℝ, ∀ i ∈ T, ω.1 i ⬝ᵥ u = ω.2 i} := by
  have e : {ω : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
      ∃ u : Fin d → ℝ, ∀ i ∈ T, ω.1 i ⬝ᵥ u = ω.2 i} =
      ⋃ N : ℕ, Prod.snd '' {p : Metric.closedBall (0 : Fin d → ℝ) N ×
        ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) | ∀ i ∈ T, p.2.1 i ⬝ᵥ (p.1 : Fin d → ℝ) = p.2.2 i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖
      exact ⟨N, (⟨u, by simpa using hN⟩, ω), hu, rfl⟩
    · rintro ⟨N, p, hp, rfl⟩
      exact ⟨p.1, hp⟩
  rw [e]
  refine MeasurableSet.iUnion fun N => ?_
  have : CompactSpace (Metric.closedBall (0 : Fin d → ℝ) N) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (isClosedMap_snd_of_compactSpace _ ?_).measurableSet
  have : {p : Metric.closedBall (0 : Fin d → ℝ) N ×
        ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) | ∀ i ∈ T, p.2.1 i ⬝ᵥ (p.1 : Fin d → ℝ) = p.2.2 i} =
      ⋂ i ∈ T, {p | p.2.1 i ⬝ᵥ (p.1 : Fin d → ℝ) = p.2.2 i} := by
    ext p; simp
  rw [this]
  refine isClosed_biInter fun i _ => isClosed_eq ?_ (by fun_prop)
  simp only [dotProduct]
  refine continuous_finsetSum _ fun k _ => ?_
  have c1 : Continuous fun p : Metric.closedBall (0 : Fin d → ℝ) N ×
      ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) => p.2.1 i k :=
    (continuous_apply k).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have c2 : Continuous fun p : Metric.closedBall (0 : Fin d → ℝ) N ×
      ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) => (p.1 : Fin d → ℝ) k :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  exact c1.mul c2

lemma no_fit {n d : ℕ} (S T : Finset (Fin n)) (j : Fin n) (hjT : j ∈ T) (hjS : j ∉ S)
    (hT : T.card = d + 1) :
    ∀ᵐ ω ∂((designLaw n d).prod (noiseLaw n S)),
      ¬ ∃ u : Fin d → ℝ, ∀ i ∈ T, ω.1 i ⬝ᵥ u = ω.2 i := by
  have hc : (T.erase j).card = d := by rw [Finset.card_erase_of_mem hjT, hT]; rfl
  refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null (meas_fit T)).2 ?_)
  filter_upwards [li_ae (T.erase j) hc.le] with X hX
  have hspan := span_top _ hc X hX
  have hXj : X j ∈ Submodule.span ℝ (X '' ((T.erase j : Finset (Fin n)) : Set (Fin n))) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hXj
  obtain ⟨c, hcX⟩ := hXj
  show noiseLaw n S (Prod.mk X ⁻¹' _) = 0
  refine measure_mono_null (t := {ε | ε j = ∑ i ∈ T.erase j, c i * ε i}) ?_ ?_
  · rintro ε ⟨u, hu⟩
    show ε j = ∑ i ∈ T.erase j, c i * ε i
    have h1 : X j ⬝ᵥ u = ε j := hu j hjT
    rw [← h1, ← hcX, sum_dotProduct]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : X i ⬝ᵥ u = ε i := hu i (Finset.mem_of_mem_erase hi)
    rw [smul_dotProduct, h2, smul_eq_mul]
  · refine slice1 (fun i => if i ∈ S then Measure.dirac (0:ℝ) else gaussianReal 0 1) j _
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)) fun ε => ?_
    rw [if_neg hjS]
    apply gauss_subsingleton
    have key : ∀ y : ℝ, Function.update ε j y ∈ {ε : Fin n → ℝ | ε j = ∑ i ∈ T.erase j, c i * ε i} →
        y = ∑ i ∈ T.erase j, c i * ε i := by
      intro y hy
      have hy' : Function.update ε j y j = ∑ i ∈ T.erase j, c i * Function.update ε j y i := hy
      rw [Function.update_self] at hy'
      rw [hy']
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    intro y hy y' hy'
    rw [key y hy, key y' hy']

lemma info (n d m : ℕ) (β : Fin d → ℝ) (hm : d + 1 ≤ m) :
      ∀ᵐ ω ∂(plantedLaw n d m), ∀ b : Fin d → ℝ,
        d + 1 ≤ (fitted ω.1 (labels β ω.1 ω.2) b).card ↔ b = β := by
  rw [ae_iff]
  refine le_antisymm (planted_le _ 0 fun S hS => le_of_eq ?_) zero_le
  rw [← ae_iff]
  have h1 : ∀ᵐ ω ∂((designLaw n d).prod (noiseLaw n S)), ∀ i, i ∈ S → ω.2 i = 0 := by
    have := noise_ae S (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae this] with ω hω i hi
    exact (hω i).1 hi
  have h2 : ∀ᵐ ω ∂((designLaw n d).prod (noiseLaw n S)), ∀ T : Finset (Fin n), T.card = d →
      LinearIndepOn ℝ ω.1 (T : Set (Fin n)) := by
    rw [ae_all_iff]
    intro T
    by_cases hT : T.card = d
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (li_ae T hT.le)] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hT
  have h3 : ∀ᵐ ω ∂((designLaw n d).prod (noiseLaw n S)), ∀ T : Finset (Fin n), ∀ j : Fin n,
      T.card = d + 1 → j ∈ T → j ∉ S → ¬ ∃ u : Fin d → ℝ, ∀ i ∈ T, ω.1 i ⬝ᵥ u = ω.2 i := by
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro j
    by_cases h : T.card = d + 1 ∧ j ∈ T ∧ j ∉ S
    · filter_upwards [no_fit S T j h.2.1 h.2.2 h.1] with ω hω _ _ _
      exact hω
    · exact Filter.Eventually.of_forall fun ω a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [h1, h2, h3] with ω w1 w2 w3 b
  constructor
  · intro hb
    obtain ⟨T, hTs, hT⟩ := Finset.exists_subset_card_eq hb
    have hfit : ∀ i ∈ T, ω.1 i ⬝ᵥ (b - β) = ω.2 i := by
      intro i hi
      have h4 := (Finset.mem_filter.1 (hTs hi)).2
      simp only [labels] at h4
      rw [dotProduct_sub, ← h4]; ring
    have hTS : T ⊆ S := by
      intro j hj
      by_contra hjS
      exact w3 T j hT hj hjS ⟨_, hfit⟩
    obtain ⟨T', hT's, hT'⟩ := Finset.exists_subset_card_eq (by omega : d ≤ T.card)
    have hsp := span_top T' hT' ω.1 (w2 T' hT')
    have hall : ∀ x : Fin d → ℝ, x ⬝ᵥ (b - β) = 0 := by
      intro x
      have hx : x ∈ Submodule.span ℝ (ω.1 '' (T' : Set (Fin n))) := by rw [hsp]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        rw [hfit i (hT's hi), w1 i (hTS (hT's hi))]
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hall (b - β)))
  · rintro rfl
    refine hm.trans (hS ▸ Finset.card_le_card fun i hi => ?_)
    simp [fitted, labels, w1 i hi]


end PlantedLR

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402_c2.main :=
  ⟨fun n d m β hm _ => PlantedLR.info n d m β hm, PlantedLR.barrier⟩
