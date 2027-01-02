import OMAStatements.S_mo_172463_c2
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace Pf172463
open OMA.S_mo_172463_c2

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private noncomputable def P (f e : Lp ℂ 2 μ) (p : ℝ × ℝ) : ℂ := conj (f p.1) * e p.2

private lemma intLp (f : Lp ℂ 2 μ) : Integrable f μ := (Lp.memLp f).integrable one_le_two

private lemma intConj (f : Lp ℂ 2 μ) : Integrable (fun x => conj (f x)) μ :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp (intLp f))

private lemma intP (f e : Lp ℂ 2 μ) : Integrable (P f e) (μ.prod μ) :=
  (intConj f).mul_prod (intLp e)

private lemma vec (A : Set ℝ) (hA : MeasurableSet A) (u : ℝ → ℂ) (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ A.indicator 1 x) :
    ∃ U : Lp ℂ 2 μ, (U =ᵐ[μ] u) ∧ ‖U‖ ^ 2 ≤ μ.real A := by
  have h1 : ∀ x, ‖u x‖ ≤ 1 := fun x => (hb x).trans (by
    by_cases h : x ∈ A <;> simp [h])
  have hm : MemLp u 2 μ := MemLp.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ h1)
  refine ⟨hm.toLp u, hm.coeFn_toLp, ?_⟩
  have h2 : ((‖hm.toLp u‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hm.toLp u)
    rw [Complex.ofReal_pow]
    refine this.symm.trans ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    simp
  rw [Complex.ofReal_injective h2]
  calc ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ∫ x, A.indicator 1 x ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_const (1 : ℝ)).indicator hA) (ae_of_all _ fun x => ?_)
        have := hb x
        by_cases h : x ∈ A
        · simp only [h, Set.indicator_of_mem, Pi.one_apply] at this ⊢
          nlinarith [norm_nonneg (u x)]
        · simp only [h, not_false_eq_true, Set.indicator_of_notMem] at this ⊢
          nlinarith [norm_nonneg (u x)]
    _ = μ.real A := integral_indicator_one hA

private lemma rankOne {n : ℕ} (e f : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (u w : ℝ → ℂ) (hu : Measurable u) (hw : Measurable w)
    (hub : ∀ x, ‖u x‖ ≤ A.indicator 1 x) (hwb : ∀ x, ‖w x‖ ≤ B.indicator 1 x) :
    ∑ i, ‖∫ p, (u p.1 * w p.2) * P (f i) (e i) p ∂(μ.prod μ)‖ ≤
      Real.sqrt (μ.real A) * Real.sqrt (μ.real B) := by
  obtain ⟨U, hU, hU2⟩ := vec (μ := μ) A hA u hu hub
  obtain ⟨W, hW, hW2⟩ := vec (μ := μ) B hB (fun x => conj (w x))
    (Complex.continuous_conj.measurable.comp hw) (by simpa using hwb)
  have key : ∀ i, ‖∫ p, (u p.1 * w p.2) * P (f i) (e i) p ∂(μ.prod μ)‖ =
      ‖inner ℂ (f i) U‖ * ‖inner ℂ (e i) W‖ := by
    intro i
    have h1 : ∫ p, (u p.1 * w p.2) * P (f i) (e i) p ∂(μ.prod μ) =
        (∫ x, u x * conj (f i x) ∂μ) * ∫ y, w y * e i y ∂μ := by
      rw [← integral_prod_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [P]; ring
    have h2 : inner ℂ (f i) U = ∫ x, u x * conj (f i x) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hU] with x hx
      rw [hx]; simp [RCLike.inner_apply]
    have h3 : inner ℂ W (e i) = ∫ y, w y * e i y ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hW] with x hx
      rw [hx]; simp [RCLike.inner_apply, mul_comm]
    rw [h1, norm_mul, ← h2, ← h3, norm_inner_symm W]
  rw [Finset.sum_congr rfl fun i _ => key i]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt ((hf.sum_inner_products_le U).trans hU2))
    (Real.sqrt_le_sqrt ((he.sum_inner_products_le W).trans hW2)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- `1_A(x) 1_B(y)`. -/
private noncomputable def box (A B : Set ℝ) (p : ℝ × ℝ) : ℂ :=
  A.indicator 1 p.1 * B.indicator 1 p.2

private lemma ind_norm (A : Set ℝ) (x : ℝ) : ‖A.indicator (1 : ℝ → ℂ) x‖ ≤ A.indicator 1 x := by
  by_cases h : x ∈ A <;> simp [h]

private lemma box_norm (A B : Set ℝ) (p : ℝ × ℝ) : ‖box A B p‖ ≤ 1 := by
  by_cases h : p.1 ∈ A <;> by_cases h' : p.2 ∈ B <;> simp [box, h, h']

private lemma box_meas (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (box A B) :=
  ((measurable_one.indicator hA).comp measurable_fst).mul
    ((measurable_one.indicator hB).comp measurable_snd)

private lemma ex_norm (c : ℝ) (t : ℝ) : ‖Complex.exp ((-1 + c * Complex.I) * t)‖ = Real.exp (-t) := by
  rw [Complex.norm_exp]; simp

private lemma expInt (c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp ((-1 + c * Complex.I) * t) = 1 / (1 - c * Complex.I) := by
  rw [integral_exp_mul_complex_Ioi (by simp) 0]
  have h : (-1 + c * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h' : (1 - c * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  field_simp
  simp
  ring

private lemma half {n : ℕ} (e f : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (b : ℝ) :
    ∑ i, ‖∫ p, (box A B p * (1 / (1 - ((b * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ)‖ ≤ Real.sqrt (μ.real A) * Real.sqrt (μ.real B) := by
  set C := Real.sqrt (μ.real A) * Real.sqrt (μ.real B)
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let E : ℝ × ℝ → ℝ → ℂ := fun p t => Complex.exp ((-1 + ((b * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) * t)
  let H : Fin n → ℝ × ℝ → ℝ → ℂ := fun i p t => (box A B p * E p t) * P (f i) (e i) p
  have hexp : Integrable (fun t : ℝ => Real.exp (-t)) ν := by
    have := integrableOn_exp_neg_Ioi 0
    exact this
  have hH : ∀ i, Integrable (Function.uncurry (H i)) ((μ.prod μ).prod ν) := by
    intro i
    have h1 : Integrable (fun q : (ℝ × ℝ) × ℝ => P (f i) (e i) q.1 * (Real.exp (-q.2) : ℂ))
        ((μ.prod μ).prod ν) := (intP (f i) (e i)).mul_prod hexp.ofReal
    have hme : Measurable fun q : (ℝ × ℝ) × ℝ =>
        box A B q.1 * Complex.exp (((b * (q.1.1 - q.1.2) : ℝ) : ℂ) * Complex.I * q.2) :=
      ((box_meas A B hA hB).comp measurable_fst).mul (by
        apply Continuous.measurable; fun_prop)
    have h2 := h1.bdd_mul (c := 1) hme.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [norm_mul, Complex.norm_exp]
      simpa using box_norm A B q.1)
    refine h2.congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, H, E]
    rw [add_mul, Complex.exp_add]
    push_cast
    ring_nf
  have hswap : ∀ i, ∫ p, (box A B p * (1 / (1 - ((b * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ) = ∫ t, ∫ p, H i p t ∂(μ.prod μ) ∂ν := by
    intro i
    rw [← integral_integral_swap (hH i)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [H, E]
    rw [integral_mul_const, integral_const_mul, expInt]
  have hpt : ∀ t, ∑ i, ‖∫ p, H i p t ∂(μ.prod μ)‖ ≤ Real.exp (-t) * C := by
    intro t
    have hr := rankOne e f he hf A B hA hB
      (fun x => A.indicator 1 x * Complex.exp (((b * x * t : ℝ) : ℂ) * Complex.I))
      (fun y => B.indicator 1 y * Complex.exp (((-(b * y * t) : ℝ) : ℂ) * Complex.I))
      ((measurable_one.indicator hA).mul (by apply Continuous.measurable; fun_prop))
      ((measurable_one.indicator hB).mul (by apply Continuous.measurable; fun_prop))
      (fun x => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ind_norm A x)
      (fun x => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ind_norm B x)
    have he' : ∀ i, ∫ p, H i p t ∂(μ.prod μ) = (Real.exp (-t) : ℂ) * ∫ p,
        ((A.indicator 1 p.1 * Complex.exp (((b * p.1 * t : ℝ) : ℂ) * Complex.I)) *
        (B.indicator 1 p.2 * Complex.exp (((-(b * p.2 * t) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ) := by
      intro i
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have : E p t = (Real.exp (-t) : ℂ) * (Complex.exp (((b * p.1 * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(b * p.2 * t) : ℝ) : ℂ) * Complex.I)) := by
        simp only [E]
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [H, this, box]; ring
    simp only [he', norm_mul (Real.exp (-t) : ℂ), ← Finset.mul_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
  have hint : ∀ i, Integrable (fun t => ‖∫ p, H i p t ∂(μ.prod μ)‖) ν :=
    fun i => (hH i).integral_prod_right.norm
  calc _ ≤ ∑ i, ∫ t, ‖∫ p, H i p t ∂(μ.prod μ)‖ ∂ν :=
        Finset.sum_le_sum fun i _ => by rw [hswap i]; exact norm_integral_le_integral_norm _
    _ = ∫ t, ∑ i, ‖∫ p, H i p t ∂(μ.prod μ)‖ ∂ν := (integral_finsetSum _ fun i _ => hint i).symm
    _ ≤ ∫ t, Real.exp (-t) * C ∂ν :=
        integral_mono (integrable_finsetSum _ fun i _ => hint i) (hexp.mul_const C) hpt
    _ = C := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

private lemma ker_eq (a x y : ℝ) (ha : 0 < a) : (kernel a x y : ℂ) =
    (1 / (1 - ((a⁻¹ * (x - y) : ℝ) : ℂ) * Complex.I) -
      1 / (1 - (((-a⁻¹) * (x - y) : ℝ) : ℂ) * Complex.I)) * (1 / (2 * Complex.I)) := by
  have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hI := Complex.I_ne_zero
  set r : ℝ := a⁻¹ * (x - y) with hr
  have hxy : x - y = a * r := by rw [hr]; field_simp
  have hk : kernel a x y = r / (1 + r ^ 2) := by
    rw [kernel, sq_abs, hxy]
    have : 1 + r ^ 2 ≠ 0 := by positivity
    have : (a * r) ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h1 : (1 - (r : ℂ) * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h2 : (1 + (r : ℂ) * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h3 : (1 - (r : ℂ) * Complex.I) * (1 + (r : ℂ) * Complex.I) = 1 + (r : ℂ) ^ 2 := by
    linear_combination (-(r : ℂ) ^ 2) * Complex.I_sq
  have h4 : ((-a⁻¹ * (x - y) : ℝ) : ℂ) = -(r : ℂ) := by rw [hr]; push_cast; ring
  rw [hk, h4, neg_mul, sub_neg_eq_add, div_sub_div _ _ h1 h2, h3]
  push_cast
  have h5 : (1 + (r : ℂ) ^ 2) ≠ 0 := h3 ▸ mul_ne_zero h1 h2
  field_simp
  ring

private lemma ker_cont (a : ℝ) (ha : 0 < a) : Continuous fun p : ℝ × ℝ => (kernel a p.1 p.2 : ℂ) := by
  refine Complex.continuous_ofReal.comp ?_
  unfold kernel
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity

private lemma ker_bound (a : ℝ) (ha : 0 < a) (x y : ℝ) : ‖(kernel a x y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, kernel, sq_abs, abs_div, abs_of_pos (by positivity : 0 < (x - y) ^ 2 + a ^ 2),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y - a), sq_nonneg (x - y + a), sq_nonneg (x - y), sq_nonneg a]

private lemma int_half (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (b : ℝ)
    (f e : Lp ℂ 2 μ) : Integrable (fun p : ℝ × ℝ =>
      (box A B p * (1 / (1 - ((b * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) * P f e p) (μ.prod μ) := by
  have hne : ∀ r : ℝ, (1 - (r : ℂ) * Complex.I) ≠ 0 := fun r h => by
    simpa using congrArg Complex.re h
  refine (intP f e).bdd_mul (c := 1) ?_ (ae_of_all _ fun p => ?_)
  · refine ((box_meas A B hA hB).mul ?_).aestronglyMeasurable
    apply Continuous.measurable
    exact Continuous.div continuous_const (by fun_prop) fun p => hne _
  · rw [norm_mul, norm_div, norm_one]
    refine mul_le_one₀ (box_norm A B p) (by positivity) ?_
    rw [div_le_one (norm_pos_iff.2 (hne _))]
    have := Complex.abs_re_le_norm (1 - ((b * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)
    simpa using this

private lemma boxBound {n : ℕ} (e f : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (a : ℝ)
    (ha : 0 < a) :
    ∑ i, ‖∫ p, (box A B p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ ≤
      Real.sqrt (μ.real A) * Real.sqrt (μ.real B) := by
  have h1 := half e f he hf A B hA hB a⁻¹
  have h2 := half e f he hf A B hA hB (-a⁻¹)
  have h3 : ∀ i, ‖∫ p, (box A B p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ ≤
      (‖∫ p, (box A B p * (1 / (1 - ((a⁻¹ * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ)‖ +
      ‖∫ p, (box A B p * (1 / (1 - (((-a⁻¹) * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ)‖) * (1 / 2) := by
    intro i
    have : ∫ p, (box A B p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ) =
      ((∫ p, (box A B p * (1 / (1 - ((a⁻¹ * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ)) -
      ∫ p, (box A B p * (1 / (1 - (((-a⁻¹) * (p.1 - p.2) : ℝ) : ℂ) * Complex.I))) *
        P (f i) (e i) p ∂(μ.prod μ)) * (1 / (2 * Complex.I)) := by
      rw [← integral_sub (int_half A B hA hB _ _ _) (int_half A B hA hB _ _ _), ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rw [ker_eq a p.1 p.2 ha]; ring
    rw [this, norm_mul]
    have h5 : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp
    rw [h5]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by norm_num)
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  linarith

private lemma int_box (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (a : ℝ)
    (ha : 0 < a) (f e : Lp ℂ 2 μ) : Integrable (fun p : ℝ × ℝ =>
      (box A B p * (kernel a p.1 p.2 : ℂ)) * P f e p) (μ.prod μ) := by
  refine (intP f e).bdd_mul (c := 1) ?_ (ae_of_all _ fun p => ?_)
  · exact ((box_meas A B hA hB).mul (ker_cont a ha).measurable).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_one₀ (box_norm A B p) (norm_nonneg _) (ker_bound a ha _ _)

private lemma pair_eq (a : ℝ) (ha : 0 < a) (f e : Lp ℂ 2 μ) :
    ∫ x, conj (f x) * K μ a e x ∂μ =
      ∫ p, (box Set.univ Set.univ p * (kernel a p.1 p.2 : ℂ)) * P f e p ∂(μ.prod μ) := by
  rw [integral_prod _ (int_box _ _ .univ .univ a ha f e)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [K]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [box, P, Set.indicator_univ, Pi.one_apply]; ring

private lemma finBound {n : ℕ} (e f : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) (S : Finset ℝ) (a : ℝ) :
    ∑ i, ‖∫ p, (box S S p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ ≤
      ∑ q ∈ S ×ˢ S, |kernel a q.1 q.2| * μ.real Set.univ := by
  have hdec : ∀ p : ℝ × ℝ, box S S p * (kernel a p.1 p.2 : ℂ) =
      ∑ q ∈ S ×ˢ S, (kernel a q.1 q.2 : ℂ) * box {q.1} {q.2} p := by
    intro p
    by_cases h : p ∈ S ×ˢ S
    · rw [Finset.sum_eq_single p]
      · have := Finset.mem_product.1 h
        simp [box, this.1, this.2]
      · intro q _ hq
        have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
          by_contra hc; push Not at hc; exact hq (Prod.ext hc.1 hc.2).symm
        rcases this with h | h <;> simp [box, h]
      · intro h'; exact absurd h h'
    · rw [Finset.sum_eq_zero]
      · have : p.1 ∉ S ∨ p.2 ∉ S := by
          by_contra hc; push Not at hc; exact h (Finset.mem_product.2 hc)
        rcases this with h | h <;> simp [box, h]
      · intro q hq
        have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
          by_contra hc; push Not at hc; exact h (by rwa [Prod.ext hc.1 hc.2])
        rcases this with h | h <;> simp [box, h]
  have hib : ∀ (q : ℝ × ℝ) i, Integrable (fun p => box {q.1} {q.2} p * P (f i) (e i) p) (μ.prod μ) :=
    fun q i => (intP (f i) (e i)).bdd_mul (c := 1)
      (box_meas _ _ (.singleton _) (.singleton _)).aestronglyMeasurable
      (ae_of_all _ fun p => box_norm _ _ p)
  have h1 : ∀ i, ‖∫ p, (box S S p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ ≤
      ∑ q ∈ S ×ˢ S, |kernel a q.1 q.2| * ‖∫ p, box {q.1} {q.2} p * P (f i) (e i) p ∂(μ.prod μ)‖ := by
    intro i
    have : ∫ p, (box S S p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ) =
        ∑ q ∈ S ×ˢ S, (kernel a q.1 q.2 : ℂ) * ∫ p, box {q.1} {q.2} p * P (f i) (e i) p ∂(μ.prod μ) := by
      simp only [hdec, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun q _ => (hib q i).const_mul _]
      exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun q _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (rankOne e f he hf {q.1} {q.2} (.singleton _) (.singleton _) _ _
    (measurable_one.indicator (.singleton _)) (measurable_one.indicator (.singleton _))
    (ind_norm _) (ind_norm _)).trans ?_
  have m : ∀ A : Set ℝ, Real.sqrt (μ.real A) ≤ Real.sqrt (μ.real Set.univ) :=
    fun A => Real.sqrt_le_sqrt (measureReal_mono (Set.subset_univ _))
  calc _ ≤ Real.sqrt (μ.real Set.univ) * Real.sqrt (μ.real Set.univ) :=
        mul_le_mul (m _) (m _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt measureReal_nonneg

private lemma uniform (a : ℝ) (ha : 0 < a) : traceNorm μ a ≤ μ Set.univ := by
  refine iSup_le fun n => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => ?_
  rw [← ofReal_measureReal (μ := μ) (s := Set.univ)]
  apply ENNReal.ofReal_le_ofReal
  simp only [pair_eq a ha]
  exact (boxBound e f he hf _ _ .univ .univ a ha).trans_eq (Real.mul_self_sqrt measureReal_nonneg)

private lemma split (S : Finset ℝ) (a : ℝ) (ha : 0 < a) : traceNorm μ a ≤
    ENNReal.ofReal ((∑ q ∈ S ×ˢ S, |kernel a q.1 q.2| * μ.real Set.univ) +
      2 * (Real.sqrt (μ.real (S : Set ℝ)ᶜ) * Real.sqrt (μ.real Set.univ))) := by
  refine iSup_le fun n => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => ?_
  apply ENNReal.ofReal_le_ofReal
  have hS : MeasurableSet (S : Set ℝ) := S.measurableSet
  have h1 := finBound e f he hf S a
  have h2 := boxBound e f he hf (S : Set ℝ)ᶜ Set.univ hS.compl .univ a ha
  have h3 := boxBound e f he hf (S : Set ℝ) (S : Set ℝ)ᶜ hS hS.compl a ha
  have h4 : Real.sqrt (μ.real (S : Set ℝ)) * Real.sqrt (μ.real (S : Set ℝ)ᶜ) ≤
      Real.sqrt (μ.real (S : Set ℝ)ᶜ) * Real.sqrt (μ.real Set.univ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (measureReal_mono (Set.subset_univ _)))
      (Real.sqrt_nonneg _)
  have h5 : ∀ i, ‖∫ x, conj (f i x) * K μ a (e i) x ∂μ‖ ≤
      ‖∫ p, (box S S p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ +
      ‖∫ p, (box (S : Set ℝ)ᶜ Set.univ p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ +
      ‖∫ p, (box S (S : Set ℝ)ᶜ p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p ∂(μ.prod μ)‖ := by
    intro i
    have i1 := int_box (S : Set ℝ) S hS hS a ha (f i) (e i)
    have i2 := int_box (S : Set ℝ)ᶜ Set.univ hS.compl .univ a ha (f i) (e i)
    have i3 := int_box (S : Set ℝ) (S : Set ℝ)ᶜ hS hS.compl a ha (f i) (e i)
    rw [pair_eq a ha]
    have : ∀ p : ℝ × ℝ, (box Set.univ Set.univ p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p =
        (box S S p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p +
        (box (S : Set ℝ)ᶜ Set.univ p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p +
        (box S (S : Set ℝ)ᶜ p * (kernel a p.1 p.2 : ℂ)) * P (f i) (e i) p := by
      intro p
      by_cases h : p.1 ∈ S <;> by_cases h' : p.2 ∈ S <;> simp [box, h, h']
    simp only [this]
    have e12 := integral_add i1 i2
    have e123 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at e123
    rw [e123, e12]
    exact norm_add₃_le
  refine (Finset.sum_le_sum fun i _ => h5 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

private lemma tail (C : Set ℝ) (hC : C.Countable) (h0 : μ Cᶜ = 0) (d : ℝ) (hd : 0 < d) :
    ∃ S : Finset ℝ, μ.real (S : Set ℝ)ᶜ < d := by
  have hC' : (insert 0 C).Countable := hC.insert 0
  obtain ⟨g, hg⟩ := hC'.exists_eq_range (Set.insert_nonempty _ _)
  let s : ℕ → Set ℝ := fun n => ((Finset.range n).image g : Finset ℝ)
  have hmono : Monotone s := fun m n h =>
    Finset.coe_subset.2 (Finset.image_subset_image (Finset.range_mono h))
  have hU : ⋃ n, s n = insert 0 C := by
    rw [hg]
    ext x
    simp only [s, Set.mem_iUnion, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_range]
    exact ⟨fun ⟨_, k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hfull : μ (insert 0 C) = μ Set.univ := by
    apply measure_congr
    rw [ae_eq_univ]
    exact measure_mono_null (Set.compl_subset_compl.2 (Set.subset_insert _ _)) h0
  rw [hU, hfull] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds (sub_lt_self (μ.real Set.univ) hd))).exists
  refine ⟨(Finset.range n).image g, ?_⟩
  rw [measureReal_compl (Finset.measurableSet _)]
  have : μ.real Set.univ - d < μ.real (((Finset.range n).image g : Finset ℝ) : Set ℝ) := hn
  linarith

private lemma ker_zero (x y : ℝ) : Tendsto (fun a => |kernel a x y|) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : x = y
  · subst h; simp [kernel]
  · have hne : |x - y| ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
      have : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 h)
      positivity
    have : ContinuousAt (fun a => |kernel a x y|) 0 := by
      unfold kernel
      have h1 : ContinuousAt (fun a : ℝ => a * (x - y)) 0 := by fun_prop
      have h2 : ContinuousAt (fun a : ℝ => |x - y| ^ 2 + a ^ 2) 0 := by fun_prop
      exact (h1.div h2 hne).abs
    have h0 := this.tendsto
    simp only [kernel, zero_mul, zero_div, abs_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds

private lemma atomic (C : Set ℝ) (hC : C.Countable) (h0 : μ Cᶜ = 0) :
    Tendsto (fun a => traceNorm μ a) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  set r := ε.toReal
  have hr : 0 < r := ENNReal.toReal_pos hε.ne' htop
  set M := μ.real Set.univ
  have hM : 0 ≤ M := measureReal_nonneg
  obtain ⟨S, hS⟩ := tail (μ := μ) C hC h0 ((r / (4 * (Real.sqrt M + 1))) ^ 2) (by positivity)
  have h1 : Real.sqrt (μ.real (S : Set ℝ)ᶜ) ≤ r / (4 * (Real.sqrt M + 1)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hS.le⟩
  have h2 : 2 * (Real.sqrt (μ.real (S : Set ℝ)ᶜ) * Real.sqrt M) ≤ r / 2 := by
    have h3 : Real.sqrt (μ.real (S : Set ℝ)ᶜ) * Real.sqrt M ≤
        r / (4 * (Real.sqrt M + 1)) * (Real.sqrt M + 1) :=
      mul_le_mul h1 (by linarith) (Real.sqrt_nonneg _) (by positivity)
    have h4 : r / (4 * (Real.sqrt M + 1)) * (Real.sqrt M + 1) = r / 4 := by field_simp
    linarith
  have hlim : Tendsto (fun a => ∑ q ∈ S ×ˢ S, |kernel a q.1 q.2| * M) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (S ×ˢ S) fun q _ => (ker_zero q.1 q.2).mul_const M
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hr)), self_mem_nhdsWithin] with a h5 ha
  refine (split S a ha).trans ?_
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Pf172463

theorem OMA.solution : type_of% @OMA.S_mo_172463_c2.main :=
  fun _ _ => ⟨fun a ha => Pf172463.uniform a ha, fun ⟨C, hC, h0⟩ => Pf172463.atomic C hC h0⟩
