import OMAStatements.S_mo_200670_c2
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MO200670

/-! ### Part A: energies of smooth functions -/

/-- smooth functions on the line -/
def Sm (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f

lemma Sm.deriv {f : ℝ → ℝ} (h : Sm f) : Sm (deriv f) :=
  (contDiff_infty_iff_deriv.1 h).2
lemma Sm.diff {f : ℝ → ℝ} (h : Sm f) : Differentiable ℝ f :=
  (contDiff_infty_iff_deriv.1 h).1
lemma Sm.cont {f : ℝ → ℝ} (h : Sm f) : Continuous f := h.diff.continuous
lemma Sm.add {f g : ℝ → ℝ} (h : Sm f) (h' : Sm g) : Sm (fun x => f x + g x) := ContDiff.add h h'
lemma Sm.sub {f g : ℝ → ℝ} (h : Sm f) (h' : Sm g) : Sm (fun x => f x - g x) := ContDiff.sub h h'
lemma Sm.mul {f g : ℝ → ℝ} (h : Sm f) (h' : Sm g) : Sm (fun x => f x * g x) := ContDiff.mul h h'
lemma Sm.cmul {f : ℝ → ℝ} (c : ℝ) (h : Sm f) : Sm (fun x => c * f x) :=
  ContDiff.mul contDiff_const h
lemma Sm.aff {f : ℝ → ℝ} (a b : ℝ) (h : Sm f) : Sm (fun x => f (a * x + b)) :=
  ContDiff.comp h (by fun_prop)

/-- the energy of `f` on `A` -/
noncomputable def En (A : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x in A, ENNReal.ofReal (f x ^ 2)

/-- the Sobolev energy of order `k` of `f` on `A` -/
noncomputable def N (A : Set ℝ) : ℕ → (ℝ → ℝ) → ℝ≥0∞
  | 0, f => En A f
  | (k + 1), f => En A f + N A k (deriv f)

lemma ofReal_add_sq (a b : ℝ) :
    ENNReal.ofReal ((a + b) ^ 2) ≤ 2 * (ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

lemma meas_sq {f : ℝ → ℝ} (h : Continuous f) :
    Measurable fun x => ENNReal.ofReal (f x ^ 2) := (h.pow 2).measurable.ennreal_ofReal

lemma En_add (A : Set ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (_hg : Continuous g) :
    En A (fun x => f x + g x) ≤ 2 * (En A f + En A g) := by
  unfold En
  rw [← lintegral_add_left (meas_sq hf), ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun x => ofReal_add_sq _ _

lemma N_add (A : Set ℝ) (k : ℕ) {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) :
    N A k (fun x => f x + g x) ≤ 2 * (N A k f + N A k g) := by
  induction k generalizing f g with
  | zero => exact En_add A hf.cont hg.cont
  | succ k ih =>
    have : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x := by
      ext x; exact deriv_add (hf.diff x) (hg.diff x)
    simp only [N, this]
    calc _ ≤ 2 * (En A f + En A g) + 2 * (N A k (deriv f) + N A k (deriv g)) :=
          add_le_add (En_add A hf.cont hg.cont) (ih hf.deriv hg.deriv)
      _ = _ := by ring

lemma N_cmul (A : Set ℝ) (k : ℕ) (c : ℝ) {f : ℝ → ℝ} (hf : Sm f) :
    N A k (fun x => c * f x) = ENNReal.ofReal (c ^ 2) * N A k f := by
  have key : ∀ g : ℝ → ℝ, Sm g → En A (fun x => c * g x) = ENNReal.ofReal (c ^ 2) * En A g := by
    intro g hg
    unfold En
    rw [← lintegral_const_mul _ (meas_sq hg.cont)]
    congr 1; ext x
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  induction k generalizing f with
  | zero => exact key f hf
  | succ k ih =>
    have : deriv (fun x => c * f x) = fun x => c * deriv f x := by
      ext x; exact deriv_const_mul _ (hf.diff x)
    simp only [N, this, key f hf, ih hf.deriv, mul_add]

lemma N_sub (A : Set ℝ) (k : ℕ) {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) :
    N A k (fun x => f x - g x) ≤ 2 * (N A k f + N A k g) := by
  have := N_add A k hf (hg.cmul (-1))
  rw [N_cmul A k _ hg] at this
  simpa [sub_eq_add_neg] using this

lemma En_mono {A B : Set ℝ} (h : A ⊆ B) (f : ℝ → ℝ) : En A f ≤ En B f :=
  lintegral_mono_set h

lemma N_mono {A B : Set ℝ} (h : A ⊆ B) (k : ℕ) (f : ℝ → ℝ) : N A k f ≤ N B k f := by
  induction k generalizing f with
  | zero => exact En_mono h f
  | succ k ih => exact add_le_add (En_mono h f) (ih _)

lemma deriv_eqOn {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ} (h : EqOn f g U) :
    EqOn (deriv f) (deriv g) U := fun x hx =>
  Filter.EventuallyEq.deriv_eq (by filter_upwards [hU.mem_nhds hx] with y hy using h hy)

lemma N_congr {A U : Set ℝ} (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U) (k : ℕ)
    {f g : ℝ → ℝ} (h : EqOn f g U) : N A k f = N A k g := by
  have key : ∀ f g : ℝ → ℝ, EqOn f g U → En A f = En A g := fun f g h =>
    setLIntegral_congr_fun hA fun x hx => by simp only [h (hAU hx)]
  induction k generalizing f g with
  | zero => exact key f g h
  | succ k ih => simp only [N, key f g h, ih (deriv_eqOn hU h)]

lemma N_supp {A B U : Set ℝ} (hU : IsOpen U) (hAU : A ⊆ B ∪ U) (k : ℕ)
    {f : ℝ → ℝ} (h : ∀ x ∈ U, f x = 0) : N A k f ≤ N B k f := by
  have key : ∀ f : ℝ → ℝ, (∀ x ∈ U, f x = 0) → En A f ≤ En B f := by
    intro f h
    calc En A f ≤ En (B ∪ U) f := En_mono hAU f
      _ ≤ En B f + En U f := lintegral_union_le _ _ _
      _ = En B f := by
        have : En U f = 0 := by
          unfold En
          rw [setLIntegral_congr_fun (g := fun _ => 0) hU.measurableSet
            (fun x hx => by simp [h x hx])]
          simp
        rw [this, add_zero]
  induction k generalizing f with
  | zero => exact key f h
  | succ k ih =>
    refine add_le_add (key f h) (ih fun x hx => ?_)
    have := deriv_eqOn hU (f := f) (g := fun _ => 0) h hx
    simpa using this

lemma N_mul {θ : ℝ → ℝ} (hθ : Sm θ) (hc : HasCompactSupport θ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (A : Set ℝ) (f : ℝ → ℝ), Sm f →
      N A k (fun x => θ x * f x) ≤ C * N A k f := by
  have key : ∀ θ : ℝ → ℝ, Sm θ → HasCompactSupport θ →
      ∃ C : ℝ≥0, ∀ (A : Set ℝ) (f : ℝ → ℝ), Sm f → En A (fun x => θ x * f x) ≤ C * En A f := by
    intro θ hθ hc
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hθ.cont
    refine ⟨(M ^ 2).toNNReal, fun A f hf => ?_⟩
    unfold En
    rw [← lintegral_const_mul _ (meas_sq hf.cont)]
    refine lintegral_mono fun x => ?_
    change _ ≤ ENNReal.ofReal _ * _
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have := hM x
    rw [← sq_abs (θ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  induction k generalizing θ with
  | zero => exact key θ hθ hc
  | succ k ih =>
    obtain ⟨C0, h0⟩ := key θ hθ hc
    obtain ⟨C1, h1⟩ := ih hθ hc
    obtain ⟨C2, h2⟩ := ih hθ.deriv hc.deriv
    refine ⟨C0 + 2 * C2 + 2 * C1, fun A f hf => ?_⟩
    have hd : deriv (fun x => θ x * f x) = fun x => deriv θ x * f x + θ x * deriv f x := by
      ext x; exact deriv_mul (hθ.diff x) (hf.diff x)
    have hle : ∀ (k : ℕ) (f : ℝ → ℝ), N A k f ≤ N A (k + 1) f := by
      intro k
      induction k with
      | zero => intro f; exact le_self_add
      | succ k ih => intro f; exact add_le_add le_rfl (ih _)
    have e1 : En A f ≤ N A (k + 1) f := le_self_add
    have e2 : N A k (deriv f) ≤ N A (k + 1) f := le_add_self
    calc N A (k + 1) (fun x => θ x * f x)
        = En A (fun x => θ x * f x) + N A k (fun x => deriv θ x * f x + θ x * deriv f x) := by
          simp only [N, hd]
      _ ≤ C0 * En A f + 2 * (C2 * N A k f + C1 * N A k (deriv f)) :=
          add_le_add (h0 A f hf) ((N_add A k (hθ.deriv.mul hf) (hθ.mul hf.deriv)).trans
            (by gcongr; exacts [h2 A f hf, h1 A _ hf.deriv]))
      _ ≤ C0 * N A (k + 1) f + 2 * (C2 * N A (k + 1) f + C1 * N A (k + 1) f) := by
          gcongr; exact hle k f
      _ = _ := by push_cast; ring

lemma lint_aff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (a * x + b) = ENNReal.ofReal |a⁻¹| * ∫⁻ x, g x := by
  have h1 : ∫⁻ x, g (a * x + b) = ∫⁻ y, g (y + b) ∂(Measure.map (a * ·) volume) :=
    (lintegral_map (f := fun y => g (y + b)) (by fun_prop) (by fun_prop)).symm
  rw [h1, Real.map_volume_mul_left ha, lintegral_smul_measure, lintegral_add_right_eq_self g b,
    smul_eq_mul]

lemma En_aff {a : ℝ} (ha : a ≠ 0) (b : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, a * x + b ∈ B) {f : ℝ → ℝ} (hf : Continuous f) :
    En A (fun x => f (a * x + b)) ≤ ENNReal.ofReal |a⁻¹| * En B f := by
  unfold En
  rw [← lintegral_indicator hA, ← lintegral_indicator hB,
    ← lint_aff ha b ((meas_sq hf).indicator hB)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ A
  · simp [hx, hAB x hx]
  · simp [hx]

lemma N_aff {a : ℝ} (ha : a ≠ 0) (b : ℝ) (k : ℕ) : ∃ C : ℝ≥0, ∀ {A B : Set ℝ},
    MeasurableSet A → MeasurableSet B → (∀ x ∈ A, a * x + b ∈ B) → ∀ {f : ℝ → ℝ}, Sm f →
      N A k (fun x => f (a * x + b)) ≤ C * N B k f := by
  induction k with
  | zero => exact ⟨Real.toNNReal |a⁻¹|, fun hA hB h f hf => En_aff ha b hA hB h hf.cont⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨Real.toNNReal |a⁻¹| + Real.toNNReal (a ^ 2) * C, fun {A B} hA hB h f hf => ?_⟩
    have hd : deriv (fun x => f (a * x + b)) = fun x => a * deriv f (a * x + b) := by
      ext x
      have h1 : HasDerivAt (fun x => a * x + b) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const b
      have := (hf.diff (a * x + b)).hasDerivAt.comp x h1
      rw [mul_comm]; exact this.deriv
    simp only [N, hd]
    rw [N_cmul A k a (hf.deriv.aff a b)]
    calc _ ≤ ENNReal.ofReal |a⁻¹| * En B f + ENNReal.ofReal (a ^ 2) * (C * N B k (deriv f)) :=
          add_le_add (En_aff ha b hA hB h hf.cont) (by gcongr; exact hC hA hB h hf.deriv)
      _ ≤ (ENNReal.ofReal |a⁻¹| + ENNReal.ofReal (a ^ 2) * C) *
          (En B f + N B k (deriv f)) := by
          rw [add_mul, mul_add, mul_add]
          refine add_le_add le_self_add ?_
          rw [mul_assoc, mul_assoc]; exact le_add_self
      _ = _ := by push_cast; rfl

lemma En_ne_top {A : Set ℝ} (hA : Bornology.IsBounded A) {f : ℝ → ℝ} (hf : Continuous f) :
    En A f ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine ne_top_of_le_ne_top ?_ (En_mono hR f)
  have : IntegrableOn (fun x => f x ^ 2) (Metric.closedBall 0 R) :=
    (hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact this.lintegral_lt_top.ne

lemma N_ne_top {A : Set ℝ} (hA : Bornology.IsBounded A) (k : ℕ) {f : ℝ → ℝ} (hf : Sm f) :
    N A k f ≠ ⊤ := by
  induction k generalizing f with
  | zero => exact En_ne_top hA hf.cont
  | succ k ih => exact ENNReal.add_ne_top.2 ⟨En_ne_top hA hf.cont, ih hf.deriv⟩

/-! ### Gluing two smooth functions at `0` -/

/-- `u` on `[0,∞)`, `v` on `(-∞,0)` -/
noncomputable def glue (u v : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then u x else v x

lemma glue_deriv {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h0 : u 0 = v 0) (h1 : deriv u 0 = deriv v 0) (x : ℝ) :
    HasDerivAt (glue u v) (glue (deriv u) (deriv v) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [glue, if_neg (not_le.2 hx)]
    refine (hv x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [glue, if_neg (not_le.2 hy)]
  · rw [glue, if_pos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · rw [h1]
      refine (hv 0).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (show y ≤ 0 from hy) with rfl | h
        · simp [glue, h0]
        · rw [glue, if_neg (not_le.2 h)]
      · simp [glue, h0]
    · refine (hu 0).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rw [glue, if_pos (show 0 ≤ y from hy)]
      · simp [glue]
  · rw [glue, if_pos hx.le]
    refine (hu x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [glue, if_pos (le_of_lt hy)]

lemma glue_sm {u v : ℝ → ℝ} (hu : Sm u) (hv : Sm v)
    (h : ∀ j : ℕ, deriv^[j] u 0 = deriv^[j] v 0) : Sm (glue u v) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing u v with
  | zero =>
    have := fun x => (glue_deriv hu.diff hv.diff (h 0) (h 1) x).differentiableAt
    exact contDiff_zero.2 (Differentiable.continuous this)
  | succ n ih =>
    have hd := glue_deriv hu.diff hv.diff (h 0) (h 1)
    have e : deriv (glue u v) = glue (deriv u) (deriv v) := funext fun x => (hd x).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [e]
    exact ih hu.deriv hv.deriv fun j => h (j + 1)

lemma glue_N (k : ℕ) (u v : ℝ → ℝ) (hu : Sm u) (hv : Sm v)
    (h : ∀ j : ℕ, deriv^[j] u 0 = deriv^[j] v 0) :
    N univ k (glue u v) ≤ N (Ioi 0) k u + N (Iio 0) k v := by
  have key : ∀ u v : ℝ → ℝ, En univ (glue u v) ≤ En (Ioi 0) u + En (Iio 0) v := by
    intro u v
    have e : (univ : Set ℝ) = (Ioi 0 ∪ Iio 0) ∪ {0} := by
      ext x; simpa using (em (x = 0))
    have h0 : En {0} (glue u v) = 0 := by simp [En]
    have h1 : En (Ioi 0) (glue u v) = En (Ioi 0) u :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [glue, if_pos (le_of_lt (show 0 < x from hx))]
    have h2 : En (Iio 0) (glue u v) = En (Iio 0) v :=
      setLIntegral_congr_fun measurableSet_Iio fun x hx => by
        simp only [glue, if_neg (not_le.2 (show x < 0 from hx))]
    calc En univ (glue u v) ≤ En (Ioi 0 ∪ Iio 0) (glue u v) + En {0} (glue u v) := by
          rw [e]; exact lintegral_union_le _ _ _
      _ ≤ _ := by
          rw [h0, add_zero, ← h1, ← h2]; exact lintegral_union_le _ _ _
  induction k generalizing u v with
  | zero => exact key u v
  | succ k ih =>
    have e : deriv (glue u v) = glue (deriv u) (deriv v) := funext fun x =>
      (glue_deriv hu.diff hv.diff (h 0) (h 1) x).deriv
    simp only [N, e]
    calc _ ≤ (En (Ioi 0) u + En (Iio 0) v) + (N (Ioi 0) k (deriv u) + N (Iio 0) k (deriv v)) :=
          add_le_add (key u v) (ih _ _ hu.deriv hv.deriv fun j => h (j + 1))
      _ = _ := by ring

/-! ### Part B: a two-sided Seeley sequence and the reflected series -/

lemma sum_two_abs : Summable fun j : ℤ => (2 : ℝ) ^ (-|j|) := by
  have h : Summable fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) := by
    simpa using (summable_geometric_two)
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h

/-- the unnormalised weights -/
noncomputable def bw (j : ℤ) : ℝ := (-1) ^ j * 2 ^ (-(j * (j - 1))) / (1 + 4 ^ j)

lemma four_zpow (j : ℤ) : (4 : ℝ) ^ j = 2 ^ (2 * j) := by
  rw [zpow_mul]; norm_num

lemma abs_neg_one_zpow (j : ℤ) : |(-1 : ℝ) ^ j| = 1 := by
  rw [abs_zpow]; simp

lemma sum_gauss (m : ℤ) : Summable fun j : ℤ => (2 : ℝ) ^ (-(j * (j - 1))) * 4 ^ (m * j) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (sum_two_abs.mul_left ((2 : ℝ) ^ ((|1 + 2 * m| + 1) ^ 2)))
  rw [four_zpow, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  have h1 : (1 + 2 * m) * j ≤ |1 + 2 * m| * |j| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |j| * |j| = j * j := abs_mul_abs_self j
  nlinarith [sq_nonneg (|1 + 2 * m| + 1 - |j|), abs_nonneg j, abs_nonneg (1 + 2 * m)]

lemma bw_abs_le (j : ℤ) : |bw j| ≤ 2 ^ (-(j * (j - 1))) := by
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have h2 : (0 : ℝ) < 2 ^ (-(j * (j - 1))) := by positivity
  rw [bw, abs_div, abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos h2,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + 4 ^ j)]
  exact div_le_self h2.le (by linarith)

lemma bw_adm (m : ℤ) : Summable fun j : ℤ => |bw j| * (4 : ℝ) ^ (m * j) :=
  Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => mul_le_mul_of_nonneg_right (bw_abs_le j) (by positivity)) (sum_gauss m)

lemma bw_adm' (m : ℤ) : Summable fun j : ℤ => bw j * (4 : ℝ) ^ (m * j) := by
  refine Summable.of_norm ((bw_adm m).congr fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (m * j))]

/-- the moments alternate, by the symmetry `j ↦ 1 + 2m - j` -/
lemma bw_step (m : ℤ) :
    ∑' j : ℤ, bw j * (4 : ℝ) ^ ((m + 1) * j) = - ∑' j : ℤ, bw j * (4 : ℝ) ^ (m * j) := by
  rw [eq_neg_iff_add_eq_zero, ← (bw_adm' _).tsum_add (bw_adm' _)]
  have e : ∀ j : ℤ, bw j * (4 : ℝ) ^ ((m + 1) * j) + bw j * (4 : ℝ) ^ (m * j)
      = (-1) ^ j * 2 ^ (-(j * (j - 1)) + 2 * (m * j)) := by
    intro j
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    rw [show (m + 1) * j = m * j + j by ring, zpow_add₀ (by norm_num), bw,
      zpow_add₀ (by norm_num), ← four_zpow]
    field_simp
    ring
  simp_rw [e]
  set f : ℤ → ℝ := fun j => (-1) ^ j * 2 ^ (-(j * (j - 1)) + 2 * (m * j)) with hf
  have h1 : ∑' j, f (Equiv.subLeft (1 + 2 * m) j) = ∑' j, f j := Equiv.tsum_eq _ _
  have h2 : ∀ j, f (Equiv.subLeft (1 + 2 * m) j) = - f j := by
    intro j
    simp only [hf, Equiv.subLeft_apply]
    have : (-1 : ℝ) ^ (1 + 2 * m - j) = - (-1) ^ j := by
      rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul]
      rcases Int.even_or_odd j with h | h <;> simp [h.neg_one_zpow]
    rw [this, neg_mul]
    congr 3
    ring
  simp_rw [h2, tsum_neg] at h1
  linarith

lemma bw_zero : ∑' j : ℤ, bw j ≠ 0 := by
  have hs : Summable bw := by simpa using bw_adm' 0
  have h1 : Summable fun n : ℕ => bw (n + 1) :=
    hs.comp_injective (i := fun n : ℕ => (n : ℤ) + 1) fun a b h => by simpa using h
  have h2 : Summable fun n : ℕ => bw (-n) :=
    hs.comp_injective (i := fun n : ℕ => -(n : ℤ)) fun a b h => by simpa using h
  have e : ∑' j : ℤ, bw j = ∑' n : ℕ, (bw (n + 1) + bw (-n)) := by
    rw [h1.tsum_add h2, add_comm]
    have := (HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => bw (-j)) (m := ∑' n : ℕ, bw (-n))
      (m' := ∑' n : ℕ, bw (n + 1)) h2.hasSum (by simpa [add_comm] using h1.hasSum)).tsum_eq
    rw [← this]
    exact ((Equiv.neg ℤ).tsum_eq bw).symm
  have hp : ∀ n : ℕ, |bw (n + 1) + bw (-n)| ≤ 2 ^ (-((n : ℤ) * (n + 1))) := by
    intro n
    have a1 : (0 : ℝ) < 4 ^ ((n : ℤ) + 1) := by positivity
    have a2 : (0 : ℝ) < 4 ^ (-(n : ℤ)) := by positivity
    have e1 : bw (n + 1) + bw (-n) = (-1) ^ (n : ℤ) * 2 ^ (-((n : ℤ) * (n + 1))) *
        (1 / (1 + 4 ^ (-(n : ℤ))) - 1 / (1 + 4 ^ ((n : ℤ) + 1))) := by
      have s1 : (-1 : ℝ) ^ ((n : ℤ) + 1) = - (-1) ^ (n : ℤ) := by
        rw [zpow_add₀ (by norm_num)]; simp
      have s2 : (-1 : ℝ) ^ (-(n : ℤ)) = (-1) ^ (n : ℤ) := by
        rcases Int.even_or_odd (n : ℤ) with h | h
        · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
        · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
      rw [bw, bw, s1, s2, show -(((n : ℤ) + 1) * ((n : ℤ) + 1 - 1)) = -((n : ℤ) * (n + 1)) by ring,
        show -(-(n : ℤ) * (-(n : ℤ) - 1)) = -((n : ℤ) * (n + 1)) by ring]
      ring
    rw [e1, abs_mul, abs_mul, abs_neg_one_zpow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-((n : ℤ) * (n + 1))))]
    refine mul_le_of_le_one_right (by positivity) ?_
    have b1 : 1 / (1 + (4 : ℝ) ^ (-(n : ℤ))) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have b2 : 1 / (1 + (4 : ℝ) ^ ((n : ℤ) + 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have b3 : 0 < 1 / (1 + (4 : ℝ) ^ (-(n : ℤ))) := by positivity
    have b4 : 0 < 1 / (1 + (4 : ℝ) ^ ((n : ℤ) + 1)) := by positivity
    rw [abs_le]; constructor <;> linarith
  have ht : ∀ n : ℕ, |bw ((n + 1 : ℕ) + 1) + bw (-(n + 1 : ℕ))| ≤ 1 / 4 * (1 / 16) ^ n := by
    intro n
    refine (hp (n + 1)).trans ?_
    have : (1 / 4 * (1 / 16) ^ n : ℝ) = 2 ^ (-(2 + 4 * (n : ℤ))) := by
      rw [neg_add, zpow_add₀ (by norm_num), ← mul_neg, zpow_mul]
      simp only [zpow_neg, zpow_natCast, one_div_pow]
      norm_num
    rw [this]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    push_cast
    have : (0 : ℤ) ≤ n * (n - 1) := by
      rcases n with _ | n
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    nlinarith
  have hsum : Summable fun n : ℕ => bw (n + 1) + bw (-n) := h1.add h2
  have hg : Summable fun n : ℕ => (1 / 4 * (1 / 16) ^ n : ℝ) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have tail : |∑' n : ℕ, (bw ((n + 1 : ℕ) + 1) + bw (-(n + 1 : ℕ)))| ≤ 4 / 15 := by
    have := tsum_of_norm_bounded (f := fun n : ℕ => bw ((n + 1 : ℕ) + 1) + bw (-(n + 1 : ℕ)))
      hg.hasSum ht
    rwa [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 / 4 * (1 - 1 / 16)⁻¹ : ℝ) = 4 / 15 by norm_num] at this
  rw [e, hsum.tsum_eq_zero_add]
  have h0 : bw ((0 : ℕ) + 1) + bw (-(0 : ℕ)) = 3 / 10 := by norm_num [bw]
  rw [h0]
  intro h
  rw [abs_le] at tail
  linarith [tail.1]

/-- sequences that decay faster than every power of `4 ^ j`, in both directions -/
def Adm (a : ℤ → ℝ) : Prop := ∀ m : ℤ, Summable fun j : ℤ => |a j| * (4 : ℝ) ^ (m * j)

/-- multiplication by `-4 ^ j` -/
noncomputable def sh (a : ℤ → ℝ) (j : ℤ) : ℝ := a j * -(4 : ℝ) ^ j

lemma Adm.sh {a : ℤ → ℝ} (h : Adm a) : Adm (sh a) := fun m => by
  refine (h (m + 1)).congr fun j => ?_
  rw [MO200670.sh, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ j), add_mul,
    one_mul, zpow_add₀ (by norm_num)]
  ring

lemma Adm.s0 {a : ℤ → ℝ} (h : Adm a) : Summable fun j => |a j| := by simpa using h 0

lemma seeley : ∃ a : ℤ → ℝ, Adm a ∧ ∀ m : ℕ, ∑' j, sh^[m] a j = 1 := by
  set M := ∑' j : ℤ, bw j with hM
  refine ⟨fun j => bw j / M, fun m => ?_, fun m => ?_⟩
  · refine ((bw_adm m).mul_right |M|⁻¹).congr fun j => ?_
    rw [abs_div]; ring
  · have e : ∀ m : ℕ, ∀ j, sh^[m] (fun j => bw j / M) j
        = (-1) ^ m / M * (bw j * (4 : ℝ) ^ ((m : ℤ) * j)) := by
      intro m
      induction m with
      | zero => intro j; simp; ring
      | succ m ih =>
        intro j
        rw [Function.iterate_succ_apply']
        change sh^[m] (fun j => bw j / M) j * -(4 : ℝ) ^ j = _
        rw [ih]
        push_cast
        rw [add_mul, one_mul, zpow_add₀ (by norm_num), pow_succ]
        ring
    have s : ∀ m : ℕ, ∑' j : ℤ, bw j * (4 : ℝ) ^ ((m : ℤ) * j) = (-1) ^ m * M := by
      intro m
      induction m with
      | zero => simp [hM]
      | succ m ih => push_cast; rw [bw_step, ih, pow_succ]; ring
    simp_rw [e]
    rw [tsum_mul_left, s]
    have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have := bw_zero
    rw [← hM] at this
    field_simp
    rw [sq, h1]

/-- the reflected series `x ↦ ∑ a_j g(-4^j x)` -/
noncomputable def Ks (a : ℤ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∑' j : ℤ, a j * g (-(4 : ℝ) ^ j * x)

lemma Ks_summable {a : ℤ → ℝ} (ha : Adm a) {g : ℝ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (x : ℝ) : Summable fun j : ℤ => a j * g (-(4 : ℝ) ^ j * x) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  refine Summable.of_norm_bounded (ha.s0.mul_right M) fun j => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

lemma Ks_deriv {a : ℤ → ℝ} (ha : Adm a) {g : ℝ → ℝ} (hg : Sm g) (hc : HasCompactSupport g)
    (x : ℝ) : HasDerivAt (Ks a g) (Ks (sh a) (deriv g) x) x := by
  obtain ⟨M, hM⟩ := hc.deriv.exists_bound_of_continuous hg.deriv.cont
  refine hasDerivAt_tsum (u := fun j => |sh a j| * M) (ha.sh.s0.mul_right M)
    (g' := fun j x => sh a j * deriv g (-(4 : ℝ) ^ j * x))
    (fun j y => ?_) (fun j y => ?_) (Ks_summable ha hg.cont hc 0) x
  · have h1 : HasDerivAt (fun x => -(4 : ℝ) ^ j * x) (-(4 : ℝ) ^ j) y := by
      simpa using (hasDerivAt_id y).const_mul (-(4 : ℝ) ^ j)
    have := ((hg.diff (-(4 : ℝ) ^ j * y)).hasDerivAt.comp y h1).const_mul (a j)
    refine this.congr_deriv ?_
    simp only [MO200670.sh]; ring
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

lemma Ks_deriv_eq {a : ℤ → ℝ} (ha : Adm a) {g : ℝ → ℝ} (hg : Sm g) (hc : HasCompactSupport g) :
    deriv (Ks a g) = Ks (sh a) (deriv g) := funext fun x => (Ks_deriv ha hg hc x).deriv

lemma Ks_sm {a : ℤ → ℝ} (ha : Adm a) {g : ℝ → ℝ} (hg : Sm g) (hc : HasCompactSupport g) :
    Sm (Ks a g) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing a g with
  | zero =>
    exact contDiff_zero.2
      (Differentiable.continuous fun x => (Ks_deriv ha hg hc x).differentiableAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (Ks_deriv ha hg hc x).differentiableAt, by simp, ?_⟩
    rw [Ks_deriv_eq ha hg hc]
    exact ih ha.sh hg.deriv hc.deriv

lemma Ks_iter {a : ℤ → ℝ} (ha : Adm a) (h1 : ∀ m : ℕ, ∑' j, sh^[m] a j = 1) {g : ℝ → ℝ}
    (hg : Sm g) (hc : HasCompactSupport g) (j : ℕ) :
    deriv^[j] (Ks a g) 0 = deriv^[j] g 0 := by
  have key : ∀ (j : ℕ) (a : ℤ → ℝ) (g : ℝ → ℝ), Adm a → Sm g → HasCompactSupport g →
      deriv^[j] (Ks a g) = Ks (sh^[j] a) (deriv^[j] g) := by
    intro j
    induction j with
    | zero => intro a g _ _ _; rfl
    | succ j ih =>
      intro a g ha hg hc
      rw [Function.iterate_succ_apply, Ks_deriv_eq ha hg hc, ih _ _ ha.sh hg.deriv hc.deriv]
      rfl
  rw [key j a g ha hg hc, Ks]
  simp only [mul_zero]
  rw [tsum_mul_right, h1, one_mul]

lemma cs_tsum {a g : ℤ → ℝ} (h0 : Summable fun j => |a j|)
    (h1 : Summable fun j => a j * g j) (h2 : Summable fun j => |a j| * g j ^ 2) :
    (∑' j, a j * g j) ^ 2 ≤ (∑' j, |a j|) * ∑' j, |a j| * g j ^ 2 := by
  refine le_of_tendsto_of_tendsto' (Tendsto.pow h1.hasSum 2)
    (Tendsto.mul h0.hasSum h2.hasSum) fun s => ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => abs_nonneg _)
    (fun i _ => by positivity) fun i _ => le_of_eq ?_
  rw [mul_pow, ← sq_abs (a i)]; ring

lemma Ks_En {a : ℤ → ℝ} (ha : Adm a) : ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, Continuous g →
    HasCompactSupport g → En (Iio 0) (Ks a g) ≤ C * En (Ioi 0) g := by
  set S := ∑' j, |a j|
  set T := ∑' j, |a j| * (4 : ℝ) ^ (-1 * j)
  have hS : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨S.toNNReal * T.toNNReal, fun g hg hc => ?_⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  have pt : ∀ x, ENNReal.ofReal (Ks a g x ^ 2) ≤ ENNReal.ofReal S *
      ∑' j, ENNReal.ofReal (|a j|) * ENNReal.ofReal (g (-(4 : ℝ) ^ j * x) ^ 2) := by
    intro x
    have h2 : Summable fun j => |a j| * g (-(4 : ℝ) ^ j * x) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        (ha.s0.mul_right (M ^ 2))
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    have := cs_tsum ha.s0 (Ks_summable ha hg hc x) h2
    calc _ ≤ ENNReal.ofReal (S * ∑' j, |a j| * g (-(4 : ℝ) ^ j * x) ^ 2) :=
          ENNReal.ofReal_le_ofReal this
      _ = _ := by
          rw [ENNReal.ofReal_mul hS, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h2]
          simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have m1 : ∀ j : ℤ, Measurable fun x => ENNReal.ofReal (g (-(4 : ℝ) ^ j * x) ^ 2) := fun j =>
    meas_sq (hg.comp (by fun_prop))
  calc En (Iio 0) (Ks a g) ≤ ∫⁻ x in Iio 0, ENNReal.ofReal S *
      ∑' j, ENNReal.ofReal (|a j|) * ENNReal.ofReal (g (-(4 : ℝ) ^ j * x) ^ 2) :=
        lintegral_mono pt
    _ = ENNReal.ofReal S * ∑' j, ENNReal.ofReal (|a j|) *
        En (Iio 0) (fun x => g (-(4 : ℝ) ^ j * x + 0)) := by
      rw [lintegral_const_mul' _ _ (by simp),
        lintegral_tsum fun j => ((m1 j).const_mul _).aemeasurable]
      congr 2; ext j
      rw [lintegral_const_mul' _ _ (by simp)]
      simp only [add_zero, En]
    _ ≤ ENNReal.ofReal S * ∑' j, ENNReal.ofReal (|a j| * (4 : ℝ) ^ (-1 * j)) * En (Ioi 0) g := by
      refine mul_le_mul_right (ENNReal.tsum_le_tsum fun j => ?_) _
      have hp : (0 : ℝ) < 4 ^ j := by positivity
      have := En_aff (a := -(4 : ℝ) ^ j) (by simpa using hp.ne') 0 measurableSet_Iio
        measurableSet_Ioi (A := Iio 0) (B := Ioi 0)
        (fun x hx => by
          have : x < 0 := hx
          simp only [mem_Ioi]; nlinarith) hg
      rw [ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
      refine mul_le_mul_right (this.trans (le_of_eq ?_)) _
      congr 2
      rw [abs_inv, abs_neg, abs_of_pos hp, neg_one_mul, zpow_neg]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (ha (-1)),
        ← mul_assoc]
      push_cast; rfl

lemma Ks_N (k : ℕ) {a : ℤ → ℝ} (ha : Adm a) : ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, Sm g →
    HasCompactSupport g → N (Iio 0) k (Ks a g) ≤ C * N (Ioi 0) k g := by
  induction k generalizing a with
  | zero =>
    obtain ⟨C, hC⟩ := Ks_En ha
    exact ⟨C, fun g hg hc => hC g hg.cont hc⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := Ks_En ha
    obtain ⟨C', hC'⟩ := ih ha.sh
    refine ⟨C + C', fun g hg hc => ?_⟩
    simp only [N]
    rw [Ks_deriv_eq ha hg hc]
    calc _ ≤ C * En (Ioi 0) g + C' * N (Ioi 0) k (deriv g) :=
          add_le_add (hC g hg.cont hc) (hC' _ hg.deriv hc.deriv)
      _ ≤ C * (En (Ioi 0) g + N (Ioi 0) k (deriv g)) +
          C' * (En (Ioi 0) g + N (Ioi 0) k (deriv g)) := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by push_cast; ring

/-! ### Part C: the extension operator -/

/-- the smooth step -/
noncomputable def st (x : ℝ) : ℝ := Real.smoothTransition x

lemma st_sm : Sm st := Real.smoothTransition.contDiff
lemma st_zero {x : ℝ} (h : x ≤ 0) : st x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma st_one {x : ℝ} (h : 1 ≤ x) : st x = 1 := Real.smoothTransition.one_of_one_le h
lemma st_symm (x : ℝ) : st x + st (1 - x) = 1 := by
  unfold st Real.smoothTransition
  have := (Real.smoothTransition.pos_denom x).ne'
  rw [show 1 - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self this]

/-- cut-off near the right end -/
noncomputable def chi (x : ℝ) : ℝ := st (-3 * x + 2) * st (1 * x + 2)
/-- cut-off on the left of `0` -/
noncomputable def eta (x : ℝ) : ℝ := st (4 * x + 2) * st (-1 * x + 2)

lemma chi_sm : Sm chi := (st_sm.aff _ _).mul (st_sm.aff _ _)
lemma eta_sm : Sm eta := (st_sm.aff _ _).mul (st_sm.aff _ _)
lemma chi_zero {x : ℝ} (h : 2 / 3 ≤ x) : chi x = 0 := by
  rw [chi, st_zero (by linarith), zero_mul]
lemma eta_zero {x : ℝ} (h : x ≤ -1 / 2) : eta x = 0 := by
  rw [eta, st_zero (by linarith), zero_mul]
lemma eta_one {x : ℝ} (h : x ∈ Ioo (-1 / 4 : ℝ) 1) : eta x = 1 := by
  rw [eta, st_one (by linarith [h.1]), st_one (by linarith [h.2]), one_mul]
lemma chi_cs : HasCompactSupport chi := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 1)) fun x hx => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [chi, st_zero (x := 1 * x + 2) (by linarith), mul_zero]
  · exact chi_zero (by linarith)
lemma eta_cs : HasCompactSupport eta := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) fun x hx => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact eta_zero (by linarith)
  · rw [eta, st_zero (x := -1 * x + 2) (by linarith), mul_zero]
lemma chi_symm {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : chi x + chi (-1 * x + 1) = 1 := by
  have h1 := h.1
  have h2 := h.2
  rw [chi, chi, st_one (x := 1 * x + 2) (by linarith),
    st_one (x := 1 * (-1 * x + 1) + 2) (by linarith), mul_one, mul_one,
    show -3 * (-1 * x + 1) + 2 = 1 - (-3 * x + 2) by ring, st_symm]

/-- the chosen Seeley sequence -/
noncomputable def sa : ℤ → ℝ := seeley.choose
lemma sa_adm : Adm sa := seeley.choose_spec.1
lemma sa_mom : ∀ m : ℕ, ∑' j, sh^[m] sa j = 1 := seeley.choose_spec.2

/-- extension past the left end -/
noncomputable def E0 (f : ℝ → ℝ) : ℝ → ℝ :=
  glue (fun x => chi x * f x) (fun x => eta x * Ks sa (fun x => chi x * f x) x)

lemma cut_sm {f : ℝ → ℝ} (h : Sm f) : Sm fun x => chi x * f x := chi_sm.mul h
lemma cut_cs (f : ℝ → ℝ) : HasCompactSupport fun x => chi x * f x := chi_cs.mul_right

lemma eta_iter {g : ℝ → ℝ} (j : ℕ) :
    EqOn (deriv^[j] fun x => eta x * g x) (deriv^[j] g) (Ioo (-1 / 4) 1) := by
  induction j with
  | zero => intro x hx; simp [eta_one hx]
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact deriv_eqOn isOpen_Ioo ih

lemma E0_match {f : ℝ → ℝ} (h : Sm f) (j : ℕ) :
    deriv^[j] (fun x => chi x * f x) 0
      = deriv^[j] (fun x => eta x * Ks sa (fun x => chi x * f x) x) 0 := by
  rw [eta_iter j (by norm_num), Ks_iter sa_adm sa_mom (cut_sm h) (cut_cs f)]

lemma E0_sm {f : ℝ → ℝ} (h : Sm f) : Sm (E0 f) :=
  glue_sm (cut_sm h) (eta_sm.mul (Ks_sm sa_adm (cut_sm h) (cut_cs f))) (E0_match h)

lemma E0_add {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) :
    E0 (fun x => f x + g x) = fun x => E0 f x + E0 g x := by
  ext x
  unfold E0 glue
  split_ifs
  · ring
  · rw [← mul_add]
    refine congrArg (eta x * ·) ?_
    unfold Ks
    rw [← (Ks_summable sa_adm (cut_sm hf).cont (cut_cs f) x).tsum_add
      (Ks_summable sa_adm (cut_sm hg).cont (cut_cs g) x)]
    exact tsum_congr fun j => by ring

lemma E0_cmul (c : ℝ) (f : ℝ → ℝ) : E0 (fun x => c * f x) = fun x => c * E0 f x := by
  ext x
  unfold E0 glue
  split_ifs
  · ring
  · rw [mul_left_comm]
    refine congrArg (eta x * ·) ?_
    unfold Ks
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring

lemma E0_pos (f : ℝ → ℝ) {x : ℝ} (h : 0 ≤ x) : E0 f x = chi x * f x := by
  rw [E0, glue, if_pos h]

lemma E0_right (f : ℝ → ℝ) {x : ℝ} (h : 2 / 3 ≤ x) : E0 f x = 0 := by
  rw [E0_pos f (by linarith), chi_zero h, zero_mul]

lemma E0_left (f : ℝ → ℝ) {x : ℝ} (h : x ≤ -1 / 2) : E0 f x = 0 := by
  rw [E0, glue, if_neg (by linarith), eta_zero h, zero_mul]

/-- the open unit interval -/
abbrev U01 : Set ℝ := Ioo 0 1

lemma E0_N (k : ℕ) : ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, Sm f → N univ k (E0 f) ≤ C * N U01 k f := by
  obtain ⟨C1, h1⟩ := N_mul chi_sm chi_cs k
  obtain ⟨C2, h2⟩ := N_mul eta_sm eta_cs k
  obtain ⟨C3, h3⟩ := Ks_N k sa_adm
  refine ⟨C1 + C2 * (C3 * C1), fun f hf => ?_⟩
  have hs : N (Ioi 0) k (fun x => chi x * f x) ≤ C1 * N U01 k f := by
    refine le_trans (N_supp (B := U01) (U := Ioi (2 / 3)) isOpen_Ioi (fun x hx => ?_) k
      fun x hx => ?_) (h1 _ f hf)
    · rcases lt_or_ge x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (show 2 / 3 < x by linarith)
    · simp only [chi_zero (le_of_lt hx), zero_mul]
  calc N univ k (E0 f) ≤ _ := glue_N k _ _ (cut_sm hf)
        (eta_sm.mul (Ks_sm sa_adm (cut_sm hf) (cut_cs f))) (E0_match hf)
    _ ≤ C1 * N U01 k f + C2 * (C3 * (C1 * N U01 k f)) := by
        refine add_le_add hs ((h2 _ _ (Ks_sm sa_adm (cut_sm hf) (cut_cs f))).trans ?_)
        gcongr
        refine (h3 _ (cut_sm hf) (cut_cs f)).trans ?_
        gcongr
    _ = _ := by push_cast; ring

/-- the extension operator -/
noncomputable def Ex (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  E0 f x + E0 (fun y => f (-1 * y + 1)) (-1 * x + 1)

lemma Ex_sm {f : ℝ → ℝ} (h : Sm f) : Sm (Ex f) := (E0_sm h).add ((E0_sm (h.aff _ _)).aff _ _)

lemma Ex_eq (f : ℝ → ℝ) {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : Ex f x = f x := by
  rw [Ex, E0_pos f h.1, E0_pos _ (by linarith [h.2]),
    show -1 * (-1 * x + 1) + 1 = x by ring, ← add_mul, chi_symm h, one_mul]

lemma Ex_left (f : ℝ → ℝ) {x : ℝ} (h : x ≤ -1 / 2) : Ex f x = 0 := by
  rw [Ex, E0_left f h, E0_right _ (by linarith), add_zero]

lemma Ex_right (f : ℝ → ℝ) {x : ℝ} (h : 3 / 2 ≤ x) : Ex f x = 0 := by
  rw [Ex, E0_right f (by linarith), E0_left _ (by linarith), add_zero]

lemma Ex_add {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) :
    Ex (fun x => f x + g x) = fun x => Ex f x + Ex g x := by
  ext x
  simp only [Ex]
  rw [E0_add hf hg, E0_add (hf.aff (-1) 1) (hg.aff (-1) 1)]
  ring

lemma Ex_cmul (c : ℝ) (f : ℝ → ℝ) : Ex (fun x => c * f x) = fun x => c * Ex f x := by
  ext x
  simp only [Ex]
  rw [E0_cmul, E0_cmul c (fun y => f (-1 * y + 1))]
  ring

lemma Ex_N (k : ℕ) : ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, Sm f → N univ k (Ex f) ≤ C * N U01 k f := by
  obtain ⟨C1, h1⟩ := E0_N k
  obtain ⟨C2, h2⟩ := N_aff (a := -1) (by norm_num) 1 k
  refine ⟨2 * (C1 + C2 * (C1 * C2)), fun f hf => ?_⟩
  have hf' := hf.aff (-1) 1
  calc N univ k (Ex f) ≤ _ := N_add univ k (E0_sm hf) ((E0_sm hf').aff (-1) 1)
    _ ≤ 2 * (C1 * N U01 k f + C2 * (C1 * (C2 * N U01 k f))) := by
        gcongr
        · exact h1 f hf
        · refine (h2 MeasurableSet.univ MeasurableSet.univ (fun _ _ => trivial) (E0_sm hf')).trans ?_
          gcongr
          refine (h1 _ hf').trans ?_
          gcongr
          exact h2 measurableSet_Ioo measurableSet_Ioo
            (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩) hf
    _ = _ := by push_cast; ring

/-- the space of smooth functions -/
def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Sm f}
  add_mem' h h' := Sm.add h h'
  zero_mem' := show Sm (fun _ => 0) from contDiff_const
  smul_mem' c _ h := Sm.cmul c h

/-- smooth functions that vanish off `[-1/2, 7/4]` -/
def Cp (h : ℝ → ℝ) : Prop := ∀ x, x < -1 / 2 ∨ 7 / 4 < x → h x = 0

/-- extension, then rescaling to a function supported in an interval of length `1` -/
noncomputable def JV : V →ₗ[ℝ] V where
  toFun f := ⟨fun y => Ex f.1 (2 * y + 0), (Ex_sm f.2).aff _ _⟩
  map_add' f g := by
    ext y; exact congrFun (Ex_add f.2 g.2) _
  map_smul' c f := by
    ext y; exact congrFun (Ex_cmul c f.1) _

/-- the two-step partition of unity -/
noncomputable def vt (y : ℝ) : ℝ := st (3 * y + -1) * st (-3 * y + 5)
lemma vt_sm : Sm vt := (st_sm.aff _ _).mul (st_sm.aff _ _)
lemma vt_zero {y : ℝ} (h : y < 1 / 3 ∨ 5 / 3 < y) : vt y = 0 := by
  rcases h with h | h
  · rw [vt, st_zero (by linarith), zero_mul]
  · rw [vt, st_zero (x := -3 * y + 5) (by linarith), mul_zero]
lemma vt_cs : HasCompactSupport vt := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun x hx => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  exact vt_zero (hx.imp (fun h => by linarith) fun h => by linarith)
lemma vt_symm {y : ℝ} (h : y ∈ Icc (0 : ℝ) 1) : vt y + vt (y + 1) = 1 := by
  have h1 := h.1
  have h2 := h.2
  rw [vt, vt, st_one (x := -3 * y + 5) (by linarith), st_one (x := 3 * (y + 1) + -1) (by linarith),
    mul_one, one_mul, show -3 * (y + 1) + 5 = 1 - (3 * y + -1) by ring, st_symm]

/-- the cut-off dilate -/
noncomputable def PV : V →ₗ[ℝ] V where
  toFun f := ⟨fun y => vt y * f.1 (1 / 2 * y + 0), vt_sm.mul (f.2.aff _ _)⟩
  map_add' f g := by
    ext y; exact mul_add _ _ _
  map_smul' c f := by
    ext y; exact mul_left_comm _ _ _

lemma JV_cp (f : V) : Cp (JV f).1 := by
  rintro x (h | h)
  · exact Ex_left _ (by linarith)
  · exact Ex_right _ (by linarith)

lemma PV_cp (f : V) : Cp (PV f).1 := by
  intro x h
  have : vt x = 0 := vt_zero (h.imp (fun h => by linarith) fun h => by linarith)
  change vt x * _ = 0
  rw [this, zero_mul]

lemma JV_N (k : ℕ) : ∃ C : ℝ≥0, ∀ f : V, N univ k (JV f).1 ≤ C * N U01 k f.1 := by
  obtain ⟨C1, h1⟩ := Ex_N k
  obtain ⟨C2, h2⟩ := N_aff (a := 2) (by norm_num) 0 k
  refine ⟨C2 * C1, fun f => ?_⟩
  refine (h2 MeasurableSet.univ MeasurableSet.univ (fun _ _ => trivial) (Ex_sm f.2)).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact h1 _ f.2

lemma PV_N (k : ℕ) : ∃ C : ℝ≥0, ∀ f : V, N univ k (PV f).1 ≤ C * N U01 k f.1 := by
  obtain ⟨C1, h1⟩ := N_mul vt_sm vt_cs k
  obtain ⟨C2, h2⟩ := N_aff (a := 1 / 2) (by norm_num) 0 k
  refine ⟨C1 * C2, fun f => ?_⟩
  calc N univ k (PV f).1 ≤ N (Ioo 0 2) k (PV f).1 := by
        refine N_supp (U := Iio (1 / 3) ∪ Ioi (5 / 3)) (isOpen_Iio.union isOpen_Ioi)
          (fun x _ => ?_) k fun x hx => ?_
        · rcases lt_or_ge 0 x with h | h
          · rcases lt_or_ge x 2 with h' | h'
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr (Or.inr (show 5 / 3 < x by linarith))
          · exact Or.inr (Or.inl (show x < 1 / 3 by linarith))
        · change vt x * _ = 0
          rw [vt_zero hx, zero_mul]
    _ ≤ C1 * N (Ioo 0 2) k (fun y => f.1 (1 / 2 * y + 0)) := h1 _ _ (f.2.aff _ _)
    _ ≤ C1 * (C2 * N U01 k f.1) := by
        gcongr
        exact h2 measurableSet_Ioo measurableSet_Ioo
          (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) f.2
    _ = _ := by push_cast; ring

/-! ### Part D: the real trigonometric system `cos + sin` -/

/-- `cos 2πnx + sin 2πnx` -/
noncomputable def cas (n : ℤ) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * n * x) + Real.sin (2 * Real.pi * n * x)

lemma cas_cont (n : ℤ) : Continuous (cas n) := by unfold cas; fun_prop

lemma cas_deriv (n : ℤ) (x : ℝ) : HasDerivAt (cas n) (2 * Real.pi * n * cas (-n) x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * n * x) (2 * Real.pi * n) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * n)
  refine (h1.cos.add h1.sin).congr_deriv ?_
  unfold cas
  rw [show 2 * Real.pi * ((-n : ℤ) : ℝ) * x = -(2 * Real.pi * n * x) by push_cast; ring,
    Real.cos_neg, Real.sin_neg]
  ring

lemma cas_abs (n : ℤ) (x : ℝ) : |cas n x| ≤ 2 := by
  unfold cas
  refine (abs_add_le _ _).trans ?_
  linarith [Real.abs_cos_le_one (2 * Real.pi * n * x), Real.abs_sin_le_one (2 * Real.pi * n * x)]

lemma cas_per (n : ℤ) (x : ℝ) : cas n (x + 1) = cas n x := by
  unfold cas
  rw [show 2 * Real.pi * n * (x + 1) = 2 * Real.pi * n * x + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma int_cos (a : ℝ) (j : ℤ) :
    ∫ x in a..(a + 1), Real.cos (2 * Real.pi * j * x) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hj : (2 * Real.pi * j : ℝ) ≠ 0 := by
      have : (j : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.sin (2 * Real.pi * j * x) / (2 * Real.pi * j)) (fun x _ => ?_)
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (2 * Real.pi * j * x)).intervalIntegrable
        _ _)]
    · rw [show 2 * Real.pi * j * (a + 1) = 2 * Real.pi * j * a + j * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, sub_self]
    · have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * j * x) (2 * Real.pi * j) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * j)
      refine (h1.sin.div_const _).congr_deriv ?_
      field_simp

lemma int_sin (a : ℝ) (j : ℤ) :
    ∫ x in a..(a + 1), Real.sin (2 * Real.pi * j * x) = 0 := by
  by_cases h : j = 0
  · simp [h]
  · have hj : (2 * Real.pi * j : ℝ) ≠ 0 := by
      have : (j : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -Real.cos (2 * Real.pi * j * x) / (2 * Real.pi * j)) (fun x _ => ?_)
      ((by fun_prop : Continuous fun x : ℝ => Real.sin (2 * Real.pi * j * x)).intervalIntegrable
        _ _)]
    · rw [show 2 * Real.pi * j * (a + 1) = 2 * Real.pi * j * a + j * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, sub_self]
    · have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * j * x) (2 * Real.pi * j) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * j)
      refine (h1.cos.neg.div_const _).congr_deriv ?_
      field_simp

lemma cas_orth (a : ℝ) (m n : ℤ) :
    ∫ x in a..(a + 1), cas m x * cas n x = if m = n then 1 else 0 := by
  have e : ∀ x, cas m x * cas n x = Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * x) +
      Real.sin (2 * Real.pi * ((m + n : ℤ) : ℝ) * x) := by
    intro x
    push_cast
    rw [show 2 * Real.pi * ((m : ℝ) - n) * x = 2 * Real.pi * m * x - 2 * Real.pi * n * x by ring,
      show 2 * Real.pi * ((m : ℝ) + n) * x = 2 * Real.pi * m * x + 2 * Real.pi * n * x by ring,
      Real.cos_sub, Real.sin_add]
    unfold cas; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, int_cos, int_sin, add_zero]
  · simp [sub_eq_zero]
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- coefficient over the period starting at `a` -/
noncomputable def hc (a : ℝ) (g : ℝ → ℝ) (n : ℤ) : ℝ := ∫ x in a..(a + 1), g x * cas n x

lemma coef_eq {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (n : ℤ) :
    fourierCoeffOn (lt_add_of_pos_right a one_pos) (fun x => (g x : ℂ)) n =
      ((∫ x in a..(a + 1), g x * Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) -
      ((∫ x in a..(a + 1), g x * Real.sin (2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I := by
  rw [fourierCoeffOn_eq_integral, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub]
  · rw [show 1 / (a + 1 - a) = 1 by simp, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [fourier_coe_apply, smul_eq_mul]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((a + 1 - a : ℝ) : ℂ)
      = ((-(2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I by push_cast; simp; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma hc_split {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (n : ℤ) :
    hc a g n = (∫ x in a..(a + 1), g x * Real.cos (2 * Real.pi * n * x)) +
      ∫ x in a..(a + 1), g x * Real.sin (2 * Real.pi * n * x) := by
  unfold hc cas
  rw [← intervalIntegral.integral_add]
  · simp only [mul_add]
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma En_Ioo {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    En (Ioo a b) g = ENNReal.ofReal (∫ x in a..b, g x ^ 2) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, En,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((hg.pow 2).continuousOn.integrableOn_compact (isCompact_Icc (a := a) (b := b))).mono_set
      Ioo_subset_Icc_self
  · exact Eventually.of_forall fun x => sq_nonneg _

lemma hc_bessel (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∑' n, ENNReal.ofReal (hc a g n ^ 2) ≤ 2 * En (Ioo a (a + 1)) g := by
  have hab : a < a + 1 := lt_add_of_pos_right a one_pos
  have hL : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc a (a + 1))) := by
    have hc : Continuous (fun x => (g x : ℂ)) := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := a + 1)).exists_bound_of_continuousOn
      hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  have h := hasSum_sq_fourierCoeffOn hab hL
  rw [show a + 1 - a = 1 by ring, inv_one, one_smul] at h
  have e : ∫ x in a..(a + 1), ‖(g x : ℂ)‖ ^ 2 = ∫ x in a..(a + 1), g x ^ 2 := by
    simp
  rw [e] at h
  rw [En_Ioo hab.le hg, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    h.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [coef_eq hg, hc_split hg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  nlinarith [sq_nonneg ((∫ x in a..(a + 1), g x * Real.cos (2 * Real.pi * n * x)) -
      ∫ x in a..(a + 1), g x * Real.sin (2 * Real.pi * n * x))]

lemma hc_recon {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h0 : g a = g (a + 1))
    (hs : Summable fun n => |hc a g n|) {x : ℝ} (hx : x ∈ Ico a (a + 1)) :
    ∑' n, hc a g n * cas n x = g x := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set A : ℤ → ℝ := fun n => ∫ x in a..(a + 1), g x * Real.cos (2 * Real.pi * n * x) with hA
  set B : ℤ → ℝ := fun n => ∫ x in a..(a + 1), g x * Real.sin (2 * Real.pi * n * x) with hB
  have hh : ∀ n, hc a g n = A n + B n := fun n => hc_split hg n
  have An : ∀ n, A (-n) = A n := by
    intro n; simp only [hA]; congr 1; ext x
    rw [show 2 * Real.pi * ((-n : ℤ) : ℝ) * x = -(2 * Real.pi * n * x) by push_cast; ring,
      Real.cos_neg]
  have Bn : ∀ n, B (-n) = - B n := by
    intro n; simp only [hB]; rw [← intervalIntegral.integral_neg]; congr 1; ext x
    rw [show 2 * Real.pi * ((-n : ℤ) : ℝ) * x = -(2 * Real.pi * n * x) by push_cast; ring,
      Real.sin_neg]
    ring
  have hs' : Summable fun n => |hc a g (-n)| := (Equiv.neg ℤ).summable_iff.2 hs
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco 1 a (fun x => (g x : ℂ)),
    AddCircle.liftIco_continuous (by simp [h0]) (by fun_prop)⟩
  have hG : ∀ n, fourierCoeff G n = (A n : ℂ) - (B n : ℂ) * Complex.I := by
    intro n
    exact (fourierCoeff_liftIco_eq (T := 1) (fun x => (g x : ℂ)) n).trans (coef_eq hg n)
  have hsum : Summable (fourierCoeff G) := by
    refine Summable.of_norm_bounded (hs.add hs') fun n => ?_
    rw [hG]
    have e1 : ‖(A n : ℂ) - (B n : ℂ) * Complex.I‖ ≤ |A n| + |B n| := by
      refine (norm_sub_le _ _).trans ?_
      simp
    refine e1.trans ?_
    rw [hh, hh, An, Bn]
    rcases abs_cases (A n) with h1 | h1 <;> rcases abs_cases (B n) with h2 | h2 <;>
    rcases abs_cases (A n + B n) with h3 | h3 <;> rcases abs_cases (A n + -B n) with h4 | h4 <;>
    linarith
  have key := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (1 : ℝ))
  have hGx : G (x : AddCircle (1 : ℝ)) = (g x : ℂ) :=
    AddCircle.liftIco_coe_apply (f := fun x => (g x : ℂ)) hx
  rw [hGx] at key
  have key2 := Complex.hasSum_re key
  have s1 : Summable fun n => hc a g n * cas n x := by
    refine Summable.of_norm_bounded (hs.mul_right 2) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cas_abs _ _) (abs_nonneg _)
  have s2 : HasSum (fun n => hc a g (-n) * cas (-n) x) (∑' n, hc a g n * cas n x) :=
    (Equiv.neg ℤ).hasSum_iff.2 s1.hasSum
  have s3 := s1.hasSum.add s2
  have s4 := key2.mul_left 2
  have := s3.unique (s4.congr_fun fun n => ?_)
  · simp at this; linarith
  · rw [hG, fourier_coe_apply, hh, hh, An, Bn, smul_eq_mul]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)
      = ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I by push_cast; simp; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold cas
    rw [show 2 * Real.pi * ((-n : ℤ) : ℝ) * x = -(2 * Real.pi * n * x) by push_cast; ring,
      Real.cos_neg, Real.sin_neg]
    generalize 2 * Real.pi * (n : ℝ) * x = t
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-! ### Part E: weighted sequence spaces and Fourier synthesis -/

/-- weighted energy of order `k` of a sequence -/
noncomputable def Q {ι : Type} (w : ι → ℝ) (k : ℕ) (c : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((w i ^ k * c i) ^ 2)

lemma Q_add {ι : Type} (w : ι → ℝ) (k : ℕ) (c d : ι → ℝ) :
    Q w k (c + d) ≤ 2 * (Q w k c + Q w k d) := by
  unfold Q
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [Pi.add_apply, mul_add]
  exact ofReal_add_sq _ _

lemma Q_smul {ι : Type} (w : ι → ℝ) (k : ℕ) (a : ℝ) (c : ι → ℝ) :
    Q w k (a • c) = ENNReal.ofReal (a ^ 2) * Q w k c := by
  unfold Q
  rw [← ENNReal.tsum_mul_left]
  congr 1; ext i
  rw [← ENNReal.ofReal_mul (sq_nonneg _), Pi.smul_apply, smul_eq_mul]
  congr 1; ring

/-- the space of sequences all of whose weighted energies are finite -/
def M {ι : Type} (w : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {c | ∀ k, Q w k c ≠ ⊤}
  add_mem' h h' k := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨h k, h' k⟩)) (Q_add w k _ _)
  zero_mem' k := by simp [Q]
  smul_mem' a c h k := by
    rw [Q_smul]; exact ENNReal.mul_ne_top (by simp) (h k)

lemma Q_reindex {ι κ : Type} (e : ι ≃ κ) {w : ι → ℝ} {w' : κ → ℝ} {C : ℝ}
    (h0 : ∀ i, 0 ≤ w' i) (hw : ∀ i, w' (e i) ≤ C * w i) (k : ℕ) (c : ι → ℝ) :
    Q w' k (c ∘ e.symm) ≤ ENNReal.ofReal ((C ^ k) ^ 2) * Q w k c := by
  unfold Q
  rw [← e.tsum_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Function.comp, Equiv.symm_apply_apply]
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_pow (C ^ k), ← mul_pow C]
  have := pow_le_pow_left₀ (h0 _) (hw i) k
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (h0 _) _) this 2) (sq_nonneg _)

/-- the weight on the integers -/
noncomputable def wt (n : ℤ) : ℝ := 1 + |(n : ℝ)|

lemma wt_one (n : ℤ) : 1 ≤ wt n := by unfold wt; linarith [abs_nonneg (n : ℝ)]
lemma wt_neg (n : ℤ) : wt (-n) = wt n := by simp [wt]

lemma wt_sum : Summable fun n : ℤ => (wt n ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simpa using this
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine h.congr fun n => ?_
    simp [wt, add_comm]

lemma M_summable {d : ℤ → ℝ} (hd : d ∈ M wt) (k : ℕ) : Summable fun n => wt n ^ k * |d n| := by
  have h1 : Summable fun n => (wt n ^ (k + 1) * d n) ^ 2 := by
    exact (ENNReal.summable_toReal (hd (k + 1))).congr fun n =>
      ENNReal.toReal_ofReal (sq_nonneg _)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (h1.add wt_sum)
  · have := wt_one n; positivity
  · have h0 : 0 < wt n := by linarith [wt_one n]
    have e : wt n ^ k * |d n| = |wt n ^ (k + 1) * d n| * (wt n)⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < wt n ^ (k + 1)), pow_succ]
      field_simp
    rw [e, ← sq_abs (wt n ^ (k + 1) * d n), ← inv_pow]
    nlinarith [sq_nonneg (|wt n ^ (k + 1) * d n| - (wt n)⁻¹), sq_nonneg (|wt n ^ (k + 1) * d n|),
      sq_nonneg ((wt n)⁻¹)]

lemma M_sum0 {d : ℤ → ℝ} (hd : d ∈ M wt) : Summable fun n => |d n| := by
  simpa using M_summable hd 0

/-- Fourier synthesis -/
noncomputable def F (d : ℤ → ℝ) (x : ℝ) : ℝ := ∑' n, d n * cas n x

/-- the sequence side of differentiation -/
noncomputable def dd (d : ℤ → ℝ) (n : ℤ) : ℝ := -(2 * Real.pi * n) * d (-n)

lemma dd_Q (k : ℕ) (d : ℤ → ℝ) : Q wt k (dd d) ≤ ENNReal.ofReal (64) * Q wt (k + 1) d := by
  unfold Q
  rw [← (Equiv.neg ℤ).tsum_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Equiv.neg_apply, wt_neg, dd, neg_neg]
  have h1 : (2 * Real.pi * (n : ℝ)) ^ 2 ≤ 64 * wt n ^ 2 := by
    have : (n : ℝ) ^ 2 ≤ wt n ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by unfold wt; linarith) 2
    have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    calc _ = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by ring
      _ ≤ 4 * 16 * wt n ^ 2 := by gcongr
      _ = _ := by ring
  calc _ = (2 * Real.pi * (n : ℝ)) ^ 2 * (wt n ^ k * d n) ^ 2 := by push_cast; ring
    _ ≤ 64 * wt n ^ 2 * (wt n ^ k * d n) ^ 2 := by gcongr
    _ = _ := by ring

lemma dd_mem {d : ℤ → ℝ} (hd : d ∈ M wt) : dd d ∈ M wt := fun k =>
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hd (k + 1))) (dd_Q k d)

lemma F_summable {d : ℤ → ℝ} (hd : d ∈ M wt) (x : ℝ) : Summable fun n => d n * cas n x := by
  refine Summable.of_norm_bounded ((M_sum0 hd).mul_right 2) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (cas_abs _ _) (abs_nonneg _)

lemma F_deriv {d : ℤ → ℝ} (hd : d ∈ M wt) (x : ℝ) : HasDerivAt (F d) (F (dd d) x) x := by
  have h := hasDerivAt_tsum (u := fun n => |dd d (-n)| * 2)
    (g := fun n x => d n * cas n x) (g' := fun n x => d n * (2 * Real.pi * n * cas (-n) x))
    (((Equiv.neg ℤ).summable_iff.2 (M_sum0 (dd_mem hd))).mul_right 2)
    (fun n y => (cas_deriv n y).const_mul (d n)) (fun n y => ?_) (F_summable hd 0) x
  · refine h.congr_deriv ?_
    unfold F
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, dd, neg_neg]
    push_cast; ring
  · have : d n * (2 * Real.pi * n * cas (-n) y) = dd d (-n) * cas (-n) y := by
      simp only [dd, neg_neg]; push_cast; ring
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left (cas_abs _ _) (abs_nonneg _)

lemma F_deriv_eq {d : ℤ → ℝ} (hd : d ∈ M wt) : deriv (F d) = F (dd d) :=
  funext fun x => (F_deriv hd x).deriv

lemma F_sm {d : ℤ → ℝ} (hd : d ∈ M wt) : Sm (F d) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing d with
  | zero =>
    exact contDiff_zero.2 (Differentiable.continuous fun x => (F_deriv hd x).differentiableAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (F_deriv hd x).differentiableAt, by simp, ?_⟩
    rw [F_deriv_eq hd]
    exact ih (dd_mem hd)

lemma F_per (d : ℤ → ℝ) (x : ℝ) : F d (x + 1) = F d x := by
  unfold F; simp_rw [cas_per]

lemma F_int {d : ℤ → ℝ} (hd : d ∈ M wt) (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun n => d n * hc a g n) (∫ x in a..(a + 1), F d x * g x) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := a + 1)
    (F := fun n x => d n * cas n x * g x) (f := fun x => F d x * g x)
    (fun n x => |d n| * 2 * |g x|)
    (fun n => ((continuous_const.mul (cas_cont n)).mul hg).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x _ => ?_)
    (Eventually.of_forall fun x _ => ((M_sum0 hd).mul_right 2).mul_right _)
    ?_ (Eventually.of_forall fun x _ => (F_summable hd x).hasSum.mul_right _)
  · refine h.congr_fun fun n => ?_
    unfold hc
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cas_abs _ _) (abs_nonneg _))
      (abs_nonneg _)
  · simp_rw [tsum_mul_right]
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma F_coef {d : ℤ → ℝ} (hd : d ∈ M wt) (a : ℝ) (n : ℤ) : hc a (F d) n = d n := by
  have h := (F_int hd a (cas_cont n)).tsum_eq
  have e : ∀ m, d m * hc a (cas n) m = if m = n then d n else 0 := by
    intro m
    unfold hc
    rw [cas_orth]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [e] at h
  rw [tsum_ite_eq] at h
  exact h.symm

lemma F_En {d : ℤ → ℝ} (hd : d ∈ M wt) (a : ℝ) : En (Ioo a (a + 1)) (F d) = Q wt 0 d := by
  rw [En_Ioo (by linarith) (F_sm hd).cont]
  have h := F_int hd a (F_sm hd).cont
  simp_rw [F_coef hd] at h
  simp_rw [sq]
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_self_nonneg _) h.summable]
  unfold Q
  simp [sq]

lemma F_En2 {d : ℤ → ℝ} (hd : d ∈ M wt) : En (Ioo 0 2) (F d) ≤ 2 * Q wt 0 d := by
  have h1 : En {1} (F d) = 0 := by simp [En]
  calc En (Ioo 0 2) (F d) ≤ En ((Ioo 0 (0 + 1) ∪ Ioo 1 (1 + 1)) ∪ {1}) (F d) := by
        refine En_mono (fun x hx => ?_) _
        rcases lt_trichotomy x 1 with h | h | h
        · exact Or.inl (Or.inl ⟨hx.1, by linarith⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨h, by linarith [hx.2]⟩)
    _ ≤ En (Ioo 0 (0 + 1) ∪ Ioo 1 (1 + 1)) (F d) + En {1} (F d) := lintegral_union_le _ _ _
    _ ≤ En (Ioo 0 (0 + 1)) (F d) + En (Ioo 1 (1 + 1)) (F d) := by
        rw [h1, add_zero]; exact lintegral_union_le _ _ _
    _ = _ := by rw [F_En hd, F_En hd, two_mul]

lemma Q_mono_k (d : ℤ → ℝ) {j k : ℕ} (h : j ≤ k) : Q wt j d ≤ Q wt k d := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow, mul_pow]
  have := wt_one n
  gcongr

lemma F_N (k : ℕ) : ∃ C : ℝ≥0, ∀ d ∈ M wt, N (Ioo 0 2) k (F d) ≤ C * Q wt k d := by
  induction k with
  | zero => exact ⟨2, fun d hd => F_En2 hd⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 + C * 64, fun d hd => ?_⟩
    simp only [N]
    rw [F_deriv_eq hd]
    calc _ ≤ 2 * Q wt (k + 1) d + C * (ENNReal.ofReal 64 * Q wt (k + 1) d) :=
          add_le_add ((F_En2 hd).trans (by gcongr; exact Q_mono_k d (Nat.zero_le _)))
            ((hC _ (dd_mem hd)).trans (by gcongr; exact dd_Q k d))
      _ = _ := by push_cast; simp; ring

/-- coefficients of a function supported in `[-1/2, 7/4]` -/
noncomputable def hf (h : ℝ → ℝ) (n : ℤ) : ℝ := ∫ x in (-1 : ℝ)..2, h x * cas n x

lemma hf_split {h : ℝ → ℝ} (hh : Continuous h) (n : ℤ) :
    hf h n = hc (-1) h n + hc 0 h n + hc 1 h n := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => h x * cas n x) volume a b := fun a b =>
    (hh.mul (cas_cont n)).intervalIntegrable _ _
  unfold hf hc
  rw [show (-1 : ℝ) + 1 = 0 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

lemma hf_Q0 {h : ℝ → ℝ} (hh : Continuous h) : Q wt 0 (hf h) ≤ 18 * En univ h := by
  unfold Q
  have key : ∀ a, ∑' n, ENNReal.ofReal (hc a h n ^ 2) ≤ 2 * En univ h := fun a =>
    (hc_bessel a hh).trans (by gcongr; exact En_mono (subset_univ _) _)
  calc _ ≤ ∑' n, 3 * (ENNReal.ofReal (hc (-1) h n ^ 2) + ENNReal.ofReal (hc 0 h n ^ 2) +
          ENNReal.ofReal (hc 1 h n ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add
          (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hf_split hh, pow_zero, one_mul]
        nlinarith [sq_nonneg (hc (-1) h n - hc 0 h n), sq_nonneg (hc 0 h n - hc 1 h n),
          sq_nonneg (hc (-1) h n - hc 1 h n)]
    _ ≤ 3 * (2 * En univ h + 2 * En univ h + 2 * En univ h) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add]
        gcongr <;> exact key _
    _ = _ := by ring

lemma Cp_deriv {h : ℝ → ℝ} (hh : Cp h) : Cp (deriv h) := by
  intro x hx
  have := deriv_eqOn (isOpen_Iio.union isOpen_Ioi) (f := h) (g := fun _ => 0)
    (U := Iio (-1 / 2) ∪ Ioi (7 / 4)) (fun x hx => hh x hx) hx
  simpa using this

lemma hf_deriv {h : ℝ → ℝ} (hs : Sm h) (hh : Cp h) (n : ℤ) :
    hf (deriv h) (-n) = 2 * Real.pi * n * hf h n := by
  unfold hf
  have e : ∀ x, deriv h x * cas (-n) x = cas (-n) x * deriv h x := fun x => mul_comm _ _
  simp_rw [e]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => cas_deriv (-n) x)
    (fun x _ => (hs.diff x).hasDerivAt)
    ((continuous_const.mul (cas_cont _)).intervalIntegrable _ _)
    (hs.deriv.cont.intervalIntegrable _ _), hh (-1) (by norm_num), hh 2 (by norm_num),
    ← intervalIntegral.integral_const_mul, mul_zero, mul_zero, sub_zero, zero_sub,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [neg_neg]
  push_cast; ring

lemma hf_Q (k : ℕ) : ∃ C : ℝ≥0, ∀ h : ℝ → ℝ, Sm h → Cp h →
    Q wt k (hf h) ≤ C * N univ k h := by
  induction k with
  | zero => exact ⟨18, fun h hs _ => hf_Q0 hs.cont⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 * C + 2 * C, fun h hs hh => ?_⟩
    have e : Q wt (k + 1) (hf h) ≤ 2 * (Q wt k (hf h) + Q wt k (hf (deriv h))) := by
      have r : Q wt k (hf (deriv h)) =
          ∑' n, ENNReal.ofReal ((wt n ^ k * hf (deriv h) (-n)) ^ 2) := by
        unfold Q
        rw [← (Equiv.neg ℤ).tsum_eq]
        simp only [Equiv.neg_apply, wt_neg]
      rw [r]
      unfold Q
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hf_deriv hs hh]
      set b := wt n ^ k * hf h n
      have h1 : wt n ^ 2 ≤ 2 * (1 + (2 * Real.pi * n) ^ 2) := by
        have h2 : (n : ℝ) ^ 2 ≤ (2 * Real.pi * n) ^ 2 := by
          have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
          rw [mul_pow (2 * Real.pi)]
          exact le_mul_of_one_le_left (sq_nonneg _) this
        unfold wt
        nlinarith [sq_nonneg (1 - |(n : ℝ)|), sq_abs (n : ℝ)]
      calc _ = wt n ^ 2 * b ^ 2 := by simp only [b]; ring
        _ ≤ 2 * (1 + (2 * Real.pi * n) ^ 2) * b ^ 2 := by gcongr
        _ = _ := by simp only [b]; ring
    have hle : N univ k h ≤ N univ (k + 1) h := by
      have : ∀ (k : ℕ) (f : ℝ → ℝ), N univ k f ≤ N univ (k + 1) f := by
        intro k
        induction k with
        | zero => intro f; exact le_self_add
        | succ k ih => intro f; exact add_le_add le_rfl (ih _)
      exact this k h
    calc _ ≤ _ := e
      _ ≤ 2 * (C * N univ (k + 1) h + C * N univ (k + 1) h) := by
          gcongr
          · exact (hC h hs hh).trans (by gcongr)
          · exact (hC _ hs.deriv (Cp_deriv hh)).trans (by gcongr; exact le_add_self)
      _ = _ := by push_cast; ring

lemma hf_mem {h : ℝ → ℝ} (hs : Sm h) (hh : Cp h) : hf h ∈ M wt := by
  intro k
  obtain ⟨C, hC⟩ := hf_Q k
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ?_) (hC h hs hh)
  have : N univ k h ≤ N (Icc (-1 / 2) (7 / 4)) k h := by
    refine N_supp (isOpen_Iio.union isOpen_Ioi) (fun x _ => ?_) k (fun x hx => hh x hx)
    rcases lt_or_ge x (-1 / 2) with h | h
    · exact Or.inr (Or.inl h)
    · rcases le_or_gt x (7 / 4) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h')
  exact ne_top_of_le_ne_top (N_ne_top (Metric.isBounded_Icc _ _) k hs) this

/-- coefficients as a linear map, on the part of `V` that `T` maps into functions with small
support -/
noncomputable def co (T : V →ₗ[ℝ] V) (hT : ∀ f, Cp (T f).1) : V →ₗ[ℝ] M wt where
  toFun f := ⟨hf (T f).1, hf_mem (T f).2 (hT f)⟩
  map_add' f g := by
    refine Subtype.ext (funext fun n => ?_)
    have hi : ∀ f : V, IntervalIntegrable (fun x => f.1 x * cas n x) volume (-1) 2 := fun f =>
      ((Sm.cont f.2).mul (cas_cont n)).intervalIntegrable _ _
    change hf (T (f + g)).1 n = hf (T f).1 n + hf (T g).1 n
    rw [map_add]
    unfold hf
    rw [← intervalIntegral.integral_add (hi _) (hi _)]
    exact intervalIntegral.integral_congr fun x _ => add_mul _ _ _
  map_smul' c f := by
    refine Subtype.ext (funext fun n => ?_)
    change hf (T (c • f)).1 n = c * hf (T f).1 n
    rw [map_smul]
    unfold hf
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => mul_assoc _ _ _

/-- synthesis followed by a dilation, as a linear map -/
noncomputable def sy (s : ℝ) : M wt →ₗ[ℝ] V where
  toFun d := ⟨fun x => F d.1 (s * x + 0), (F_sm d.2).aff _ _⟩
  map_add' d e := by
    refine Subtype.ext (funext fun x => ?_)
    change F (d.1 + e.1) _ = F d.1 _ + F e.1 _
    unfold F
    rw [← (F_summable d.2 _).tsum_add (F_summable e.2 _)]
    exact tsum_congr fun n => add_mul _ _ _
  map_smul' c d := by
    refine Subtype.ext (funext fun x => ?_)
    change F (c • d.1) _ = c * F d.1 _
    unfold F
    rw [← tsum_mul_left]
    exact tsum_congr fun n => mul_assoc _ _ _

lemma sy_N {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (k : ℕ) : ∃ C : ℝ≥0, ∀ d : M wt,
    N U01 k (sy s d).1 ≤ C * Q wt k d.1 := by
  obtain ⟨C1, h1⟩ := N_aff hs.ne' 0 k
  obtain ⟨C2, h2⟩ := F_N k
  refine ⟨C1 * C2, fun d => ?_⟩
  refine (h1 (B := Ioo 0 2) measurableSet_Ioo measurableSet_Ioo (fun x hx => ⟨?_, ?_⟩)
    (F_sm d.2)).trans ?_
  · rw [add_zero]; exact mul_pos hs hx.1
  · rw [add_zero]; nlinarith [hx.1, hx.2]
  · rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact h2 _ d.2

lemma co_N (T : V →ₗ[ℝ] V) (hT : ∀ f, Cp (T f).1) (k : ℕ)
    (hN : ∃ C : ℝ≥0, ∀ f : V, N univ k (T f).1 ≤ C * N U01 k f.1) :
    ∃ C : ℝ≥0, ∀ f : V, Q wt k (co T hT f).1 ≤ C * N U01 k f.1 := by
  obtain ⟨C1, h1⟩ := hf_Q k
  obtain ⟨C2, h2⟩ := hN
  refine ⟨C1 * C2, fun f => (h1 _ (T f).2 (hT f)).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact h2 f

/-- restriction undoes extension -/
lemma RJ (f : V) {x : ℝ} (hx : x ∈ U01) : (sy (1 / 2) (co JV JV_cp f)).1 x = f.1 x := by
  change F (hf (JV f).1) (1 / 2 * x + 0) = f.1 x
  set h := (JV f).1 with hh
  have hs : Sm h := (JV f).2
  have hl : ∀ y ≤ -1 / 4, h y = 0 := fun y hy => Ex_left _ (by linarith)
  have hr : ∀ y, 3 / 4 ≤ y → h y = 0 := fun y hy => Ex_right _ (by linarith)
  have e : hf h = hc (-1 / 4) h := by
    ext n
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => h x * cas n x) volume a b := fun a b =>
      (hs.cont.mul (cas_cont n)).intervalIntegrable _ _
    unfold hf hc
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-1 / 4)) (hi _ 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-1 / 4) (-1 / 4 + 1)) (hi _ 2)]
    have z1 : ∫ x in (-1 : ℝ)..(-1 / 4), h x * cas n x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => ?_)]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hy
        simp only [hl y hy.2, zero_mul]
    have z2 : ∫ x in (-1 / 4 + 1 : ℝ)..2, h x * cas n x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => ?_)]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hy
        simp only [hr y (by linarith [hy.1]), zero_mul]
    rw [z1, z2, zero_add, add_zero]
  have hm : Summable fun n => |hc (-1 / 4) h n| := by
    rw [← e]; exact M_sum0 (hf_mem hs (JV_cp f))
  rw [e, F, hc_recon hs.cont (by rw [hl _ le_rfl, hr _ (by norm_num)]) hm
    ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  change Ex f.1 (2 * (1 / 2 * x + 0) + 0) = f.1 x
  rw [show 2 * (1 / 2 * x + 0) + 0 = x by ring]
  exact Ex_eq _ ⟨hx.1.le, hx.2.le⟩

/-- the folded product undoes the restriction of a periodic function to two periods -/
lemma PI (d : M wt) : co PV PV_cp (sy 2 d) = d := by
  refine Subtype.ext (funext fun n => ?_)
  change hf (fun y => vt y * F d.1 (2 * (1 / 2 * y + 0) + 0)) n = d.1 n
  have hF : Continuous (F d.1) := (F_sm d.2).cont
  have hv : Continuous vt := vt_sm.cont
  have hcas := cas_cont n
  have e : (fun y => vt y * F d.1 (2 * (1 / 2 * y + 0) + 0)) = fun y => vt y * F d.1 y := by
    ext y; rw [show 2 * (1 / 2 * y + 0) + 0 = y by ring]
  rw [e, hf_split (h := fun y => vt y * F d.1 y) (hv.mul hF)]
  have z : hc (-1) (fun y => vt y * F d.1 y) n = 0 := by
    unfold hc
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => ?_)]
    · simp
    · rw [uIcc_of_le (by norm_num)] at hy
      simp only [vt_zero (Or.inl (show y < 1 / 3 by linarith [hy.2])), zero_mul]
  have s : hc 1 (fun y => vt y * F d.1 y) n
      = ∫ y in (0 : ℝ)..(0 + 1), vt (y + 1) * F d.1 y * cas n y := by
    unfold hc
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := 0 + 1)
      (fun y => vt y * F d.1 y * cas n y) 1
    rw [show (1 : ℝ) + 1 = 0 + 1 + 1 by norm_num]
    nth_rw 1 [show (1 : ℝ) = 0 + 1 by norm_num]
    rw [← this]
    simp only [F_per, cas_per]
  rw [z, zero_add, s, hc, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), ← F_coef d.2 0 n, hc]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by norm_num)] at hy
  rw [← add_mul, ← add_mul, vt_symm ⟨hy.1, by linarith [hy.2]⟩, one_mul]

/-! ### Part F: the decomposition method -/

/-- the weight on the natural numbers -/
noncomputable def wn (n : ℕ) : ℝ := 1 + n

/-- the sequence scale -/
noncomputable abbrev S := M wn

/-- energies on `V` -/
noncomputable def qV (k : ℕ) (f : V) : ℝ≥0∞ := N U01 k f.1
/-- energies on `S` -/
noncomputable def qS (k : ℕ) (c : S) : ℝ≥0∞ := Q wn k c.1

/-- boundedness at every level -/
def Bd {X Y : Type} (p : ℕ → X → ℝ≥0∞) (q : ℕ → Y → ℝ≥0∞) (T : X → Y) : Prop :=
  ∀ k, ∃ C : ℝ≥0, ∀ x, q k (T x) ≤ C * p k x

lemma Bd.comp {X Y Z : Type} {p : ℕ → X → ℝ≥0∞} {q : ℕ → Y → ℝ≥0∞} {r : ℕ → Z → ℝ≥0∞}
    {T : Y → Z} {T' : X → Y} (h : Bd q r T) (h' : Bd p q T') : Bd p r fun x => T (T' x) := by
  intro k
  obtain ⟨C, hC⟩ := h k
  obtain ⟨C', hC'⟩ := h' k
  refine ⟨C * C', fun x => (hC _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC' x

/-- sums of bounded maps are bounded -/
lemma Bd.gen {X Y : Type} [Add Y] {p : ℕ → X → ℝ≥0∞} {q : ℕ → Y → ℝ≥0∞}
    (hq : ∀ k x y, q k (x + y) ≤ 2 * (q k x + q k y)) {T T' : X → Y}
    (h : Bd p q T) (h' : Bd p q T') : Bd p q fun x => T x + T' x := by
  intro k
  obtain ⟨C, hC⟩ := h k
  obtain ⟨C', hC'⟩ := h' k
  refine ⟨2 * (C + C'), fun x => (hq _ _ _).trans ?_⟩
  calc _ ≤ 2 * (C * p k x + C' * p k x) := by gcongr; exacts [hC x, hC' x]
    _ = _ := by push_cast; ring

lemma qV_add (k : ℕ) (f g : V) : qV k (f + g) ≤ 2 * (qV k f + qV k g) := N_add _ k f.2 g.2
lemma qS_add (k : ℕ) (c d : S) : qS k (c + d) ≤ 2 * (qS k c + qS k d) := Q_add _ k _ _
lemma qV_neg (k : ℕ) (f : V) : qV k (-f) = qV k f := by
  have := N_cmul U01 k (-1) f.2
  rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at this
  rw [qV, qV, ← this]
  congr 1; ext x; simp
lemma qS_neg (k : ℕ) (c : S) : qS k (-c) = qS k c := by
  have := Q_smul wn k (-1) c.1
  rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at this
  rw [qS, qS, ← this]
  congr 1; simp
lemma qV_sub (k : ℕ) (f g : V) : qV k (f - g) ≤ 2 * (qV k f + qV k g) := by
  rw [sub_eq_add_neg, ← qV_neg k g]; exact qV_add _ _ _

lemma qS_zero {c : S} (h : qS 0 c = 0) : c = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  have := (ENNReal.tsum_eq_zero.1 h) i
  rw [ENNReal.ofReal_eq_zero, pow_zero, one_mul] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

/-- moving sequences along a bijection of index sets -/
noncomputable def ri {ι κ : Type} (e : ι ≃ κ) {w : ι → ℝ} {w' : κ → ℝ} {C : ℝ}
    (h0 : ∀ i, 0 ≤ w' i) (hw : ∀ i, w' (e i) ≤ C * w i) : M w →ₗ[ℝ] M w' where
  toFun c := ⟨c.1 ∘ e.symm, fun k => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (c.2 k)) (Q_reindex e h0 hw k c.1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma w_up (n : ℤ) : wn (Equiv.intEquivNat n) ≤ 2 * wt n := by
  rcases n with n | n
  · change wn (2 * n) ≤ 2 * wt (n : ℤ)
    simp [wn, wt]; linarith
  · change wn (2 * n + 1) ≤ 2 * wt (Int.negSucc n)
    rw [wt, Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    simp only [wn]; push_cast; linarith

lemma w_down (n : ℕ) : wt (Equiv.intEquivNat.symm n) ≤ 2 * wn n := by
  obtain ⟨m, rfl⟩ := Equiv.intEquivNat.surjective n
  rw [Equiv.symm_apply_apply]
  rcases m with n | n
  · change wt (n : ℤ) ≤ 2 * wn (2 * n)
    simp [wn, wt]; linarith
  · change wt (Int.negSucc n) ≤ 2 * wn (2 * n + 1)
    rw [wt, Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    simp only [wn]; push_cast; linarith

/-- everything the decomposition needs from analysis -/
lemma package : ∃ (J P : V →ₗ[ℝ] S) (R I : S →ₗ[ℝ] V), Bd qV qS J ∧ Bd qV qS P ∧ Bd qS qV R ∧
    Bd qS qV I ∧ (∀ k f, qV k (R (J f) - f) = 0) ∧ ∀ c, P (I c) = c := by
  have wn0 : ∀ i, 0 ≤ wn i := fun i => by unfold wn; positivity
  have wt0 : ∀ i, 0 ≤ wt i := fun i => by linarith [wt_one i]
  let A : M wt →ₗ[ℝ] S := ri Equiv.intEquivNat wn0 w_up
  let B : S →ₗ[ℝ] M wt := ri Equiv.intEquivNat.symm wt0 w_down
  have hA : Bd (fun k (c : M wt) => Q wt k c.1) qS A := fun k =>
    ⟨_, fun c => Q_reindex Equiv.intEquivNat wn0 w_up k c.1⟩
  have hB : Bd qS (fun k (c : M wt) => Q wt k c.1) B := fun k =>
    ⟨_, fun c => Q_reindex Equiv.intEquivNat.symm wt0 w_down k c.1⟩
  have hAB : ∀ c, A (B c) = c := fun c => Subtype.ext (funext fun i => by
    change c.1 (Equiv.intEquivNat (Equiv.intEquivNat.symm i)) = _
    rw [Equiv.apply_symm_apply])
  have hBA : ∀ c, B (A c) = c := fun c => Subtype.ext (funext fun i => by
    change c.1 (Equiv.intEquivNat.symm (Equiv.intEquivNat i)) = _
    rw [Equiv.symm_apply_apply])
  have hsy : ∀ s : ℝ, 0 < s → s ≤ 2 → Bd (fun k (c : M wt) => Q wt k c.1) qV (sy s) :=
    fun s h h' k => sy_N h h' k
  refine ⟨A ∘ₗ co JV JV_cp, A ∘ₗ co PV PV_cp, sy (1 / 2) ∘ₗ B, sy 2 ∘ₗ B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hA.comp fun k => co_N JV JV_cp k (JV_N k)
  · exact hA.comp fun k => co_N PV PV_cp k (PV_N k)
  · exact (hsy (1 / 2) (by norm_num) (by norm_num)).comp hB
  · exact (hsy 2 (by norm_num) le_rfl).comp hB
  · intro k f
    simp only [LinearMap.comp_apply, hBA]
    have : N U01 k (fun _ => 0) = 0 := by
      have := N_cmul U01 k 0 (f := fun _ => 0) contDiff_const
      simpa using this
    rw [← this]
    refine N_congr isOpen_Ioo measurableSet_Ioo subset_rfl k fun x hx => ?_
    change (sy (1 / 2) (co JV JV_cp f)).1 x - f.1 x = 0
    rw [RJ f hx, sub_self]
  · intro c
    simp only [LinearMap.comp_apply, PI, hAB]

/-- the dyadic pairing `(n, i) ↦ 2 ^ n (2 i + 1) - 1` -/
def pr (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * (2 * p.2 + 1) - 1

lemma pr_succ (p : ℕ × ℕ) : pr p + 1 = 2 ^ p.1 * (2 * p.2 + 1) :=
  Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))

lemma pr_bij : Function.Bijective pr := by
  constructor
  · rintro ⟨n, i⟩ ⟨m, j⟩ h
    have h : 2 ^ n * (2 * i + 1) = 2 ^ m * (2 * j + 1) := by
      rw [← pr_succ (n, i), ← pr_succ (m, j), h]
    induction n generalizing m with
    | zero =>
      rcases m with _ | m
      · simp at h; simp [h]
      · rw [pow_succ, pow_zero, one_mul, mul_comm (2 ^ m), mul_assoc] at h; omega
    | succ n ih =>
      rcases m with _ | m
      · rw [pow_succ, pow_zero, one_mul, mul_comm (2 ^ n), mul_assoc] at h; omega
      · have h' : 2 ^ n * (2 * i + 1) = 2 ^ m * (2 * j + 1) := by
          rw [pow_succ, pow_succ, mul_comm (2 ^ n), mul_comm (2 ^ m), mul_assoc, mul_assoc] at h
          omega
        have := ih m (by unfold pr; rw [h']) h'
        simp only [Prod.mk.injEq] at this ⊢
        omega
  · intro y
    obtain ⟨n, m, ⟨i, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := y + 1) (by omega)
    refine ⟨(n, i), ?_⟩
    have := pr_succ (n, i)
    rw [← h] at this
    omega

/-- the pairing as an equivalence -/
noncomputable def pe : ℕ × ℕ ≃ ℕ := Equiv.ofBijective pr pr_bij

lemma wn_pe (n i : ℕ) : wn (pe (n, i)) = 2 ^ n * (2 * i + 1) := by
  have := pr_succ (n, i)
  change (1 : ℝ) + (pr (n, i) : ℝ) = _
  rw [add_comm]
  exact_mod_cast this

/-- energies on sequences of elements of `S` -/
noncomputable def qW (k : ℕ) (t : ℕ → S) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * qS k (t n)

lemma Q_pe (k : ℕ) (c : ℕ → ℝ) :
    Q wn k c = ∑' n, ∑' i, ENNReal.ofReal ((wn (pe (n, i)) ^ k * c (pe (n, i))) ^ 2) := by
  unfold Q
  rw [← pe.tsum_eq, ENNReal.tsum_prod']

lemma qW_term (k n : ℕ) (d : ℕ → ℝ) : ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * Q wn k d
    = ∑' i, ENNReal.ofReal (((2 ^ n * wn i) ^ k * d i) ^ 2) := by
  unfold Q
  rw [← ENNReal.tsum_mul_left]
  congr 1; ext i
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma slice_le (k : ℕ) (c : ℕ → ℝ) :
    ∑' n, ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * Q wn k (fun i => c (pe (n, i))) ≤ Q wn k c := by
  rw [Q_pe]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [qW_term]
  refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow _ (c (pe (n, i))), mul_pow _ (c (pe (n, i)))]
  have h1 : 0 ≤ wn i := by unfold wn; positivity
  have h : (2 : ℝ) ^ n * wn i ≤ wn (pe (n, i)) := by
    rw [wn_pe]; unfold wn
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) h k) 2) (sq_nonneg _)

/-- the `n`-th slice -/
noncomputable def sl (n : ℕ) : S →ₗ[ℝ] S where
  toFun c := ⟨fun i => c.1 (pe (n, i)), fun k => by
    have h := (ENNReal.le_tsum n).trans (slice_le k c.1)
    intro h'
    rw [h', ENNReal.mul_top (by simp)] at h
    exact c.2 k (top_le_iff.1 h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sl_W (k : ℕ) (c : S) : qW k (fun n => sl n c) ≤ qS k c := slice_le k c.1

lemma asm_le (k : ℕ) (t : ℕ → S) :
    Q wn k (fun j => (t (pe.symm j).1).1 (pe.symm j).2) ≤ ENNReal.ofReal ((2 ^ k) ^ 2) * qW k t := by
  rw [Q_pe, qW, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [qS, qW_term, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Equiv.symm_apply_apply]
  have h0 : 0 ≤ wn (pe (n, i)) := by unfold wn; positivity
  have h : wn (pe (n, i)) ≤ 2 * (2 ^ n * wn i) := by
    rw [wn_pe]; unfold wn
    rw [mul_left_comm]; gcongr; linarith
  calc _ = (wn (pe (n, i)) ^ k) ^ 2 * (t n).1 i ^ 2 := by ring
    _ ≤ ((2 * (2 ^ n * wn i)) ^ k) ^ 2 * (t n).1 i ^ 2 := by gcongr
    _ = _ := by ring

/-- gluing slices back together -/
noncomputable def asm (t : ℕ → S) (h : ∀ k, qW k t ≠ ⊤) : S :=
  ⟨fun j => (t (pe.symm j).1).1 (pe.symm j).2, fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (h k)) (asm_le k t)⟩

lemma sl_asm (t : ℕ → S) (h : ∀ k, qW k t ≠ ⊤) (n : ℕ) : sl n (asm t h) = t n := by
  refine Subtype.ext (funext fun i => ?_)
  change (t (pe.symm (pe (n, i))).1).1 (pe.symm (pe (n, i))).2 = _
  rw [Equiv.symm_apply_apply]

lemma sl_ext {c d : S} (h : ∀ n, sl n c = sl n d) : c = d := by
  refine Subtype.ext (funext fun j => ?_)
  obtain ⟨⟨n, i⟩, rfl⟩ := pe.surjective j
  exact congrFun (congrArg Subtype.val (h n)) i

lemma qW_add (k : ℕ) (t t' : ℕ → S) : qW k (t + t') ≤ 2 * (qW k t + qW k t') := by
  unfold qW
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * (2 * (qS k (t n) + qS k (t' n))) := by
        gcongr; exact qS_add _ _ _
    _ = _ := by ring

lemma qW_map {A : S → S} (h : Bd qS qS A) : Bd qW qW fun t n => A (t n) := by
  intro k
  obtain ⟨C, hC⟩ := h k
  refine ⟨C, fun t => ?_⟩
  unfold qW
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * (C * qS k (t n)) := by gcongr; exact hC _
    _ = _ := by ring

lemma qW_shift : Bd qW qW fun t n => t (n + 1) := by
  intro k
  refine ⟨1, fun t => ?_⟩
  rw [ENNReal.coe_one, one_mul]
  unfold qW
  rw [tsum_eq_zero_add' (f := fun n => ENNReal.ofReal (((2 : ℝ) ^ n) ^ k) ^ 2 * qS k (t n))
    ENNReal.summable]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) le_add_self
  gcongr
  · norm_num
  · omega

/-- put `x` in front of `t` -/
def cns (x : S) (t : ℕ → S) : ℕ → S
  | 0 => x
  | (n + 1) => t n

lemma qW_cns (k : ℕ) (x : S) (t : ℕ → S) :
    qW k (cns x t) = qS k x + ENNReal.ofReal ((2 : ℝ) ^ k) ^ 2 * qW k t := by
  unfold qW
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp [cns]
  · congr 1; ext n
    rw [cns, ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
    congr 3
    rw [pow_succ, mul_pow]; ring

lemma Bd.cns {X : Type} {p : ℕ → X → ℝ≥0∞} {T : X → S} {T' : X → ℕ → S}
    (h : Bd p qS T) (h' : Bd p qW T') : Bd p qW fun x => cns (T x) (T' x) := by
  intro k
  obtain ⟨C, hC⟩ := h k
  obtain ⟨C', hC'⟩ := h' k
  refine ⟨C + ((2 : ℝ) ^ k).toNNReal ^ 2 * C', fun x => ?_⟩
  rw [qW_cns]
  calc _ ≤ C * p k x + ENNReal.ofReal ((2 : ℝ) ^ k) ^ 2 * (C' * p k x) := by
        gcongr; exacts [hC x, hC' x]
    _ = _ := by push_cast; rw [add_mul, mul_assoc]; rfl

/-- `C^∞[0,1]` with its Sobolev energies is isomorphic to the sequence scale -/
theorem iso : ∃ (T : V →ₗ[ℝ] S) (U : S → V), Bd qV qS T ∧ Bd qS qV U ∧ (∀ c, T (U c) = c) ∧
    ∀ k f, qV k (U (T f) - f) = 0 := by
  obtain ⟨J, P, R, I, hJ, hP, hR, hI, hRJ, hPI⟩ := package
  have null : ∀ (A : V →ₗ[ℝ] S), Bd qV qS A → ∀ f g : V, qV 0 (f - g) = 0 → A f = A g := by
    intro A hA f g h
    obtain ⟨C, hC⟩ := hA 0
    have := hC (f - g)
    rw [h, mul_zero] at this
    have := qS_zero (le_antisymm this bot_le)
    rwa [map_sub, sub_eq_zero] at this
  -- the two complementary projections of `S`
  obtain ⟨p, pa⟩ : ∃ p : S →ₗ[ℝ] S, ∀ c, p c = J (R c) := ⟨J ∘ₗ R, fun _ => rfl⟩
  obtain ⟨q, qa⟩ : ∃ q : S →ₗ[ℝ] S, ∀ c, q c = c - p c := ⟨LinearMap.id - p, fun _ => rfl⟩
  have JRJ : ∀ f, J (R (J f)) = J f := fun f => null J hJ _ _ (hRJ 0 f)
  have pp : ∀ c, p (p c) = p c := fun c => by rw [pa, pa, JRJ]
  have pJ : ∀ f, p (J f) = J f := fun f => by rw [pa, JRJ]
  have hp : Bd qS qS p := by
    rw [show (p : S → S) = fun c => J (R c) from funext pa]; exact hJ.comp hR
  have idS : Bd qS qS fun c => c := fun k => ⟨1, fun c => by simp⟩
  have idV : Bd qV qV fun c => c := fun k => ⟨1, fun c => by simp⟩
  have negS : Bd qS qS fun c => -c := fun k => ⟨1, fun c => by simp [qS_neg]⟩
  have negV : Bd qV qV fun c => -c := fun k => ⟨1, fun c => by simp [qV_neg]⟩
  have hq : Bd qS qS q := by
    rw [show (q : S → S) = fun c => c + -p c from funext fun c => (qa c).trans (sub_eq_add_neg _ _)]
    exact Bd.gen qS_add idS (negS.comp hp)
  have slB : Bd qS qW fun c n => sl n c := fun k => ⟨1, fun c => by simpa using sl_W k c⟩
  have sl0 : Bd qS qS (sl 0) := fun k => ⟨1, fun c => by
    have h1 := (ENNReal.le_tsum 0).trans (sl_W k c)
    simpa using h1⟩
  -- the first component after splitting off a copy of `S`
  obtain ⟨e, ea⟩ : ∃ e : V →ₗ[ℝ] V, ∀ f, e f = f - I (P f) + I (sl 0 (P f)) :=
    ⟨LinearMap.id - I ∘ₗ P + I ∘ₗ sl 0 ∘ₗ P, fun _ => rfl⟩
  have he : Bd qV qV e := by
    have h1 := Bd.gen qV_add idV (negV.comp (hI.comp hP))
    have := Bd.gen qV_add h1 (hI.comp (sl0.comp hP))
    rwa [show (e : V → V) = fun f => f + -I (P f) + I (sl 0 (P f)) from
      funext fun f => (ea f).trans (by rw [sub_eq_add_neg])]
  obtain ⟨t, t0, ts⟩ : ∃ t : V →ₗ[ℝ] (ℕ → S), (∀ f, t f 0 = J (e f) + q (sl 1 (P f))) ∧
      ∀ f n, t f (n + 1) = p (sl (n + 1) (P f)) + q (sl (n + 2) (P f)) :=
    ⟨LinearMap.pi fun n => match n with
      | 0 => J ∘ₗ e + q ∘ₗ sl 1 ∘ₗ P
      | (n + 1) => p ∘ₗ sl (n + 1) ∘ₗ P + q ∘ₗ sl (n + 2) ∘ₗ P, fun _ => rfl, fun _ _ => rfl⟩
  have sh0 := slB.comp hP
  have sh1 := qW_shift.comp sh0
  have ht : Bd qV qW t := by
    have h1 := Bd.gen qW_add (Bd.cns (hJ.comp he) ((qW_map hp).comp sh1)) ((qW_map hq).comp sh1)
    convert h1 using 1
    funext f n
    rcases n with _ | n
    · exact t0 f
    · exact ts f n
  have tfin : ∀ f k, qW k (t f) ≠ ⊤ := by
    intro f k
    obtain ⟨C, hC⟩ := ht k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (N_ne_top (Metric.isBounded_Ioo _ _) k f.2)) (hC f)
  obtain ⟨T, Ta⟩ : ∃ T : V →ₗ[ℝ] S, ∀ f, T f = asm (t f) (tfin f) :=
    ⟨{toFun := fun f => asm (t f) (tfin f)
      map_add' := fun f g => sl_ext fun n => by
        rw [sl_asm, map_add, map_add, sl_asm, sl_asm]; rfl
      map_smul' := fun c f => sl_ext fun n => by
        rw [sl_asm, map_smul, map_smul, sl_asm]; rfl }, fun _ => rfl⟩
  have slT : ∀ f n, sl n (T f) = t f n := fun f n => by rw [Ta, sl_asm]
  have hT : Bd qV qS T := by
    have h1 : ∀ k, ∃ C : ℝ≥0, ∀ f, qS k (T f) ≤ C * qW k (t f) := fun k =>
      ⟨((2 ^ k) ^ 2 : ℝ).toNNReal, fun f => by rw [Ta]; exact asm_le k (t f)⟩
    intro k
    obtain ⟨C, hC⟩ := h1 k
    obtain ⟨C', hC'⟩ := ht k
    refine ⟨C * C', fun f => (hC f).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hC' f
  -- the inverse
  obtain ⟨e', e'a⟩ : ∃ e' : S → V, ∀ c, e' c = R (sl 0 c) := ⟨_, fun _ => rfl⟩
  obtain ⟨m, ma⟩ : ∃ m : S → ℕ → S, ∀ c, m c =
      cns (P (e' c)) fun n => p (sl (n + 1) c) + q (sl n c) := ⟨_, fun _ => rfl⟩
  have he' : Bd qS qV e' := by rw [show e' = _ from funext e'a]; exact hR.comp sl0
  have hm : Bd qS qW m := by
    rw [show m = _ from funext ma]
    have h1 := qW_shift.comp slB
    have h2 := (qW_map hp).comp h1
    have h3 := (qW_map hq).comp slB
    have h4 := Bd.gen qW_add h2 h3
    have h5 := hP.comp he'
    have h6 := Bd.cns h5 h4
    exact h6
  have mfin : ∀ c k, qW k (m c) ≠ ⊤ := by
    intro c k
    obtain ⟨C, hC⟩ := hm k
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (c.2 k)) (hC c)
  obtain ⟨a, aa⟩ : ∃ a : S → S, ∀ c, a c = asm (m c) (mfin c) := ⟨_, fun _ => rfl⟩
  have ha : Bd qS qS a := by
    intro k
    obtain ⟨C', hC'⟩ := hm k
    refine ⟨((2 ^ k) ^ 2 : ℝ).toNNReal * C', fun c => ?_⟩
    rw [aa]
    refine (asm_le k (m c)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC' c) _
  obtain ⟨U, Ua⟩ : ∃ U : S → V, ∀ c, U c = e' c - I (P (e' c)) + I (a c) := ⟨_, fun _ => rfl⟩
  have hU : Bd qS qV U := by
    have h1 := Bd.gen qV_add he' (negV.comp (hI.comp (hP.comp he')))
    have := Bd.gen qV_add h1 (hI.comp ha)
    rwa [show U = fun c => e' c + -I (P (e' c)) + I (a c) from
      funext fun c => (Ua c).trans (by rw [sub_eq_add_neg])]
  have a0 : ∀ c, sl 0 (a c) = P (e' c) := fun c => by rw [aa, sl_asm, ma]; rfl
  have as : ∀ c n, sl (n + 1) (a c) = p (sl (n + 1) c) + q (sl n c) := fun c n => by
    rw [aa, sl_asm, ma]; rfl
  refine ⟨T, U, hT, hU, fun c => ?_, fun k f => ?_⟩
  · have hPU : P (U c) = a c := by
      simp only [Ua, map_add, map_sub, hPI]; abel
    have heU : e (U c) = e' c := by
      rw [ea, hPU, a0]; rw [Ua]; abel
    refine sl_ext fun n => ?_
    rw [slT]
    rcases n with _ | n
    · rw [t0, hPU, heU, as]
      rw [e'a, ← pa]
      simp only [qa, map_add, map_sub, pp]; abel
    · rw [ts, hPU, as, as]
      simp only [qa, map_add, map_sub, pp]; abel
  · -- `e' (T f)` agrees with `e f` on the unit interval
    have h1 : ∀ k, qV k (e' (T f) - e f) = 0 := by
      intro k
      have : e' (T f) - e f = (R (J (e f)) - e f) -
          (R (J (R (sl 1 (P f)))) - R (sl 1 (P f))) := by
        rw [e'a, slT, t0, map_add, qa, map_sub, pa]
        abel
      rw [this]
      refine le_antisymm ((qV_sub _ _ _).trans ?_) bot_le
      rw [hRJ, hRJ]; simp
    have h2 : P (e' (T f)) = sl 0 (P f) := by
      rw [null P hP _ _ (h1 0), ea]; simp only [map_add, map_sub, hPI]; abel
    have h3 : a (T f) = P f := by
      refine sl_ext fun n => ?_
      rcases n with _ | n
      · rw [a0, h2]
      · rw [as, slT, slT, ts]
        rcases n with _ | n
        · rw [t0]; simp only [qa, map_add, map_sub, pp, pJ]; abel
        · rw [ts]; simp only [qa, map_add, map_sub, pp]; abel
    have h4 : U (T f) - f = e' (T f) - e f := by
      rw [Ua, h2, h3, ea]; abel
    rw [h4]; exact h1 k

open OMA.S_mo_200670_c2

/-! ### Part G: weak derivatives and smooth functions -/

/-- Lebesgue measure on `[0,1]` -/
noncomputable abbrev mu : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

lemma memLp_of_cont {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 mu := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

/-- the class of a smooth function -/
noncomputable def cl : V →ₗ[ℝ] L2I where
  toFun f := (memLp_of_cont (Sm.cont f.2)).toLp f.1
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

lemma cl_ae (f : V) : cl f =ᵐ[mu] f.1 := MemLp.coeFn_toLp (memLp_of_cont (Sm.cont f.2))

lemma int_Icc {f : ℝ → ℝ} : ∫ x in Icc (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma cl_inner (f g : V) : inner ℝ (cl f) (cl g) = ∫ x in (0 : ℝ)..1, f.1 x * g.1 x := by
  rw [L2.inner_def, ← int_Icc]
  refine integral_congr_ae ?_
  filter_upwards [cl_ae f, cl_ae g] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma cl_norm (f : V) : ENNReal.ofReal (‖cl f‖ ^ 2) = En U01 f.1 := by
  rw [← real_inner_self_eq_norm_sq, cl_inner, En_Ioo zero_le_one (Sm.cont f.2)]
  simp_rw [sq]

/-- the derivative on `V` -/
noncomputable def D (f : V) : V := ⟨deriv f.1, Sm.deriv f.2⟩

lemma test_ends {φ : ℝ → ℝ} (h : IsTest φ) : φ 0 = 0 ∧ φ 1 = 0 := by
  constructor
  · by_contra h0
    exact lt_irrefl _ (h.2.2 (subset_tsupport φ h0)).1
  · by_contra h0
    exact lt_irrefl _ (h.2.2 (subset_tsupport φ h0)).2

lemma cl_int (f : V) (ψ : ℝ → ℝ) :
    ∫ x in Icc (0 : ℝ) 1, ψ x * cl f x = ∫ x in (0 : ℝ)..1, ψ x * f.1 x := by
  rw [← int_Icc]
  refine integral_congr_ae ?_
  filter_upwards [cl_ae f] with x h
  rw [h]

lemma parts {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) :
    ∫ x in (0 : ℝ)..1, deriv f x * g x =
      f 1 * g 1 - f 0 * g 0 - ∫ x in (0 : ℝ)..1, f x * deriv g x := by
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ => (hf.diff x).hasDerivAt) (fun x _ => (hg.diff x).hasDerivAt)
    (hf.deriv.cont.intervalIntegrable _ _) (hg.deriv.cont.intervalIntegrable _ _)
  linarith

lemma weak_cl (f : V) : IsWeakDeriv (cl f) (cl (D f)) := by
  intro φ hφ
  rw [cl_int, cl_int, parts hφ.1 f.2, (test_ends hφ).1, (test_ends hφ).2]
  simp [D]

lemma test_mem {φ : ℝ → ℝ} (h : IsTest φ) : MemLp φ 2 mu := memLp_of_cont h.1.continuous

/-- pairing with a test function is an inner product -/
lemma pair_inner {φ : ℝ → ℝ} (h : MemLp φ 2 mu) (f : L2I) :
    ∫ x in Icc (0 : ℝ) 1, φ x * f x = inner ℝ (h.toLp φ) f := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]; simp [mul_comm]

/-- the fundamental lemma on `(0,1)` -/
lemma fund {f : L2I} (h : ∀ φ, IsTest φ → ∫ x in Icc (0 : ℝ) 1, φ x * f x = 0) : f = 0 := by
  have hi : Integrable f mu := (Lp.memLp f).integrable (by norm_num)
  have hi' : IntegrableOn f (Icc 0 1) volume := hi
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (U := Ioo (0 : ℝ) 1) (f := f)
    (hi'.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
    fun g h1 h2 h3 => by
      have h4 := h g ⟨h1, h2, h3⟩
      refine Eq.trans ?_ h4
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp [hx]
      · have : g x = 0 := by
          by_contra h0
          exact hx (Ioo_subset_Icc_self (h3 (subset_tsupport g h0)))
        rw [this, zero_smul, indicator_of_notMem hx]
  refine Lp.ext ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  have h5 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), f x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).2 key
  have h6 : ∀ g : ℝ → ℝ, (∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), g x = 0) →
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), g x = 0 := by
    intro g hg
    rwa [← restrict_Ioo_eq_restrict_Icc]
  exact h6 _ h5

lemma weak_unique {f g g' : L2I} (h : IsWeakDeriv f g) (h' : IsWeakDeriv f g') : g = g' := by
  rw [← sub_eq_zero]
  refine fund fun φ hφ => ?_
  have h1 := h φ hφ
  have h2 := h' φ hφ
  rw [pair_inner (test_mem hφ)] at h1 h2 ⊢
  rw [inner_sub_right]
  linarith

lemma wD_eq {f g : L2I} (h : IsWeakDeriv f g) : wD f = g := by
  have hh : ∃ g, IsWeakDeriv f g := ⟨g, h⟩
  rw [wD, dif_pos hh]
  exact weak_unique hh.choose_spec h

lemma wD_cl (j : ℕ) (f : V) : wD^[j] (cl f) = cl (D^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact wD_eq (weak_cl _)

lemma jets {k : ℕ} {f : L2I} {g : ℕ → L2I} (h0 : g 0 = f)
    (h : ∀ j < k, IsWeakDeriv (g j) (g (j + 1))) : ∀ j ≤ k, wD^[j] f = g j := by
  intro j
  induction j with
  | zero => intro _; exact h0.symm
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact wD_eq (h j (by omega))

lemma sob_iff {k : ℕ} {f : L2I} :
    f ∈ Sob k ↔ ∀ j < k, IsWeakDeriv (wD^[j] f) (wD^[j + 1] f) := by
  constructor
  · rintro ⟨g, h0, h⟩ j hj
    rw [jets h0 h j hj.le, jets h0 h (j + 1) hj]
    exact h j hj
  · intro h
    exact ⟨fun j => wD^[j] f, rfl, h⟩

lemma cl_sob (k : ℕ) (f : V) : cl f ∈ Sob k :=
  sob_iff.2 fun j _ => by
    rw [wD_cl, wD_cl, Function.iterate_succ_apply']; exact weak_cl _

lemma weak_add {f g f' g' : L2I} (h : IsWeakDeriv f g) (h' : IsWeakDeriv f' g') :
    IsWeakDeriv (f + f') (g + g') := by
  intro φ hφ
  have h1 := h φ hφ
  have h2 := h' φ hφ
  have hd : MemLp (deriv φ) 2 mu := memLp_of_cont (Sm.cont (Sm.deriv hφ.1))
  rw [pair_inner (test_mem hφ), pair_inner hd] at h1 h2 ⊢
  rw [inner_add_right, inner_add_right]; linarith

lemma weak_smul (c : ℝ) {f g : L2I} (h : IsWeakDeriv f g) : IsWeakDeriv (c • f) (c • g) := by
  intro φ hφ
  have h1 := h φ hφ
  have hd : MemLp (deriv φ) 2 mu := memLp_of_cont (Sm.cont (Sm.deriv hφ.1))
  rw [pair_inner (test_mem hφ), pair_inner hd] at h1 ⊢
  rw [real_inner_smul_right, real_inner_smul_right, h1]; ring

lemma wD_add {k : ℕ} {f g : L2I} (hf : f ∈ Sob k) (hg : g ∈ Sob k) {j : ℕ} (hj : j ≤ k) :
    wD^[j] (f + g) = wD^[j] f + wD^[j] g :=
  jets (g := fun j => wD^[j] f + wD^[j] g) rfl
    (fun j hj => weak_add (sob_iff.1 hf j hj) (sob_iff.1 hg j hj)) j hj

lemma wD_smul {k : ℕ} (c : ℝ) {f : L2I} (hf : f ∈ Sob k) {j : ℕ} (hj : j ≤ k) :
    wD^[j] (c • f) = c • wD^[j] f :=
  jets (g := fun j => c • wD^[j] f) rfl
    (fun j hj => weak_smul c (sob_iff.1 hf j hj)) j hj

lemma wD_sub {k : ℕ} {f g : L2I} (hf : f ∈ Sob k) (hg : g ∈ Sob k) {j : ℕ} (hj : j ≤ k) :
    wD^[j] (f - g) = wD^[j] f - wD^[j] g := by
  have h := wD_add hf ((Sob k).smul_mem (-1) hg) hj
  rw [wD_smul (-1) hg hj] at h
  simpa [sub_eq_add_neg] using h

/-- the square of the standard norm -/
noncomputable def nS (k : ℕ) (f : L2I) : ℝ := ∑ j ∈ Finset.range (k + 1), ‖wD^[j] f‖ ^ 2

lemma nS_eq (k : ℕ) (f : L2I) : stdInner k f f = nS k f := by
  unfold stdInner nS; simp_rw [real_inner_self_eq_norm_sq]

lemma nS_nonneg (k : ℕ) (f : L2I) : 0 ≤ nS k f := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma nS_ge (k : ℕ) (f : L2I) : ‖f‖ ^ 2 ≤ nS k f := by
  have h := Finset.single_le_sum (s := Finset.range (k + 1)) (a := 0)
    (f := fun j => ‖wD^[j] f‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.succ_pos k))
  exact h

lemma norm_sq_sub (a b : L2I) : ‖a‖ ^ 2 ≤ 2 * (‖b‖ ^ 2 + ‖a - b‖ ^ 2) := by
  have h : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖b‖ - ‖a - b‖)]

lemma nS_sub {k : ℕ} {f g : L2I} (hf : f ∈ Sob k) (hg : g ∈ Sob k) :
    nS k f ≤ 2 * (nS k g + nS k (f - g)) := by
  unfold nS
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [wD_sub hf hg (by have := Finset.mem_range.1 hj; omega)]
  exact norm_sq_sub _ _

lemma nS_symm {k : ℕ} {f g : L2I} (hf : f ∈ Sob k) (hg : g ∈ Sob k) :
    nS k (f - g) = nS k (g - f) := by
  unfold nS
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := by have := Finset.mem_range.1 hj; omega
  rw [wD_sub hf hg hj, wD_sub hg hf hj, norm_sub_rev]

lemma nS_cl (k : ℕ) (f : V) : ENNReal.ofReal (nS k (cl f)) = qV k f := by
  unfold nS qV
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp_rw [wD_cl, cl_norm]
  induction k generalizing f with
  | zero => simp [N]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [N, Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [ih (D f), add_comm]; rfl

/-! ### Density of smooth functions in the Sobolev spaces -/

lemma cl_dense : DenseRange cl := by
  have h := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℝ) (μ := mu) (p := 2) (by simp)
  refine h.mono ?_
  rintro f ⟨g, h1, _, h3⟩
  exact ⟨⟨g, h3⟩, Lp.ext ((cl_ae _).trans h1.symm)⟩

/-- integration from `0` on `V` -/
noncomputable def vol0 : V →ₗ[ℝ] V where
  toFun f := ⟨fun x => ∫ t in (0 : ℝ)..x, f.1 t, by
    have h : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f.1 t) (f.1 x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right ((Sm.cont f.2).intervalIntegrable _ _)
        (Sm.cont f.2).aestronglyMeasurable.stronglyMeasurableAtFilter (Sm.cont f.2).continuousAt
    exact contDiff_infty_iff_deriv.2 ⟨fun x => (h x).differentiableAt, by
      rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, f.1 t) = f.1 from funext fun x => (h x).deriv]
      exact f.2⟩⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    exact intervalIntegral.integral_add ((Sm.cont f.2).intervalIntegrable _ _)
      ((Sm.cont g.2).intervalIntegrable _ _)
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    exact intervalIntegral.integral_const_mul _ _

lemma vol0_deriv (f : V) (x : ℝ) : HasDerivAt (vol0 f).1 (f.1 x) x :=
  intervalIntegral.integral_hasDerivAt_right ((Sm.cont f.2).intervalIntegrable _ _)
    (Sm.cont f.2).aestronglyMeasurable.stronglyMeasurableAtFilter (Sm.cont f.2).continuousAt

lemma D_vol0 (f : V) : D (vol0 f) = f :=
  Subtype.ext (funext fun x => (vol0_deriv f x).deriv)

lemma mu_one : measureUnivNNReal mu = 1 := by
  unfold measureUnivNNReal; simp

lemma vol0_norm (f : V) : ‖cl (vol0 f)‖ ≤ 1 * ‖cl f‖ := by
  have hb : ∀ᵐ x ∂mu, ‖cl (vol0 f) x‖ ≤ ‖cl f‖ := by
    filter_upwards [cl_ae (vol0 f), ae_restrict_mem measurableSet_Icc] with x hx hx1
    rw [hx]
    set g : ℝ → ℝ := (Icc 0 x).indicator fun _ => 1 with hg
    have hgm : MemLp g 2 mu := (memLp_const 1).indicator measurableSet_Icc
    have e : (vol0 f).1 x = inner ℝ (hgm.toLp g) (cl f) := by
      rw [← pair_inner, cl_int]
      change ∫ t in (0 : ℝ)..x, f.1 t = _
      rw [intervalIntegral.integral_of_le hx1.1, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases h : t ∈ Icc 0 x
      · have h' : t ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans hx1.2⟩
        simp [hg, h, h']
      · rw [indicator_of_notMem h, indicator_apply]
        split_ifs
        · simp only [hg, indicator_of_notMem h, zero_mul]
        · rfl
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    refine (Lp.norm_le_of_ae_bound (C := 1) zero_le_one ?_).trans (by rw [mu_one]; simp)
    filter_upwards [hgm.coeFn_toLp] with t ht
    rw [ht, hg]
    by_cases h : t ∈ Icc 0 x <;> simp [h]
  refine (Lp.norm_le_of_ae_bound (norm_nonneg _) hb).trans ?_
  rw [mu_one]; simp

/-- integration from `0` on `L²` -/
noncomputable def Vo : L2I →L[ℝ] L2I := (cl ∘ₗ vol0).extendOfNorm cl

lemma Vo_cl (f : V) : Vo (cl f) = cl (vol0 f) :=
  LinearMap.extendOfNorm_eq cl_dense ⟨1, vol0_norm⟩ f

lemma Vo_norm (f : L2I) : ‖Vo f‖ ≤ ‖f‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le (f := cl ∘ₗ vol0) cl_dense 1 vol0_norm f
  rw [one_mul] at h
  exact h

lemma Vo_weak (f : L2I) : IsWeakDeriv (Vo f) f := by
  intro φ hφ
  have hd : MemLp (deriv φ) 2 mu := memLp_of_cont (Sm.cont (Sm.deriv hφ.1))
  rw [pair_inner (test_mem hφ), pair_inner hd]
  refine cl_dense.induction_on (p := fun f => inner ℝ (hd.toLp _) (Vo f) =
    - inner ℝ ((test_mem hφ).toLp φ) f) f (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  rw [Vo_cl, ← pair_inner, ← pair_inner]
  have := weak_cl (vol0 g) φ hφ
  rwa [D_vol0] at this

/-- the constant functions -/
noncomputable def cst (c : ℝ) : V := ⟨fun _ => c, show Sm _ from contDiff_const⟩

lemma exists_bump : ∃ ρ : ℝ → ℝ, IsTest ρ ∧ ∫ x in (0 : ℝ)..1, ρ x = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have ht : tsupport b ⊆ Ioo (0 : ℝ) 1 := by
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have h1 : -(1 / 4 : ℝ) ≤ x - 1 / 2 := hx.1
    have h2 : x - 1 / 2 ≤ (1 / 4 : ℝ) := hx.2
    constructor <;> linarith
  have hp : 0 < ∫ x in (0 : ℝ)..1, b x := by
    refine intervalIntegral.integral_pos (by norm_num) b.continuous.continuousOn
      (fun x _ => b.nonneg) ⟨1 / 2, by norm_num, ?_⟩
    exact b.pos_of_mem_ball (Metric.mem_ball_self (by norm_num))
  refine ⟨fun x => (∫ x in (0 : ℝ)..1, b x)⁻¹ * b x, ⟨contDiff_const.mul b.contDiff,
    b.hasCompactSupport.mul_left, (tsupport_mul_subset_right).trans ht⟩, ?_⟩
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hp.ne']

/-- du Bois-Reymond: a function with zero weak derivative is constant -/
lemma weak_zero {f : L2I} (h : IsWeakDeriv f 0) : ∃ c, f = cl (cst c) := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_bump
  have h0 : ∀ φ, IsTest φ → ∫ x in Icc (0 : ℝ) 1, deriv φ x * f x = 0 := by
    intro φ hφ
    rw [h φ hφ, pair_inner (test_mem hφ), inner_zero_right, neg_zero]
  refine ⟨∫ x in Icc (0 : ℝ) 1, ρ x * f x, ?_⟩
  set c := ∫ x in Icc (0 : ℝ) 1, ρ x * f x with hc
  rw [← sub_eq_zero]
  refine fund fun ψ hψ => ?_
  rw [pair_inner (test_mem hψ), inner_sub_right, ← pair_inner, ← pair_inner, cl_int]
  set A := ∫ x in (0 : ℝ)..1, ψ x with hA
  let g : V := ⟨fun x => ψ x - A * ρ x, Sm.sub hψ.1 (Sm.cmul A hρ.1)⟩
  have hK : ∃ K, IsCompact K ∧ K ⊆ Ioo (0 : ℝ) 1 ∧ ∀ x ∉ K, g.1 x = 0 := by
    refine ⟨tsupport ψ ∪ tsupport ρ, hψ.2.1.isCompact.union hρ.2.1.isCompact,
      union_subset hψ.2.2 hρ.2.2, fun x hx => ?_⟩
    rw [mem_union, not_or] at hx
    simp only [g, image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
    simp
  obtain ⟨K, hK, hK1, hK0⟩ := hK
  have hKb : ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ a ≤ b ∧ K ⊆ Icc a b := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, empty_subset _⟩
    · have h1 := hK1 (hK.sInf_mem hne)
      have h2 := hK1 (hK.sSup_mem hne)
      exact ⟨sInf K, sSup K, h1.1, h2.2, csInf_le_csSup hne hK.bddBelow hK.bddAbove, fun x hx =>
        ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩⟩
  obtain ⟨a, b, ha, hb, hab, hKab⟩ := hKb
  have g0 : ∀ x ∉ Icc a b, g.1 x = 0 := fun x hx => hK0 x fun h => hx (hKab h)
  have hg1 : ∫ x in (0 : ℝ)..1, g.1 x = 0 := by
    change ∫ x in (0 : ℝ)..1, (ψ x - A * ρ x) = 0
    rw [intervalIntegral.integral_sub (hψ.1.continuous.intervalIntegrable _ _)
      ((Sm.cont (Sm.cmul A hρ.1)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hρ1, ← hA]
    ring
  have hi : ∀ a b : ℝ, IntervalIntegrable g.1 volume a b := fun a b =>
    (Sm.cont g.2).intervalIntegrable _ _
  have zl : ∀ x < a, (vol0 g).1 x = 0 := by
    intro x hx
    change ∫ t in (0 : ℝ)..x, g.1 t = 0
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => g0 t fun h => ?_)]
    · simp
    · have := ht.2
      have h1 : t ≤ max 0 x := ht.2
      have := h.1
      rcases le_max_iff.1 h1 with h2 | h2 <;> linarith
  have zr : ∀ x, b < x → (vol0 g).1 x = 0 := by
    intro x hx
    change ∫ t in (0 : ℝ)..x, g.1 t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 x), hg1, zero_add,
      intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => g0 t fun h => ?_)]
    · simp
    · have h1 : min 1 x ≤ t := ht.1
      have := h.2
      rcases min_le_iff.1 h1 with h2 | h2 <;> linarith
  have hts : tsupport (vol0 g).1 ⊆ Icc a b := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact hx (h.elim (zl x) (zr x))
  have hT : IsTest (vol0 g).1 := ⟨(vol0 g).2,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans hts),
    hts.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have key := h0 _ hT
  rw [show deriv (vol0 g).1 = g.1 from funext fun x => (vol0_deriv g x).deriv] at key
  have e : ∫ x in Icc (0 : ℝ) 1, g.1 x * f x =
      (∫ x in Icc (0 : ℝ) 1, ψ x * f x) - A * c := by
    rw [hc, ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub ((test_mem hψ).integrable_mul (Lp.memLp f))
      (((test_mem hρ).integrable_mul (Lp.memLp f)).const_mul A))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g]; ring
  rw [e] at key
  change _ - ∫ x in (0 : ℝ)..1, ψ x * c = 0
  rw [intervalIntegral.integral_mul_const]
  exact key

lemma sob_dense (k : ℕ) {f : L2I} (hf : f ∈ Sob k) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : V, nS k (f - cl v) < ε := by
  induction k generalizing f ε with
  | zero =>
    obtain ⟨v, hv⟩ := cl_dense.exists_dist_lt f (Real.sqrt_pos.2 hε)
    refine ⟨v, ?_⟩
    rw [dist_eq_norm] at hv
    have := Real.lt_sqrt (norm_nonneg _) |>.1 hv
    simpa [nS] using this
  | succ k ih =>
    have hw := sob_iff.1 hf
    have h1 : wD f ∈ Sob k := sob_iff.2 fun j hj => by
      have := hw (j + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
    obtain ⟨v', hv'⟩ := ih h1 (half_pos hε)
    have h2 : IsWeakDeriv (f - Vo (wD f)) 0 := by
      have a1 := hw 0 (by omega)
      have a2 := weak_add a1 (weak_smul (-1) (Vo_weak (wD f)))
      simpa [sub_eq_add_neg] using a2
    obtain ⟨c, hc⟩ := weak_zero h2
    refine ⟨cst c + vol0 v', ?_⟩
    have e1 : f - cl (cst c + vol0 v') = Vo (wD f - cl v') := by
      rw [map_add, map_sub, Vo_cl, ← hc]; abel
    have e2 : wD (f - cl (cst c + vol0 v')) = wD f - cl v' := by
      rw [e1]; exact wD_eq (Vo_weak _)
    unfold nS
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [e2, e1]
    have h3 : ‖Vo (wD f - cl v')‖ ^ 2 ≤ nS k (wD f - cl v') :=
      (pow_le_pow_left₀ (norm_nonneg _) (Vo_norm _) 2).trans (nS_ge k _)
    have h4 : ∑ j ∈ Finset.range (k + 1), ‖wD^[j] (wD f - cl v')‖ ^ 2 < ε / 2 := hv'
    linarith

/-! ### Part H: the inner products on the Sobolev spaces -/

/-- the coordinates extend to `L²`, and describe every Sobolev norm up to constants -/
lemma coords : ∃ (c : ℕ → L2I →L[ℝ] ℝ) (e : ℕ → V),
    (∀ i j, c j (cl (e i)) = if j = i then 1 else 0) ∧
    (∀ k, ∃ C : ℝ, 0 < C ∧ ∀ f ∈ Sob k, Summable (fun i => (wn i ^ k * c i f) ^ 2) ∧
      ∑' i, (wn i ^ k * c i f) ^ 2 ≤ C * nS k f) ∧
    ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ f ∈ Sob k, nS k f ≤ C * ∑' i, (wn i ^ k * c i f) ^ 2 := by
  obtain ⟨T, U, hT, hU, hTU, hUT⟩ := iso
  -- bounds for smooth functions, in real numbers
  have up : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ (v : V) (s : Finset ℕ),
      ∑ i ∈ s, (wn i ^ k * (T v).1 i) ^ 2 ≤ A * nS k (cl v) := by
    intro k
    obtain ⟨C, hC⟩ := hT k
    refine ⟨C, C.2, fun v s => ?_⟩
    have h1 : ENNReal.ofReal (∑ i ∈ s, (wn i ^ k * (T v).1 i) ^ 2) ≤ qS k (T v) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact ENNReal.sum_le_tsum s
    have h2 := h1.trans (hC v)
    rw [← nS_cl, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.2 (nS_nonneg _ _))).1 h2
  have low : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ v : V,
      nS k (cl v) ≤ B * ∑' i, (wn i ^ k * (T v).1 i) ^ 2 := by
    intro k
    obtain ⟨C, hC⟩ := hU k
    refine ⟨2 * C, by positivity, fun v => ?_⟩
    have h1 : qV k v ≤ ENNReal.ofReal 2 * (C * qS k (T v)) := by
      rw [show ENNReal.ofReal 2 = 2 by simp]
      have h := qV_sub k (U (T v)) (U (T v) - v)
      rw [hUT, add_zero, sub_sub_cancel] at h
      exact h.trans (by gcongr; exact hC _)
    obtain ⟨A, hA, hA'⟩ := up k
    have hs : Summable fun i => (wn i ^ k * (T v).1 i) ^ 2 :=
      summable_of_sum_le (fun _ => sq_nonneg _) (hA' v)
    have h2 : qS k (T v) = ENNReal.ofReal (∑' i, (wn i ^ k * (T v).1 i) ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs).symm
    rw [h2, ← nS_cl, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul (by norm_num)] at h1
    have h0 : 0 ≤ ∑' i, (wn i ^ k * (T v).1 i) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (mul_nonneg C.2 h0))).1 h1
    exact this.trans (le_of_eq (mul_assoc _ _ _).symm)
  -- the coordinate functionals
  let co : ℕ → V →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun v => (T v).1 i
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun a v => by rw [map_smul]; rfl }
  have hco : ∀ i, ∃ C : ℝ, ∀ v, ‖co i v‖ ≤ C * ‖cl v‖ := by
    intro i
    obtain ⟨A, hA, hA'⟩ := up 0
    refine ⟨Real.sqrt A, fun v => ?_⟩
    have h := hA' v {i}
    have e : nS 0 (cl v) = ‖cl v‖ ^ 2 := by simp [nS]
    rw [Finset.sum_singleton, pow_zero, one_mul, e] at h
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hA]
    exact h
  let c : ℕ → L2I →L[ℝ] ℝ := fun i => (co i).extendOfNorm cl
  have hc : ∀ i v, c i (cl v) = (T v).1 i := fun i v =>
    LinearMap.extendOfNorm_eq cl_dense (hco i) v
  have sqadd : ∀ (k : ℕ) (s : Finset ℕ) (f g : L2I), ∑ i ∈ s, (wn i ^ k * c i f) ^ 2 ≤
      2 * (∑ i ∈ s, (wn i ^ k * c i g) ^ 2 + ∑ i ∈ s, (wn i ^ k * c i (f - g)) ^ 2) := by
    intro k s f g
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_sub]
    nlinarith [sq_nonneg (wn i ^ k * c i g - (wn i ^ k * (c i f - c i g)))]
  -- the upper bound on the whole Sobolev space
  have UP : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ f ∈ Sob k, ∀ s : Finset ℕ,
      ∑ i ∈ s, (wn i ^ k * c i f) ^ 2 ≤ C * nS k f := by
    intro k
    obtain ⟨A, hA, hA'⟩ := up k
    refine ⟨4 * A + 1, by positivity, fun f hf s => ?_⟩
    have main : ∀ δ > 0, ∑ i ∈ s, (wn i ^ k * c i f) ^ 2 ≤
        4 * A * nS k f + (4 * A + 2 * ∑ i ∈ s, (wn i ^ k * ‖c i‖) ^ 2) * δ := by
      intro δ hδ
      obtain ⟨v, hv⟩ := sob_dense k hf hδ
      have h1 := sqadd k s f (cl v)
      have h2 := hA' v s
      simp_rw [← hc] at h2
      have h3 : nS k (cl v) ≤ 2 * (nS k f + δ) := by
        have := nS_sub (cl_sob k v) hf
        rw [nS_symm (cl_sob k v) hf] at this
        linarith
      have h4 : ∑ i ∈ s, (wn i ^ k * c i (f - cl v)) ^ 2 ≤
          (∑ i ∈ s, (wn i ^ k * ‖c i‖) ^ 2) * δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have h5 : (c i (f - cl v)) ^ 2 ≤ ‖c i‖ ^ 2 * δ := by
          have h6 := (c i).le_opNorm (f - cl v)
          have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
          rw [Real.norm_eq_abs, sq_abs, mul_pow] at h7
          exact h7.trans (mul_le_mul_of_nonneg_left ((nS_ge k _).trans hv.le) (sq_nonneg _))
        rw [mul_pow, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      have h8 := mul_le_mul_of_nonneg_left h3 hA
      linarith
    set K := 4 * A + 2 * ∑ i ∈ s, (wn i ^ k * ‖c i‖) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    have h9 : ∑ i ∈ s, (wn i ^ k * c i f) ^ 2 ≤ 4 * A * nS k f := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      refine (main (ε / (K + 1)) (by positivity)).trans ?_
      have : K * (ε / (K + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    nlinarith [nS_nonneg k f]
  have SM : ∀ k, ∀ f ∈ Sob k, Summable fun i => (wn i ^ k * c i f) ^ 2 := by
    intro k f hf
    obtain ⟨C, _, hC⟩ := UP k
    exact summable_of_sum_le (fun _ => sq_nonneg _) (hC f hf)
  refine ⟨c, fun i => U ⟨Pi.single i 1, fun k => ?_⟩, fun i j => ?_, fun k => ?_, fun k => ?_⟩
  · unfold Q
    rw [tsum_eq_single i]
    · simp
    · intro j hj; simp [hj]
  · rw [hc, hTU]
    change (Pi.single i (1 : ℝ) : ℕ → ℝ) j = _
    rw [Pi.single_apply]
  · obtain ⟨C, hC0, hC⟩ := UP k
    exact ⟨C, hC0, fun f hf => ⟨SM k f hf, (SM k f hf).tsum_le_of_sum_le (hC f hf)⟩⟩
  · obtain ⟨B, hB, hB'⟩ := low k
    obtain ⟨A, hA, hA'⟩ := UP k
    refine ⟨4 * B + 1, by positivity, fun f hf => ?_⟩
    have h0 : 0 ≤ ∑' i, (wn i ^ k * c i f) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have main : ∀ δ > 0, nS k f ≤ 4 * B * (∑' i, (wn i ^ k * c i f) ^ 2) +
        (4 * B * A + 2) * δ := by
      intro δ hδ
      obtain ⟨v, hv⟩ := sob_dense k hf hδ
      have h1 := nS_sub hf (cl_sob k v)
      have h2 := hB' v
      simp_rw [← hc] at h2
      have hm : cl v - f ∈ Sob k := (Sob k).sub_mem (cl_sob k v) hf
      have h3 : ∑' i, (wn i ^ k * c i (cl v)) ^ 2 ≤
          2 * (∑' i, (wn i ^ k * c i f) ^ 2 + A * δ) := by
        refine (SM k _ (cl_sob k v)).tsum_le_of_sum_le fun s => ?_
        refine (sqadd k s (cl v) f).trans ?_
        have h4 := (SM k f hf).sum_le_tsum s fun _ _ => sq_nonneg _
        have h5 := hA' _ hm s
        rw [nS_symm (cl_sob k v) hf] at h5
        have h6 := mul_le_mul_of_nonneg_left hv.le hA.le
        linarith
      have h7 := mul_le_mul_of_nonneg_left h3 hB
      linarith
    have h9 : nS k f ≤ 4 * B * (∑' i, (wn i ^ k * c i f) ^ 2) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      refine (main (ε / (4 * B * A + 2)) (by positivity)).trans ?_
      rw [mul_div_cancel₀ _ (by positivity)]
    linarith

/-- the positive answer -/
lemma positive : ∃ u : ℕ → L2I, IsSmoothSeq u ∧ (∀ i, u i ≠ 0) ∧ IsComplete u ∧
      ∀ k : ℕ, ∃ hu : ∀ i, u i ∈ Sob k, ∃ B : Sob k →ₗ[ℝ] Sob k →ₗ[ℝ] ℝ,
        IsInner k B ∧ InducesUsualTopology k B ∧
        ∀ i j, i ≠ j → B ⟨u i, hu i⟩ ⟨u j, hu j⟩ = 0 := by
  obtain ⟨c, e, hce, hup, hlow⟩ := coords
  refine ⟨fun i => cl (e i), fun i => ⟨(e i).1, (e i).2, cl_ae _⟩, fun i h => ?_,
    fun k f hf ε hε => ?_, fun k => ⟨fun i => cl_sob k _, ?_⟩⟩
  · have := hce i i
    change cl (e i) = 0 at h
    rw [h, map_zero, if_pos rfl] at this
    exact zero_ne_one this
  · obtain ⟨C, hC0, hC⟩ := hlow k
    have hs := (hup k).choose_spec.2 f hf |>.1
    have ht : Tendsto (fun s : Finset ℕ => ∑' i : {i // i ∉ s}, (wn i ^ k * c i f) ^ 2) atTop
        (𝓝 0) := tendsto_tsum_compl_atTop_zero fun i => (wn i ^ k * c i f) ^ 2
    obtain ⟨s, hs'⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε ^ 2 / C by positivity))).exists
    refine ⟨Finsupp.onFinset s (fun i => if i ∈ s then c i f else 0) (fun i h => by
      by_contra h'; exact h (if_neg h')), ?_⟩
    rw [Finsupp.onFinset_sum _ (fun i => by rw [zero_smul])]
    set g : L2I := ∑ i ∈ s, (if i ∈ s then c i f else 0) • cl (e i) with hg
    have hgS : g ∈ Sob k := (Sob k).sum_mem fun i _ => (Sob k).smul_mem _ (cl_sob k _)
    have hcg : ∀ j, c j (f - g) = if j ∈ s then 0 else c j f := by
      intro j
      rw [map_sub, hg, map_sum]
      simp_rw [map_smul, hce, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hj : j ∈ s <;> simp [hj]
    have h1 := hC _ ((Sob k).sub_mem hf hgS)
    have h2 : ∑' i, (wn i ^ k * c i (f - g)) ^ 2 =
        ∑' i : {i // i ∉ s}, (wn i ^ k * c i f) ^ 2 := by
      rw [show (∑' i : {i // i ∉ s}, (wn i ^ k * c i f) ^ 2) =
        ∑' i : ({i | i ∉ s} : Set ℕ), (wn i ^ k * c i f) ^ 2 from rfl,
        tsum_subtype ({i | i ∉ s} : Set ℕ) fun i => (wn i ^ k * c i f) ^ 2]
      refine tsum_congr fun j => ?_
      rw [hcg]
      by_cases hj : j ∈ s <;> simp [hj, indicator]
    rw [h2] at h1
    rw [sobNorm, nS_eq, Real.sqrt_lt' hε]
    calc _ ≤ _ := h1
      _ < C * (ε ^ 2 / C) := by gcongr
      _ = _ := by field_simp
  · obtain ⟨C, hC0, hC⟩ := hup k
    obtain ⟨C', hC0', hC'⟩ := hlow k
    have hs : ∀ f g : Sob k, Summable fun i => (wn i ^ k * c i f.1) * (wn i ^ k * c i g.1) := by
      intro f g
      refine Summable.of_norm_bounded ((hC _ f.2).1.add (hC _ g.2).1) fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (wn i ^ k * c i f.1 + wn i ^ k * c i g.1),
        sq_nonneg (wn i ^ k * c i f.1 - wn i ^ k * c i g.1),
        sq_nonneg (wn i ^ k * c i f.1), sq_nonneg (wn i ^ k * c i g.1)]
    let B : Sob k →ₗ[ℝ] Sob k →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun f g => ∑' i, (wn i ^ k * c i f.1) * (wn i ^ k * c i g.1))
      (fun f f' g => by
        rw [← (hs f g).tsum_add (hs f' g)]
        refine tsum_congr fun i => ?_
        rw [Submodule.coe_add, map_add]; ring)
      (fun a f g => by
        rw [smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [Submodule.coe_smul, map_smul, smul_eq_mul]; ring)
      (fun f g g' => by
        rw [← (hs f g).tsum_add (hs f g')]
        refine tsum_congr fun i => ?_
        rw [Submodule.coe_add, map_add]; ring)
      (fun a f g => by
        rw [smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [Submodule.coe_smul, map_smul, smul_eq_mul]; ring)
    have hB : ∀ f g, B f g = ∑' i, (wn i ^ k * c i f.1) * (wn i ^ k * c i g.1) := fun _ _ => rfl
    have hBB : ∀ f, B f f = ∑' i, (wn i ^ k * c i f.1) ^ 2 := fun f => by
      rw [hB]; simp_rw [sq]
    refine ⟨B, ⟨fun f g => ?_, fun f hf => ?_⟩, ⟨(Real.sqrt C')⁻¹, Real.sqrt C, by positivity,
      by positivity, fun f => ⟨?_, ?_⟩⟩, fun i j hij => ?_⟩
    · rw [hB, hB]; exact tsum_congr fun i => mul_comm _ _
    · have h1 := hC' _ f.2
      rw [← hBB] at h1
      have h2 : 0 < ‖f.1‖ ^ 2 := by
        have : f.1 ≠ 0 := fun h => hf (Subtype.ext h)
        positivity
      have h3 := h2.trans_le ((nS_ge k _).trans h1)
      exact pos_of_mul_pos_right h3 hC0'.le
    · have h1 := Real.sqrt_le_sqrt (hC' _ f.2)
      rw [← hBB, Real.sqrt_mul hC0'.le] at h1
      rw [sobNorm, nS_eq, inv_mul_le_iff₀ (by positivity)]
      exact h1
    · have h1 := Real.sqrt_le_sqrt (hC _ f.2).2
      rw [← hBB, Real.sqrt_mul hC0.le] at h1
      rw [sobNorm, nS_eq]
      exact h1
    · rw [hB]
      convert tsum_zero with n
      simp only [hce]
      by_cases h : n = i
      · subst h; simp [hij]
      · simp [h]

/-! ### Part I: the standard inner products have no such sequence -/

lemma zero_of_int {h p : ℝ → ℝ} (hh : Continuous h) (hp : Continuous p)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ p x) (h1 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x)
    (hi : ∫ x in (0 : ℝ)..1, h x * (h x * p x) = 0) : ∀ x ∈ Icc (0 : ℝ) 1, h x = 0 := by
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, h x = 0 := by
    intro x hx
    by_contra hne
    have : 0 < ∫ x in (0 : ℝ)..1, h x * (h x * p x) := by
      refine intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun y hy => ?_)
        ⟨x, Ioo_subset_Icc_self hx, ?_⟩
      · rw [← mul_assoc]
        exact mul_nonneg (mul_self_nonneg _) (h0 y (Ioc_subset_Icc_self hy))
      · rw [← mul_assoc]
        exact mul_pos (mul_self_pos.2 hne) (h1 x hx)
    exact this.ne' hi
  have hc : EqOn h (fun _ => 0) (closure (Ioo (0 : ℝ) 1)) :=
    EqOn.closure (fun x hx => key x hx) hh continuous_const
  rw [closure_Ioo (by norm_num)] at hc
  exact fun x hx => hc hx

lemma ode {f : ℝ → ℝ} (hf : Sm f) {l m : ℝ} (hl : 0 ≤ l)
    (A1 : ∀ g, Sm g → ∫ x in (0 : ℝ)..1, deriv f x * deriv g x
      = l * ∫ x in (0 : ℝ)..1, f x * g x)
    (A2 : ∀ g, Sm g → ∫ x in (0 : ℝ)..1, deriv (deriv f) x * deriv (deriv g) x
      = m * ∫ x in (0 : ℝ)..1, f x * g x)
    (hne : 0 < ∫ x in (0 : ℝ)..1, f x * f x) : l = 0 := by
  have hf1 := hf.deriv
  have hf2 := hf1.deriv
  have cf := hf.cont
  have cf1 := hf1.cont
  have cf2 := hf2.cont
  have ii : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 1 := fun h =>
    h.intervalIntegrable _ _
  -- the first relation, integrated by parts
  have B1 : ∀ g, Sm g → ∫ x in (0 : ℝ)..1, (deriv (deriv f) x + l * f x) * g x
      = deriv f 1 * g 1 - deriv f 0 * g 0 := by
    intro g hg
    have cg := hg.cont
    have h1 := parts hf1 hg
    have h2 := A1 g hg
    have h3 : ∫ x in (0 : ℝ)..1, (deriv (deriv f) x + l * f x) * g x =
        (∫ x in (0 : ℝ)..1, deriv (deriv f) x * g x) + l * ∫ x in (0 : ℝ)..1, f x * g x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (ii (by fun_prop)) (ii (by fun_prop))]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [h3, h1]; linarith
  have hq : ∀ x ∈ Icc (0 : ℝ) 1, deriv (deriv f) x + l * f x = 0 := by
    refine zero_of_int (p := fun x => x * (1 - x)) (by fun_prop) (by fun_prop)
      (fun x hx => mul_nonneg hx.1 (by linarith [hx.2]))
      (fun x hx => mul_pos hx.1 (by linarith [hx.2])) ?_
    have hs : Sm fun x => (deriv (deriv f) x + l * f x) * (x * (1 - x)) :=
      (hf2.add (hf.cmul l)).mul (show ContDiff ℝ ∞ _ by fun_prop)
    rw [B1 _ hs]; simp
  -- the second relation, integrated by parts
  have B2 : ∀ g, Sm g → (l ^ 2 - m) * ∫ x in (0 : ℝ)..1, f x * g x
      = l * (f 1 * deriv g 1 - f 0 * deriv g 0) := by
    intro g hg
    have h1 := parts hf hg.deriv
    have h2 := A1 g hg
    have h3 := A2 g hg
    have h4 : ∫ x in (0 : ℝ)..1, deriv (deriv f) x * deriv (deriv g) x =
        -l * ∫ x in (0 : ℝ)..1, f x * deriv (deriv g) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      have := hq x hx
      have e : deriv (deriv f) x = -l * f x := by linarith
      simp only [e]; ring
    have h5 : ∫ x in (0 : ℝ)..1, f x * deriv (deriv g) x =
        f 1 * deriv g 1 - f 0 * deriv g 0 - l * ∫ x in (0 : ℝ)..1, f x * g x := by linarith
    rw [h4, h5] at h3
    linarith
  have hlm : l ^ 2 - m = 0 := by
    by_contra h
    have hs : Sm fun x => x ^ 2 * (1 - x) ^ 2 := show ContDiff ℝ ∞ _ by fun_prop
    have hb := B2 _ (hf.mul hs)
    have hd : ∀ x : ℝ, deriv (fun x => f x * (x ^ 2 * (1 - x) ^ 2)) x =
        deriv f x * (x ^ 2 * (1 - x) ^ 2) + f x * (2 * x * (1 - x) ^ 2 - x ^ 2 * (2 * (1 - x))) := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x) ^ 2)
          (2 * x * (1 - x) ^ 2 - x ^ 2 * (2 * (1 - x))) x := by
        have a1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have a2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-(2 * (1 - x))) x := by
          have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
          exact (h0.fun_pow 2).congr_deriv (by push_cast; ring)
        exact (a1.mul a2).congr_deriv (by ring)
      exact ((hf.diff x).hasDerivAt.mul h1).deriv
    rw [hd, hd] at hb
    have h0 : ∫ x in (0 : ℝ)..1, f x * (f x * (x ^ 2 * (1 - x) ^ 2)) = 0 := by
      refine (mul_eq_zero.1 (hb.trans ?_)).resolve_left h
      ring
    have hz := zero_of_int (p := fun x => x ^ 2 * (1 - x) ^ 2) cf (by fun_prop)
      (fun x _ => by positivity)
      (fun x hx => by have := hx.1; have : 0 < 1 - x := by linarith [hx.2]
                      positivity) h0
    refine hne.ne' ?_
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => ?_)]
    · simp
    · rw [uIcc_of_le zero_le_one] at hx
      simp only [hz x hx, zero_mul]
  -- the boundary values at `1`
  have b1 : deriv f 1 = 0 := by
    have hs : Sm fun x => x := show ContDiff ℝ ∞ _ by fun_prop
    have h := B1 _ hs
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => ?_)] at h
    · simpa using h.symm
    · rw [uIcc_of_le zero_le_one] at hx
      simp only [hq x hx, zero_mul]
  have b2 : l * f 1 = 0 := by
    have hs : Sm fun x => x ^ 2 := show ContDiff ℝ ∞ _ by fun_prop
    have h := B2 _ hs
    have hd : ∀ x : ℝ, deriv (fun x : ℝ => x ^ 2) x = 2 * x := fun x => by simp
    rw [hlm, hd, hd] at h
    linarith
  -- the energy vanishes
  set W : ℝ → ℝ := fun x => deriv f x * deriv f x + l * (f x * f x) with hW
  have hWs : Sm W := (hf1.mul hf1).add ((hf.mul hf).cmul l)
  have hWd : ∀ x ∈ Icc (0 : ℝ) 1, deriv W x = 0 := by
    intro x hx
    have h1 := (hf1.diff x).hasDerivAt
    have h2 := (hf.diff x).hasDerivAt
    have h3 := (h1.mul h1).add ((h2.mul h2).const_mul l)
    have h4 : deriv W x = _ := h3.deriv
    rw [h4]
    have := hq x hx
    linear_combination (2 * deriv f x) * this
  have hs : Sm fun x => x := show ContDiff ℝ ∞ _ by fun_prop
  have h := parts hs hWs
  have e1 : ∫ x in (0 : ℝ)..1, x * deriv W x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => ?_)]
    · simp
    · rw [uIcc_of_le zero_le_one] at hx
      simp only [hWd x hx, mul_zero]
  have e2 : W 1 = 0 := by
    simp only [hW, b1]; rw [← mul_assoc, b2]; ring
  have e3 : ∀ x : ℝ, deriv (fun x : ℝ => x) x = 1 := fun x => by simp
  simp only [e1, e2, e3, one_mul, zero_mul, sub_zero] at h
  have h5 : l * ∫ x in (0 : ℝ)..1, f x * f x ≤ ∫ x in (0 : ℝ)..1, W x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop)) (ii hWs.cont)
      fun x _ => ?_
    simp only [hW]
    linarith [mul_self_nonneg (deriv f x)]
  rw [h] at h5
  have h6 : l * ∫ x in (0 : ℝ)..1, f x * f x = 0 := le_antisymm (by simpa using h5)
    (mul_nonneg hl hne.le)
  exact (mul_eq_zero.1 h6).resolve_right hne.ne'

lemma negative : ¬ ∃ u : ℕ → L2I, IsSmoothSeq u ∧ IsComplete u ∧
      ∀ k : ℕ, ∀ i j, i ≠ j → stdInner k (u i) (u j) = 0 := by
  rintro ⟨u, hu, hcomp, horth⟩
  have hv : ∀ i, ∃ v : V, u i = cl v := by
    intro i
    obtain ⟨φ, h1, h2⟩ := hu i
    exact ⟨⟨φ, h1⟩, Lp.ext (h2.trans (cl_ae ⟨φ, h1⟩).symm)⟩
  choose v hv using hv
  have hS : ∀ k i, u i ∈ Sob k := fun k i => by rw [hv]; exact cl_sob k _
  -- orthogonality at each single order
  have hj : ∀ j i m, i ≠ m → inner ℝ (wD^[j] (u i)) (wD^[j] (u m)) = 0 := by
    intro j i m h
    have h1 := horth j i m h
    unfold stdInner at h1
    rw [Finset.sum_range_succ] at h1
    rcases j with _ | j
    · simpa using h1
    · have h2 := horth j i m h
      unfold stdInner at h2
      rw [h2, zero_add] at h1
      exact h1
  -- by completeness the order `j` form is a multiple of the order `0` form
  have rel : ∀ (j i : ℕ) (l : ℝ), ‖wD^[j] (u i)‖ ^ 2 = l * ‖u i‖ ^ 2 → ∀ g : V,
      inner ℝ (wD^[j] (u i)) (wD^[j] (cl g)) = l * inner ℝ (u i) (cl g) := by
    intro j i l hl g
    let W : Submodule ℝ L2I :=
      { carrier := {h | h ∈ Sob j ∧ inner ℝ (wD^[j] (u i)) (wD^[j] h) = l * inner ℝ (u i) h}
        zero_mem' := ⟨(Sob j).zero_mem, by
          have := wD_smul (k := j) 0 (Sob j).zero_mem le_rfl
          rw [zero_smul, zero_smul] at this
          rw [this]; simp⟩
        add_mem' := fun {a b} ha hb => ⟨(Sob j).add_mem ha.1 hb.1, by
          rw [wD_add ha.1 hb.1 le_rfl, inner_add_right, inner_add_right, ha.2, hb.2]; ring⟩
        smul_mem' := fun c a ha => ⟨(Sob j).smul_mem c ha.1, by
          rw [wD_smul c ha.1 le_rfl, real_inner_smul_right, real_inner_smul_right, ha.2]; ring⟩ }
    have hW : ∀ m, u m ∈ W := by
      intro m
      refine ⟨hS j m, ?_⟩
      by_cases h : i = m
      · subst h
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hl]
      · rw [hj j i m h, show inner ℝ (u i) (u m) = 0 from hj 0 i m h, mul_zero]
    set K := ‖wD^[j] (u i)‖ + |l| * ‖u i‖ with hK
    have hK0 : 0 ≤ K := by positivity
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨c, hc⟩ := hcomp j (cl g) (cl_sob j g) (ε / (K + 1)) (by positivity)
    set s := c.sum fun i a => a • u i with hs
    have hsW : s ∈ W := W.sum_mem fun m _ => W.smul_mem _ (hW m)
    have e : inner ℝ (wD^[j] (u i)) (wD^[j] (cl g)) - l * inner ℝ (u i) (cl g) =
        inner ℝ (wD^[j] (u i)) (wD^[j] (cl g - s)) - l * inner ℝ (u i) (cl g - s) := by
      rw [wD_sub (cl_sob j g) hsW.1 le_rfl, inner_sub_right, inner_sub_right, hsW.2]; ring
    have n1 : ‖wD^[j] (cl g - s)‖ ≤ ε / (K + 1) := by
      refine le_trans ?_ hc.le
      rw [sobNorm, nS_eq]
      refine Real.le_sqrt_of_sq_le ?_
      have h := Finset.single_le_sum (s := Finset.range (j + 1)) (a := j)
        (f := fun n => ‖wD^[n] (cl g - s)‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self j))
      exact h
    have n0 : ‖cl g - s‖ ≤ ε / (K + 1) := by
      refine le_trans ?_ hc.le
      rw [sobNorm, nS_eq]
      exact Real.le_sqrt_of_sq_le (nS_ge j _)
    rw [e, zero_add]
    calc _ ≤ |inner ℝ (wD^[j] (u i)) (wD^[j] (cl g - s))| + |l * inner ℝ (u i) (cl g - s)| :=
          abs_sub _ _
      _ ≤ ‖wD^[j] (u i)‖ * (ε / (K + 1)) + |l| * (‖u i‖ * (ε / (K + 1))) := by
          rw [abs_mul]
          refine add_le_add ((abs_real_inner_le_norm _ _).trans (by gcongr))
            (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (by gcongr))
              (abs_nonneg _))
      _ = K * (ε / (K + 1)) := by rw [hK]; ring
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  -- so every member is constant
  have hz : ∀ i, wD (u i) = 0 := by
    intro i
    by_cases h0 : u i = 0
    · rw [h0]
      have := wD_smul (k := 1) (j := 1) 0 (Sob 1).zero_mem le_rfl
      rw [zero_smul, zero_smul] at this
      exact this
    · have hp : 0 < ‖u i‖ ^ 2 := by positivity
      set l := ‖wD^[1] (u i)‖ ^ 2 / ‖u i‖ ^ 2 with hl
      set m := ‖wD^[2] (u i)‖ ^ 2 / ‖u i‖ ^ 2 with hm
      have r1 := rel 1 i l (by rw [hl]; field_simp)
      have r2 := rel 2 i m (by rw [hm]; field_simp)
      have hl0 : l = 0 := by
        refine ode (f := (v i).1) (v i).2 (m := m) (by positivity) (fun g hg => ?_)
          (fun g hg => ?_) ?_
        · have := r1 ⟨g, hg⟩
          rwa [hv, wD_cl, wD_cl, cl_inner, cl_inner] at this
        · have := r2 ⟨g, hg⟩
          rwa [hv, wD_cl, wD_cl, cl_inner, cl_inner] at this
        · rw [← cl_inner, ← hv, real_inner_self_eq_norm_sq]; exact hp
      have h1 : ‖wD^[1] (u i)‖ ^ 2 = 0 := by
        rw [hl, div_eq_zero_iff] at hl0
        exact hl0.resolve_right hp.ne'
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  -- but `x` is not a limit of constants in the first Sobolev norm
  let X : V := ⟨fun x => x, show ContDiff ℝ ∞ _ by fun_prop⟩
  obtain ⟨c, hc⟩ := hcomp 1 (cl X) (cl_sob 1 X) 1 one_pos
  set s := c.sum fun i a => a • u i with hs
  let W : Submodule ℝ L2I :=
    { carrier := {h | h ∈ Sob 1 ∧ wD^[1] h = 0}
      zero_mem' := ⟨(Sob 1).zero_mem, by
        have := wD_smul (k := 1) 0 (Sob 1).zero_mem le_rfl
        rwa [zero_smul, zero_smul] at this⟩
      add_mem' := fun {a b} ha hb => ⟨(Sob 1).add_mem ha.1 hb.1, by
        rw [wD_add ha.1 hb.1 le_rfl, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c a ha => ⟨(Sob 1).smul_mem c ha.1, by
        rw [wD_smul c ha.1 le_rfl, ha.2, smul_zero]⟩ }
  have hsW : s ∈ W := W.sum_mem fun m _ => W.smul_mem _ ⟨hS 1 m, hz m⟩
  have h1 : ‖wD^[1] (cl X - s)‖ ^ 2 = 1 := by
    rw [wD_sub (cl_sob 1 X) hsW.1 le_rfl, hsW.2, sub_zero, wD_cl, ← real_inner_self_eq_norm_sq,
      cl_inner]
    simp only [Function.iterate_one]
    have : ∀ x, (D X).1 x = 1 := fun x => by
      change deriv (fun x : ℝ => x) x = 1
      simp
    simp [this]
  have h2 : (1 : ℝ) ≤ sobNorm 1 (cl X - s) := by
    rw [sobNorm, nS_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.single_le_sum (s := Finset.range (1 + 1)) (a := 1)
      (f := fun n => ‖wD^[n] (cl X - s)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self 1))
    rw [one_pow]
    exact h1.symm.le.trans h
  exact absurd hc (not_lt.2 h2)

end MO200670

/-- The corrected edition: a common sequence exists for suitable inner products, and none exists
for the standard ones. -/
theorem OMA.solution : type_of% @OMA.S_mo_200670_c2.main :=
  ⟨MO200670.positive, MO200670.negative⟩
