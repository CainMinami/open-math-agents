import OMAStatements.S_mse_5091826_c2

open MeasureTheory Finset Real Filter Topology
open Set (Ioc Icc Ioo)
open OMA.S_mse_5091826_c2

noncomputable section
namespace AbelApprox

local instance : IsFiniteMeasure μ := by unfold μ; infer_instance

def D := Ioc (0 : ℝ) 1

lemma onD : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem measurableSet_Ioc

lemma onSq : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ D ∧ p.2 ∈ D :=
  (Measure.quasiMeasurePreserving_fst.ae onD).and
    (Measure.quasiMeasurePreserving_snd.ae onD)

def cell (n i : ℕ) := Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
def idx (n : ℕ) (x : ℝ) := ⌈x * n⌉₊ - 1
def step (n : ℕ) (a : ℕ → ℝ) (x : ℝ) := a (idx n x)
def avg (n : ℕ) (f : ℝ → ℝ) (i : ℕ) := (n : ℝ) * ∫ x in cell n i, f x

variable {n : ℕ} {f g : ℝ → ℝ}

lemma measIdx (n : ℕ) : Measurable (idx n) :=
  ((measurable_id.mul measurable_const).nat_ceil).sub measurable_const

lemma idx_eq (hn : 0 < n) {i : ℕ} {x : ℝ} (hx : x ∈ cell n i) : idx n x = i := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ⌈x * n⌉₊ = i + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨(div_lt_iff₀ h).mp hx.1, (le_div_iff₀ h).mp hx.2⟩
  simp [idx, he]

lemma idx_spec (hn : 0 < n) {x : ℝ} (hx : x ∈ D) :
    idx n x < n ∧ x ∈ cell n (idx n x) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Nat.ceil_pos.mpr (mul_pos hx.1 h)
  have hl : ⌈x * n⌉₊ ≤ n := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hx.2 h.le)
  have he := (Nat.ceil_eq_iff hp.ne').mp (rfl : ⌈x * n⌉₊ = ⌈x * n⌉₊)
  refine ⟨by unfold idx; omega, (div_lt_iff₀ h).mpr he.1, (le_div_iff₀ h).mpr ?_⟩
  rw [← Nat.cast_add_one, show idx n x + 1 = ⌈x * n⌉₊ by unfold idx; omega]
  exact he.2

lemma subsetD (hn : 0 < n) {i : ℕ} (hi : i ∈ range n) : cell n i ⊆ D := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  intro x hx
  refine ⟨lt_of_le_of_lt (by positivity : 0 ≤ (i : ℝ) / n) hx.1, hx.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast (show i + 1 ≤ n from mem_range.mp hi)

lemma partitionD (hn : 0 < n) : D = ⋃ i ∈ range n, cell n i := by
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun hx => ⟨_, mem_range.mpr (idx_spec hn hx).1, (idx_spec hn hx).2⟩,
    fun ⟨_, hi, hx⟩ => subsetD hn hi hx⟩

lemma parts (hn : 0 < n) (hf : ∀ i ∈ range n, IntegrableOn f (cell n i)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∑ i ∈ range n, ∫ x in cell n i, f x := by
  change IntegrableOn f D ∧ (∫ x in D, f x) = _
  rw [partitionD hn]
  refine ⟨integrableOn_finset_iUnion.mpr hf,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_ hf⟩
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij ((idx_eq hn hi).symm.trans (idx_eq hn hj))

lemma localInt (hn : 0 < n) (hf : Integrable f μ) (i : ℕ) (hi : i ∈ range n) :
    IntegrableOn f (cell n i) :=
  (show IntegrableOn f D volume from hf).mono_set (subsetD hn hi)

lemma cell_const (hn : 0 < n) (i : ℕ) (a : ℝ) :
    (∫ _ in cell n i, a) = a / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [setIntegral_const, cell, Real.volume_real_Ioc_of_le (by gcongr; linarith), smul_eq_mul]
  ring

lemma step_int (hn : 0 < n) (a : ℕ → ℝ) :
    Integrable (step n a) μ ∧ (∫ x, step n a x ∂μ) = (∑ i ∈ range n, a i) / n := by
  have h := parts (f := step n a) hn fun i _ =>
    (integrableOn_const (s := cell n i) (C := a i) (by unfold cell; simp)).congr_fun
      (fun x hx => by simp [step, idx_eq hn hx]) measurableSet_Ioc
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← cell_const hn i (a i)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp [step, idx_eq hn hx]

lemma step_sq (hn : 0 < n) (a : ℕ → ℝ) :
    MemLp (step n a) 2 μ ∧
    (∫ x, step n a x ^ 2 ∂μ) = (∑ i ∈ range n, (a i)^2) / n := by
  have h := step_int hn (fun i => (a i)^2)
  exact ⟨(memLp_two_iff_integrable_sq (step_int hn a).1.aestronglyMeasurable).mpr h.1, h.2⟩

lemma step_avg (hn : 0 < n) (a : ℕ → ℝ) : avg n (step n a) = a := by
  have h : (n : ℝ) ≠ 0 := by positivity
  funext i
  unfold avg
  rw [setIntegral_congr_fun (g := fun _ => a i) (s := cell n i) measurableSet_Ioc
    (fun x hx => by simp [step, idx_eq hn hx]), cell_const hn]
  field_simp

lemma avg_sq (hn : 0 < n) (hf : MemLp f 2 μ) :
    (∑ i ∈ range n, (avg n f i)^2) ≤ (n : ℝ) * ∫ x, (f x)^2 ∂μ := by
  have h : (0 : ℝ) < n := by positivity
  rw [(parts hn (localInt hn hf.integrable_sq)).2, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  let a := avg n f i
  have h1 := localInt hn (hf.integrable (by norm_num)) i hi
  have h2 := localInt hn hf.integrable_sq i hi
  have hc : IntegrableOn (fun _ => a^2) (cell n i) := integrableOn_const (by unfold cell; simp)
  have hm := integral_mono ((h1.const_mul (2*a)).sub hc) h2
    (show (fun x => 2*a * f x) - (fun _ => a^2) ≤ (fun x => (f x)^2) from
      fun x => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f x - a)])
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (h1.const_mul (2*a)) hc, integral_const_mul, cell_const hn] at hm
  have ht := mul_le_mul_of_nonneg_left hm h.le
  rw [mul_sub, mul_div_cancel₀ _ h.ne'] at ht
  change a^2 ≤ _
  have he : (n : ℝ) * (2 * a * ∫ x in cell n i, f x) = 2 * a * a := by
    unfold a avg
    ring
  rw [he] at ht
  linarith


/- 先分别计算原核的行积分和列积分。 -/
def weight (t : ℝ) := (√t)⁻¹

lemma weight_int {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    IntervalIntegrable weight volume a b ∧
    (∫ t in a..b, weight t) = 2 * √b := by
  have hz : Set.EqOn weight (fun _ => 0) (Ioc a 0) := by
    intro x hx
    simp [weight, Real.sqrt_eq_zero_of_nonpos hx.2]
  have ha' : IntervalIntegrable weight volume a 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
      ((integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun hz.symm measurableSet_Ioc)
  have hc : ContinuousOn (fun t => 2 * √t) (Icc 0 b) := by fun_prop
  have hd : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt (fun u => 2 * √u) (weight t) t := by
    intro t ht
    suffices weight t = 2 * (1 / (2 * √t)) by
      rw [this]
      exact (Real.hasDerivAt_sqrt ht.1.ne').const_mul (2 : ℝ)
    unfold weight
    have h : 0 < √t := Real.sqrt_pos.mpr ht.1
    field_simp
  have hb' : IntervalIntegrable weight volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => by unfold weight; positivity)
  refine ⟨ha'.trans hb', ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ha' hb',
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc hd hb',
    intervalIntegral.integral_of_le ha, setIntegral_congr_fun measurableSet_Ioc hz]
  simp

lemma kernel_row {x : ℝ} (hx : x ∈ D) :
    Integrable (kernel x) μ ∧ (∫ y, kernel x y ∂μ) = 2 * √x := by
  have h := weight_int (sub_nonpos.mpr hx.2) hx.1.le
  change IntegrableOn (fun y => weight (x-y)) (Ioc 0 1) ∧
    (∫ y in Ioc (0 : ℝ) 1, weight (x-y)) = _
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_zero, h.2]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (by simpa using h.1.symm.comp_sub_left x), rfl⟩

lemma kernel_col {y : ℝ} (hy : y ∈ D) :
    Integrable (fun x => kernel x y) μ ∧ (∫ x, kernel x y ∂μ) = 2 * √(1-y) := by
  have h := weight_int (sub_nonpos.mpr hy.1.le) (sub_nonneg.mpr hy.2)
  change IntegrableOn (fun x => weight (x-y)) (Ioc 0 1) ∧
    (∫ x in Ioc (0 : ℝ) 1, weight (x-y)) = _
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_right, h.2]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (by simpa using h.1.comp_sub_right y), rfl⟩

def approxK (n : ℕ) (x y : ℝ) := (n : ℝ) * entry n (idx n x) (idx n y)

lemma entry_pos (n i j : ℕ) : 0 ≤ entry n i j := by
  unfold entry primitive
  apply sub_nonneg.mpr
  have : i - (j + 1) ≤ i - j := by omega
  gcongr

lemma minorant (hn : 0 < n) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    approxK n x y ≤ kernel x y := by
  have h : (0 : ℝ) < n := by positivity
  have hi := (idx_spec hn hx).2
  have hj := (idx_spec hn hy).2
  unfold approxK
  generalize idx n x = i at hi ⊢
  generalize idx n y = j at hj ⊢
  by_cases hij : j < i
  · have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i from hij)
    have hp : 0 < x - y := sub_pos.mpr (hj.2.trans_lt
      ((div_le_div_of_nonneg_right hji h.le).trans_lt hi.1))
    let u := ((i : ℝ) - j + 2) / n
    let v := ((i : ℝ) - j + 1) / n
    have hv : x - y ≤ v := by
      calc
        _ ≤ ((i : ℝ) + 1) / n - (j : ℝ) / n := sub_le_sub hi.2 hj.1.le
        _ = v := by unfold v; ring
    have hu : v ≤ u := by unfold u v; gcongr; linarith
    have he : entry n i j = 2 * √u - 2 * √v := by
      unfold entry primitive u v
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add_one,
        show (i : ℝ) - (j + 1) + 2 = i - (j : ℝ) + 1 by ring]
    have hs : (n : ℝ) * entry n i j * (√u + √v) = 2 := by
      rw [he]
      calc
        _ = 2 * n * ((√u)^2 - (√v)^2) := by ring
        _ = 2 := by
          rw [Real.sq_sqrt ((hp.le.trans hv).trans hu), Real.sq_sqrt (hp.le.trans hv)]
          unfold u v
          field_simp
          ring
    have hb : 2 * √(x-y) ≤ √u + √v := by
      rw [two_mul]
      exact add_le_add (Real.sqrt_le_sqrt (hv.trans hu)) (Real.sqrt_le_sqrt hv)
    have ht := mul_le_mul_of_nonneg_left hb (mul_nonneg h.le (entry_pos n i j))
    unfold kernel
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hp)]
    nlinarith only [ht, hs]
  · rw [entry, Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega),
      sub_self, mul_zero]
    unfold kernel
    positivity


/- 下阶梯核的行、列积分都能用相邻差求和。 -/
lemma approx_row (hn : 0 < n) {x : ℝ} (hx : x ∈ D) :
    Integrable (approxK n x) μ ∧
    (∫ y, kernel x y ∂μ) - (∫ y, approxK n x y ∂μ) ≤ primitive n 0 := by
  have h : (0 : ℝ) < n := by positivity
  let i := idx n x
  have hi : i < n := (idx_spec hn hx).1
  have s := step_int hn (fun j => (n : ℝ) * entry n i j)
  refine ⟨s.1, ?_⟩
  rw [(kernel_row hx).2, show (∫ y, approxK n x y ∂μ) = _ from s.2,
    ← Finset.mul_sum, mul_div_cancel_left₀ _ h.ne']
  have ht : (∑ j ∈ range n, entry n i j) = primitive n i - primitive n 0 := by
    simpa only [entry, Nat.sub_zero, Nat.sub_eq_zero_of_le hi.le] using
      (sum_range_sub' (fun j => primitive n (i - j)) n)
  have hh : 2 * √x ≤ primitive n i := by
    unfold primitive
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    exact (idx_spec hn hx).2.2.trans (div_le_div_of_nonneg_right (by unfold i; linarith) h.le)
  rw [ht]
  linarith

lemma approx_col (hn : 0 < n) {y : ℝ} (hy : y ∈ D) :
    Integrable (fun x => approxK n x y) μ ∧
    (∫ x, kernel x y ∂μ) - (∫ x, approxK n x y ∂μ) ≤ primitive n 0 := by
  have h : (0 : ℝ) < n := by positivity
  let j := idx n y
  have hj : j < n := (idx_spec hn hy).1
  have s := step_int hn (fun i => (n : ℝ) * entry n i j)
  refine ⟨s.1, ?_⟩
  rw [(kernel_col hy).2, show (∫ x, approxK n x y ∂μ) = _ from s.2,
    ← Finset.mul_sum, mul_div_cancel_left₀ _ h.ne']
  have ht : (∑ i ∈ range n, entry n i j) = primitive n (n - (j+1)) - primitive n 0 := by
    simpa only [entry, Nat.succ_sub_succ_eq_sub, Nat.zero_sub] using
      (sum_range_sub (fun i => primitive n (i - (j+1))) n)
  have hh : 2 * √(1-y) ≤ primitive n (n - (j+1)) := by
    unfold primitive
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_sub (by omega), Nat.cast_add_one, le_div_iff₀ h]
    have ht : (j : ℝ) < y * n := (div_lt_iff₀ h).mp (idx_spec hn hy).2.1
    linarith
  rw [ht]
  linarith

def rows (K : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ D, Integrable (K x) μ ∧ (∫ y, K x y ∂μ) ≤ L

def remK (n : ℕ) (x y : ℝ) := kernel x y - approxK n x y

lemma rem_rows (hn : 0 < n) : rows (remK n) (primitive n 0) := by
  intro x hx
  have ha := kernel_row hx
  have hb := approx_row hn hx
  refine ⟨ha.1.sub hb.1, ?_⟩
  unfold remK
  rw [integral_sub ha.1 hb.1]
  exact hb.2

lemma rem_cols (hn : 0 < n) : rows (fun y x => remK n x y) (primitive n 0) := by
  intro y hy
  have ha := kernel_col hy
  have hb := approx_col hn hy
  refine ⟨ha.1.sub hb.1, ?_⟩
  unfold remK
  rw [integral_sub ha.1 hb.1]
  exact hb.2


/- Schur 估计。先控制只有一个变量带平方因子的积分。 -/
def energy (f : ℝ → ℝ) := ∫ x, (f x)^2 ∂μ
def pairFun (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  K p.1 p.2 * f p.1 * g p.2

variable {K : ℝ → ℝ → ℝ} {L : ℝ}

lemma one_side (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hp : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ K x y) (hr : rows K L) (hf : MemLp f 2 μ) :
    Integrable (fun p : ℝ × ℝ => K p.1 p.2 * (f p.1)^2) (μ.prod μ) ∧
    (∫ p : ℝ × ℝ, K p.1 p.2 * (f p.1)^2 ∂μ.prod μ) ≤ L * energy f := by
  let F := fun p : ℝ × ℝ => K p.1 p.2 * (f p.1)^2
  have hF : AEStronglyMeasurable F (μ.prod μ) :=
    hm.aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable.comp_fst
  have ha : ∀ᵐ x ∂μ, (∫ y, F (x,y) ∂μ) ≤ L * (f x)^2 := by
    filter_upwards [onD] with x hx
    change (∫ y, K x y * (f x)^2 ∂μ) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hr x hx).2 (sq_nonneg _)
  have hi : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff hF).mpr ⟨?_, ?_⟩
    · filter_upwards [onD] with x hx
      exact (hr x hx).1.mul_const ((f x)^2)
    · refine (hf.integrable_sq.const_mul L).mono' hF.norm.integral_prod_right' ?_
      filter_upwards [onD, ha] with x hx hax
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hax
      filter_upwards [onD] with y hy
      exact Real.norm_of_nonneg (mul_nonneg (hp x hx y hy) (sq_nonneg _))
  refine ⟨hi, ?_⟩
  change (∫ p, F p ∂μ.prod μ) ≤ _
  rw [integral_prod _ hi, energy, ← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left (hf.integrable_sq.const_mul L) ha

lemma schur (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hp : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ K x y)
    (hr : rows K L) (hc : rows (fun y x => K x y) L) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (pairFun K f g) (μ.prod μ) ∧
    2 * (∫ p, pairFun K f g p ∂μ.prod μ) ≤ L * (energy f + energy g) := by
  have hx := one_side hm hp hr hf
  have hy := one_side (K := fun y x => K x y) (hm.comp measurable_swap)
    (fun y hy x hx => hp x hx y hy) hc hg
  let A := fun p : ℝ × ℝ => K p.1 p.2 * (f p.1)^2
  let B := fun p : ℝ × ℝ => K p.1 p.2 * (g p.2)^2
  have hb : Integrable B (μ.prod μ) := hy.1.swap
  have hb' : (∫ p, B p ∂μ.prod μ) ≤ L * energy g := by
    rw [← integral_prod_swap]
    exact hy.2
  have ha : Integrable A (μ.prod μ) := hx.1
  have hdom : ∀ᵐ p ∂μ.prod μ, 2 * ‖pairFun K f g p‖ ≤ A p + B p := by
    filter_upwards [onSq] with p h
    have hk := hp p.1 h.1 p.2 h.2
    unfold pairFun A B
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk]
    have hsq := sq_nonneg (|f p.1| - |g p.2|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith only [mul_nonneg hk hsq]
  have hi : Integrable (pairFun K f g) (μ.prod μ) := by
    refine (ha.add hb).mono' ((hm.aestronglyMeasurable.mul hf.1.comp_fst).mul hg.1.comp_snd) ?_
    filter_upwards [hdom] with p h
    change ‖pairFun K f g p‖ ≤ A p + B p
    linarith [norm_nonneg (pairFun K f g p)]
  refine ⟨hi, ?_⟩
  have hle : (∫ p, 2 * pairFun K f g p ∂μ.prod μ) ≤
      ∫ p, A p + B p ∂μ.prod μ := by
    apply integral_mono_ae (hi.const_mul 2) (ha.add hb)
    filter_upwards [hdom] with p h
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)) h
  rw [integral_const_mul, integral_add ha hb] at hle
  rw [mul_add]
  exact hle.trans (add_le_add hx.2 hb')


lemma measKernel : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2) := by
  unfold kernel
  fun_prop

lemma base : abelBound 2 := by
  refine ⟨by norm_num, fun f g hf hg =>
    schur measKernel (fun x _ y _ => by unfold kernel; positivity) ?_ ?_ hf hg⟩
  · intro x hx
    refine ⟨(kernel_row hx).1, ?_⟩
    rw [(kernel_row hx).2]
    nlinarith [Real.sqrt_le_sqrt hx.2, Real.sqrt_one]
  · intro y hy
    refine ⟨(kernel_col hy).1, ?_⟩
    rw [(kernel_col hy).2]
    have hh := Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith [hy.1])
    rw [Real.sqrt_one] at hh
    linarith

lemma error_est (hn : 0 < n) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (pairFun (remK n) f g) (μ.prod μ) ∧
    2 * (∫ p, pairFun (remK n) f g p ∂μ.prod μ) ≤ primitive n 0 * (energy f + energy g) := by
  have hm : Measurable (fun p : ℝ × ℝ => approxK n p.1 p.2) := by
    unfold approxK entry
    apply measurable_const.mul
    have hp := measurable_of_countable (primitive n)
    have hi : Measurable (fun p : ℝ × ℝ => idx n p.1) := (measIdx n).comp measurable_fst
    have hj : Measurable (fun p : ℝ × ℝ => idx n p.2) := (measIdx n).comp measurable_snd
    exact (hp.comp (hi.sub hj)).sub (hp.comp (hi.sub (hj.add measurable_const)))
  exact schur (K := remK n) (measKernel.sub hm)
    (fun x hx y hy => sub_nonneg.mpr (minorant hn hx hy)) (rem_rows hn) (rem_cols hn) hf hg

lemma approx_integrable (hn : 0 < n) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (pairFun (approxK n) f g) (μ.prod μ) := by
  have ha : Integrable (pairFun kernel f g) (μ.prod μ) := (base.2 _ _ hf hg).1
  apply (ha.sub (error_est hn hf hg).1).congr
  exact Eventually.of_forall fun p => by simp only [Pi.sub_apply, pairFun, remK]; ring


/- 分段核在任意 L² 函数上的配对精确化为两个平均向量的有限和。 -/
lemma weighted_step (hn : 0 < n) (hf : Integrable f μ) (a : ℕ → ℝ) :
    (∫ x, (n : ℝ) * step n a x * f x ∂μ) = ∑ i ∈ range n, a i * avg n f i := by
  have he : ∀ i, Set.EqOn (fun x => (n : ℝ) * step n a x * f x)
      (fun x => ((n : ℝ) * a i) * f x) (cell n i) := by
    intro i x hx
    simp [step, idx_eq hn hx]
  rw [(parts (f := fun x => (n : ℝ) * step n a x * f x) hn (fun i hi =>
    IntegrableOn.congr_fun ((localInt hn hf i hi).const_mul ((n : ℝ) * a i))
      (he i).symm measurableSet_Ioc)).2]
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (s := cell n i) measurableSet_Ioc (he i), integral_const_mul, avg]
  ring

def pairing (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) := ∫ p, pairFun K f g p ∂μ.prod μ
def bil (n : ℕ) (a b : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, entry n i j * a i * b j
def squares (n : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range n, (a i)^2

lemma matrix_eval (hn : 0 < n) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (n : ℝ) * pairing (approxK n) f g = bil n (avg n f) (avg n g) := by
  let a := fun i => ∑ j ∈ range n, entry n i j * avg n g j
  have he (x : ℝ) : (∫ y, pairFun (approxK n) f g (x,y) ∂μ) = step n a x * f x := by
    rw [← show (∫ y, (n : ℝ) * step n (entry n (idx n x)) y * g y ∂μ) = step n a x from
      weighted_step hn (hg.integrable (by norm_num)) (entry n (idx n x)), ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [pairFun, approxK, step]; ring
  rw [pairing, integral_prod _ (approx_integrable hn hf hg)]
  simp_rw [he]
  rw [← integral_const_mul]
  simp_rw [← mul_assoc]
  rw [weighted_step hn (hf.integrable (by norm_num)) a]
  refine sum_congr rfl fun i _ => ?_
  unfold a
  rw [Finset.sum_mul]
  exact sum_congr rfl fun j _ => by ring


variable {c : ℝ}

lemma step_energy (hn : 0 < n) (a : ℕ → ℝ) :
    (n : ℝ) * energy (step n (fun i => |a i|)) = squares n a := by
  rw [energy, (step_sq hn _).2, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  simp only [squares, sq_abs]

lemma from_abel (hn : 0 < n) (hc : abelBound c) : matrixBound n c := by
  refine ⟨hc.1, ?_⟩
  intro a b
  let u := fun i => |a i|
  let v := fun i => |b i|
  have hu := (step_sq hn u).1
  have hv := (step_sq hn v).1
  have hs := hc.2 _ _ hu hv
  have hm : pairing (approxK n) (step n u) (step n v) ≤
      pairing kernel (step n u) (step n v) := by
    apply integral_mono_ae (approx_integrable hn hu hv) hs.1
    filter_upwards [onSq] with p hp
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (minorant hn hp.1 hp.2) (abs_nonneg _)) (abs_nonneg _)
  have hle : 2 * pairing (approxK n) (step n u) (step n v) ≤
      c * (energy (step n u) + energy (step n v)) :=
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans hs.2
  have hscaled := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ n)
  rw [mul_left_comm (n : ℝ) 2, matrix_eval hn hu hv, step_avg hn, step_avg hn,
    mul_left_comm (n : ℝ) c, mul_add, step_energy hn a, step_energy hn b] at hscaled
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) hscaled
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (le_abs_self (entry n i j * a i * b j)).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg (entry_pos n i j)])

lemma to_abel (hn : 0 < n) (hc : matrixBound n c) : abelBound (c + primitive n 0) := by
  refine ⟨add_nonneg hc.1 (by unfold primitive; positivity), ?_⟩
  intro f g hf hg
  refine ⟨(base.2 _ _ hf hg).1, ?_⟩
  have hm : 2 * pairing (approxK n) f g ≤ c * (energy f + energy g) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
    rw [mul_left_comm (n : ℝ) 2, matrix_eval hn hf hg, mul_left_comm (n : ℝ) c, mul_add]
    exact (hc.2 (avg n f) (avg n g)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (avg_sq hn hf) (avg_sq hn hg)) hc.1)
  have he := error_est hn hf hg
  have hadd : pairing kernel f g = pairing (approxK n) f g + pairing (remK n) f g := by
    unfold pairing
    rw [← integral_add (approx_integrable hn hf hg) he.1]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by unfold pairFun remK; ring
  change 2 * pairing kernel f g ≤ (c + primitive n 0) * (energy f + energy g)
  rw [hadd, mul_add, add_mul]
  exact add_le_add hm he.2


lemma least_bound : ∃ C, IsLeast {c | abelBound c} C := by
  have hclosed : IsClosed {c | abelBound c} := by
    simp only [abelBound, Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_Ici.inter (isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_const.inter ?_)
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  exact ⟨_, hclosed.isLeast_csInf ⟨2, base⟩ ⟨0, fun _ hc => hc.1⟩⟩

lemma increase {d : ℝ} (hc : abelBound c) (hcd : c ≤ d) : abelBound d := by
  refine ⟨hc.1.trans hcd, fun f g hf hg =>
    ⟨(hc.2 f g hf hg).1, (hc.2 f g hf hg).2.trans (mul_le_mul_of_nonneg_right hcd ?_)⟩⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

lemma error_limit (c : ℝ) :
    Tendsto (fun n : ℕ => c + primitive n 0) atTop (𝓝 c) := by
  simpa [primitive] using
    (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).sqrt)

end AbelApprox

open AbelApprox

theorem OMA.solution : type_of% @OMA.S_mse_5091826_c2.main := by
  obtain ⟨C, hC⟩ := least_bound
  refine ⟨C, hC, ?_, ?_⟩
  · intro c
    constructor
    · exact fun h n hn => from_abel hn (increase hC.1 h)
    · intro h
      apply ge_of_tendsto (error_limit c)
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact hC.2 (to_abel hn (h n hn))
  · intro n hn
    refine ⟨from_abel hn hC.1, fun c hc => ?_⟩
    simpa [primitive] using hC.2 (to_abel hn hc)

end

