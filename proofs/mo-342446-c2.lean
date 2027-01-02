import OMAStatements.S_mo_342446_c2

/-!
# 带绝对可分约束的积分

把四个特征值改写为两个差 x、y 和一个量 w。排序要求 |x-y| ≤ w ≤ x+y，
绝对可分条件则给出 w + 2√(x²+y²) < 1。积分域和密度在 x、y 互换下不变。
在 x ≥ y 的一半取 (x,y,w) = r (1-t², 2t, u)。于是
* 0 ≤ t ≤ √2 - 1，
* 1 - t² - 2t ≤ u ≤ 1 - t² + 2t，
* 0 < r < 1 / (u + 2(1+t²))。

忽略的对角平面为零测集。密度的齐次次数为 12，乘上 Jacobian 后径向幂次为 14。
先对 r 积分，再对 u 和 t 分别验证显式原函数。最后一个原函数只含一个反正切项。
-/

open MeasureTheory Set Real OMA.S_mo_342446_c2
noncomputable section
namespace HSCalc

abbrev V := Fin 3 → ℝ

/- 先在迹为一的仿射超平面上引入坐标 x = λ₁ - λ₃、y = λ₂ - λ₄、
   w = λ₁ + λ₃ - λ₂ - λ₄。以下验证逆变换和体积因子。 -/
def l₁ (p : V) : ℝ := (1 + p 2 + 2 * p 0) / 4
def l₂ (p : V) : ℝ := (1 - p 2 + 2 * p 1) / 4
def l₃ (p : V) : ℝ := (1 + p 2 - 2 * p 0) / 4
def l₄ (p : V) : ℝ := (1 - p 2 - 2 * p 1) / 4

def spectrum (p : V) : V := ![l₁ p, l₂ p, l₃ p]

def gaps (v : V) : V :=
  ![v 0 - v 2, v 1 - fourth v, v 0 + v 2 - v 1 - fourth v]

lemma fourth_spectrum (p : V) : fourth (spectrum p) = l₄ p := by
  change 1 - l₁ p - l₂ p - l₃ p = _
  unfold l₁ l₂ l₃ l₄
  ring

lemma spectrum_bij : Function.Bijective spectrum := by
  have h₁ : Function.LeftInverse gaps spectrum := by
    intro p
    ext i
    fin_cases i <;> simp [gaps, spectrum, fourth, l₁, l₂, l₃] <;> ring
  have h₂ : Function.RightInverse gaps spectrum := by
    intro p
    ext i
    fin_cases i <;> simp [spectrum, l₁, l₂, l₃, gaps, fourth] <;> ring
  exact ⟨h₁.injective, h₂.surjective⟩

def lin : V →L[ℝ] V :=
  (Matrix.toLin' !![1/2, 0, 1/4; 0, 1/2, -1/4; -1/2, 0, 1/4]).toContinuousLinearMap

lemma spectrum_deriv (p : V) : HasFDerivAt spectrum lin p := by
  have he : spectrum = fun v => ![1/4, 1/4, 1/4] + lin v := by
    ext v i
    fin_cases i <;>
      simp [spectrum, l₁, l₂, l₃, lin, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [he]
  exact lin.hasFDerivAt.const_add _

lemma lin_det : |lin.det| = 1 / 8 := by
  rw [lin, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_fin_three]
  change |(1/2 : ℝ) * (1/2) * (1/4) - 1/2 * (-1/4) * 0 - 0 * 0 * (1/4) +
    0 * (-1/4) * (-1/2) + 1/4 * 0 * 0 - 1/4 * (1/2) * (-1/2)| = 1/8
  norm_num

def region : Set V := spectrum ⁻¹' orderedSeparable

def hs (p : V) := hsMeasure (l₁ p) (l₂ p) (l₃ p) (l₄ p)

lemma to_gaps :
    (∫ p in orderedSeparable, hsMeasure (p 0) (p 1) (p 2) (fourth p)) =
      ∫ p in region, hs p / 8 := by
  have hm : MeasurableSet region := by
    apply MeasurableSet.preimage _ (show Measurable spectrum from
      (show Continuous spectrum from continuous_iff_continuousAt.mpr
        (fun x => (spectrum_deriv x).continuousAt)).measurable)
    unfold orderedSeparable fourth
    simp only [ofPred_and]
    repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop
  have him : spectrum '' region = orderedSeparable :=
    image_preimage_eq _ spectrum_bij.surjective
  conv_lhs => rw [← him]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (f' := fun _ => lin) (fun p _ => (spectrum_deriv p).hasFDerivWithinAt) spectrum_bij.1.injOn]
  apply setIntegral_congr_fun hm
  intro p _
  simp only [lin_det, smul_eq_mul, fourth_spectrum]
  change 1 / 8 * hs p = hs p / 8
  ring

/- 在两个特征值差上，绝对可分约束恰好给出一个圆锥。 -/
def radius (x y : ℝ) := √(x ^ 2 + y ^ 2)

lemma rad_sq (x y : ℝ) : radius x y ^ 2 = x ^ 2 + y ^ 2 :=
  sq_sqrt (by positivity)

lemma rad_ge (x y : ℝ) : x ≤ radius x y := by
  nlinarith [rad_sq x y, show 0 ≤ radius x y from sqrt_nonneg _]

lemma region_iff (p : V) : p ∈ region ↔
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 - p 1 ≤ p 2 ∧ p 1 - p 0 ≤ p 2 ∧
    p 2 ≤ p 0 + p 1 ∧ p 2 + 2 * radius (p 0) (p 1) < 1 := by
  have hr : 0 ≤ radius (p 0) (p 1) := sqrt_nonneg _
  have hsq := rad_sq (p 0) (p 1)
  simp only [region, mem_preimage, orderedSeparable, mem_ofPred_eq, fourth_spectrum,
    show spectrum p 0 = l₁ p from rfl, show spectrum p 1 = l₂ p from rfl,
    show spectrum p 2 = l₃ p from rfl, l₁, l₂, l₃, l₄]
  generalize hz : (1 - p 2 + 2 * p 1) / 4 * ((1 - p 2 - 2 * p 1) / 4) = z
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    have hx : 0 ≤ p 0 := by linarith
    have hy : 0 ≤ p 1 := by linarith
    have hz' : 0 ≤ z := hz ▸ mul_nonneg (by linarith) h₄
    refine ⟨hx, hy, by linarith, by linarith, by linarith, ?_⟩
    have h : p 0 ^ 2 < (2 * √z) ^ 2 := by
      exact pow_lt_pow_left₀ (by linarith) hx (by decide)
    have : (2 * radius (p 0) (p 1)) ^ 2 < (1 - p 2) ^ 2 := by
      nlinarith only [hsq, hz, h, sq_sqrt hz']
    nlinarith only [this, hr, h₄, hy]
  · rintro ⟨hx, hy, h₁, h₂, h₃, h₄⟩
    have h : p 1 ≤ radius (p 0) (p 1) := by nlinarith
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have hz' : 0 ≤ z := hz ▸ mul_nonneg (by linarith) (by linarith)
    have hl : (2 * radius (p 0) (p 1)) ^ 2 < (1 - p 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have : p 0 ^ 2 < (2 * √z) ^ 2 := by
      nlinarith only [hsq, hz, hl, sq_sqrt hz']
    nlinarith only [this, sqrt_nonneg z, hx]

def half : Set V := {p | 0 < p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 - p 1 ≤ p 2 ∧
    p 2 ≤ p 0 + p 1 ∧ p 2 + 2 * radius (p 0) (p 1) < 1}

def flipG (p : V) : V := ![p 1, p 0, p 2]

lemma meas_half : MeasurableSet half := by
  unfold half radius
  simp only [ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop

lemma off_diag : ∀ᵐ p : V, p 0 ≠ p 1 := by
  let L : V →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 3) : V →ₗ[ℝ] ℝ) - (LinearMap.proj (1 : Fin 3) : V →ₗ[ℝ] ℝ)
  have h : LinearMap.ker L ≠ ⊤ := by
    intro he
    have h' : ![1,0,0] ∈ LinearMap.ker L := by rw [he]; trivial
    change (1 : ℝ) - 0 = 0 at h'
    norm_num at h'
  rw [ae_iff]
  have hh : {p : V | ¬ p 0 ≠ p 1} = ↑(LinearMap.ker L) := by
    ext p
    change (¬p 0 ≠ p 1) ↔ p 0 - p 1 = 0
    simp [sub_eq_zero]
  rw [hh]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) h

lemma decomp : region =ᵐ[volume] (flipG ⁻¹' half ∪ half : Set V) := by
  filter_upwards [off_diag] with p hp
  apply propext
  change p ∈ region ↔ p ∈ flipG ⁻¹' half ∪ half
  rw [mem_union, mem_preimage, region_iff]
  simp only [half, mem_ofPred_eq, show flipG p 0 = p 1 from rfl,
    show flipG p 1 = p 0 from rfl, show flipG p 2 = p 2 from rfl, radius, add_comm (p 1) (p 0), add_comm (p 1 ^ 2) (p 0 ^ 2)]
  rcases lt_or_gt_of_ne hp with h | h <;> constructor
  · rintro ⟨_, _, _, _, _, _⟩
    left
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩) <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨_, _, _, _, _, _⟩
    right
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩) <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def density (p : V) := hs p / 8

lemma density_eq (p : V) : density p =
    p 0 ^ 2 * p 1 ^ 2 * (p 2 ^ 2 - (p 0 - p 1) ^ 2) ^ 2 *
      (p 2 ^ 2 - (p 0 + p 1) ^ 2) ^ 2 / 2048 := by
  unfold density hs hsMeasure l₁ l₂ l₃ l₄
  have h : ((1 + p 2 + 2 * p 0) / 4 - (1 - p 2 + 2 * p 1) / 4) *
      ((1 + p 2 + 2 * p 0) / 4 - (1 + p 2 - 2 * p 0) / 4) *
      ((1 + p 2 + 2 * p 0) / 4 - (1 - p 2 - 2 * p 1) / 4) *
      ((1 - p 2 + 2 * p 1) / 4 - (1 + p 2 - 2 * p 0) / 4) *
      ((1 - p 2 + 2 * p 1) / 4 - (1 - p 2 - 2 * p 1) / 4) *
      ((1 + p 2 - 2 * p 0) / 4 - (1 - p 2 - 2 * p 1) / 4) =
      -(p 0 * p 1 * (p 2 ^ 2 - (p 0 - p 1) ^ 2) * (p 2 ^ 2 - (p 0 + p 1) ^ 2)) / 16 := by
    ring
  rw [h, div_pow, neg_sq, mul_pow, mul_pow, mul_pow]
  ring

lemma density_flip (p : V) : density (flipG p) = density p := by
  rw [density_eq, density_eq]
  change p 1 ^ 2 * p 0 ^ 2 * (p 2 ^ 2 - (p 1 - p 0) ^ 2) ^ 2 *
      (p 2 ^ 2 - (p 1 + p 0) ^ 2) ^ 2 / 2048 = _
  rw [sub_sq_comm (p 1) (p 0), add_comm (p 1) (p 0), mul_comm (p 1 ^ 2)]

lemma int_half : IntegrableOn density half := by
  have hc : Continuous density := by
    unfold density hs hsMeasure l₁ l₂ l₃ l₄
    fun_prop
  apply (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : V)) (b := 1))).mono_set
  rintro p ⟨hx, hy, hxy, hw, _, h⟩
  have hr := rad_ge (p 0) (p 1)
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

/-- 把已知分母的倒数和对称性贡献的因子 2 一并计入。 -/
def scaled (p : V) := (9081072000 * 2) * density p

lemma by_symmetry :
    (∫ p in region, hs p / 8) / (1 / 9081072000) = ∫ p in half, scaled p := by
  let e : V ≃ᵐ V := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 0 1)
  have he : (⇑e) = flipG := by
    ext p i
    fin_cases i <;> rfl
  have hmp : MeasurePreserving flipG volume volume := by
    rw [← he]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 0 1)
  have hem : MeasurableEmbedding flipG := he ▸ e.measurableEmbedding
  have hi := (hmp.integrableOn_comp_preimage hem).mpr int_half
  have hi' : density ∘ flipG = density := funext density_flip
  rw [hi'] at hi
  have hd : AEDisjoint volume (flipG ⁻¹' half) half := by
    change volume (flipG ⁻¹' half ∩ half) = 0
    apply measure_mono_null _ (ae_iff.mp off_diag)
    intro p hp
    exact fun h => h (le_antisymm hp.1.2.2.1 hp.2.2.2.1)
  have h := hmp.setIntegral_preimage_emb hem density half
  simp_rw [density_flip] at h
  change (∫ p in region, density p) / (1 / 9081072000) = _
  unfold scaled
  rw [setIntegral_congr_set decomp, setIntegral_union₀ hd meas_half.nullMeasurableSet hi int_half,
      h, integral_const_mul]
  ring

/- 有理极坐标。t 是半角的正切，r 是按 1+t² 缩放的半径。 -/
def b : ℝ := √2 - 1
def a (t : ℝ) := 1 - t ^ 2 + 2 * t
def d (t : ℝ) := 2 * (1 + t ^ 2)

lemma two_sq : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
lemma b_pos : 0 < b := by unfold b; nlinarith [two_sq, sqrt_nonneg 2]
lemma b_lt : b < 1 := by unfold b; nlinarith [two_sq]

lemma angle {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a (-t) ↔ t ≤ b := by
  unfold a b
  constructor <;> intro h <;> nlinarith [two_sq, sqrt_nonneg 2]

lemma a_le {t : ℝ} (h : 0 ≤ t) : a (-t) ≤ a t := by unfold a; linarith

lemma denom_pos {t u : ℝ} (ht : t ∈ Icc 0 b) (hu : a (-t) ≤ u) : 0 < u + d t :=
  add_pos_of_nonneg_of_pos (((angle ht.1).mpr ht.2).trans hu) (by unfold d; positivity)

def box : Set V := {q | q 0 ∈ Icc 0 b ∧ q 1 ∈ Icc (a (-q 0)) (a (q 0)) ∧
    q 2 ∈ Ioo 0 (1 / (q 1 + d (q 0)))}

lemma meas_box : MeasurableSet box := by
  unfold box a d
  simp only [mem_Icc, mem_Ioo, ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop

def chart (q : V) : V := ![q 2 * (1 - q 0 ^ 2), q 2 * (2 * q 0), q 2 * q 1]

lemma radius_chart (q : V) (hr : 0 < q 2) :
    radius (chart q 0) (chart q 1) = q 2 * (1 + q 0 ^ 2) := by
  unfold radius
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  change (q 2 * (1 - q 0 ^ 2)) ^ 2 + (q 2 * (2 * q 0)) ^ 2 = _
  ring

lemma chart_mem (q : V) (hr : 0 < q 2) : chart q ∈ half ↔ q ∈ box := by
  have hc : chart q 0 - chart q 1 = q 2 * a (-q 0) := by
    change q 2 * (1 - q 0 ^ 2) - q 2 * (2 * q 0) = _
    unfold a
    ring
  have ha : chart q 0 + chart q 1 = q 2 * a (q 0) := by
    change q 2 * (1 - q 0 ^ 2) + q 2 * (2 * q 0) = _
    unfold a
    ring
  have he : chart q 2 + 2 * radius (chart q 0) (chart q 1) = q 2 * (q 1 + d (q 0)) := by
    rw [radius_chart q hr]
    change q 2 * q 1 + _ = _
    unfold d
    ring
  have hw : chart q 2 = q 2 * q 1 := rfl
  have hy : chart q 1 = q 2 * (2 * q 0) := rfl
  constructor
  · rintro ⟨_, h₁, h₂, h₃, h₄, h₅⟩
    have ht : 0 ≤ q 0 := by
      rw [hy] at h₁
      linarith [nonneg_of_mul_nonneg_right h₁ hr]
    have ht' : q 0 ∈ Icc 0 b := ⟨ht, (angle ht).mp <|
      nonneg_of_mul_nonneg_right (hc ▸ sub_nonneg.mpr h₂) hr⟩
    rw [hc, hw, mul_le_mul_iff_right₀ hr] at h₃
    rw [ha, hw, mul_le_mul_iff_right₀ hr] at h₄
    rw [he] at h₅
    exact ⟨ht', ⟨h₃, h₄⟩, hr, (lt_div_iff₀ (denom_pos ht' h₃)).mpr h₅⟩
  · rintro ⟨ht, hu, _, hr'⟩
    have h₁ : 0 < 1 - q 0 ^ 2 := by nlinarith [ht.1, ht.2, b_lt]
    refine ⟨mul_pos hr h₁, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact mul_nonneg hr.le (mul_nonneg (by norm_num) ht.1)
    · rw [← sub_nonneg, hc]
      exact mul_nonneg hr.le ((angle ht.1).mpr ht.2)
    · rw [hc, hw, mul_le_mul_iff_right₀ hr]
      exact hu.1
    · rw [ha, hw, mul_le_mul_iff_right₀ hr]
      exact hu.2
    · rw [he]
      exact (lt_div_iff₀ (denom_pos ht hu.1)).mp hr'

def recover (p : V) : V :=
  let r := (p 0 + radius (p 0) (p 1)) / 2
  ![p 1 / (2 * r), p 2 / r, r]

lemma chart_left (q : V) (hq : q ∈ box) : recover (chart q) = q := by
  have hr := hq.2.2.1
  have hr' : (chart q 0 + radius (chart q 0) (chart q 1)) / 2 = q 2 := by
    rw [radius_chart q hr]
    change (q 2 * (1 - q 0 ^ 2) + _) / 2 = _
    ring
  unfold recover
  rw [hr']
  ext i
  fin_cases i
  · change q 2 * (2 * q 0) / (2 * q 2) = q 0
    field_simp
  · change q 2 * q 1 / q 2 = q 1
    field_simp
  · rfl

lemma chart_inj : InjOn chart box := by
  intro p hp q hq h
  rw [← chart_left p hp, ← chart_left q hq, h]

lemma chart_image : chart '' box = half := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (chart_mem q hq.2.2.1).mpr hq
  · intro hp
    let r := (p 0 + radius (p 0) (p 1)) / 2
    have hr : 0 < r := by unfold r; linarith [hp.1, rad_ge (p 0) (p 1)]
    have he : chart (recover p) = p := by
      ext i
      fin_cases i
      · change r * (1 - (p 1 / (2 * r)) ^ 2) = p 0
        field_simp
        unfold r
        nlinarith [rad_sq (p 0) (p 1)]
      · change r * (2 * (p 1 / (2 * r))) = p 1
        field_simp
      · change r * (p 2 / r) = p 2
        field_simp
    exact ⟨recover p, (chart_mem (recover p) hr).mp (he.symm ▸ hp : chart (recover p) ∈ half), he⟩

def jac (q : V) : V →L[ℝ] V :=
  (Matrix.toLin' !![-2 * q 2 * q 0, 0, 1 - q 0 ^ 2;
                     2 * q 2, 0, 2 * q 0;
                     0, q 2, q 1]).toContinuousLinearMap

lemma chart_deriv (q : V) : HasFDerivAt chart (jac q) q := by
  have ht := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) q
  have hu := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) q
  have hr := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) q
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · convert! hr.mul ((ht.pow 2).const_sub 1) using 1
    ext z
    simp [jac, dotProduct, Fin.sum_univ_succ]
    ring
  · convert! hr.mul (ht.const_mul 2) using 1
    ext z
    simp [jac, dotProduct, Fin.sum_univ_succ]
    ring
  · convert! hr.mul hu using 1
    ext z
    simp [jac, dotProduct, Fin.sum_univ_succ]

lemma jac_det (q : V) : |(jac q).det| = 2 * q 2 ^ 2 * (1 + q 0 ^ 2) := by
  have h : (jac q).det = 2 * q 2 ^ 2 * (1 + q 0 ^ 2) := by
    unfold jac
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_fin_three]
    simp
    ring
  rw [h, abs_of_nonneg (by positivity)]

/-- k 包含对 r 的十四次幂积分产生的因子 1/15。 -/
def k (t : ℝ) := 9081072000 / 7680 * (1 + t ^ 2) * (1 - t ^ 2) ^ 2 * (2 * t) ^ 2

def P (t u : ℝ) := (u ^ 2 - a (-t) ^ 2) ^ 2 * (u ^ 2 - a t ^ 2) ^ 2

def weight (q : V) := (15 * k (q 0) * P (q 0) (q 1)) * q 2 ^ 14

lemma pull (q : V) : |(jac q).det| • scaled (chart q) = weight q := by
  rw [smul_eq_mul, jac_det, scaled, density_eq]
  have e₁ : chart q 2 ^ 2 - (chart q 0 - chart q 1) ^ 2 =
      q 2 ^ 2 * (q 1 ^ 2 - a (-q 0) ^ 2) := by
    change (q 2 * q 1) ^ 2 - (q 2 * (1 - q 0 ^ 2) - q 2 * (2 * q 0)) ^ 2 = _
    unfold a
    ring
  have e₂ : chart q 2 ^ 2 - (chart q 0 + chart q 1) ^ 2 =
      q 2 ^ 2 * (q 1 ^ 2 - a (q 0) ^ 2) := by
    change (q 2 * q 1) ^ 2 - (q 2 * (1 - q 0 ^ 2) + q 2 * (2 * q 0)) ^ 2 = _
    unfold a
    ring
  rw [e₁, e₂, show chart q 0 = q 2 * (1 - q 0 ^ 2) from rfl,
    show chart q 1 = q 2 * (2 * q 0) from rfl]
  unfold weight P k
  generalize 1 + q 0 ^ 2 = H
  generalize 1 - q 0 ^ 2 = X
  generalize q 1 ^ 2 - a (-q 0) ^ 2 = U
  generalize q 1 ^ 2 - a (q 0) ^ 2 = W
  ring

lemma substitution : (∫ p in half, scaled p) = ∫ q in box, weight q := by
  rw [← chart_image, integral_image_eq_integral_abs_det_fderiv_smul volume meas_box
    (fun q _ => (chart_deriv q).hasFDerivWithinAt) chart_inj]
  simp_rw [pull]

lemma weight_int : IntegrableOn weight box := by
  have hi : IntegrableOn scaled half := int_half.const_mul _
  rw [← chart_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume meas_box
    (fun q _ => (chart_deriv q).hasFDerivWithinAt) chart_inj] at hi
  simp_rw [pull] at hi
  exact hi

/- 将三维 Lebesgue 测度写为三个一维 Lebesgue 测度的乘积。 -/
def coords : V ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma coords_mp : MeasurePreserving coords volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma coords_inv (t u r : ℝ) : coords.symm (t, u, r) = ![t,u,r] := by
  apply coords.injective
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

def inner (t u : ℝ) := k t * P t u / (u + d t) ^ 15

lemma radial (t u : ℝ) (ht : t ∈ Icc 0 b) (hu : u ∈ Icc (a (-t)) (a t)) :
    (∫ r, box.indicator weight ![t,u,r]) = inner t u := by
  have he : (fun r => box.indicator weight ![t,u,r]) =
      (Ioo 0 (1 / (u + d t))).indicator (fun r => (15 * k t * P t u) * r ^ 14) := by
    ext r
    have hm : ![t,u,r] ∈ box ↔ r ∈ Ioo 0 (1 / (u + d t)) := by
      change (_ ∧ _ ∧ r ∈ Ioo 0 (1 / (u + d t))) ↔ _
      exact ⟨fun h => h.2.2, fun h => ⟨ht,hu,h⟩⟩
    by_cases h : r ∈ Ioo 0 (1 / (u + d t))
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h]
  have hp := denom_pos ht hu.1
  rw [he, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      integral_const_mul, ← intervalIntegral.integral_of_le (by positivity), integral_pow]
  unfold inner
  norm_num
  ring

lemma fubini :
    (∫ q in box, weight q) = ∫ t in 0..b, ∫ u in a (-t)..a t, inner t u := by
  let g := box.indicator weight
  have hi : Integrable g := (integrable_indicator_iff meas_box).mpr weight_int
  have hmp := coords_mp.symm coords
  have hprod : Integrable (g ∘ coords.symm)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← integral_indicator meas_box]
  change (∫ p, g p) = _
  rw [← hmp.integral_comp' g, intervalIntegral.integral_of_le b_pos.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine (integral_prod (g ∘ coords.symm) hprod).trans ?_
  apply integral_congr_ae
  filter_upwards [hprod.prod_right_ae] with t hit
  rw [integral_prod _ hit]
  simp only [Function.comp_apply, coords_inv]
  by_cases ht : t ∈ Icc 0 b
  · rw [indicator_of_mem ht, intervalIntegral.integral_of_le (a_le ht.1),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Icc (a (-t)) (a t)
    · rw [indicator_of_mem hu]
      exact radial t u ht hu
    · rw [indicator_of_notMem hu]
      have hz (r : ℝ) : g ![t,u,r] = 0 :=
        indicator_of_notMem (fun h : ![t,u,r] ∈ box => hu h.2.1) _
      simp_rw [hz, integral_zero]
  · rw [indicator_of_notMem ht]
    have hz (u r : ℝ) : g ![t,u,r] = 0 :=
      indicator_of_notMem (fun h : ![t,u,r] ∈ box => ht h.1) _
    simp_rw [hz, integral_zero]

/- 下面两次积分都给出原函数，并以多项式恒等式验证其导数。 -/
lemma hornerStep {f : ℝ → ℝ} {m x : ℝ} (c : ℝ) (h : HasDerivAt f m x) :
    HasDerivAt (fun y => c + y * f y) (f x + x * m) x := by
  simpa only [one_mul] using ((hasDerivAt_id' x).fun_mul h).const_add c

lemma quotPow {f g : ℝ → ℝ} {m n x : ℝ} (j : ℕ) (hf : HasDerivAt f m x)
    (hg : HasDerivAt g n x) (hn : g x ≠ 0) :
    HasDerivAt (fun y => f y / g y ^ j)
      ((m * g x - (j : ℝ) * f x * n) / g x ^ (j + 1)) x := by
  cases j with
  | zero => simpa [hn] using hf
  | succ j =>
    convert! hf.fun_div (hg.fun_pow (j + 1)) (pow_ne_zero _ hn) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp

/- 对 u 积分。S 和 T 分别为两个端点的平方之和与平方之积。
   R 是 (u+D)R' - 14R = 180180 (u⁴-Su²+T)² 的八次多项式解。 -/
def R (S T D u : ℝ) :=
  (-10 * D ^ 8 + 15 * D ^ 6 * S - 18 * D ^ 4 * S ^ 2 - 36 * D ^ 4 * T + 330 * D ^ 2 * S * T - 12870 * T ^ 2) + u *
    ((-140 * D ^ 7 + 210 * D ^ 5 * S - 252 * D ^ 3 * S ^ 2 - 504 * D ^ 3 * T + 4620 * D * S * T) + u *
    ((-910 * D ^ 6 + 1365 * D ^ 4 * S - 1638 * D ^ 2 * S ^ 2 - 3276 * D ^ 2 * T + 30030 * S * T) + u *
    ((-3640 * D ^ 5 + 5460 * D ^ 3 * S - 6552 * D * S ^ 2 - 13104 * D * T) + u *
    ((-10010 * D ^ 4 + 15015 * D ^ 2 * S - 18018 * S ^ 2 - 36036 * T) + u *
    ((-20020 * D ^ 3 + 30030 * D * S) + u *
    ((-30030 * D ^ 2 + 45045 * S) + u *
    ((-34320 * D) + u *
    ((-30030)))))))))

set_option maxHeartbeats 4000000 in
lemma derivR (S T D u : ℝ) (hu : u + D ≠ 0) :
    HasDerivAt (fun v => R S T D v / (v + D) ^ 14)
      (180180 * (u ^ 4 - S * u ^ 2 + T) ^ 2 / (u + D) ^ 15) u := by
  have hf := (hornerStep (-10 * D ^ 8 + 15 * D ^ 6 * S - 18 * D ^ 4 * S ^ 2 - 36 * D ^ 4 * T + 330 * D ^ 2 * S * T - 12870 * T ^ 2)
      (hornerStep (-140 * D ^ 7 + 210 * D ^ 5 * S - 252 * D ^ 3 * S ^ 2 - 504 * D ^ 3 * T + 4620 * D * S * T)
      (hornerStep (-910 * D ^ 6 + 1365 * D ^ 4 * S - 1638 * D ^ 2 * S ^ 2 - 3276 * D ^ 2 * T + 30030 * S * T)
      (hornerStep (-3640 * D ^ 5 + 5460 * D ^ 3 * S - 6552 * D * S ^ 2 - 13104 * D * T)
      (hornerStep (-10010 * D ^ 4 + 15015 * D ^ 2 * S - 18018 * S ^ 2 - 36036 * T)
      (hornerStep (-20020 * D ^ 3 + 30030 * D * S)
      (hornerStep (-30030 * D ^ 2 + 45045 * S)
      (hornerStep (-34320 * D)
      (hasDerivAt_const (u : ℝ) (-30030 : ℝ))))))))))
  have hg := (hasDerivAt_id' u).add_const D
  convert! quotPow 14 hf hg hu using 1
  congr 1
  ring

/-- 将上端点代入 R，提出二次分母的平方后剩下的多项式。 -/
def Q (t : ℝ) :=
  49 * t ^ 12 + 1176 * t ^ 11 + 6438 * t ^ 10 - 73240 * t ^ 9 +
    70671 * t ^ 8 + 323376 * t ^ 7 - 254060 * t ^ 6 - 615408 * t ^ 5 +
    287679 * t ^ 4 + 934712 * t ^ 3 + 629862 * t ^ 2 + 190728 * t + 23841

def B (t : ℝ) := (t + 1) ^ 2 + 2
lemma B_pos (t : ℝ) : 0 < B t := by unfold B; positivity

def midPrim (t u : ℝ) := k t / 180180 *
  (R (a (-t) ^ 2 + a t ^ 2) (a (-t) ^ 2 * a t ^ 2) (d t) u / (u + d t) ^ 14)

lemma mid_deriv (t u : ℝ) (hu : u + d t ≠ 0) :
    HasDerivAt (midPrim t) (inner t u) u := by
  have h := derivR (a (-t) ^ 2 + a t ^ 2) (a (-t) ^ 2 * a t ^ 2) (d t) u hu
  convert! h.const_mul (k t / 180180) using 1
  unfold inner P
  ring

def F (t : ℝ) := (-2 * k t / 180180 * Q t) / B t ^ 12

set_option maxHeartbeats 6000000 in
lemma endpoint_R (t : ℝ) :
    R (a (-t) ^ 2 + a t ^ 2) (a (-t) ^ 2 * a t ^ 2) (d t) (a t) =
      -2 * Q t * B t ^ 2 := by
  unfold R Q a d B
  ring

lemma mid_upper (t : ℝ) : midPrim t (a t) = F t := by
  unfold midPrim F
  rw [endpoint_R, show a t + d t = B t by unfold a d B; ring]
  have hb := B_pos t
  field_simp

lemma mid_lower (t : ℝ) : midPrim t (a (-t)) = F (-t) := by
  rw [← mid_upper]
  unfold midPrim
  rw [neg_neg, add_comm (a t ^ 2), mul_comm (a t ^ 2),
      show d (-t) = d t by unfold d; ring,
      show k (-t) = k t by unfold k; ring]

lemma middle (t : ℝ) (ht : t ∈ Icc 0 b) :
    (∫ u in a (-t)..a t, inner t u) = F t - F (-t) := by
  have hD : ∀ u ∈ uIcc (a (-t)) (a t), u + d t ≠ 0 := by
    rw [uIcc_of_le (a_le ht.1)]
    exact fun u hu => (denom_pos ht hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => mid_deriv t u (hD u hu)), mid_upper, mid_lower]
  apply ContinuousOn.intervalIntegrable
  unfold inner
  apply ContinuousOn.div
  · unfold P
    fun_prop
  · fun_prop
  · exact fun u hu => pow_ne_zero _ (hD u hu)


/- 外层原函数为有理函数与反正切之和。
   B = (t+1)² + 2 始终为正，因而无需再分区间。 -/
def N (t : ℝ) :=
  (122557036382523) + t *
    ((838274995199367) + t *
    ((3021878232623646) + t *
    ((7433043836664510) + t *
    ((13838454497220375) + t *
    ((20581746617043547) + t *
    ((25262761183611688) + t *
    ((26129271397049704) + t *
    ((23089545723448710) + t *
    ((17589313141862910) + t *
    ((11614536044328756) + t *
    ((6664751683064244) + t *
    ((3323387546510262) + t *
    ((1436267585519550) + t *
    ((534980740709800) + t *
    ((170188952366440) + t *
    ((45602646171775) + t *
    ((10076479094395) + t *
    ((1777210548190) + t *
    ((236922677950) + t *
    ((21507708915) + t *
    ((1024176615))))))))))))))))))))))

lemma derivB (t : ℝ) : HasDerivAt B (2 * (t + 1)) t := by
  convert! (((hasDerivAt_id' t).add_const 1).fun_pow 2).add_const 2 using 1
  norm_num

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
lemma derivN (t : ℝ) : HasDerivAt (fun y => N y / B y ^ 11)
    ((8192 * k t / 180180 * Q t - 1024176615 * B t ^ 11) / B t ^ 12) t := by
  have hf := (hornerStep (122557036382523)
      (hornerStep (838274995199367)
      (hornerStep (3021878232623646)
      (hornerStep (7433043836664510)
      (hornerStep (13838454497220375)
      (hornerStep (20581746617043547)
      (hornerStep (25262761183611688)
      (hornerStep (26129271397049704)
      (hornerStep (23089545723448710)
      (hornerStep (17589313141862910)
      (hornerStep (11614536044328756)
      (hornerStep (6664751683064244)
      (hornerStep (3323387546510262)
      (hornerStep (1436267585519550)
      (hornerStep (534980740709800)
      (hornerStep (170188952366440)
      (hornerStep (45602646171775)
      (hornerStep (10076479094395)
      (hornerStep (1777210548190)
      (hornerStep (236922677950)
      (hornerStep (21507708915)
      (hasDerivAt_const (t : ℝ) (1024176615 : ℝ)))))))))))))))))))))))
  convert! quotPow 11 hf (derivB t) (B_pos t).ne' using 1
  congr 1
  unfold k Q B
  ring

def arcTerm (t : ℝ) := 1024176615 / √2 * arctan ((t + 1) / √2)

lemma arc_deriv (t : ℝ) : HasDerivAt arcTerm (1024176615 / B t) t := by
  have h := (((hasDerivAt_id' t).add_const 1).div_const (√2)).arctan
  convert! h.const_mul (1024176615 / √2) using 1
  rw [div_pow, two_sq]
  unfold B
  have hs : 0 < √2 := by positivity
  field_simp
  nlinarith [two_sq]

def G (t : ℝ) := (-1 / 4096) * (N t / B t ^ 11 + arcTerm t)

lemma derivG (t : ℝ) : HasDerivAt G (F t) t := by
  convert! ((derivN t).fun_add (arc_deriv t)).const_mul (-1 / 4096) using 1
  have h := B_pos t
  unfold F
  field_simp
  ring

lemma outer :
    (∫ t in 0..b, ∫ u in a (-t)..a t, inner t u) =
      G b + G (-b) - (G 0 + G 0) := by
  have hc : Continuous F := by
    unfold F
    apply Continuous.div
    · unfold k Q
      fun_prop
    · unfold B
      fun_prop
    · intro x
      exact pow_ne_zero _ (B_pos x).ne'
  have hD (t : ℝ) : HasDerivAt (fun x => G x + G (-x)) (F t - F (-t)) t := by
    have h := (derivG t).fun_add ((derivG (-t)).comp t (hasDerivAt_id' t).neg)
    simpa only [Function.comp_def, mul_neg, mul_one, sub_eq_add_neg] using h
  calc
    _ = ∫ t in 0..b, F t - F (-t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le b_pos.le]
      exact fun t ht => middle t ht
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) _,
          neg_zero]
      exact (hc.sub (hc.comp continuous_neg)).intervalIntegrable _ _


/- 端点代入。代数部分在 ℚ(√2) 中化简。 -/

set_option maxHeartbeats 4000000 in
lemma N_pos : N b / B b ^ 11 = 568782848 := by
  apply (div_eq_iff (pow_ne_zero 11 (B_pos b).ne')).mpr
  unfold N b B
  linear_combination
    (-568782848 * (√2) ^ 20 + 1024176615 * (√2) ^ 19 - 13650788352 * (√2) ^ 18
      + 23893942030 * (√2) ^ 17 - 152444340224 * (√2) ^ 16 + 259163918160 * (√2) ^ 15
      - 1054161778688 * (√2) ^ 14 + 1694991521440 * (√2) ^ 13 - 4778366345216 * (√2) ^ 12
      + 6483811110560 * (√2) ^ 11 - 12852629553152 * (√2) ^ 10 + 12967622221120 * (√2) ^ 9
      - 19113465380864 * (√2) ^ 8 + 13559932171520 * (√2) ^ 7 - 16866588459008 * (√2) ^ 6
      + 8293245381120 * (√2) ^ 5 - 9756437774336 * (√2) ^ 4 + 3058424579840 * (√2) ^ 3
      - 3494601818112 * (√2) ^ 2 + 524378426880 * √2 - 582433636352) * two_sq

set_option maxHeartbeats 4000000 in
lemma N_neg : N (-b) / B (-b) ^ 11 = (568782848 + 201096436 * √2) := by
  apply (div_eq_iff (pow_ne_zero 11 (B_pos (-b)).ne')).mpr
  unfold N b B
  linear_combination
    (-201096436 * (√2) ^ 21 + 8279460336 * (√2) ^ 20 - 166637152631 * (√2) ^ 19
      + 2175978719494 * (√2) ^ 18 - 20650395152342 * (√2) ^ 17 + 151276018637116 * (√2) ^ 16
      - 887178604529072 * (√2) ^ 15 + 4264657905930944 * (√2) ^ 14 - 17067927138233440 * (√2) ^ 13
      + 57457998781040768 * (√2) ^ 12 - 163717751852128288 * (√2) ^ 11 + 395993587879007936 * (√2) ^ 10
      - 813030237783538496 * (√2) ^ 9 + 1412658829545422720 * (√2) ^ 8 - 2064109839781684992 * (√2) ^ 7
      + 2510123316717436928 * (√2) ^ 6 - 2500795486457551360 * (√2) ^ 5 + 1993357419366973440 * (√2) ^ 4
      - 1225480801357004544 * (√2) ^ 3 + 546972899977059840 * (√2) ^ 2 - 158180339349333504 * √2
      + 22322033876855808) * two_sq

lemma N_zero : N 0 / B 0 ^ 11 = 168116647987 / 243 := by
  norm_num [N, B]

lemma atan_b : arctan b = π / 8 := by
  have hd := two_mul_arctan (show -1 < b by linarith [b_pos]) b_lt
  have e : 2 * b / (1 - b ^ 2) = 1 := by
    apply (div_eq_iff (by nlinarith [b_pos, b_lt] : 1 - b ^ 2 ≠ 0)).mpr
    unfold b
    nlinarith [two_sq]
  rw [e, arctan_one] at hd
  linarith

lemma answer :
    G b + G (-b) - (G 0 + G 0) =
      29902415923 / 497664 +
        (-3217542976 + 5120883075 * π - 16386825840 * arctan (√2)) / (32768 * √2) := by
  have hs : 0 < √2 := by positivity
  have hp : (b + 1) / √2 = 1 := by unfold b; rw [sub_add_cancel, div_self hs.ne']
  have hn : (-b + 1) / √2 = b := by
    apply (div_eq_iff hs.ne').mpr
    unfold b
    nlinarith [two_sq]
  unfold G arcTerm
  rw [N_pos, N_neg, N_zero, hp, hn, arctan_one, atan_b, zero_add, one_div (√2),
      arctan_inv_of_pos hs]
  field_simp
  nlinarith only [two_sq]

end HSCalc

open HSCalc

theorem OMA.solution : type_of% @OMA.S_mo_342446_c2.main := by
  rw [to_gaps, by_symmetry, substitution, fubini, outer, answer]

end
