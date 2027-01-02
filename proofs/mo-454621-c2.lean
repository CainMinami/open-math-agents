import OMAStatements.S_mo_454621_c2

open Filter Topology ModularGroup
namespace OMA.S_mo_454621_c2

private def Good (x : ℝ) (n : ℕ) (m : ModMat) : Prop :=
  1 ≤ m 1 0 ∧ 1 ≤ m 1 1 ∧ (n : ℤ) + 2 ≤ den m ∧
  (0 ≤ (m 0 0 : ℝ) - x * m 1 0 ∧ (m 0 0 : ℝ) - x * m 1 0 ≤ 1) ∧
  (0 ≤ x * m 1 1 - m 0 1 ∧ x * m 1 1 - m 0 1 ≤ 1)

private theorem good (x : ℝ) (n : ℕ) : Good x n (cfPrefix x n) := by
  induction n with
  | zero =>
    simp [cfPrefix, Good, den, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow,
      coe_T, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> first
      | constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.fract_lt_one x]
      | linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.fract_lt_one x]
  | succ n ih =>
    rw [cfPrefix]
    generalize cfPrefix x n = m at *
    unfold Good den at ih
    rcases ih with ⟨ha,hb,hc,⟨hd,he⟩,hf,hg⟩
    split <;> rename_i h <;> simp only [num, den, Int.cast_add] at h <;>
      simp [Good, den, Matrix.SpecialLinearGroup.coe_mul, coe_T, coe_S,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      repeat' first | apply And.intro | linarith

private def Close (q a : StreamZ) (x : ℝ) : Prop :=
  ∀ n, |(a n : ℝ) - x * q n| ≤ 1

private theorem cfClose (x : ℝ) : Close (den ∘ cfPrefix x) (num ∘ cfPrefix x) x := by
  intro n
  obtain ⟨_,_,_,⟨h,i⟩,j,k⟩ := good x n
  simp only [Function.comp_apply, num, den, Int.cast_add, abs_le]
  constructor <;> linarith

private noncomputable def scale (q a : StreamZ) : ℕ → ℝ := fun n => (a n : ℝ) / q n

variable {q a b z : StreamZ} {x y : ℝ}

private theorem grows (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n) :
    Tendsto (fun n => (q n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact_mod_cast (show (n : ℤ) ≤ q n by linarith [hq n])

private theorem pos (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n) (n : ℕ) :
    1 ≤ (q n : ℝ) := by
  exact_mod_cast (show (1 : ℤ) ≤ q n by linarith [hq n, Int.natCast_nonneg n])

private theorem small (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n) (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, |f n| ≤ C / q n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (grows hq)) (fun n => abs_nonneg _) h

private theorem closeLim (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n) (h : Close q a x) :
    Tendsto (scale q a) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply small hq _ 1
  intro n
  have hp : 0 < (q n : ℝ) := by linarith [pos hq n]
  rw [Real.norm_eq_abs, abs_abs, scale, div_sub' hp.ne', mul_comm (q n : ℝ) x, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h n) hp.le


private def Quad (q a : StreamZ) (x : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, |(a n : ℝ) - x * (q n : ℝ)^2| ≤ C * q n

private theorem compareQuad (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (ha : Quad q a x) (hb : Quad q b x) : LinearError q a b := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := exists_nat_gt (A+B)
  refine ⟨C, fun n => ?_⟩
  have hp : 0 ≤ (q n : ℝ) := by linarith [pos hq n]
  have h := abs_sub_le (a n : ℝ) (x * (q n : ℝ)^2) (b n : ℝ)
  rw [abs_sub_comm (x * (q n : ℝ)^2) (b n : ℝ)] at h
  have h' : |(a n : ℝ) - b n| ≤ (C : ℝ) * q n := by
    linarith [hA n, hB n, mul_le_mul_of_nonneg_right hC.le hp]
  exact_mod_cast h'

private theorem productQuad (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (ha : Close q a x) (hb : Close q b y) : Quad q (a*b) (x*y) := by
  refine ⟨1 + |x| + |y|, fun n => ?_⟩
  simp only [Pi.mul_apply, Int.cast_mul]
  have hp : 0 ≤ (q n : ℝ) := by linarith [pos hq n]
  have h1 : |(a n : ℝ)| ≤ 1 + |x| * q n := by
    have h := abs_sub_le (a n : ℝ) (x * q n) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hp] at h
    linarith [ha n]
  rw [show (a n : ℝ) * b n - x*y*(q n : ℝ)^2 =
      a n * ((b n : ℝ) - y*q n) + ((a n : ℝ) - x*q n) * (y*q n) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp]
  linarith [mul_le_mul_of_nonneg_left (hb n) (abs_nonneg (a n : ℝ)),
    mul_le_mul_of_nonneg_right (ha n) (mul_nonneg (abs_nonneg y) hp), pos hq n]

private theorem timesQ (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (ha : Close q a x) : Quad q (a*q) x := by
  simpa using productQuad hq ha (show Close q q 1 by intro n; simp)

private theorem subQuad (ha : Quad q (a*q) x) (hb : Quad q (b*q) y) :
    Quad q ((a-b)*q) (x-y) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B, fun n => ?_⟩
  rw [sub_mul]
  simp only [Pi.sub_apply, Int.cast_sub, abs_le] at *
  constructor <;> linarith [(hA n).1, (hA n).2, (hB n).1, (hB n).2]

private theorem lower (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n) (K n : ℕ) :
    q n ≤ (K : ℤ) * |a n| ↔ 1 ≤ (K : ℝ) * |scale q a n| := by
  have hp : 0 < (q n : ℝ) := by linarith [pos hq n]
  unfold scale
  rw [abs_div, abs_of_pos hp, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
  norm_cast

private theorem boundInv (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (ha : Close q a x) (hx : x ≠ 0) :
    ∃ K N : ℕ, ∀ n ≥ N, q n ≤ (K : ℤ) * |a n| := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / |x|)
  have hlim := (tendsto_const_nhds (x := (K : ℝ))).mul (closeLim hq ha).abs
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hlim.eventually (Ioi_mem_nhds ((div_lt_iff₀ (abs_pos.mpr hx)).mp hK)))
  exact ⟨K,N,fun n hn => (lower hq K n).mpr (le_of_lt (hN n hn))⟩

private noncomputable def rounded (q : StreamZ) (x : ℝ) : StreamZ :=
  fun n => ⌊x * q n⌋

private theorem rounding (q : StreamZ) (x : ℝ) : Close q (rounded q x) x := by
  intro n
  unfold rounded
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (x * q n), Int.lt_floor_add_one (x * q n)]

private theorem forward (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (h : Constructible x) : Generated q (rounded q x) := by
  have unit : Quad q (q*q) 1 := timesQ hq (by intro n; simp)
  induction h with
  | one => exact .one (compareQuad hq (timesQ hq (rounding q 1)) unit)
  | @sub x y _ _ ih ij =>
    exact .sub ih ij (compareQuad hq (timesQ hq (rounding q (x-y)))
      (subQuad (timesQ hq (rounding q x)) (timesQ hq (rounding q y))))
  | @mul x y _ _ ih ij =>
    exact .mul ih ij (compareQuad hq (timesQ hq (rounding q (x*y)))
      (productQuad hq (rounding q x) (rounding q y)))
  | @inv x _ hx ih =>
    apply Generated.inv ih (boundInv hq (rounding q x) hx)
    have hprod := productQuad hq (rounding q x⁻¹) (rounding q x)
    rw [inv_mul_cancel₀ hx] at hprod
    exact compareQuad hq hprod unit
  | @root x _ hx ih =>
    apply Generated.root ih
    · intro n
      exact Int.floor_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (by linarith [pos hq n]))
    · have hprod := productQuad hq (rounding q (Real.sqrt x)) (rounding q (Real.sqrt x))
      rw [Real.mul_self_sqrt hx] at hprod
      exact compareQuad hq hprod (timesQ hq (rounding q x))

private theorem transfer {c d : StreamZ} (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (h : LinearError q (a*b) (c*d))
    (hl : Tendsto (fun n => scale q c n * scale q d n) atTop (𝓝 x)) :
    Tendsto (fun n => scale q a n * scale q b n) atTop (𝓝 x) := by
  obtain ⟨C,hC⟩ := h
  have err : Tendsto (fun n => scale q a n * scale q b n - scale q c n * scale q d n)
      atTop (𝓝 0) := by
    apply small hq _ C
    intro n
    have hp : 0 < (q n : ℝ) := by linarith [pos hq n]
    have hh : |(a n : ℝ) * b n - c n * d n| ≤ (C : ℝ) * q n := by
      exact_mod_cast (show |a n * b n - c n * d n| ≤ (C : ℤ) * q n from hC n)
    simp only [scale, div_mul_div_comm, ← sub_div, abs_div, abs_mul, abs_of_pos hp]
    rw [div_le_div_iff₀ (mul_pos hp hp) hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hp.le
  simpa only [sub_add_cancel, zero_add] using err.add hl

private theorem backward (hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ q n)
    (h : Generated q z) :
    ∃ x, Constructible x ∧ Tendsto (scale q z) atTop (𝓝 x) := by
  have eq : ∀ n, scale q q n = 1 := fun n =>
    div_self (show (q n : ℝ) ≠ 0 by linarith [pos hq n])
  have lim : Tendsto (scale q q) atTop (𝓝 1) := by
    rw [show scale q q = fun _ => 1 from funext eq]
    exact tendsto_const_nhds
  induction h with
  | copy _ he ih =>
    obtain ⟨x,hx,h⟩ := ih
    exact ⟨x,hx,by simpa only [eq, mul_one] using transfer hq he (h.mul lim)⟩
  | one he =>
    exact ⟨1,.one,by simpa only [eq, mul_one] using transfer hq he (lim.mul lim)⟩
  | @sub a b z _ _ he ih ij =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨y,hy,g⟩ := ij
    have hh : Tendsto (scale q (a-b)) atTop (𝓝 (x-y)) := by
      apply (h.sub g).congr'
      apply Eventually.of_forall
      intro n
      simp only [scale, Pi.sub_apply, Int.cast_sub, sub_div]
    exact ⟨x-y,.sub hx hy,by simpa only [eq, mul_one] using transfer hq he (hh.mul lim)⟩
  | mul _ _ he ih ij =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨y,hy,g⟩ := ij
    exact ⟨x*y,.mul hx hy,by simpa only [eq, mul_one] using transfer hq he (h.mul g)⟩
  | @inv a z _ hb he ih =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨K,N,hN⟩ := hb
    have hk : 1 ≤ (K : ℝ) * |x| := by
      apply ge_of_tendsto ((tendsto_const_nhds (x := (K : ℝ))).mul h.abs)
      exact eventually_atTop.2 ⟨N,fun n hn => (lower hq K n).mp (hN n hn)⟩
    have hn : x ≠ 0 := by
      intro e
      rw [e, abs_zero, mul_zero] at hk
      exact one_pos.not_ge hk
    refine ⟨x⁻¹,.inv hx hn,?_⟩
    have ht := (transfer hq he (lim.mul lim)).div h hn
    rw [one_mul, one_div] at ht
    apply ht.congr'
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hn)] with n hne
    exact mul_div_cancel_right₀ _ (show scale q a n ≠ 0 from hne)
  | @root a z _ hz he ih =>
    obtain ⟨x,hx,h⟩ := ih
    have ht := transfer hq he (h.mul lim)
    rw [mul_one] at ht
    have hn : 0 ≤ x := ge_of_tendsto ht (Eventually.of_forall fun n => mul_self_nonneg _)
    refine ⟨Real.sqrt x,.root hx hn,?_⟩
    apply ht.sqrt.congr'
    apply Eventually.of_forall
    intro n
    exact Real.sqrt_mul_self (div_nonneg (show 0 ≤ (z n : ℝ) by exact_mod_cast hz n)
      (show 0 ≤ (q n : ℝ) by linarith [pos hq n]))

end OMA.S_mo_454621_c2

open OMA.S_mo_454621_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_454621_c2.main := by
  intro x
  have hq : ∀ n : ℕ, (n : ℤ) + 2 ≤ (den ∘ cfPrefix x) n :=
    fun n => (good x n).2.2.1
  constructor
  · intro hx
    exact .copy (forward hq hx) (compareQuad hq (timesQ hq (cfClose x))
      (timesQ hq (rounding _ x)))
  · intro h
    obtain ⟨y,hy,hl⟩ := backward hq h
    exact (tendsto_nhds_unique hl (closeLim hq (cfClose x))) ▸ hy
