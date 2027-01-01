import OMAStatements.S_mo_408934_c2

/-!
普通符号的 Peetre 估计及微分归纳改编自
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-408934.lean
这里推广到有各阶绝对矩的算子值核，以处理 Euler 算子与卷积的交换项。
-/
open MeasureTheory Filter Topology OMA.S_mo_408934_c2
open scoped ContDiff
noncomputable section
namespace SymbolProof

structure Kernel (n : ℕ) (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  op : E n → F →L[ℝ] G
  cont : Continuous op
  w : E n → ℝ
  pos : ∀ y, 0 ≤ w y
  bound : ∀ y z, ‖op y z‖ ≤ w y * ‖z‖
  moments : ∀ k : ℕ, Integrable (fun y => ‖y‖ ^ k * w y)

variable {n : ℕ} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℝ} {b : E n → F} (K : Kernel n F G)

def liftK : Kernel n (E n →L[ℝ] F) (E n →L[ℝ] G) where
  op y := ContinuousLinearMap.compL ℝ (E n) F G (K.op y)
  cont := (ContinuousLinearMap.compL ℝ (E n) F G).continuous.comp K.cont
  w := K.w
  pos := K.pos
  bound y z := ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (K.pos y) (norm_nonneg z))
    fun x => (K.bound y (z x)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (z.le_opNorm x) (K.pos y))
  moments := K.moments

def momentK : Kernel n (E n →L[ℝ] F) G where
  op y := (K.op y).comp (ContinuousLinearMap.apply ℝ F y)
  cont := by
    have := K.cont
    fun_prop
  w y := ‖y‖ * K.w y
  pos y := mul_nonneg (norm_nonneg _) (K.pos y)
  bound y z := (K.bound y (z y)).trans (by
    convert mul_le_mul_of_nonneg_left (z.le_opNorm y) (K.pos y) using 1
    ring)
  moments k := by
    simpa only [pow_succ, mul_assoc] using K.moments (k + 1)

def T (b : E n → F) (x : E n) := ∫ y, K.op y (b (x - y))

theorem p (x y : E n) (s : ℝ) : (1 + ‖x - y‖) ^ s ≤ (1 + ‖x‖) ^ s * (1 + ‖y‖) ^ |s| := by
  obtain h | h := le_total 0 s
  · rw [abs_of_nonneg h, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    nlinarith [norm_sub_le x y, norm_nonneg x, norm_nonneg y]
  · rw [abs_of_nonpos h, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ h
    nlinarith [norm_sub_norm_le x y, norm_nonneg (x - y), norm_nonneg y]

theorem B (h : SymbolClass m b) : ∃ g : E n → ℝ, Integrable g ∧ ∀ x y, ‖K.op y (b (x - y))‖ ≤ (1 + ‖x‖) ^ m * g y := by
  obtain ⟨C, h⟩ := h.2 0
  simp at h
  obtain ⟨N, k⟩ := exists_nat_ge |m|
  refine ⟨fun y => 2 ^ (N - 1) * C * (K.w y + ‖y‖ ^ N * K.w y), ((show Integrable K.w by simpa using K.moments 0).add (K.moments N)).const_mul _, fun x y => ?_⟩
  have c : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  calc _ ≤ K.w y * (C * ((1 + ‖x‖) ^ m * (2 ^ (N - 1) * (1 + ‖y‖ ^ N)))) := by
        refine (K.bound y _).trans ?_
        have := K.pos y
        gcongr
        refine (h _).trans ?_
        gcongr
        refine (p x y m).trans ?_
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by simp) k).trans (by simpa using add_pow_le zero_le_one (norm_nonneg y) N)
    _ = _ := by ring

theorem I (h : SymbolClass m b) : SymbolClass (m - 1) (fderiv ℝ b) := by
  refine ⟨(contDiff_infty_iff_fderiv.1 h.1).2, fun k => (h.2 (k + 1)).imp fun C l x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  convert l x using 3
  grind

theorem D (h : SymbolClass m b) (x : E n) : HasFDerivAt (T K b) (T (liftK K) (fderiv ℝ b) x) x := by
  obtain ⟨g, g1, g2⟩ := B K h
  obtain ⟨f, f1, f2⟩ := B (liftK K) (I h)
  have := h.1.continuous
  have := (I h).1.continuous
  have := K.cont
  have := (liftK K).cont
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x y => (liftK K).op y (fderiv ℝ b (x - y)))
    (s := {z | (1 + ‖z‖) ^ (m - 1) < (1 + ‖x‖) ^ (m - 1) + 1}) ?_
    (.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
    ((g1.const_mul _).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (g2 x)))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun y z hz => (f2 z y).trans (mul_le_mul_of_nonneg_right hz.le
      ((mul_nonneg_iff_of_pos_left (by positivity)).1 ((norm_nonneg _).trans (f2 z y)))))
    (f1.const_mul _)
    (.of_forall fun y z _ => (K.op y).hasFDerivAt.comp z
      ((hasFDerivAt_comp_sub y).2 (h.1.differentiable (by simp) _).hasFDerivAt))
  have : Continuous fun z : E n => (1 + ‖z‖) ^ (m - 1) := (by fun_prop : Continuous fun z : E n => 1 + ‖z‖).rpow_const fun z => .inl (by positivity)
  exact (this.tendsto x).eventually (gt_mem_nhds (lt_add_one _))

theorem M (k : ℕ) (h : SymbolClass m b) :
    ContDiff ℝ k (T K b) ∧ ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (T K b) x‖ ≤ C * (1 + ‖x‖) ^ (m - k) := by
  induction k generalizing F G m with
  | zero =>
    obtain ⟨g, g1, g2⟩ := B K h
    refine ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (D K h x).continuousAt), ∫ y, g y, fun x => ?_⟩
    simpa [T, mul_comm, integral_mul_const] using norm_integral_le_of_norm_le (g1.const_mul _) (.of_forall (g2 x))
  | succ k j =>
    have e : fderiv ℝ (T K b) = T (liftK K) (fderiv ℝ b) := funext fun x => (D K h x).fderiv
    obtain ⟨u, C, v⟩ := j (liftK K) (I h)
    refine ⟨mod_cast contDiff_succ_iff_fderiv.2 ⟨fun x => (D K h x).differentiableAt, by simp, e ▸ u⟩, C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, e]
    convert v x using 3
    grind

theorem radialD (h : SymbolClass m b) :
    radial (m - 1) (fderiv ℝ b) = fderiv ℝ (radial m b) := by
  funext x
  have hb := (h.1.differentiable (by simp) x).hasFDerivAt
  have hd := ((I h).1.differentiable (by simp) x).hasFDerivAt
  have hs := (contDiff_infty.1 h.1 2).contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  unfold radial
  erw [((hd.clm_apply (hasFDerivAt_id x)).sub (hb.const_smul m)).fderiv]
  ext v
  simp [ContinuousLinearMap.flip_apply, hs x v, sub_smul]
  abel

theorem classicalD (k : ℕ) (h : ClassicalTo k m b) :
    ClassicalTo k (m - 1) (fderiv ℝ b) := by
  induction k generalizing m b with
  | zero => exact I h
  | succ k ih =>
    rw [ClassicalTo] at h ⊢
    exact ⟨I h.1, by rw [radialD h.1]; exact ih h.2⟩

theorem ordinary (h : SymbolClass m b) : SymbolClass m (T K b) :=
  ⟨contDiff_infty.2 fun k => (M K k h).1, fun k => (M K k h).2⟩

theorem intK (h : SymbolClass m b) (x : E n) :
    Integrable (fun y => K.op y (b (x-y))) := by
  obtain ⟨g, hg, hb⟩ := B K h
  have := h.1.continuous
  have := K.cont
  exact (hg.const_mul _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall (hb x))

theorem base {k : ℕ} (h : ClassicalTo k m b) : SymbolClass m b := by
  cases k with
  | zero => exact h
  | succ k => rw [ClassicalTo] at h; exact h.1

theorem plus {a : E n → F} (ha : SymbolClass m a) (hb : SymbolClass m b) :
    SymbolClass m (a + b) := by
  refine ⟨ha.1.add hb.1, fun k => ?_⟩
  obtain ⟨A, hA⟩ := ha.2 k
  obtain ⟨B, hB⟩ := hb.2 k
  refine ⟨A + B, fun x => ?_⟩
  rw [iteratedFDeriv_add (contDiff_infty.1 ha.1 k) (contDiff_infty.1 hb.1 k), Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA x) (hB x))

theorem classicalPlus {a : E n → F} (k : ℕ) (ha : ClassicalTo k m a)
    (hb : ClassicalTo k m b) : ClassicalTo k m (a + b) := by
  induction k generalizing m a b with
  | zero => exact plus (base ha) (base hb)
  | succ k ih =>
    rw [ClassicalTo] at ha hb ⊢
    refine ⟨plus ha.1 hb.1, ?_⟩
    have e : radial m (a + b) = radial m a + radial m b := by
      funext x
      unfold radial
      rw [fderiv_add (ha.1.1.differentiable (by simp) x) (hb.1.1.differentiable (by simp) x)]
      simp only [add_apply, Pi.add_apply, smul_add]
      abel
    rw [e]
    exact ih ha.2 hb.2

/- 交换项将输入换为 Db，并把核替换为作用在 L 上的 K(y)(L y)。 -/
theorem radialT (h : SymbolClass m b) (hr : SymbolClass (m-1) (radial m b)) :
    radial m (T K b) = T K (radial m b) + T (momentK K) (fderiv ℝ b) := by
  funext x
  rw [radial, (D K h x).fderiv, Pi.add_apply]
  unfold T
  have hx : Integrable (fun y => (liftK K).op y (fderiv ℝ b (x - y)) x) :=
    (ContinuousLinearMap.apply ℝ G x).integrable_comp (intK (liftK K) (I h) x)
  have hm : Integrable (fun y => m • K.op y (b (x - y))) := (intK K h x).smul m
  rw [ContinuousLinearMap.integral_apply (intK (liftK K) (I h) x),
      ← integral_smul, ← integral_sub hx hm,
      ← integral_add (intK K hr x) (intK (momentK K) (I h) x)]
  · apply integral_congr_ae
    filter_upwards with y
    change K.op y (fderiv ℝ b (x-y) x) - m • K.op y (b (x-y)) =
      K.op y (radial m b (x-y)) + K.op y (fderiv ℝ b (x-y) y)
    simp only [radial, map_sub, map_smul]
    abel

theorem lower (k : ℕ) (h : ClassicalTo (k+1) m b) : ClassicalTo k m b := by
  induction k generalizing m b with
  | zero => exact base h
  | succ k ih =>
    rw [ClassicalTo] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem preserve (k : ℕ) (h : ClassicalTo k m b) : ClassicalTo k m (T K b) := by
  induction k generalizing F m with
  | zero => exact ordinary K (base h)
  | succ k ih =>
    have hd := classicalD k (lower k h)
    rw [ClassicalTo] at h ⊢
    refine ⟨ordinary K h.1, ?_⟩
    rw [radialT K h.1 (base h.2)]
    exact classicalPlus k (ih K h.2) (ih (momentK K) hd)

def scalarK (φ : SchwartzMap (E n) ℂ) : Kernel n ℂ ℂ where
  op y := ContinuousLinearMap.lsmul ℝ ℂ (φ y)
  cont := (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)).continuous.comp φ.continuous
  w y := ‖φ y‖
  pos _ := norm_nonneg _
  bound y z := (norm_mul (φ y) z).le
  moments k := φ.integrable_pow_mul volume k

end SymbolProof
open SymbolProof

theorem OMA.solution : type_of% @OMA.S_mo_408934_c2.main := by
  intro n m φ a
  exact ⟨fun h => ordinary (scalarK φ) h, fun h k => preserve (scalarK φ) k (h k)⟩
