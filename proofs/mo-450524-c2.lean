import OMAStatements.S_mo_450524_c2
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OMA.S_mo_450524_c2
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {μ σ : ℝ → ℝ} {K L : ℝ≥0}

private abbrev E (W : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (x : ℝ) (h : ℝ≥0) (k : ℕ) :=
  fun ω => euler μ σ x h (fun s => W s ω) k

private abbrev D (W : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (k : ℕ) :=
  fun ω => W (k • h + h) ω - W (k • h) ω

omit [MeasurableSpace Ω] in
private lemma past (hm : LipschitzWith K μ) (hs : LipschitzWith L σ)
    (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (h t : ℝ≥0) (k : ℕ) (hk : k • h ≤ t) :
    ∃ f : (Set.Iic t → ℝ) → ℝ, Measurable f ∧
      ∀ ω, f (fun s => W s ω) = E W μ σ x h k ω := by
  induction k with
  | zero => exact ⟨fun _ => x, measurable_const, fun _ => rfl⟩
  | succ k ih =>
    rw [succ_nsmul] at hk
    have hi : k • h ≤ t := le_trans (le_self_add) hk
    obtain ⟨f, hf, he⟩ := ih hi
    refine ⟨fun w => f w + (h : ℝ) * μ (f w) +
      (w ⟨k • h + h, hk⟩ - w ⟨k • h, hi⟩) * σ (f w), ?_, ?_⟩
    · have := hm.continuous.measurable
      have ms := hs.continuous.measurable
      fun_prop
    · intro ω
      dsimp only
      rw [he]
      rfl

omit [IsProbabilityMeasure P] in
private lemma independent (hw : IsPreBrownianReal W P) (hm : LipschitzWith K μ)
    (hs : LipschitzWith L σ) (x y : ℝ) (h : ℝ≥0) (k : ℕ)
    (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    IndepFun (D W h k) (fun ω => g (E W μ σ x h k ω, E W μ σ y h k ω)) P := by
  obtain ⟨f, hf, ef⟩ := past hm hs W x h (k • h) k le_rfl
  obtain ⟨q, hq, eq⟩ := past hm hs W y h (k • h) k le_rfl
  have hi := (hw.indepFun_shift (k • h)).comp (measurable_pi_apply h)
    (hg.comp (hf.prodMk hq))
  simpa only [Function.comp_def, ef, eq, D] using hi

private lemma lipInt {f : ℝ → ℝ} (hf : LipschitzWith K f)
    {a : Ω → ℝ} (ha : Integrable a P) : Integrable (fun ω => f (a ω)) P := by
  apply ((ha.abs.const_mul (K : ℝ)).add (integrable_const |f 0|)).mono'
    (hf.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable)
  filter_upwards with ω
  have h := hf.dist_le_mul (a ω) 0
  simp only [Real.dist_eq, sub_zero] at h
  simpa [Real.norm_eq_abs] using
    (abs_sub_le (f (a ω)) (f 0) 0).trans (add_le_add_left h |f 0 - 0|)

private lemma eint (hw : IsPreBrownianReal W P) (hm : LipschitzWith K μ)
    (hs : LipschitzWith L σ) (x : ℝ) (h : ℝ≥0) (k : ℕ) :
    Integrable (E W μ σ x h k) P := by
  induction k with
  | zero => exact integrable_const x
  | succ k ih =>
    have hi := independent hw hm hs x x h k (fun p => σ p.1)
      (hs.continuous.measurable.comp measurable_fst)
    have hd : Integrable (D W h k) P := (hw.integrable_eval _).sub (hw.integrable_eval _)
    exact (ih.add ((lipInt hm ih).const_mul (h : ℝ))).add
      (hi.integrable_mul hd (lipInt hs ih))

private def signedDiff (σ : ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ p.1 then σ p.1 - σ p.2 else σ p.2 - σ p.1

private lemma step (hm : LipschitzWith K μ) (a b z : ℝ) (h : ℝ≥0) :
    (1 - ((K : ℝ) + 1) * h) * |a - b| + z * signedDiff σ (a,b) ≤
      |(a + h * μ a + z * σ a) - (b + h * μ b + z * σ b)| := by
  have hl := hm.dist_le_mul a b
  simp only [Real.dist_eq] at hl
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) h.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hl) h.coe_nonneg
  simp only [signedDiff]
  split
  next hab =>
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h₁ h₂ ⊢
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg h.coe_nonneg (sub_nonneg.mpr hab)]
  next hab =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))] at h₁ h₂ ⊢
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_nonneg h.coe_nonneg (sub_nonneg.mpr (le_of_not_ge hab))]

private lemma bound (hw : IsPreBrownianReal W P) (hm : LipschitzWith K μ)
    (hs : LipschitzWith L σ) (x y : ℝ) (h : ℝ≥0)
    (hp : 0 ≤ 1 - ((K : ℝ) + 1) * h) (k : ℕ) :
    (1 - ((K : ℝ) + 1) * h)^k * |x - y| ≤
      ∫ ω, |E W μ σ x h k ω - E W μ σ y h k ω| ∂P := by
  induction k with
  | zero => simp [E, euler]
  | succ k ih =>
    let a := E W μ σ x h k
    let b := E W μ σ y h k
    let g := fun ω => signedDiff σ (a ω, b ω)
    have ms := hs.continuous.measurable
    have mg : Measurable (signedDiff σ) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        ((ms.comp measurable_fst).sub (ms.comp measurable_snd))
        ((ms.comp measurable_snd).sub (ms.comp measurable_fst))
    have ia : Integrable a P := eint hw hm hs x h k
    have ib : Integrable b P := eint hw hm hs y h k
    have ig : Integrable g P := by
      apply ((lipInt hs ia).sub (lipInt hs ib)).abs.mono'
        (mg.comp_aemeasurable (ia.aemeasurable.prodMk ib.aemeasurable)).aestronglyMeasurable
      filter_upwards with ω
      simp only [Function.comp_apply, signedDiff, Real.norm_eq_abs, Pi.sub_apply]
      split <;> simp [abs_sub_comm]
    have hd : Integrable (D W h k) P := (hw.integrable_eval _).sub (hw.integrable_eval _)
    have hi : IndepFun (D W h k) g P := independent hw hm hs x y h k _ mg
    have iz : Integrable (fun ω => D W h k ω * g ω) P := hi.integrable_mul hd ig
    have hz : (∫ ω, D W h k ω * g ω ∂P) = 0 := by
      rw [hi.integral_fun_mul_eq_mul_integral hd.aestronglyMeasurable ig.aestronglyMeasurable]
      unfold D
      rw [integral_sub (hw.integrable_eval _) (hw.integrable_eval _),
        hw.integral_eval, hw.integral_eval, sub_zero, zero_mul]
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih hp).trans ?_
    have il := (ia.sub ib).abs.const_mul (1 - ((K : ℝ) + 1) * h)
    have ir := ((eint hw hm hs x h (k+1)).sub (eint hw hm hs y h (k+1))).abs
    have cmp := integral_mono (il.add iz) ir
      (fun ω => step (σ := σ) hm (a ω) (b ω) (D W h k ω) h)
    simp only [Pi.add_apply] at cmp
    rw [integral_add il iz, hz, add_zero, integral_const_mul] at cmp
    exact cmp

end
end OMA.S_mo_450524_c2

open OMA.S_mo_450524_c2

theorem OMA.solution : type_of% @OMA.S_mo_450524_c2.main := by
  intro μ σ K L hm hs δ _
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro Ω m P p W hW X hX x y _ _ t _
  have hw := hW.toIsPreBrownianReal
  obtain ⟨ix, hx⟩ := (hX x).2.2 t
  obtain ⟨iy, hy⟩ := (hX y).2.2 t
  let B := (K : ℝ) + 1
  let C := ∫ ω, |X x t ω - X y t ω| ∂P
  have left := (Real.tendsto_one_add_div_pow_exp (-B * t)).mul_const |x-y|
  have right := (hx.add hy).add_const C
  rw [zero_add, zero_add] at right
  apply le_of_tendsto_of_tendsto left right
  obtain ⟨N, hN⟩ := exists_nat_gt (B * (t : ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : B * (t : ℝ) < n := hN.trans_le (by exact_mod_cast hn)
  have np : 0 < (n : ℝ) := lt_of_le_of_lt (by unfold B; positivity) hn'
  have eq : 1 + -B * (t : ℝ) / n = 1 - B * ((t / n : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast, neg_mul, neg_div, sub_eq_add_neg, mul_div_assoc]
  have hp : 0 ≤ 1 - B * ((t / n : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one np).mpr hn'.le)
  rw [eq]
  refine (bound hw hm hs x y (t / n) hp n).trans ?_
  have ia := eint hw hm hs x (t / n) n
  have ib := eint hw hm hs y (t / n) n
  unfold C
  erw [← integral_add (ia.sub ix).abs (ib.sub iy).abs,
    ← integral_add ((ia.sub ix).abs.add (ib.sub iy).abs) (ix.sub iy).abs]
  apply integral_mono (ia.sub ib).abs (((ia.sub ix).abs.add (ib.sub iy).abs).add (ix.sub iy).abs)
  intro ω
  let a := E W μ σ x (t / n) n ω
  let b := E W μ σ y (t / n) n ω
  change |a - b| ≤ |a - X x t ω| + |b - X y t ω| + |X x t ω - X y t ω|
  rw [abs_sub_comm b]
  linarith [abs_sub_le a (X x t ω) b, abs_sub_le (X x t ω) (X y t ω) b]
