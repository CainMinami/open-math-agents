import OMAStatements.S_mo_114224_c2

noncomputable section

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_114224_c2

namespace CovarianceShrinkage

private def Q (d b t : ℝ) := t ^ 2 * d - (2 * t) * b

private lemma clip_mem (d b : ℝ) : clipRatio d b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clipRatio
  split_ifs
  iterate 2 simp
  have h : 0 < d := by linarith
  exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩

private lemma minimum {d b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    d * (t - clipRatio d b) ^ 2 ≤ Q d b t - Q d b (clipRatio d b) := by
  have aux : 0 ≤ (d * clipRatio d b - b) * (t - clipRatio d b) := by
    unfold clipRatio
    split_ifs
    · exact mul_nonneg (by linarith) (by linarith [ht.1])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [ht.2])
    · rw [mul_div_cancel₀ _ (by linarith : d ≠ 0), sub_self, zero_mul]
  unfold Q
  linarith only [aux]

variable {p n : ℕ}

private lemma pairing_nonneg (A : Mat p) : 0 ≤ pairing A A :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _) p.cast_nonneg

private lemma expansion (A B R : Mat p) (t : ℝ) :
    loss A B R t = loss A B R 0 +
      Q (pairing (A - B) (A - B)) (pairing A (A - B) - pairing R (A - B)) t := by
  simp only [loss, pairing, blend, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Q, ← sub_div, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma contrast_bound (d g D b t r : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |(Q d g t - Q d g r) - (Q D b t - Q D b r)| ≤ |d - D| + 2 * |g - b| := by
  rw [show (Q d g t - Q d g r) - (Q D b t - Q D b r) =
    (t ^ 2 - r ^ 2) * (d - D) - 2 * ((t - r) * (g - b)) by unfold Q; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  gcongr
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_of_nonneg_of_le (sq_nonneg _)
      (pow_le_one₀ ht.1 ht.2) (sq_nonneg _) (pow_le_one₀ hr.1 hr.2))
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_of_nonneg_of_le ht.1 ht.2 hr.1 hr.2)

/- 先逐点比较三个二次式，分别对应可观测准则、总体风险和实际损失。 -/
private lemma comparison (d g h D G H : ℝ) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    let t := clipRatio d g
    let r := clipRatio D (G - H)
    let e := |d - D| + 2 * (|g - G| + |H|) + 2 * |h|
    |Q d (g - h) t - Q d (g - h) r| ≤ e ∧ D * (t - r) ^ 2 ≤ e := by
  intro t r e
  have ht := clip_mem d g
  have hr := clip_mem D (G - H)
  have h₁ : 0 ≤ Q d g r - Q d g t :=
    (mul_nonneg hd (sq_nonneg _)).trans (minimum hr)
  have h₂ : D * (t - r) ^ 2 ≤ Q D (G - H) t - Q D (G - H) r := minimum ht
  have h₃ := (abs_le.mp (contrast_bound d g D (G - H) t r ht hr)).1
  have h₄ := abs_le.mp (contrast_bound d g d (g - h) t r ht hr)
  rw [sub_self, abs_zero, zero_add, sub_sub_cancel] at h₄
  have h₅ : |g - (G - H)| ≤ |g - G| + |H| := sub_add g G H ▸ abs_add_le _ _
  have h₆ := mul_nonneg hD (sq_nonneg (t - r))
  dsimp only [e]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [h₂, h₃, h₄.2, h₅, h₆]
  · linarith only [h₁, h₄.1, abs_nonneg (d - D), abs_nonneg (g - G), abs_nonneg H]
  · linarith only [h₁, h₂, h₃, h₅, abs_nonneg h]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Study Ω}

private lemma measurable_estimate (hd : Integrable s.gap μ) (hg : Integrable s.score μ) :
    AEStronglyMeasurable s.estimate μ := by
  have hm : Measurable (fun x : ℝ × ℝ => clipRatio x.1 x.2) := by
    unfold clipRatio
    exact .ite (measurableSet_le measurable_snd measurable_const) measurable_const
      (.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
        (measurable_snd.div measurable_fst))
  exact (hm.comp_aemeasurable (hd.aemeasurable.prodMk hg.aemeasurable)).aestronglyMeasurable

private lemma risk_const (hs : s.valid μ) (t : ℝ) :
    s.risk μ (fun _ => t) = (∫ ω, s.base ω ∂μ) +
      Q (∫ ω, s.gap ω ∂μ) ((∫ ω, s.score ω ∂μ) - (∫ ω, s.proj ω ∂μ)) t := by
  obtain ⟨-, -, -, -, -, -, -, -, h₀, hd, hg, hh⟩ := hs
  unfold Study.risk
  simp_rw [expansion _ _ _ t]
  change (∫ ω, s.base ω + (t ^ 2 * s.gap ω - 2 * t * (s.score ω - s.proj ω)) ∂μ) = _
  rw [integral_add h₀, integral_sub, integral_const_mul, integral_const_mul, integral_sub hg hh]
  · rfl
  all_goals fun_prop

private lemma loss_integrable (hs : s.valid μ) (w : Ω → ℝ)
    (hw : AEStronglyMeasurable w μ) (hb : ∀ ω, w ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => loss (s.A ω) (s.B ω) s.R (w ω)) μ := by
  obtain ⟨-, -, -, -, -, -, -, -, h₀, hd, hg, hh⟩ := hs
  have h (ω) : ‖w ω ^ 2‖ ≤ 1 ∧ ‖2 * w ω‖ ≤ 2 := by
    simp only [Real.norm_eq_abs, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [(hb ω).1, (hb ω).2]
  simp_rw [expansion _ _ _ (w _)]
  exact h₀.add ((hd.bdd_mul (hw.pow 2) (.of_forall fun ω => (h ω).1)).sub
    ((hg.sub hh).bdd_mul (hw.const_mul 2) (.of_forall fun ω => (h ω).2)))

private def error (s : Study Ω) (μ : Measure Ω) (ω : Ω) : ℝ :=
  |s.gap ω - ∫ x, s.gap x ∂μ| +
    2 * (|s.score ω - ∫ x, s.score x ∂μ| + |∫ x, s.proj x ∂μ|) + 2 * |s.proj ω|

variable [IsProbabilityMeasure μ]

private lemma finite_bounds (hs : s.valid μ) :
    |s.risk μ s.estimate - s.risk μ (fun _ => s.oracle μ)| ≤ bound s μ ∧
    (∫ ω, s.gap ω ∂μ) * (∫ ω, (s.estimate ω - s.oracle μ) ^ 2 ∂μ) ≤ bound s μ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, hg, hh⟩ := id hs
  have he : Integrable (error s μ) μ := by unfold error; fun_prop
  have heb : ∫ ω, error s μ ω ∂μ ≤ bound s μ := by
    unfold error bound deviation
    simp (disch := fun_prop) only [integral_add, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    linarith only [abs_integral_le_integral_abs (μ := μ) (f := s.proj)]
  have hc (ω : Ω) := comparison (s.gap ω) (s.score ω) (s.proj ω)
    (∫ x, s.gap x ∂μ) (∫ x, s.score x ∂μ) (∫ x, s.proj x ∂μ)
    (pairing_nonneg _) (integral_nonneg fun _ => pairing_nonneg _)
  constructor
  · unfold Study.risk
    rw [← integral_sub
      (loss_integrable hs s.estimate (measurable_estimate hd hg) fun _ => clip_mem _ _)
      (loss_integrable hs (fun _ => s.oracle μ) aestronglyMeasurable_const fun _ => clip_mem _ _)]
    refine (norm_integral_le_of_norm_le (G := ℝ) he (.of_forall fun ω => ?_)).trans heb
    rw [expansion, expansion _ _ _ (s.oracle μ), add_sub_add_left_eq_sub]
    exact (hc ω).1
  · rw [← integral_const_mul]
    exact (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg
      (integral_nonneg fun _ => pairing_nonneg _) (sq_nonneg _)) he
      (.of_forall fun ω => (hc ω).2)).trans heb

private lemma oracle_result : oracleInequality := by
  intro Ω _ μ _ s hs
  obtain ⟨-, -, -, -, -, -, -, hpsd, -, hd, hg, -⟩ := id hs
  refine ⟨clip_mem _ _, fun t ht => ?_, measurable_estimate hd hg, fun ω => ?_, finite_bounds hs⟩
  · rw [risk_const hs, risk_const hs]
    have h : 0 ≤ ∫ ω, s.gap ω ∂μ := integral_nonneg fun _ => pairing_nonneg _
    exact add_le_add_right (sub_nonneg.mp ((mul_nonneg h (sq_nonneg _)).trans (minimum ht))) _
  · have hw : s.estimate ω ∈ Set.Icc (0 : ℝ) 1 := clip_mem _ _
    exact ⟨hw, ((hpsd ω).1.smul (sub_nonneg.mpr hw.2)).add ((hpsd ω).2.smul hw.1)⟩

private lemma positive_result : consistentCombination := by
  intro Ω _ μ _ s hs _ _ _ hd hg hh
  have hb : Tendsto (fun k => bound (s k) (μ k)) atTop (𝓝 0) := by
    simpa only [bound, add_zero, mul_zero] using
      (hd.add (hg.const_mul (2 : ℝ))).add (hh.const_mul (4 : ℝ))
  refine ⟨squeeze_zero_norm (fun k => (finite_bounds (hs k)).1) hb, fun ⟨c, hc, hc'⟩ => ?_⟩
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    (by simpa using hb.div_const c)
  filter_upwards [hc'] with k hk
  rw [le_div_iff₀' hc]
  exact (mul_le_mul_of_nonneg_right hk (integral_nonneg fun _ => sq_nonneg _)).trans
    (finite_bounds (hs k)).2

/- 反例。每个向量的坐标相同。第一个比特标记稀有事件，第二个比特给出对称符号。 -/
private def flat (p : ℕ) (u : ℝ) : Mat p := Matrix.of fun _ _ => u

private lemma flat_psd (p : ℕ) {u : ℝ} (hu : 0 ≤ u) : (flat p u).PosSemidef := by
  convert (Matrix.posSemidef_vecMulVec_self_star (1 : Fin p → ℝ)).smul hu
  ext
  simp [flat, Matrix.vecMulVec]

private def mass (q : ℝ) (a : Atom) := (if a.1 then q else 1 - q) / 2

private def draw (p : ℕ) (u v : ℝ) (a : Atom) : Vec p :=
  fun _ => if a.2 then Real.sqrt (if a.1 then v else u) else -Real.sqrt (if a.1 then v else u)

private def world (p : ℕ) (q a b c d r : ℝ) : Model p where
  mass := mass q
  left := draw p a b
  right := draw p c d
  R := flat p r

private lemma mass_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a : Atom) : 0 ≤ mass q a := by
  unfold mass
  split <;> linarith [hq.1, hq.2]

private lemma draw_center (q u v : ℝ) (i : Fin p) :
    (∑ a, mass q a * draw p u v a i) = 0 := by
  rw [Fintype.sum_prod_type]
  simp [mass, draw]

private lemma draw_product {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a : Atom) (i j : Fin p) :
    draw p u v a i * draw p u v a j = if a.1 then v else u := by
  have h : 0 ≤ if a.1 then v else u := by split <;> assumption
  unfold draw
  split <;> simp [Real.mul_self_sqrt h]

private lemma draw_cov (q : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i j : Fin p) :
    (∑ a, mass q a * (draw p u v a i * draw p u v a j)) = (1 - q) * u + q * v := by
  simp [draw_product hu hv, Fintype.sum_prod_type, mass]
  ring

private lemma world_valid (p : ℕ) {q a b c d r : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (h₁ : (1 - q) * a + q * b = r)
    (h₂ : (1 - q) * c + q * d = r) : (world p q a b c d r).valid := by
  refine ⟨mass_nonneg hq, ?_, flat_psd p hr, fun i => ⟨draw_center q a b i, draw_center q c d i⟩,
    fun i j => ⟨(draw_cov q ha hb i j).trans h₁, (draw_cov q hc hd i j).trans h₂⟩⟩
  simp [world, mass, Fintype.sum_prod_type]

private lemma sample_eq {u v : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (x : Fin n → Atom) (hx : ∀ i, (x i).1 = false ∨ v = u) :
    sampleCov (draw p u v ∘ x) = flat p u := by
  ext i j
  have h (k : Fin n) : draw p u v (x k) i * draw p u v (x k) j = u := by
    rw [draw_product hu hv]
    rcases hx k with h | h <;> simp [h]
  simp [sampleCov, flat, h, hn.ne']

private lemma flat_loss (hp : 0 < p) (u v r t : ℝ) :
    loss (flat p u) (flat p v) (flat p r) t =
      (p : ℝ) * ((1 - t) * u + t * v - r) ^ 2 := by
  simp [loss, pairing, blend, flat]
  field_simp

private lemma left_exact {q u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    (world p q u u v 0 u).risk (fun _ _ => 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  simp [world, sample_eq (by omega : 0 < 2 * p) hu hu x, loss, blend, pairing]

private lemma right_exact {q u v z : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    (world p q u z v v v).risk (fun _ _ => 1) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  simp [world, sample_eq hp hv hv y, loss, blend, pairing]

private def ordinary (q : ℝ) (a : Atom) := if a.1 = false then mass q a else 0

/- 两个实验中所有样本都未发生稀有事件时，原始数据逐项相同。 -/
private lemma common_bound {q u v z : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hchance : (1 : ℝ) / 2 ≤ (1 - q) ^ (2 * p + p))
    (f g : Rule p) (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ x y, 0 ≤ g x y)
    (hc : ∀ (x : Fin (2 * p) → Atom) (y : Fin p → Atom),
      (∀ i, (x i).1 = false) → (∀ i, (y i).1 = false) →
      1 / 2 ≤ f (draw p u u ∘ x) (draw p v 0 ∘ y) +
        g (draw p u u ∘ x) (draw p v 0 ∘ y)) :
    1 / 4 ≤ (world p q u u v 0 u).expect f + (world p q u z v v v).expect g := by
  have hm (n) (x : Fin n → Atom) : 0 ≤ ∏ i, mass q (x i) :=
    Finset.prod_nonneg fun _ _ => mass_nonneg hq _
  have hs (n) : (∑ x : Fin n → Atom, ∏ i, ordinary q (x i)) = (1 - q) ^ n := by
    rw [← Fintype.sum_pow, Fintype.sum_prod_type]
    simp [ordinary, mass]
  refine le_trans (b := ∑ x : Fin (2 * p) → Atom, ∑ y : Fin p → Atom,
    (∏ i, ordinary q (x i)) * (∏ j, ordinary q (y j)) * (1 / 2)) ?_ ?_
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, ← pow_add]
    linarith
  unfold Model.expect
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  simp only [ordinary, Fintype.prod_ite_zero, world, ← mul_add]
  split_ifs with hx hy
  · have he₁ : draw p u z ∘ x = draw p u u ∘ x := by
      funext i j
      simp [draw, hx i]
    have he₂ : draw p v v ∘ y = draw p v 0 ∘ y := by
      funext i j
      simp [draw, hy i]
    rw [he₁, he₂]
    exact mul_le_mul_of_nonneg_left (hc x y hx hy) (mul_nonneg (hm _ _) (hm _ _))
  all_goals
    simp only [zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (hm _ _) (hm _ _)) (add_nonneg (hf _ _) (hg _ _))

private lemma two_squares (t : ℝ) : (1 : ℝ) / 2 ≤ (t - 0) ^ 2 + (t - 1) ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma separation {u v t : ℝ} (hp : 0 < p) (hv : v = u + 1) :
    1 / 2 ≤ loss (flat p u) (flat p v) (flat p u) t +
      loss (flat p u) (flat p v) (flat p v) t := by
  rw [flat_loss hp, flat_loss hp, ← mul_add, hv]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (mod_cast hp))
  exact (two_squares t).trans_eq (by ring)

private lemma negative_result : obstruction := by
  intro p hp
  have hp' : (1 : ℝ) ≤ p := mod_cast hp
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 6 * p := ⟨_, rfl⟩
  have hv0 : 0 < v := by linarith
  have hu : 0 ≤ v - 1 := by linarith
  have hz : 0 ≤ 2 * v - 1 := by linarith
  have hq : v⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hqv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv0.ne'
  have hchance : (1 : ℝ) / 2 ≤ (1 - v⁻¹) ^ (2 * p + p) := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith [hq.2]) _)
    subst v
    push_cast
    linarith
  refine ⟨world p v⁻¹ (v - 1) (v - 1) v 0 (v - 1), world p v⁻¹ (v - 1) (2 * v - 1) v v v,
    world_valid p hq hu hu hv0.le le_rfl hu (by ring) (by linear_combination -hqv),
    world_valid p hq hu hz hv0.le hv0.le hv0.le (by linear_combination hqv) (by ring),
    left_exact hp hu, right_exact hp hv0.le, fun w =>
    ⟨common_bound hq hchance _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      fun _ _ _ _ => two_squares _,
    common_bound hq hchance _ _ (fun _ _ => pairing_nonneg _) (fun _ _ => pairing_nonneg _)
      fun x y hx hy => ?_⟩⟩
  dsimp only [world]
  rw [sample_eq (by omega : 0 < 2 * p) hu hu x (fun i => Or.inl (hx i)),
    sample_eq hp hv0.le le_rfl y (fun j => Or.inl (hy j))]
  exact separation hp (by ring)

end CovarianceShrinkage
end

theorem OMA.solution : type_of% @OMA.S_mo_114224_c2.main :=
  ⟨CovarianceShrinkage.oracle_result, CovarianceShrinkage.positive_result,
    CovarianceShrinkage.negative_result⟩
