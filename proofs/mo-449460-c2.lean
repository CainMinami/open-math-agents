import OMAStatements.S_mo_449460_c2

open MeasureTheory Set
namespace OMA.S_mo_449460_c2
noncomputable section

local instance clockFinite (t : ℝ) : IsFiniteMeasure (clock t) := by
  unfold clock
  infer_instance
local instance markProb : IsProbabilityMeasure unitMark := by
  constructor
  simp [unitMark, Real.volume_Ioc]
local instance cubeFinite (T : ℝ) (n : ℕ) : IsFiniteMeasure (cube T n) := by
  induction n with
  | zero => rw [cube]; infer_instance
  | succ n ih => rw [cube]; infer_instance
local instance simplexFinite (T t : ℝ) (n : ℕ) : IsFiniteMeasure (simplex T t n) := by
  unfold simplex
  infer_instance

private lemma push_m : Measurable (fun a : (ℝ × ℝ) × Stream => push a.1 a.2) := by
  apply measurable_pi_lambda
  rintro (_ | i) <;> simp only [push] <;> fun_prop

private lemma shift_m : Measurable shift := by unfold shift; fun_prop

private lemma ord_m {α : Type} [MeasurableSpace α] (n : ℕ) {t : α → ℝ} {p : α → Stream}
    (ht : Measurable t) (hp : Measurable p) : MeasurableSet {a | ordered n (t a) (p a)} := by
  induction n generalizing t p with
  | zero => simp [ordered]
  | succ n ih =>
    simp only [ordered, mem_Ioc, ofPred_and]
    exact ((measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) ht)).inter (ih (by fun_prop) (shift_m.comp hp))

/- 先对首个剩余时间和标记积分，余下 n 个点落在更小的时间单纯形上。 -/
private lemma step_int {T t : ℝ} (ht : t ≤ T) (n : ℕ) (F : Stream → ℝ)
    (hF : Measurable F) (hi : Integrable F (simplex T t (n+1))) :
    (∫ p, F p ∂simplex T t (n+1)) =
    ∫ q, ∫ p, F (push q p) ∂simplex T q.1 n ∂(clock t).prod unitMark := by
  let A := {p : Stream | ordered (n+1) t p}
  have hA : MeasurableSet A := ord_m _ measurable_const measurable_id
  have h : Integrable (A.indicator F) (cube T (n+1)) :=
    (integrable_indicator_iff hA).2 hi
  have hm := hF.indicator hA
  change (∫ p in A, F p ∂cube T (n+1)) = _
  rw [← integral_indicator hA, cube, integral_map push_m.aemeasurable hm.aestronglyMeasurable]
  rw [cube] at h
  rw [integral_prod (fun a => A.indicator F (push a.1 a.2)) ((integrable_map_measure hm.aestronglyMeasurable
    push_m.aemeasurable).mp h)]
  have he : clock t = (clock T).restrict (Ioc 0 t) := by
    rw [clock, clock, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht)]
  rw [he, Measure.restrict_prod_eq_prod_univ,
    ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q.1 ∈ Ioc 0 t
  · rw [indicator_of_mem (show q ∈ Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ) from ⟨hq,trivial⟩),
        simplex, ← integral_indicator (show MeasurableSet {p | ordered n q.1 p} from
          ord_m n measurable_const measurable_id)]
    apply integral_congr_ae
    filter_upwards with p
    have eq : shift (push q p) = p := rfl
    by_cases ho : ordered n q.1 p <;> simp [A, ordered, push, hq.1, hq.2, eq, ho]
  · simp [A, indicator, ordered, push, hq]

private lemma mass {T t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    (simplex T t n).real univ = t ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simp [simplex, ordered, cube, Measure.real]
  | succ n ih =>
    have e := step_int ht.2 n (fun _ => 1) measurable_const (integrable_const _)
    simp only [integral_const, smul_eq_mul, mul_one] at e
    rw [e, integral_fun_fst (fun s => (simplex T s n).real univ), probReal_univ, one_smul, clock]
    trans ∫ s in Ioc 0 t, s ^ n / (n.factorial : ℝ)
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        ih ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [integral_div, ← intervalIntegral.integral_of_le ht.1, integral_pow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, zero_pow (by omega), sub_zero,
      div_div]

/- 路径泛函可随跳数指数增长，单纯形体积中的阶乘保证绝对可积。 -/
private lemma split_sum {T t M K : ℝ} (ht : t ∈ Icc 0 T) (_hM : 0 ≤ M) (_hK : 0 ≤ K)
    (F : Path → ℝ) (hm : Measurable F)
    (hb : ∀ n p, ordered n t p → ‖F (n,p)‖ ≤ M * K ^ n) :
    Integrable F (poisson T t) ∧
    Real.exp t * (∫ p, F p ∂poisson T t) =
      ∑' n, ∫ p, F (n,p) ∂simplex T t n := by
  have ha : ∀ n, ∀ᵐ p ∂simplex T t n, ‖F (n,p)‖ ≤ M * K ^ n := by
    intro n
    exact (ae_restrict_mem (ord_m n (measurable_const (a := t)) measurable_id)).mono
      (fun p hp => hb n p hp)
  have hi : Integrable F (history T t) := by
    apply integrable_sum_measure
    · intro n
      rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
      exact (integrable_const _).mono' (hm.comp (by fun_prop)).aestronglyMeasurable (ha n)
    · refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun p => norm_nonneg _))
        ?_ ((Real.summable_pow_div_factorial (K*t)).mul_left M)
      intro n
      rw [integral_map (by fun_prop) hm.norm.aestronglyMeasurable]
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => norm_nonneg _)
        (integrable_const _) (ha n)).trans ?_
      rw [integral_const, mass ht, smul_eq_mul, mul_pow]
      exact le_of_eq (by ring)
  constructor
  · exact hi.smul_measure ENNReal.ofReal_ne_top
  · rw [poisson, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    unfold history at *
    rw [integral_sum_measure hi]
    exact tsum_congr fun n => integral_map (by fun_prop) hm.aestronglyMeasurable

private lemma prob {T t : ℝ} (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (poisson T t) := by
  have h := (split_sum ht zero_le_one zero_le_one (fun _ => 1)
    measurable_const (by simp)).2
  simp only [integral_const, smul_eq_mul, mul_one, mass ht] at h
  have he : (∑' n, t ^ n / n.factorial) = Real.exp t := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he] at h
  exact isProbabilityMeasure_iff_real.mpr (mul_left_cancel₀
    (Real.exp_pos t).ne' (h.trans (mul_one _).symm))


private structure Bounds (L : Flight) (T M K : ℝ) : Prop where
  hm : 0 ≤ M
  hk : 0 ≤ K
  ms : Measurable L.start
  mm : Measurable L.move
  mw : Measurable L.weight
  bs : ∀ a : ℝ × State, a.1 ∈ Icc 0 T → ‖L.start a‖ ≤ M
  bw : ∀ (a : ℝ × State) (q : ℝ × ℝ), a.1 ∈ Icc 0 T → q.1 ∈ Ioc 0 a.1 →
    ‖L.weight (a,q)‖ ≤ K

variable {T M K : ℝ} {L : Flight}

private lemma pay_m (h : Bounds L T M K) (n : ℕ) {α : Type} [MeasurableSpace α]
    {a : α → ℝ × State} {p : α → Stream} (ha : Measurable a) (hp : Measurable p) :
    Measurable (fun b => payoff L n (a b) (p b)) := by
  induction n generalizing a p with
  | zero => exact h.ms.comp ha
  | succ n ih =>
    simp only [payoff]
    have hq : Measurable (fun b => (a b, p b 0)) := by fun_prop
    exact (h.mw.comp hq).mul (ih (Measurable.prodMk (by fun_prop) (h.mm.comp hq))
      (shift_m.comp hp))

private lemma pay_bound (h : Bounds L T M K) (n : ℕ) {a : ℝ × State}
    (ht : a.1 ∈ Icc 0 T) (p : Stream) (hp : ordered n a.1 p) :
    ‖payoff L n a p‖ ≤ M * K ^ n := by
  induction n generalizing a p with
  | zero => simpa [payoff] using h.bs a ht
  | succ n ih =>
    rw [ordered] at hp
    rw [payoff, norm_mul, pow_succ, ← mul_assoc, mul_comm _ K]
    exact mul_le_mul (h.bw a _ ht hp.1)
      (ih ⟨hp.1.1.le, hp.1.2.trans ht.2⟩ _ hp.2) (norm_nonneg _) h.hk

private def part (T : ℝ) (L : Flight) (n : ℕ) (a : ℝ × State) :=
  ∫ p, payoff L n a p ∂simplex T a.1 n

private lemma part_m (h : Bounds L T M K) (n : ℕ) : Measurable (part T L n) := by
  let F := fun (a : ℝ × State) => {p | ordered n a.1 p}.indicator (payoff L n a)
  have hm : Measurable (Function.uncurry F) := by
    have hs : MeasurableSet {b : (ℝ × State) × Stream | ordered n b.1.1 b.2} :=
      ord_m _ (by fun_prop) measurable_snd
    exact (pay_m h n measurable_fst measurable_snd).indicator hs
  have e : part T L n = fun a => ∫ p, F a p ∂cube T n := by
    funext a
    exact (integral_indicator (show MeasurableSet {p | ordered n a.1 p} from
      ord_m _ measurable_const measurable_id)).symm
  rw [e]
  exact (hm.stronglyMeasurable.integral_prod_right (ν := cube T n)).measurable

private lemma pay_ae (h : Bounds L T M K) (n : ℕ) {a : ℝ × State}
    (ht : a.1 ∈ Icc 0 T) :
    ∀ᵐ p ∂simplex T a.1 n, ‖payoff L n a p‖ ≤ M * K ^ n :=
  (ae_restrict_mem (ord_m n (measurable_const (a := a.1)) measurable_id)).mono
    fun p hp => pay_bound h n ht p hp

private lemma part_bound (h : Bounds L T M K) (n : ℕ) {a : ℝ × State}
    (ht : a.1 ∈ Icc 0 T) :
    ‖part T L n a‖ ≤ M * ((K*T)^n / n.factorial) := by
  refine (norm_integral_le_of_norm_le_const (pay_ae h n ht)).trans ?_
  rw [mass ht]
  have := h.hm
  have := h.hk
  calc
    _ ≤ M * K ^ n * (T ^ n / n.factorial) := by
      gcongr
      · exact ht.1
      · exact ht.2
    _ = _ := by rw [mul_pow]; ring

private lemma part_step (h : Bounds L T M K) (n : ℕ) {a : ℝ × State}
    (ht : a.1 ∈ Icc 0 T) :
    part T L (n+1) a = ∫ q, L.weight (a,q) * part T L n (q.1, L.move (a,q))
      ∂(clock a.1).prod unitMark := by
  have hm : Measurable (payoff L (n+1) a) := pay_m h _ measurable_const measurable_id
  have hi : Integrable (payoff L (n+1) a) (simplex T a.1 (n+1)) :=
    (integrable_const _).mono' hm.aestronglyMeasurable (pay_ae h _ ht)
  rw [part, step_int ht.2 _ _ hm hi]
  apply integral_congr_ae
  filter_upwards with q
  simp only [payoff, part, push, integral_const_mul]
  rfl

private lemma expansion (h : Bounds L T M K) {a : ℝ × State} (ht : a.1 ∈ Icc 0 T) :
    Integrable (fun p : Path => payoff L p.1 a p.2) (poisson T a.1) ∧
    value T L a.1 a.2 = ∑' n, part T L n a := by
  exact split_sum ht h.hm h.hk (fun p => payoff L p.1 a p.2)
    (measurable_from_prod_countable_right fun n => pay_m h n measurable_const measurable_id)
    (fun n p hp => pay_bound h n ht p hp)

/- 统一按首次跳跃分解。换向过程的权为 1，带势波的权由时长和势相乘得到。 -/
private lemma renewal (h : Bounds L T M K) {a : ℝ × State} (ht : a.1 ∈ Icc 0 T) :
    Integrable (fun p : Path => payoff L p.1 a p.2) (poisson T a.1) ∧
    Integrable (fun q : ℝ × ℝ => L.weight (a,q) * value T L q.1 (L.move (a,q)))
      ((clock a.1).prod unitMark) ∧
    value T L a.1 a.2 = L.start a +
      ∫ q, L.weight (a,q) * value T L q.1 (L.move (a,q)) ∂(clock a.1).prod unitMark := by
  let μ := (clock a.1).prod unitMark
  let F := fun (n : ℕ) (q : ℝ × ℝ) => L.weight (a,q) * part T L n (q.1, L.move (a,q))
  let B := fun n : ℕ => M * ((K*T)^n / n.factorial)
  have hs : Summable B := (Real.summable_pow_div_factorial _).mul_left _
  have hs' : Summable (fun n => K * B n) := hs.mul_left _
  have hq : ∀ᵐ q ∂μ, q.1 ∈ Ioc 0 a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hm : ∀ n, Measurable (F n) := by
    intro n
    exact (h.mw.comp (measurable_const.prodMk measurable_id)).mul
      ((part_m h n).comp (measurable_fst.prodMk
        (h.mm.comp (measurable_const.prodMk measurable_id))))
  have hb : ∀ᵐ q ∂μ, ∀ n, ‖F n q‖ ≤ K * B n := by
    filter_upwards [hq] with q hq'
    intro n
    simp only [F, norm_mul]
    exact mul_le_mul (h.bw a q ht hq')
      (part_bound h n (a := (q.1,L.move (a,q))) ⟨hq'.1.le, hq'.2.trans ht.2⟩)
      (norm_nonneg _) h.hk
  have hi : ∀ n, Integrable (F n) μ := fun n =>
    (integrable_const (K * B n)).mono' (hm n).aestronglyMeasurable
      (hb.mono fun q hq' => hq' n)
  have hsum : Summable (fun n => ∫ q, ‖F n q‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun q => norm_nonneg _))
      ?_ (hs'.mul_right (μ.real univ))
    intro n
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => norm_nonneg _)
      (integrable_const _) (hb.mono fun q hq' => hq' n)).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  have he : (fun q => ∑' n, F n q) =ᵐ[μ]
      (fun q => L.weight (a,q) * value T L q.1 (L.move (a,q))) := by
    filter_upwards [hq] with q hq'
    rw [(expansion h (a := (q.1,L.move (a,q))) ⟨hq'.1.le, hq'.2.trans ht.2⟩).2]
    exact tsum_mul_left
  refine ⟨(expansion h ht).1, ?_, ?_⟩
  · refine Integrable.congr ?_ he
    refine (integrable_const (∑' n, K * B n)).mono'
      (Measurable.tsum hm).aestronglyMeasurable ?_
    filter_upwards [hb] with q hq'
    have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (F n q)) hq' hs'
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hq' hs')
  · have hparts : Summable (fun n => part T L n a) :=
      Summable.of_norm_bounded hs (fun n => part_bound h n ht)
    rw [(expansion h ht).2, hparts.tsum_eq_zero_add, ← integral_congr_ae he,
      ← (hasSum_integral_of_summable_integral_norm hi hsum).tsum_eq]
    congr 1
    · simp [part, payoff, simplex, ordered, cube]
    · exact tsum_congr fun n => part_step h n ht


private lemma kac_bounds {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M)
    (T : ℝ) : Bounds (kacFlight f) T M 1 := by
    refine ⟨(norm_nonneg _).trans (hb 0), zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
    · exact hf.comp (by fun_prop)
    · simp only [kacFlight]; fun_prop
    · exact measurable_const
    · exact fun a _ => hb _
    · simp [kacFlight]

private lemma telegraph {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    Integrable (fun p : Path => payoff (kacFlight f) p.1 (t,x,v) p.2) (poisson T t) ∧
    Real.exp t * kac T f t x v = f (x + v*t) +
      ∫ s, Real.exp s * kac T f s (x + v*(t-s)) (-v) ∂clock t := by
  have r := renewal (kac_bounds hf hb T) (a := (t,x,v)) ht
  refine ⟨r.1, r.2.2.trans ?_⟩
  congr 1
  simp only [kacFlight, one_mul, value, kac]
  exact (integral_fun_fst (ν := unitMark) (μ := clock t)
    (fun s => Real.exp s * kac T f s (x + v*(t-s)) (-v))).trans
      (by rw [probReal_univ, one_smul]; rfl)

private lemma dmt_bounds {w V : ℝ × ℝ → ℝ} (c : ℝ) (hw : Measurable w)
    (hv : Measurable V) (bw : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖w q‖ ≤ M)
    (bv : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖V q‖ ≤ K)
    (hT : 0 ≤ T) : Bounds (dmtFlight c w V) T M (T*K) := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hK := (norm_nonneg _).trans (bv (0,0) ht)
  have h : Bounds (dmtFlight c w V) T M (T*K) := by
    refine ⟨(norm_nonneg _).trans (bw (0,0) ht), mul_nonneg (ht.1.trans ht.2) hK,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact hw.comp (by fun_prop)
    · simp only [dmtFlight, landing]; fun_prop
    · simp only [dmtFlight, landing]; fun_prop
    · exact fun a ha => bw (a.1,a.2.1) ha
    · intro a q ha hq
      simp only [dmtFlight, norm_mul]
      refine mul_le_mul ?_ (bv _ ⟨hq.1.le,hq.2.trans ha.2⟩) (norm_nonneg _) (ht.1.trans ht.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq.2)]
      exact (sub_le_self _ hq.1.le).trans ha.2
  exact h

private lemma potential {w V : ℝ × ℝ → ℝ} (c : ℝ) (hw : Measurable w)
    (hv : Measurable V) (bw : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖w q‖ ≤ M)
    (bv : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖V q‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    Integrable (fun p : Path => payoff (dmtFlight c w V) p.1 (t,x,0) p.2) (poisson T t) ∧
    Integrable (fun q : ℝ × ℝ => ((t-q.1) * V (q.1, landing c t x q)) *
      dmt T c w V q.1 (landing c t x q)) ((clock t).prod unitMark) ∧
    dmt T c w V t x = w (t,x) +
      ∫ q, ((t-q.1) * V (q.1, landing c t x q)) *
        dmt T c w V q.1 (landing c t x q) ∂(clock t).prod unitMark := by
  exact renewal (dmt_bounds c hw hv bw bv (ht.1.trans ht.2)) (a := (t,x,0)) ht

private lemma tally_m {φ : ℝ → ℝ} (h : Continuous φ) (n : ℕ) : Measurable (tally φ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (h.measurable.comp (show Measurable (fun p : Stream => (p 0).1) by fun_prop)).add
      (ih.comp shift_m)

private lemma tally_bound {φ : ℝ → ℝ} (hm : 0 ≤ M) (hb : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (p : Stream) (hp : ordered n t p) :
    ‖tally φ n p‖ ≤ M * 2^n := by
  induction n generalizing p t with
  | zero => simpa [tally] using hm
  | succ n ih =>
    rw [ordered] at hp
    have hq : (p 0).1 ∈ Icc 0 T := ⟨hp.1.1.le,hp.1.2.trans ht.2⟩
    rw [tally, pow_succ]
    refine (norm_add_le _ _).trans ?_
    have hpow : M ≤ M * 2^n := le_mul_of_one_le_right hm (one_le_pow₀ (by norm_num))
    linarith [hb _ hq, ih hq _ hp.2]

private lemma tally_int {φ : ℝ → ℝ} (h : Continuous φ) (hm : 0 ≤ M)
    (hb : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ M) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (tally φ n) (simplex T t n) := by
  refine (integrable_const (M * 2^n)).mono' (tally_m h n).aestronglyMeasurable ?_
  exact (ae_restrict_mem (ord_m n (measurable_const (a := t)) measurable_id)).mono
    fun p hp => tally_bound hm hb n ht p hp

private lemma factorial_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r^(n+1) / (n+1).factorial) (s^n / n.factorial) s := by
  refine (((hasDerivAt_id' s).pow (n+1)).div_const _).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  field_simp

/- 固定 n+1 个点。对首点积分时，乘积求导的两项分别对应余下 n 点与首点。 -/
private lemma tally_simplex {φ G : ℝ → ℝ} (h : Continuous φ) (hd : ∀ s, HasDerivAt G (φ s) s)
    (hm : 0 ≤ M) (hb : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ M) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ p, tally φ (n+1) p ∂simplex T t (n+1)) =
      t^n / n.factorial * (G t - G 0) := by
  induction n generalizing t with
  | zero =>
    rw [step_int ht.2 _ _ (tally_m h _) (tally_int h hm hb _ ht)]
    simp only [tally, push, add_zero, simplex, ordered, ofPred_true, Measure.restrict_univ,
      cube, integral_dirac, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [integral_fun_fst φ, probReal_univ, one_smul, clock,
      ← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (h.intervalIntegrable _ _)
  | succ n ih =>
    rw [step_int ht.2 _ _ (tally_m h _) (tally_int h hm hb _ ht)]
    let F := fun s => s^n / (n.factorial : ℝ) * (G s - G 0) +
      s^(n+1) / ((n+1).factorial : ℝ) * φ s
    have hg : Continuous G := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    have hF : Continuous F := by unfold F; fun_prop
    trans ∫ q, F q.1 ∂(clock t).prod unitMark
    · have hq : ∀ᵐ q ∂(clock t).prod unitMark, q.1 ∈ Ioc 0 t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      apply integral_congr_ae
      filter_upwards [hq] with q hq'
      have hs : q.1 ∈ Icc 0 T := ⟨hq'.1.le,hq'.2.trans ht.2⟩
      change (∫ p, φ q.1 + tally φ (n+1) p ∂simplex T q.1 (n+1)) = _
      rw [integral_add (integrable_const _) (tally_int h hm hb _ hs),
        integral_const, mass hs, smul_eq_mul, ih hs, add_comm]
    rw [integral_fun_fst F, probReal_univ, one_smul, clock,
      ← intervalIntegral.integral_of_le ht.1]
    have d : ∀ s, HasDerivAt (fun r => r^(n+1) / ((n+1).factorial : ℝ) * (G r - G 0))
        (F s) s := fun s => (factorial_deriv n s).mul ((hd s).sub_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      (hF.intervalIntegrable _ _), sub_self, mul_zero, sub_zero]

/- 对所有跳数求和，得到单位强度 Poisson 过程的 Campbell 公式。 -/
private lemma campbell {φ G : ℝ → ℝ} (h : Continuous φ) (hd : ∀ s, HasDerivAt G (φ s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : Path => tally φ p.1 p.2) (poisson t t) ∧
    (∫ p, tally φ p.1 p.2 ∂poisson t t) = G t - G 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 t) h.continuousOn
  have hc := (norm_nonneg _).trans (hC _ (left_mem_Icc.mpr ht))
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have r := split_sum ht' hc (by norm_num : (0 : ℝ) ≤ 2) (fun p => tally φ p.1 p.2)
    (measurable_from_prod_countable_right fun n => tally_m h n)
    (fun n p hp => tally_bound hc hC n ht' p hp)
  refine ⟨r.1, mul_left_cancel₀ (Real.exp_pos t).ne' (r.2.trans ?_)⟩
  have hs : Summable (fun n => ∫ p, tally φ n p ∂simplex t t n) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [tally_simplex h hd hc hC _ ht']
    exact (Real.summable_pow_div_factorial _).mul_right _
  rw [hs.tsum_eq_zero_add]
  rw [show (∫ p, tally φ 0 p ∂simplex t t 0) = 0 from integral_zero _ _, zero_add]
  simp_rw [tally_simplex h hd hc hC _ ht']
  rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]


private def prim (g : ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..x, g y

private lemma prim_d {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (prim g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

private def profile (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := (f x + prim g x / c) / 2

private lemma profile_d {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (c x : ℝ) :
    HasDerivAt (profile c f g) ((deriv f x + g x / c) / 2) x :=
  ((hf x).hasDerivAt.fun_add ((prim_d hg x).div_const _)).div_const _

private lemma profile_c2 {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (c : ℝ) : ContDiff ℝ 2 (profile c f g) := by
  have hd := profile_d (hf.differentiable (by norm_num)) hg.continuous c
  have he : deriv (profile c f g) = fun x => (deriv f x + g x / c) / 2 :=
    funext fun x => (hd x).deriv
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
  rw [he]
  fun_prop

private lemma wave_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    Integrable (sample c f g t x) (poisson |t| |t|) ∧
    wave c f g t x = profile c f g (x+c*t) + profile (-c) f g (x-c*t) := by
  let y := fun s => x + c * (t - 2 * orientation t * s)
  have hd : ∀ s, HasDerivAt (fun r => profile (-c) f g (y r)) (signal c f g t x s) s := by
    intro s
    have dy : HasDerivAt y (c * (-(2 * orientation t * 1))) s :=
      ((((hasDerivAt_id' s).const_mul _).const_sub _).const_mul _).const_add _
    refine ((profile_d (hf.differentiable (by norm_num)) hg.continuous (-c)
      (y s)).comp s dy).congr_deriv ?_
    change _ = orientation t * (g (y s) - c * deriv f (y s))
    field_simp
    ring
  have hh : Continuous (signal c f g t x) := by
    have hf' := hf.continuous_deriv (by norm_num)
    have hg' := hg.continuous
    unfold signal
    fun_prop
  have he : orientation t * |t| = t := by
    unfold orientation
    split
    · rw [abs_of_nonneg (by assumption), one_mul]
    · rw [abs_of_neg (by linarith)]
      ring
  have h0 : y 0 = x+c*t := by simp [y]
  have h1 : y |t| = x-c*t := by
    unfold y
    rw [mul_assoc, he]
    ring
  have hh' := campbell hh hd (abs_nonneg t)
  have : IsProbabilityMeasure (poisson |t| |t|) := prob ⟨abs_nonneg _,le_rfl⟩
  refine ⟨(integrable_const _).add hh'.1, ?_⟩
  rw [wave]
  unfold sample
  rw [integral_add (integrable_const _) hh'.1, integral_const, probReal_univ, one_smul,
    hh'.2, h1, h0]
  unfold profile
  ring

private def travel (c : ℝ) (A B : ℝ → ℝ) (t x : ℝ) := A (x+c*t) + B (x-c*t)

private lemma travel_dt {A B : ℝ → ℝ} (ha : Differentiable ℝ A) (hb : Differentiable ℝ B)
    (c t x : ℝ) : HasDerivAt (fun s => travel c A B s x)
      (deriv A (x+c*t) * c + deriv B (x-c*t) * (-c)) t := by
  have d : HasDerivAt (fun r : ℝ => c * r) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  exact ((ha _).hasDerivAt.comp t (d.const_add x)).fun_add
    ((hb _).hasDerivAt.comp t (d.const_sub x))

private lemma travel_dx {A B : ℝ → ℝ} (ha : Differentiable ℝ A) (hb : Differentiable ℝ B)
    (c t x : ℝ) : HasDerivAt (travel c A B t)
      (deriv A (x+c*t) + deriv B (x-c*t)) x := by
  refine (((ha _).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (c*t))).fun_add
    ((hb _).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (c*t)))).congr_deriv ?_
  simp

private lemma travel_pde {A B : ℝ → ℝ} (ha : ContDiff ℝ 2 A) (hb : ContDiff ℝ 2 B)
    (c t x : ℝ) :
    DifferentiableAt ℝ (fun s => deriv (fun r => travel c A B r x) s) t ∧
    DifferentiableAt ℝ (deriv (travel c A B t)) x ∧
    deriv (deriv (fun r => travel c A B r x)) t = c^2 * deriv (deriv (travel c A B t)) x := by
  have ha' := (show ContDiff ℝ 1 (deriv A) from ha.deriv').differentiable (by norm_num)
  have hb' := (show ContDiff ℝ 1 (deriv B) from hb.deriv').differentiable (by norm_num)
  have ht := travel_dt (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)) c
  have hx := travel_dx (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)) c
  have d : HasDerivAt (fun r : ℝ => c * r) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have htt := (((ha' _).hasDerivAt.comp t (d.const_add x)).mul_const c).fun_add
    (((hb' _).hasDerivAt.comp t (d.const_sub x)).mul_const (-c))
  have hxx := travel_dx ha' hb' c t x
  have et : deriv (fun r => travel c A B r x) =
      fun s => deriv A (x+c*s) * c + deriv B (x-c*s) * (-c) := funext fun s => (ht s x).deriv
  have ex : deriv (travel c A B t) = travel c (deriv A) (deriv B) t :=
    funext fun y => (hx t y).deriv
  rw [et, ex]
  refine ⟨htt.differentiableAt,hxx.differentiableAt,?_⟩
  exact htt.deriv.trans (by rw [hxx.deriv]; ring)


open Filter Topology
/- 用 exp(t) 消去无跳跃概率。沿特征线求导会转入相反速度的分量。 -/
private def H (T : ℝ) (f : ℝ → ℝ) (v t x : ℝ) := Real.exp t * kac T f t x v

private lemma endpt (n : ℕ) (p : Stream) (v t : ℝ) :
    ∃ d : ℝ, ∀ (g : ℝ → ℝ) (x : ℝ), payoff (kacFlight g) n (t,x,v) p = g (x + d) := by
  induction n generalizing p v t with
  | zero => exact ⟨v*t, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := ih (shift p) (-v) (p 0).1
    refine ⟨v*(t-(p 0).1)+d, ?_⟩
    intro g x
    rw [payoff]
    change 1 * payoff (kacFlight g) n ((p 0).1,x + v*(t-(p 0).1),-v) (shift p) = _
    rw [one_mul, hd, add_assoc]

private lemma kac_dx {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    HasDerivAt (fun y => kac T f t y v) (kac T (deriv f) t x v) x := by
  have : IsProbabilityMeasure (poisson T t) := prob ht
  have hi := fun y => (telegraph hf.continuous.measurable hb ht y v).1
  have hi' := (telegraph (hf.continuous_deriv le_rfl).measurable hb' ht x v).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y (p : Path) => payoff (kacFlight f) p.1 (t,y,v) p.2)
    (F' := fun y (p : Path) => payoff (kacFlight (deriv f)) p.1 (t,y,v) p.2)
    (x₀ := x) (bound := fun _ => K) univ_mem
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi x)
    hi'.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with p y _
    obtain ⟨d,hd⟩ := endpt p.1 p.2 v t
    rw [hd]
    exact hb' _
  · filter_upwards with p y _
    obtain ⟨d,hd⟩ := endpt p.1 p.2 v t
    simp_rw [hd]
    exact (((hf.differentiable (by norm_num)) _).hasDerivAt.comp y
      ((hasDerivAt_id' y).add_const d)).congr_deriv (mul_one _)


private lemma H_fiber {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : ℝ) :
    Continuous (H T f v t) ∧ ∀ x, ‖H T f v t x‖ ≤ Real.exp T * M := by
  have : IsProbabilityMeasure (poisson T t) := prob ht
  have bound : ∀ x (p : Path), ‖payoff (kacFlight f) p.1 (t,x,v) p.2‖ ≤ M := by
    intro x p
    obtain ⟨d,hd⟩ := endpt p.1 p.2 v t
    rw [hd]
    exact hb _
  constructor
  · refine continuous_const.mul (continuous_of_dominated
      (F := fun x (p : Path) => payoff (kacFlight f) p.1 (t,x,v) p.2)
      (μ := poisson T t) (bound := fun _ => M)
      (fun x => (telegraph hf.measurable hb ht x v).1.aestronglyMeasurable)
      (fun x => Eventually.of_forall (bound x)) (integrable_const M) ?_)
    filter_upwards with p
    obtain ⟨d,hd⟩ := endpt p.1 p.2 v t
    simp_rw [hd]
    fun_prop
  · intro x
    have h : ‖kac T f t x v‖ ≤ M := by
      simpa only [kac,probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ := poisson T t)
          (f := fun p => payoff (kacFlight f) p.1 (t,x,v) p.2)
          (Eventually.of_forall (bound x))
    rw [H, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ht.2) h (norm_nonneg _) (Real.exp_pos _).le

private lemma H_int {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hT : 0 ≤ T) (v y : ℝ) : Integrable (fun s => H T f (-v) s (y - v*s)) (clock T) := by
  have h := (renewal (kac_bounds hf.measurable hb T) (a := (T,y-v*T,v))
    ⟨hT,le_rfl⟩).2.1.integral_prod_left
  refine h.congr (Eventually.of_forall fun s => ?_)
  change (∫ _ : ℝ, (1 : ℝ) * H T f (-v) s (y - v*T + v*(T-s)) ∂unitMark) = _
  rw [integral_const, probReal_univ, one_smul, one_mul, show y - v*T + v*(T-s) = y - v*s by ring]

private lemma H_eq {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v y : ℝ) :
    H T f v t (y-v*t) = f y + ∫ s in (0:ℝ)..t, H T f (-v) s (y-v*s) := by
  rw [H, (telegraph hf.measurable hb ht (y-v*t) v).2, sub_add_cancel,
    intervalIntegral.integral_of_le ht.1]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [show y-v*t+v*(t-s) = y-v*s by ring]
  rfl

private lemma H_cont {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (v : ℝ) : ContinuousOn (Function.uncurry (H T f v)) {a | a.1 ∈ Icc 0 T} := by
  rintro ⟨t,x⟩ (ht : t ∈ Icc 0 T)
  let F := fun (y s : ℝ) => H T f (-v) s (y-v*s)
  have hT := ht.1.trans ht.2
  have hs : ∀ᵐ s ∂clock T, s ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ => ∫ s in (0:ℝ)..p.2, F p.1 s ∂clock T)
      (x+v*t,t) := by
    apply intervalIntegral.continuousAt_parametric_primitive_of_dominated
      (F := F) (fun _ => Real.exp T * M) (-1) (T+1)
    · exact fun y => (H_int hf hb hT v y).aestronglyMeasurable.restrict
    · exact Eventually.of_forall fun y => ae_restrict_of_ae <| hs.mono fun s h =>
        (H_fiber hf hb h (-v)).2 _
    · exact (integrable_const _).intervalIntegrable
    · refine ae_restrict_of_ae (hs.mono fun s h => ?_)
      exact ((H_fiber hf hb h (-v)).1.comp
        (show Continuous (fun y => y - v*s) by fun_prop)).continuousAt
    · constructor <;> linarith
    · constructor <;> linarith [ht.1,ht.2]
    · unfold clock; simp
  have hv : Continuous (fun a : ℝ × ℝ => a.2+v*a.1) := by fun_prop
  have hp : ContinuousAt (fun a : ℝ × ℝ => f (a.2+v*a.1) +
      ∫ s in (0:ℝ)..a.1, F (a.2+v*a.1) s ∂clock T) (t,x) :=
    (hf.comp hv).continuousAt.add
      (hc.comp (x := (t,x)) (f := fun a : ℝ × ℝ => (a.2+v*a.1,a.1)) (hv.prodMk continuous_fst).continuousAt)
  have he : ∀ a : ℝ × ℝ, a.1 ∈ Icc 0 T → H T f v a.1 a.2 = f (a.2+v*a.1) +
      ∫ s in (0:ℝ)..a.1, F (a.2+v*a.1) s ∂clock T := by
    intro a ha
    have h := H_eq hf hb ha v (a.2+v*a.1)
    rw [add_sub_cancel_right, intervalIntegral.integral_of_le ha.1] at h
    rw [intervalIntegral.integral_of_le ha.1, clock, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ha.2)]
    exact h
  exact hp.continuousWithinAt.congr he (he _ ht)


private lemma H_char {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (v y : ℝ) :
    HasDerivAt (fun r => H T f v r (y-v*r)) (H T f (-v) t (y-v*t)) t := by
  have hc : ContinuousOn (fun r => H T f (-v) r (y-v*r)) (Icc 0 T) :=
    (H_cont hf hb (-v)).comp (f := fun r => (r,y-v*r)) (by fun_prop) (fun r hr => hr)
  have hi : IntervalIntegrable (fun r => H T f (-v) r (y-v*r)) volume 0 t :=
    (hc.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  have d := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  exact (d.const_add (f y)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)).mono fun _ hr => H_eq hf hb hr v y)

private lemma chain2 (A D E : ℝ → ℝ → ℝ) (t x v : ℝ)
    (hd : ∀ᶠ a : ℝ × ℝ in 𝓝 (t,x+v*t), HasDerivAt (fun s => A s a.2) (D a.1 a.2) a.1)
    (he : ∀ᶠ a : ℝ × ℝ in 𝓝 (t,x+v*t), HasDerivAt (A a.1) (E a.1 a.2) a.2)
    (cd : ContinuousAt (Function.uncurry D) (t,x+v*t))
    (ce : ContinuousAt (Function.uncurry E) (t,x+v*t)) :
    HasDerivAt (fun s => A s (x+v*s)) (D t (x+v*t) + v * E t (x+v*t)) t := by
  let S := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have hh := hasStrictFDerivAt_uncurry_coprod
    (f := A) (u := (t,x+v*t))
    (f₁ := fun a b => S (D a b)) (f₂ := fun a b => S (E a b))
    (hd.mono fun _ h => h.hasFDerivAt) (he.mono fun _ h => h.hasFDerivAt)
    (S.continuous.continuousAt.comp cd) (S.continuous.continuousAt.comp ce)
  have hp : HasDerivAt (fun s : ℝ => (s,x+v*s)) (1,v) t :=
    (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).const_mul v).const_add x |>.congr_deriv
      (mul_one _))
  refine (hh.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv ?_
  change 1 * D t (x+v*t) + v * E t (x+v*t) = _
  rw [one_mul]

private lemma H_dt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {t : ℝ} (ht : t ∈ Ioo 0 T) (v x : ℝ) :
    HasDerivAt (fun s => H T f v s x) (H T f (-v) t x + v * H T (deriv f) v t x) t := by
  let A := fun (s y : ℝ) => H T f v s (y-v*s)
  let D := fun (s y : ℝ) => H T f (-v) s (y-v*s)
  let E := fun (s y : ℝ) => H T (deriv f) v s (y-v*s)
  have hn : ∀ᶠ a : ℝ × ℝ in 𝓝 (t,x+v*t), a.1 ∈ Ioo 0 T :=
    continuousAt_fst.eventually (Ioo_mem_nhds ht.1 ht.2)
  have hd : ∀ᶠ a : ℝ × ℝ in 𝓝 (t,x+v*t), HasDerivAt (fun s => A s a.2) (D a.1 a.2) a.1 :=
    hn.mono fun a ha => H_char hf.continuous hb ha v a.2
  have he : ∀ᶠ a : ℝ × ℝ in 𝓝 (t,x+v*t), HasDerivAt (A a.1) (E a.1 a.2) a.2 := by
    filter_upwards [hn] with a ha
    have d := (kac_dx hf hb hb' (Ioo_subset_Icc_self ha) (a.2-v*a.1) v).const_mul
      (Real.exp a.1)
    exact (d.comp a.2 ((hasDerivAt_id' a.2).sub_const (v*a.1))).congr_deriv (mul_one _)
  have hcont : ∀ (g : ℝ → ℝ) (u C : ℝ), Continuous g → (∀ z, ‖g z‖ ≤ C) →
      ContinuousAt (fun a : ℝ × ℝ => H T g u a.1 (a.2-v*a.1)) (t,x+v*t) := by
    intro g u C hg bg
    have h := (H_cont hg bg u).comp (f := fun a : ℝ × ℝ => (a.1,a.2-v*a.1))
      (s := {a | a.1 ∈ Icc 0 T}) (by fun_prop) (fun a ha => ha)
    exact h.continuousAt (hn.mono fun a ha => Ioo_subset_Icc_self ha)
  have d := chain2 A D E t x v hd he (hcont f (-v) M hf.continuous hb)
    (hcont _ v K (hf.continuous_deriv le_rfl) hb')
  simpa only [A,D,E,add_sub_cancel_right] using d

private lemma kac_dt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {t : ℝ} (ht : t ∈ Ioo 0 T) (v x : ℝ) :
    HasDerivAt (fun s => kac T f s x v)
      (kac T f t x (-v) + v * kac T (deriv f) t x v - kac T f t x v) t := by
  have hd := (H_dt hf hb hb' ht v x).fun_div (Real.hasDerivAt_exp t) (Real.exp_pos t).ne'
  have he : (fun s => H T f v s x / Real.exp s) = fun s => kac T f s x v := by
    funext s
    rw [H, mul_div_cancel_left₀ _ (Real.exp_pos s).ne']
  rw [he] at hd
  refine hd.congr_deriv ?_
  unfold H
  field_simp

private lemma kac_zero {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hT : 0 ≤ T) (x v : ℝ) : kac T f 0 x v = f x := by
  simpa [clock] using (telegraph hf.measurable hb (t := 0) ⟨le_rfl,hT⟩ x v).2

private lemma kac_limit {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hT : 0 < T) (x v : ℝ) : Tendsto (fun t => kac T f t x v) (𝓝[>] 0) (𝓝 (f x)) := by
  have h : ContinuousOn (fun t => H T f v t x) (Icc 0 T) :=
    (H_cont hf hb v).comp (f := fun r => (r,x)) (by fun_prop) (fun r hr => hr)
  have h0 : Tendsto (fun t => H T f v t x) (𝓝[>] 0) (𝓝 (H T f v 0 x)) :=
    (h 0 ⟨le_rfl,hT.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hT)
      Ioo_subset_Icc_self)
  have h1 := h0.div (Real.continuous_exp.continuousWithinAt (x := 0) (s := Ioi 0))
    (Real.exp_pos _).ne'
  have he : ((fun t => H T f v t x) / Real.exp) = fun t => kac T f t x v := by
    funext t
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rw [he] at h1
  simpa [H, kac_zero hf hb hT.le] using h1

private lemma tw_dt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {t : ℝ} (ht : t ∈ Ioo 0 T) (c x : ℝ) :
    HasDerivAt (fun s => telegraphWave T c f s x)
      (c * (kac T (deriv f) t x c - kac T (deriv f) t x (-c)) / 2) t := by
  refine (((kac_dt hf hb hb' ht c x).fun_add (kac_dt hf hb hb' ht (-c) x)).div_const
    2).congr_deriv ?_
  rw [neg_neg]
  ring

private lemma tw_dx {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) (c x : ℝ) :
    HasDerivAt (telegraphWave T c f t) (telegraphWave T c (deriv f) t x) x :=
  ((kac_dx hf hb hb' ht x c).fun_add (kac_dx hf hb hb' ht x (-c))).div_const 2

private lemma tw_initial {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) (hT : 0 < T) (c x : ℝ) :
    telegraphWave T c f 0 x = f x ∧
      HasDerivWithinAt (fun t => telegraphWave T c f t x) 0 (Ici 0) 0 := by
  have h0 : telegraphWave T c f 0 x = f x := by
    rw [telegraphWave, kac_zero hf.continuous hb hT.le, kac_zero hf.continuous hb hT.le]
    ring
  have hd := fun t (ht : t ∈ Ioo 0 T) => tw_dt hf hb hb' ht c x
  refine ⟨h0,hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 T)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsGT hT) ?_⟩
  · have h := kac_limit hf.continuous hb hT x
    have e := ((h c).add (h (-c))).div_const 2
    rw [show (f x + f x) / 2 = f x by ring, ← h0] at e
    exact e.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · have h := kac_limit (hf.continuous_deriv le_rfl) hb' hT x
    have e := (tendsto_const_nhds (x := c) |>.mul ((h c).sub (h (-c)))).div_const 2
    rw [sub_self, mul_zero, zero_div] at e
    exact e.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hT)).mono fun t ht => (hd t ht).deriv.symm)

private lemma tw_pde {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hb' : ∀ x, ‖deriv f x‖ ≤ K) {N : ℝ} (hb'' : ∀ x, ‖deriv (deriv f) x‖ ≤ N)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (c x : ℝ) :
    DifferentiableAt ℝ (deriv (fun s => telegraphWave T c f s x)) t ∧
    DifferentiableAt ℝ (deriv (telegraphWave T c f t)) x ∧
    deriv (deriv (fun s => telegraphWave T c f s x)) t +
      2 * deriv (fun s => telegraphWave T c f s x) t =
      c^2 * deriv (deriv (telegraphWave T c f t)) x := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hi := Ioo_subset_Icc_self ht
  have ex : deriv (telegraphWave T c f t) = telegraphWave T c (deriv f) t :=
    funext fun y => (tw_dx h1 hb hb' hi c y).deriv
  have hxx := tw_dx h2 hb' hb'' hi c x
  have et : deriv (fun s => telegraphWave T c f s x) =ᶠ[𝓝 t]
      fun r => c * (kac T (deriv f) r x c - kac T (deriv f) r x (-c)) / 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (tw_dt h1 hb hb' hr c x).deriv
  have htt := ((((kac_dt h2 hb' hb'' ht c x).fun_sub
    (kac_dt h2 hb' hb'' ht (-c) x)).const_mul c).div_const 2).congr_of_eventuallyEq et
  rw [ex]
  refine ⟨htt.differentiableAt,hxx.differentiableAt,?_⟩
  rw [htt.deriv, hxx.deriv, (tw_dt h1 hb hb' ht c x).deriv, neg_neg, telegraphWave]
  ring



private lemma count_law {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    (poisson T t).real {p | p.1 = n} = Real.exp (-t) * (t ^ n / n.factorial) := by
  let A := {p : Path | p.1 = n}
  have ha : MeasurableSet A := measurable_fst (measurableSet_singleton n)
  have e := (split_sum ht zero_le_one zero_le_one (A.indicator (1 : Path → ℝ))
    (measurable_const.indicator ha) (by
      intro i p _
      by_cases h : i = n <;> simp [A,h])).2
  rw [integral_indicator_one ha, tsum_eq_single n] at e
  · simp [A, integral_const, mass ht] at e
    change (poisson T t).real A = _
    rw [← e, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro i hi
    simp [A,hi]

private lemma wave_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {c : ℝ} (hc : 0 < c) (bf : ∀ x, ‖f x‖ ≤ M) (bg : ∀ x, ‖g x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : ‖wave c f g t x‖ ≤ M + T*M := by
  have hM := (norm_nonneg _).trans (bf 0)
  have hG : prim g (x+c*t) - prim g (x-c*t) = ∫ y in (x-c*t)..(x+c*t), g y :=
    sub_eq_iff_eq_add.mpr (by
      rw [add_comm _ (prim g (x-c*t))]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable (μ := volume) 0 (x-c*t))
        (hg.continuous.intervalIntegrable (x-c*t) (x+c*t))).symm)
  have he : wave c f g t x = (f (x+c*t)+f (x-c*t))/2 +
      (∫ y in (x-c*t)..(x+c*t), g y)/(2*c) := by
    rw [(wave_eq hf hg hc t x).2, ← hG]
    unfold profile
    ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x-c*t) (b := x+c*t) (fun y _ => bg y)
  rw [show x+c*t-(x-c*t) = 2*c*t by ring, abs_of_nonneg
    (mul_nonneg (by positivity) ht.1)] at hi
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [norm_add_le (f (x+c*t)) (f (x-c*t)), bf (x+c*t), bf (x-c*t)]
  · rw [norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*c),
      div_le_iff₀ (by positivity)]
    exact hi.trans (by
      rw [show M*(2*c*t) = t*M*(2*c) by ring]
      gcongr
      exact ht.2)

private lemma dmt_mild {w V : ℝ × ℝ → ℝ} (c : ℝ) (hw : Measurable w)
    (hv : Measurable V) (bw : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖w q‖ ≤ M)
    (bv : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖V q‖ ≤ K)
    (hT : 0 ≤ T) : Mild T c w V (dmt T c w V) := by
  have h := dmt_bounds c hw hv bw bv hT
  refine ⟨?_,fun t ht x => (potential c hw hv bw bv ht x).2⟩
  have hs := (Real.summable_pow_div_factorial (T*K*T)).mul_left M
  refine ⟨∑' n, M * ((T*K*T)^n / n.factorial), ?_⟩
  intro t ht x
  let a : ℝ × State := (t,x,0)
  have hb := fun n => part_bound h n (a := a) ht
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
  rw [dmt, (expansion h (a := (t,x,0)) ht).2]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb hs)

/- 对两个解的差迭代 Volterra 估计，令迭代次数趋于无穷。 -/
private lemma unique_mild {c : ℝ} {w V : ℝ × ℝ → ℝ}
    (bv : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 T → ‖V q‖ ≤ K)
    {u v : ℝ → ℝ → ℝ} (hu : Mild T c w V u) (hv : Mild T c w V v)
    {r : ℝ} (hr : r ∈ Icc 0 T) (y : ℝ) : u r y = v r y := by
  obtain ⟨U,hU⟩ := hu.1
  obtain ⟨W,hW⟩ := hv.1
  have hT := hr.1.trans hr.2
  have hK := (norm_nonneg _).trans (bv (r,y) hr)
  let C := U+W
  let B := T*K
  have hB : 0 ≤ B := mul_nonneg hT hK
  have est : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x - v t x‖ ≤ C * ((B*t)^n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      simpa [C] using (norm_sub_le _ _).trans (add_le_add (hU t ht x) (hW t ht x))
    | succ n ih =>
      intro t ht x
      let F := fun s : ℝ => B * (C * ((B*s)^n / n.factorial))
      have hi : Integrable F (clock t) :=
        (show Continuous F by unfold F; fun_prop).integrableOn_Ioc
      have hq : ∀ᵐ q ∂(clock t).prod unitMark, q.1 ∈ Ioc 0 t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      rw [(hu.2 t ht x).2, (hv.2 t ht x).2, add_sub_add_left_eq_sub,
        ← integral_sub (hu.2 t ht x).1 (hv.2 t ht x).1]
      refine (norm_integral_le_of_norm_le (hi.comp_fst unitMark) ?_).trans ?_
      · filter_upwards [hq] with q hq'
        have hs : q.1 ∈ Icc 0 T := ⟨hq'.1.le,hq'.2.trans ht.2⟩
        rw [← mul_sub, norm_mul]
        refine mul_le_mul ?_ (ih _ hs _) (norm_nonneg _) hB
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq'.2)]
        exact mul_le_mul ((sub_le_self _ hq'.1.le).trans ht.2)
          (bv _ hs) (norm_nonneg _) hT
      · rw [integral_fun_fst F, probReal_univ, one_smul,clock]
        unfold F
        simp_rw [mul_pow]
        rw [integral_const_mul, integral_const_mul, integral_div, integral_const_mul,
          ← intervalIntegral.integral_of_le ht.1, integral_pow, zero_pow (by omega), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by rw [pow_succ, pow_succ B]; simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  have hs := ((Real.summable_pow_div_factorial (B*r)).mul_left C).tendsto_atTop_zero
  have hz : Tendsto (fun _ : ℕ => u r y - v r y) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => est n r hr y) hs
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)


/- 将跳时序列映到紧开拓扑下的连续路径空间。 -/
private lemma trajectory_step (n : ℕ) (t : ℝ) (p : Stream) (r : ℝ) :
    trajectory (n+1) t p r = r - max (r - (t - (p 0).1)) 0 -
      trajectory n (p 0).1 (shift p) (max (r - (t - (p 0).1)) 0) := by
  rw [trajectory]
  rfl

private lemma trajectory_cont (n : ℕ) {α : Type} [TopologicalSpace α]
    {p : α → Stream} {t r : α → ℝ} (hp : Continuous p) (ht : Continuous t)
    (hr : Continuous r) : Continuous (fun x => trajectory n (t x) (p x) (r x)) := by
  induction n generalizing t p r with
  | zero => exact hr
  | succ n ih =>
    simp only [trajectory_step]
    exact (hr.sub (by fun_prop)).sub (ih (by unfold shift; fun_prop) (by fun_prop) (by fun_prop))

private lemma traj_m (t : ℝ) : Measurable (fun p : Path => trajectory p.1 t p.2) := by
  apply measurable_from_prod_countable_right
  intro n
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact trajectory_cont n continuous_fst continuous_const continuous_snd

private lemma turn_c (t : ℝ) : Continuous (turn t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun a : ℝ × ℝ => trajectory 1 t (push (a.1,0) (fun _ => (0,0))) a.2)
  refine trajectory_cont 1 ?_ continuous_const continuous_snd
  apply continuous_pi
  rintro (_|n) <;> simp only [push] <;> fun_prop

private lemma turn_end (t : ℝ) {s : ℝ} (hs : 0 ≤ s) : turn t s t = t - 2*s := by
  unfold turn
  rw [trajectory_step]
  simp only [push, sub_sub_cancel, max_eq_left hs, trajectory, ContinuousMap.id_apply]
  ring

private lemma pay_end (n : ℕ) {t : ℝ} {p : Stream} (hp : ordered n t p)
    (f : ℝ → ℝ) (x v : ℝ) :
    payoff (kacFlight f) n (t,x,v) p = f (x + v * trajectory n t p t) := by
  induction n generalizing p t x v with
  | zero => rfl
  | succ n ih =>
    rw [ordered] at hp
    rw [payoff, trajectory_step, sub_sub_cancel, max_eq_left hp.1.1.le]
    change 1 * payoff (kacFlight f) n ((p 0).1,x + v*(t-(p 0).1),-v) (shift p) = _
    rw [one_mul, ih hp.2]
    congr 1
    ring

private lemma kac_path {t : ℝ} (ht : t ∈ Icc 0 T) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ M) (x v : ℝ) :
    Integrable (fun γ : Curve => f (x + v * γ t)) (flightLaw T t) ∧
    kac T f t x v = ∫ γ, f (x + v * γ t) ∂flightLaw T t := by
  have hm : Measurable (fun γ : Curve => f (x + v * γ t)) :=
    hf.comp (show Continuous (fun γ : Curve => x + v * γ t) by fun_prop).measurable
  have hp := prob ht
  have hq : IsProbabilityMeasure (flightLaw T t) :=
    Measure.isProbabilityMeasure_map (traj_m t).aemeasurable
  refine ⟨(integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun γ => hb _), ?_⟩
  rw [flightLaw, integral_map (traj_m t).aemeasurable hm.aestronglyMeasurable]
  have he : Measurable (fun p : Path => payoff (kacFlight f) p.1 (t,x,v) p.2) :=
    measurable_from_prod_countable_right fun n =>
      pay_m (kac_bounds hf hb T) n measurable_const measurable_id
  apply integral_congr_ae
  refine Measure.ae_smul_measure ?_ _
  apply Measure.ae_sum_iff.mpr
  intro n
  apply (ae_map_iff (by fun_prop) (measurableSet_eq_fun he (hm.comp (traj_m t)))).mpr
  exact (ae_restrict_mem (ord_m n (measurable_const (a := t)) measurable_id)).mono
    fun p hp => pay_end n hp f x v

private lemma turn_prob {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (turnLaw t) := by
  constructor
  rw [turnLaw, Measure.smul_apply, Measure.map_apply (turn_c t).measurable MeasurableSet.univ,
    preimage_univ,clock,Measure.restrict_apply_univ, Real.volume_Ioc,sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ ht.ne',ENNReal.ofReal_one]

private lemma turn_diffuse (t y : ℝ) : turnLaw t {γ | γ t = y} = 0 := by
  have hm : MeasurableSet {γ : Curve | γ t = y} :=
    measurableSet_eq_fun (show Continuous (fun γ : Curve => γ t) by fun_prop).measurable measurable_const
  rw [turnLaw, Measure.smul_apply, Measure.map_apply (turn_c t).measurable hm,
    clock, Measure.restrict_apply ((turn_c t).measurable hm)]
  suffices h : volume ((turn t ⁻¹' {γ : Curve | γ t = y}) ∩ Ioc 0 t) = 0 by
    rw [h,smul_zero]
  refine measure_mono_null (t := {(t-y)/2}) ?_ (measure_singleton _)
  rintro s ⟨(he : turn t s t = y),hs⟩
  rw [turn_end _ hs.1.le] at he
  exact mem_singleton_iff.mpr (by linarith)

/- 单次换向时终点是 t-2s。对加权初位移分部积分得到自由波公式。 -/
private lemma turn_formula {t c : ℝ} (ht : 0 < t) (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x : ℝ) :
    Integrable (terminal c f g t x) (turnLaw t) ∧
      wave c f g t x = ∫ γ, terminal c f g t x γ ∂turnLaw t := by
  let y := fun s => x+c*(t-2*s)
  let F := fun s => f (y s) + c*(t-2*s) * deriv f (y s) + t*g (y s)
  let A := fun s => -(t-2*s) * f (y s) / 2 - t * prim g (y s) / (2*c)
  have h1 := hf.continuous
  have h2 := hf.continuous_deriv (by norm_num)
  have h3 := hg.continuous
  have hm : Continuous (terminal c f g t x) := by unfold terminal; fun_prop
  have hi : Integrable (terminal c f g t x) ((clock t).map (turn t)) := by
    rw [integrable_map_measure hm.measurable.aestronglyMeasurable
      (turn_c t).measurable.aemeasurable]
    exact (hm.comp (turn_c t)).integrableOn_Ioc
  have hd : ∀ s, HasDerivAt A (F s) s := by
    intro s
    have dz := ((hasDerivAt_id' s).const_mul 2).const_sub t
    have dy : HasDerivAt y (c * (-(2*1))) s := (dz.const_mul c).const_add x
    have df := ((hf.differentiable (by norm_num)) (y s)).hasDerivAt.comp s dy
    have dg := (prim_d h3 (y s)).comp s dy
    refine ((((dz.neg.mul df).div_const 2).fun_sub
      ((dg.const_mul t).div_const (2*c)))).congr_deriv ?_
    simp only [Function.comp_apply,Pi.neg_apply,F]
    field_simp
    ring
  have hh : Continuous F := by unfold F y; fun_prop
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [turnLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (turn_c t).measurable.aemeasurable hm.measurable.aestronglyMeasurable]
  have he : (∫ s, terminal c f g t x (turn t s) ∂clock t) = A t - A 0 := by
    trans ∫ s in (0:ℝ)..t, F s
    · rw [intervalIntegral.integral_of_le ht.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [terminal,turn_end t hs.1.le]
      rfl
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hh.intervalIntegrable _ _)
  rw [he,(wave_eq hf hg hc t x).2]
  have hy : y t = x-c*t := by unfold y; ring
  have hy0 : y 0 = x+c*t := by simp [y]
  unfold A profile
  rw [hy,hy0]
  field_simp
  ring

end
end OMA.S_mo_449460_c2

open OMA.S_mo_449460_c2

theorem OMA.solution : type_of% @OMA.S_mo_449460_c2.main := by
  refine ⟨fun T t ht => ⟨prob ht, count_law ht⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c f g hc hf hg
    have hw : wave c f g = travel c (profile c f g) (profile (-c) f g) :=
      funext fun t => funext fun x => (wave_eq hf hg hc t x).2
    have ha := profile_c2 hf hg c
    have hb := profile_c2 hf hg (-c)
    refine ⟨fun t x => (wave_eq hf hg hc t x).1, ?_, ?_, ?_, ?_⟩
    · rw [hw]
      change ContDiff ℝ 2 (fun a : ℝ × ℝ => profile c f g (a.2+c*a.1) +
        profile (-c) f g (a.2-c*a.1))
      fun_prop
    · intro x
      rw [hw]
      constructor
      · simp only [travel, profile, mul_zero, add_zero, sub_zero]
        ring
      · refine (travel_dt (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num))
          c 0 x).congr_deriv ?_
        have d := profile_d (hf.differentiable (by norm_num)) hg.continuous
        rw [mul_zero, add_zero, sub_zero, (d c x).deriv, (d (-c) x).deriv]
        field_simp
        ring
    · rw [hw]
      exact fun t x => (travel_pde ha hb c t x).2.2
    · exact fun T M bf bg t ht x => wave_bound hf hg hc bf bg ht x
  · exact fun t ht => ⟨turn_prob ht, turn_diffuse t, fun c f g hc hf hg x =>
      turn_formula ht hc hf hg x⟩
  · intro T t ht
    have hp := prob ht
    have hq : IsProbabilityMeasure (flightLaw T t) :=
      Measure.isProbabilityMeasure_map (traj_m t).aemeasurable
    exact ⟨hq,fun f M hf hb x v => kac_path ht hf hb x v⟩
  · exact fun T M f hf hb t ht x v => telegraph hf hb ht x v
  · intro T c M f hT _ hf bf bd bdd
    exact ⟨tw_initial (hf.of_le (by norm_num)) bf bd hT c,
      fun t ht x => tw_pde hf bf bd bdd ht c x⟩
  · intro T c M K w V hT _ hw hv bw bv
    have h := dmt_mild c hw hv bw bv hT
    exact ⟨fun t ht x => (potential c hw hv bw bv ht x).1, h,
      fun u hu t ht x => unique_mild bv hu h ht x⟩
