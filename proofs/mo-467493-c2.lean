import OMAStatements.S_mo_467493_c2

namespace Packing
open MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_467493_c2

instance squareProb : IsProbabilityMeasure square :=
  ⟨by simp [square, Measure.volume_eq_prod, -Set.Icc_prod_Icc]⟩

instance lawProb : ∀ n, IsProbabilityMeasure (law square n)
  | 0 => Measure.dirac.isProbabilityMeasure
  | n + 1 => by have := lawProb n; exact Measure.prod.instIsProbabilityMeasure _ _

variable {Ω : Type} [MeasurableSpace Ω]

lemma goodCons (r : ℝ) (s : Ω → List Point) {x y : Ω → Point}
    (hx : Measurable x) (hy : Measurable y)
    (h : MeasurableSet {a | Good r (s a) (x a)}) :
    MeasurableSet {a | Good r (y a :: s a) (x a)} := by
  simp only [Good, separated]
  refine ((measurableSet_eq_fun hx hy).compl.inter
    (measurableSet_le (measurable_const (a := r^2)) ?_)).inter h
  fun_prop

lemma goodFixed (r : ℝ) (s : List Point) {x : Ω → Point} (hx : Measurable x) :
    MeasurableSet {a | Good r s (x a)} := by
  induction s with
  | nil => simp [Good]
  | cons y s ih => exact goodCons r (fun _ => s) hx measurable_const ih

lemma countMeas (r : ℝ) (n : ℕ) (s : Ω → List Point)
    (hs : ∀ x : Ω → Point, Measurable x → MeasurableSet {a | Good r (s a) (x a)})
    (z : Ω → Samples n) (hz : Measurable z) :
    Measurable (fun a => count r n (s a) (z a)) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (hs _ hz.fst)
      ((ih _ (fun x hx => goodCons r s hx hz.fst (hs x hx)) _ hz.snd).add_const 1)
      (ih s hs _ hz.snd)

noncomputable def prob (r : ℝ) (n : ℕ) (s : List Point) (P : ℕ → Prop) :=
  law square n {x | P (count r n s x)}

lemma step (r : ℝ) (n : ℕ) (s : List Point) (P : ℕ → Prop) :
    prob r (n+1) s P =
    (∫⁻ x in {x | Good r s x}, prob r n (x :: s) (fun t => P (t+1)) ∂square) +
    covered r s * prob r n s P := by
  have hm : MeasurableSet {z : Point × Samples n | P (count r (n+1) s z)} :=
    countMeas r (n+1) (fun _ => s) (fun _ hx => goodFixed r s hx) id measurable_id .of_discrete
  have hg := goodFixed r s (Ω := Point) measurable_id
  refine (Measure.prod_apply hm).trans ?_
  rw [← lintegral_add_compl _ hg, mul_comm, covered, ← setLIntegral_const]
  congr 1 <;> [apply setLIntegral_congr_fun hg; apply setLIntegral_congr_fun hg.compl] <;>
    intro x hx <;> simp_all [Set.preimage, count, prob]

lemma exactMass (r : ℝ) (n k : ℕ) (s : List Point) :
    prob r n s (fun t => t = k) = mass r k n s := by
  induction n generalizing k s with
  | zero => cases k <;> simp [prob, count, mass]
  | succ n ih =>
    rw [step]
    cases k with
    | zero =>
      rw [ih]
      simp [prob, mass, pow_succ']
    | succ k => simp [ih, mass, Finset.sum_range_succ', Finset.mul_sum, pow_succ', mul_assoc,
        add_comm]

lemma area (r : ℝ) (hr : 0 ≤ r) (s : List Point) :
    covered r s ≤ ENNReal.ofReal (s.length * (4 * r^2)) := by
  induction s with
  | nil => simp [covered, Good]
  | cons y s ih =>
    let B := Metric.closedBall y.1 r ×ˢ Metric.closedBall y.2 r
    have hb : square B ≤ ENNReal.ofReal (4*r^2) := by
      refine (Measure.restrict_le_self _).trans_eq ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
        Real.volume_closedBall, ← ENNReal.ofReal_mul (by linarith)]
      ring_nf
    refine (measure_mono (?_ : _ ⊆ B ∪ {x | ¬ Good r s x})).trans
      ((measure_union_le _ _).trans ((add_le_add hb ih).trans_eq ?_))
    · intro x hx
      refine or_iff_not_imp_right.mpr fun h => ?_
      have ht : (x.1-y.1)^2 + (x.2-y.2)^2 ≤ r^2 := not_lt.mp fun g =>
        hx ⟨⟨fun e => g.not_ge (by simp [e, sq_nonneg]), g.le⟩, not_not.mp h⟩
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x.2-y.2)]) hr,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x.1-y.1)]) hr⟩
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), List.length_cons]
      push_cast
      ring_nf

lemma tailBound (r : ℝ) (hr : 0 ≤ r) (n k : ℕ) (s : List Point)
    (h : ((s.length : ℝ) + k) * (4*r^2) ≤ 1/4) :
    prob r n s (fun t => t ≤ k) ≤ ENNReal.ofReal (2^k * (3/4)^n) := by
  induction n generalizing s k with
  | zero => simp [prob, count, one_le_pow₀]
  | succ n ih =>
    have ha : covered r s ≤ ENNReal.ofReal (1/4) :=
      (area r hr s).trans (ENNReal.ofReal_le_ofReal
        (by nlinarith [show 0 ≤ (k : ℝ) * r^2 by positivity]))
    have hi (x : Point) : prob r n (x :: s) (fun t => t+1 ≤ k) ≤
        ENNReal.ofReal (2^k / 2 * (3/4)^n) := by
      cases k with
      | zero => simp [prob]
      | succ k =>
        simp only [add_le_add_iff_right, pow_succ, mul_div_cancel_right₀ _ (two_ne_zero' ℝ)]
        apply ih
        simp at h ⊢
        linarith
    rw [step]
    grw [lintegral_mono hi, ha, ih k s h, lintegral_const, Measure.restrict_apply_univ, prob_le_one]
    rw [mul_one, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
    rfl

lemma estimate (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    lowerTail c n ≤ (9 / 10 : ℝ≥0∞)^n := by
  have hf : (cutoff c n : ℝ) * (16 * (1+c^2)) ≤ n :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hc2 : 0 ≤ (cutoff c n : ℝ) * c^2 := by positivity
  have hk : 4 * cutoff c n ≤ n := by
    rify
    nlinarith
  refine (tailBound (c / Real.sqrt n) (by positivity) n (cutoff c n) [] ?_).trans ?_
  · simp [div_pow, mul_div_assoc']
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  have hp : (2 : ℝ)^cutoff c n ≤ (6/5)^n := by
    refine (pow_le_pow_left₀ (b := (6/5)^4) (by norm_num) (by norm_num) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  refine (ENNReal.ofReal_le_ofReal (q := (9/10)^n) ?_).trans_eq
    (by norm_num [ENNReal.ofReal_pow, ENNReal.ofReal_div_of_pos])
  grw [hp, ← mul_pow]
  norm_num

end Packing

theorem OMA.solution : type_of% @OMA.S_mo_467493_c2.main := by
  exact ⟨Packing.squareProb, fun r _ n k => Packing.exactMass r n k [], fun c hc => ⟨Packing.estimate c hc,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 9/10)
        (ENNReal.div_lt_of_lt_mul (by norm_num))) (fun _ => zero_le)
      (Packing.estimate c hc)⟩⟩
