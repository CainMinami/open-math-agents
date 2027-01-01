import OMAStatements.S_mo_467493_c2
open MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_467493_c2

namespace Packing

instance squareProb : IsProbabilityMeasure square := by
  constructor
  rw [square, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

instance lawProb (n : ℕ) : IsProbabilityMeasure (law square n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit)); infer_instance
  | succ n ih => change IsProbabilityMeasure (square.prod (law square n)); infer_instance

variable {Ω : Type} [MeasurableSpace Ω]

lemma goodCons (r : ℝ) (s : Ω → List Point) {x y : Ω → Point}
    (hx : Measurable x) (hy : Measurable y)
    (h : MeasurableSet {a | Good r (s a) (x a)}) :
    MeasurableSet {a | Good r (y a :: s a) (x a)} := by
  simp only [Good, separated]
  exact ((measurableSet_eq_fun hx hy).compl.inter
    (measurableSet_le measurable_const
      (((hx.fst.sub hy.fst).pow_const 2).add ((hx.snd.sub hy.snd).pow_const 2)))).inter h

lemma goodFixed (r : ℝ) (s : List Point) {x : Ω → Point} (hx : Measurable x) :
    MeasurableSet {a | Good r s (x a)} := by
  induction s with
  | nil => simp [Good]
  | cons y s ih => exact goodCons r (fun _ => s) hx (measurable_const (a := y)) ih

lemma countMeas (r : ℝ) (n : ℕ) (s : Ω → List Point)
    (hs : ∀ x : Ω → Point, Measurable x → MeasurableSet {a | Good r (s a) (x a)})
    (z : Ω → Samples n) (hz : Measurable z) :
    Measurable (fun a => count r n (s a) (z a)) := by
  classical
  induction n generalizing s with
  | zero => simp only [count]; exact measurable_const
  | succ n ih =>
    change Measurable (show Ω → Point × Samples n from z) at hz
    simp only [count]
    exact Measurable.ite (hs _ hz.fst)
      ((ih (fun a => (z a).1 :: s a) (fun x hx => goodCons r s hx hz.fst (hs x hx))
        _ hz.snd).add_const 1) (ih s hs _ hz.snd)

noncomputable def prob (r : ℝ) (n : ℕ) (s : List Point) (P : ℕ → Prop) :=
  law square n {x | P (count r n s x)}

lemma step (r : ℝ) (n : ℕ) (s : List Point) (P : ℕ → Prop) :
    prob r (n+1) s P =
    (∫⁻ x in {x | Good r s x}, prob r n (x :: s) (fun t => P (t+1)) ∂square) +
    covered r s * prob r n s P := by
  classical
  have hm : MeasurableSet {z : Point × Samples n | P (count r (n+1) s z)} :=
    (countMeas r (n+1) (fun _ => s) (fun _ hx => goodFixed r s hx) id measurable_id)
      (Set.to_countable {t | P t}).measurableSet
  have hg := goodFixed r s (Ω := Point) measurable_id
  unfold prob
  change (square.prod (law square n)) {z : Point × Samples n | P (count r (n+1) s z)} = _
  rw [Measure.prod_apply hm, ← lintegral_add_compl _ hg]
  congr 1
  · apply setLIntegral_congr_fun hg
    intro x hx
    change Good r s x at hx
    simp [Set.preimage, count, hx]
  · rw [mul_comm, covered, ← setLIntegral_const]
    apply setLIntegral_congr_fun hg.compl
    intro x hx
    change ¬ Good r s x at hx
    simp [Set.preimage, count, hx]

lemma exactMass (r : ℝ) (n k : ℕ) (s : List Point) :
    prob r n s (fun t => t = k) = mass r k n s := by
  induction k generalizing n s with
  | zero =>
    induction n with
    | zero => simp [prob, count, mass]
    | succ n ih =>
      rw [step, ih]
      simp [prob, mass, pow_succ']
  | succ k hk =>
    induction n with
    | zero => simp [prob, count, mass]
    | succ n ih =>
      rw [step, ih]
      simp only [Nat.succ.injEq, hk]
      rw [mass, mass, Finset.sum_range_succ', add_comm, Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ',
        mul_assoc]

lemma area (r : ℝ) (hr : 0 ≤ r) (s : List Point) :
    covered r s ≤ ENNReal.ofReal (s.length * (4 * r^2)) := by
  induction s with
  | nil => simp [covered, Good]
  | cons y s ih =>
    let B := Set.Icc (y.1-r) (y.1+r) ×ˢ Set.Icc (y.2-r) (y.2+r)
    have hb : square B ≤ ENNReal.ofReal (4*r^2) := by
      apply le_trans (Measure.restrict_le_self (μ := volume) (s := _) B)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have sub : {x | ¬ Good r (y :: s) x} ⊆ B ∪ {x | ¬ Good r s x} := by
      intro x hx
      by_cases h : Good r s x
      · left
        change ¬ Good r (y :: s) x at hx
        by_cases he : x = y
        · subst x
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have ht : (x.1-y.1)^2 + (x.2-y.2)^2 < r^2 :=
          lt_of_not_ge fun g => hx ⟨⟨he,g⟩,h⟩
        have h₁ := abs_lt.mp (show |x.1-y.1| < r by
          nlinarith [sq_abs (x.1-y.1), sq_nonneg (x.2-y.2), abs_nonneg (x.1-y.1)])
        have h₂ := abs_lt.mp (show |x.2-y.2| < r by
          nlinarith [sq_abs (x.2-y.2), sq_nonneg (x.1-y.1), abs_nonneg (x.2-y.2)])
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact Or.inr h
    apply le_trans (measure_mono (μ := square) sub)
    apply le_trans (measure_union_le _ _)
    apply le_trans (add_le_add hb ih)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), List.length_cons, Nat.cast_add,
      Nat.cast_one]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma tailBound (r : ℝ) (hr : 0 ≤ r) (n k : ℕ) (s : List Point)
    (h : ((s.length : ℝ) + k) * (4*r^2) ≤ 1/4) :
    prob r n s (fun t => t ≤ k) ≤ ENNReal.ofReal (2^k * (3/4)^n) := by
  induction n generalizing s k with
  | zero =>
    simp only [prob, count, Nat.zero_le, Set.ofPred_true, measure_univ, pow_zero, mul_one]
    exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
  | succ n ih =>
    have ha : covered r s ≤ ENNReal.ofReal (1/4) := by
      apply (area r hr s).trans
      apply ENNReal.ofReal_le_ofReal
      exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)) h
    have hi (x : Point) : prob r n (x :: s) (fun t => t+1 ≤ k) ≤
        ENNReal.ofReal (2^k / 2 * (3/4)^n) := by
      cases k with
      | zero => simp [prob]
      | succ k =>
        simp only [Nat.succ_le_succ_iff]
        rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        apply ih
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *
        convert h using 1
        ring
    rw [step]
    have hint := lintegral_mono (μ := square.restrict {x | Good r s x}) hi
    rw [lintegral_const, Measure.restrict_apply_univ] at hint
    have ht := hint.trans (mul_le_of_le_one_right (zero_le) (prob_le_one))
    apply (add_le_add ht (mul_le_mul' ha (ih k s h))).trans
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma estimate (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    lowerTail c n ≤ (9 / 10 : ℝ≥0∞)^n := by
  have hf : (cutoff c n : ℝ) * (16 * (1+c^2)) ≤ n :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hk : 4 * cutoff c n ≤ n := by
    have aux : 4 * (cutoff c n : ℝ) ≤ n := by
      nlinarith [show 0 ≤ (cutoff c n : ℝ) * c^2 by positivity]
    exact_mod_cast aux
  have h : ((([] : List Point).length : ℝ) + cutoff c n) * (4*(c / Real.sqrt n)^2) ≤ 1/4 := by
    simp only [List.length_nil, Nat.cast_zero, zero_add, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    by_cases hn : n = 0
    · simp [hn]
    have hn' : (0 : ℝ) < n := by positivity
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn']
    nlinarith
  apply (tailBound _ (by positivity) n (cutoff c n) [] h).trans
  have hp : (2 : ℝ)^cutoff c n ≤ (6/5 : ℝ)^n := by
    calc
      _ ≤ ((6/5 : ℝ)^4)^cutoff c n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (6/5 : ℝ)^(4*cutoff c n) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have he : ENNReal.ofReal ((9/10 : ℝ)^n) = (9/10 : ℝ≥0∞)^n := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [← he]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (3/4)^n)).trans
  rw [← mul_pow]
  norm_num

end Packing

open Packing

theorem OMA.solution : type_of% @OMA.S_mo_467493_c2.main := by
  refine ⟨squareProb, fun r _ n k => exactMass r n k [], fun c hc => ⟨estimate c hc, ?_⟩⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 9/10) ?_) (fun _ => zero_le)
    (estimate c hc)
  rw [ENNReal.div_lt_iff (by norm_num) (by simp)]
  norm_num
