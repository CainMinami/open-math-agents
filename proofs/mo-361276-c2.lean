import OMAStatements.S_mo_361276_c2
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Ray

/- Work with the inverse. Below 3 the extension has constant slope 1/3. -/
structure Good (g : ℝ → ℝ) : Prop where
  fix : g 3 = 3
  inc : ∀ x y : ℝ, x ≤ y → g x ≤ g y ∧ g y - g x ≤ (y - x) / 2

variable {g h : ℝ → ℝ}

lemma Good.lip (hg : Good g) (x y : ℝ) : |g x - g y| ≤ |x - y| / 2 := by
  rcases le_total x y with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr (hg.inc x y e).1), abs_of_nonpos (sub_nonpos.mpr e)]
    linarith [(hg.inc x y e).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hg.inc y x e).1), abs_of_nonneg (sub_nonneg.mpr e)]
    exact (hg.inc y x e).2

lemma Good.cont (hg : Good g) : Continuous g := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  linarith [hg.lip x y, abs_nonneg (x-y)]

lemma Good.bounds (hg : Good g) (m : ℕ) {x : ℝ} (hx : 3 ≤ x) :
    3 ≤ g^[m] x ∧ g^[m] x ≤ x := by
  induction m with
  | zero => exact ⟨hx, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a,b⟩ := hg.inc 3 _ ih.1
    rw [hg.fix] at a b
    exact ⟨a, by linarith [ih.2]⟩

def rate (n : ℕ) (g : ℝ → ℝ) (x : ℝ) := (g^[n+1] (max 3 x))⁻¹
def step (n : ℕ) (g : ℝ → ℝ) (x : ℝ) := 3 + ∫ t in (3 : ℝ)..x, rate n g t

variable (n : ℕ)

lemma Good.rc (hg : Good g) : Continuous (rate n g) := by
  apply ((hg.cont.iterate (n+1)).comp (continuous_const.max continuous_id')).inv₀
  intro x
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3)
    (hg.bounds (n+1) (le_max_left 3 x)).1)

lemma Good.rpos (hg : Good g) (x : ℝ) : 0 < rate n g x ∧ rate n g x ≤ 1/2 := by
  have a := (hg.bounds (n+1) (le_max_left 3 x)).1
  unfold rate
  have b : 0 < g^[n+1] (max 3 x) := by linarith
  exact ⟨inv_pos.mpr b, (inv_le_iff_one_le_mul₀ b).mpr (by linarith)⟩

lemma Good.der (hg : Good g) (x : ℝ) : HasDerivAt (step n g) (rate n g x) x := by
  have c := hg.rc n
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 3 x)
    (c.stronglyMeasurableAtFilter volume _) c.continuousAt).const_add 3

lemma Good.next (hg : Good g) : Good (step n g) := by
  refine ⟨by simp [step], ?_⟩
  intro x y e
  rcases e.eq_or_lt with rfl | lt
  · simp
  have c : Continuous (step n g) := continuous_iff_continuousAt.mpr fun z =>
    (hg.der n z).continuousAt
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn
    (fun t _ => hg.der n t)
  have he := (eq_div_iff (sub_pos.mpr lt).ne').mp hz
  obtain ⟨a,b⟩ := hg.rpos n z
  constructor
  · linarith [mul_pos a (sub_pos.mpr lt)]
  · linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr lt.le)]

lemma Good.low (hg : Good g) {x : ℝ} (hx : x ≤ 3) :
    step n g x = 3 + (x-3) * (3:ℝ)⁻¹ := by
  unfold step
  have e : EqOn (rate n g) (fun _ => (3:ℝ)⁻¹) (uIcc 3 x) := by
    rw [uIcc_of_ge hx]
    intro t ht
    simp [rate, max_eq_left ht.2, Function.iterate_fixed hg.fix]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul]

def Close (C : ℝ) (g h : ℝ → ℝ) :=
  ∀ x : ℝ, 3 ≤ x → |g x - h x| ≤ C * Real.exp x

lemma iterClose (hg : Good g) (hh : Good h) {C : ℝ} (hc : 0 ≤ C)
    (e : Close C g h) (m : ℕ) {x : ℝ} (hx : 3 ≤ x) :
    |g^[m] x - h^[m] x| ≤ 2 * (C * Real.exp x) := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, sub_self, abs_zero]; positivity
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨a,b⟩ := hh.bounds k hx
    have d := (e _ a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) hc)
    exact (abs_sub_le _ (g (h^[k] x)) _).trans (by linarith [hg.lip (g^[k] x) (h^[k] x)])

/- The exponential weight absorbs integration on an unbounded interval.
The factor 2 in iterClose is independent of the number of iterations. -/
lemma contract (hg : Good g) (hh : Good h) {C : ℝ} (hc : 0 ≤ C)
    (e : Close C g h) : Close (C * (1/2)) (step n g) (step n h) := by
  intro x hx
  unfold step
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((hg.rc n).intervalIntegrable _ _) ((hh.rc n).intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  have c : Continuous (fun t : ℝ => C * (1/2) * Real.exp t) :=
    continuous_const.mul Real.continuous_exp
  apply (intervalIntegral.integral_mono_on hx
    (((hg.rc n).sub (hh.rc n)).abs.intervalIntegrable _ _) (c.intervalIntegrable _ _) ?_).trans
  · rw [intervalIntegral.integral_const_mul, integral_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
  intro t ht
  simp only [Pi.sub_apply, rate]
  rw [max_eq_right ht.1]
  have a := (hg.bounds (n+1) ht.1).1
  have b := (hh.bounds (n+1) ht.1).1
  have ap : 0 < g^[n+1] t := by linarith
  have bp : 0 < h^[n+1] t := by linarith
  rw [inv_sub_inv ap.ne' bp.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos ap bp),
    div_le_iff₀ (mul_pos ap bp)]
  apply (iterClose hg hh hc e (n+1) ht.1).trans
  have ab : 4 ≤ g^[n+1] t * h^[n+1] t := by nlinarith
  linarith [mul_le_mul_of_nonneg_left ab (show 0 ≤ C * Real.exp t by positivity)]

def seq (k : ℕ) : ℝ → ℝ := (step n)^[k+1] (fun _ => 3)

lemma succSeq (k : ℕ) : seq n (k+1) = step n (seq n k) :=
  Function.iterate_succ_apply' _ _ _

lemma seqGood (k : ℕ) : Good (seq n k) := by
  induction k with
  | zero =>
    exact Good.next n (g := fun _ => 3) ⟨rfl, fun x y e => ⟨le_rfl, by linarith⟩⟩
  | succ k ih => rw [succSeq]; exact ih.next n

lemma delta (k : ℕ) : Close ((1/2)^k) (seq n k) (seq n (k+1)) := by
  induction k with
  | zero =>
    intro x hx
    rw [pow_zero, one_mul]
    have a := (seqGood n 0).inc 3 x hx
    have b := (seqGood n (0+1)).inc 3 x hx
    rw [(seqGood n 0).fix] at a
    rw [(seqGood n (0+1)).fix] at b
    exact abs_le.mpr (by constructor <;> linarith [Real.add_one_le_exp x])
  | succ k ih =>
    rw [pow_succ, succSeq n k, succSeq n (k+1)]
    exact contract n (seqGood n k) (seqGood n (k+1)) (by positivity) ih

lemma estimate (x : ℝ) (k : ℕ) :
    dist (seq n k x) (seq n (k+1) x) ≤ Real.exp x * (1/2)^k := by
  rw [Real.dist_eq, mul_comm]
  rcases le_total 3 x with a | a
  · exact delta n k x a
  have low : ∀ i, seq n i x = 3 + (x-3) * (3:ℝ)⁻¹ := by
    intro i
    cases i with
    | zero => exact Good.low n (g := fun _ => 3) ⟨rfl, fun u v e => ⟨le_rfl, by linarith⟩⟩ a
    | succ i => rw [succSeq]; exact (seqGood n i).low n a
  rw [low, low, sub_self, abs_zero]
  positivity

lemma fixed : ∃ g, Good g ∧ step n g = g := by
  have lim : ∀ x : ℝ, ∃ y, Tendsto (fun k => seq n k x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) (Real.exp x)
      (by norm_num) (estimate n x))
  choose g hg using lim
  have good : Good g := by
    constructor
    · exact tendsto_nhds_unique (hg 3) (by
        simp only [(seqGood n _).fix]
        exact tendsto_const_nhds)
    intro x y hxy
    exact ⟨le_of_tendsto_of_tendsto (hg x) (hg y)
      (Eventually.of_forall fun k => ((seqGood n k).inc x y hxy).1),
      le_of_tendsto ((hg y).sub (hg x))
        (Eventually.of_forall fun k => ((seqGood n k).inc x y hxy).2)⟩
  refine ⟨g, good, ?_⟩
  have tail : ∀ k : ℕ, Close (2 * (1/2)^k) (seq n k) g := by
    intro k x _
    have e := dist_le_of_le_geometric_of_tendsto (1/2) (Real.exp x)
      (by norm_num) (estimate n x) (hg x) k
    rw [Real.dist_eq] at e
    exact e.trans (le_of_eq (by ring))
  funext x
  have shifted : Tendsto (fun k => seq n (k+1) x) atTop (𝓝 (g x)) :=
    (hg x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique _ shifted
  rw [tendsto_iff_dist_tendsto_zero]
  have b : Tendsto (fun k : ℕ => (1/2:ℝ)^k * Real.exp x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (Real.exp x)
  apply squeeze_zero (fun k => dist_nonneg) _ b
  intro k
  rw [succSeq, Real.dist_eq]
  rcases le_total 3 x with a | a
  · linarith [contract n (seqGood n k) good (by positivity) (tail k) x a]
  rw [(seqGood n k).low n a, good.low n a, sub_self, abs_zero]
  positivity

lemma onto (hg : Good g) (eq : step n g = g)
    (hd : ∀ x, HasDerivAt g (rate n g x) x) : Function.Surjective g := by
  intro y
  rcases le_total y 3 with hy | hy
  · refine ⟨3 + 3*(y-3), ?_⟩
    rw [← congrFun eq _, hg.low n (by linarith)]
    ring
  have yp : 0 < y := by linarith
  let B := 3 + y*y
  have lt : 3 < B := by unfold B; nlinarith
  have up : y ≤ g B := by
    by_contra! bad
    obtain ⟨t, ht, d⟩ := exists_hasDerivAt_eq_slope g (rate n g) lt
      hg.cont.continuousOn (fun x _ => hd x)
    have b := (hg.bounds n ht.1.le).2
    have small : g^[n+1] t ≤ y := by
      rw [Function.iterate_succ_apply']
      exact ((hg.inc _ _ (b.trans ht.2.le)).1).trans bad.le
    have p : 0 < g^[n+1] t := by linarith [(hg.bounds (n+1) ht.1.le).1]
    unfold rate at d
    rw [max_eq_right ht.1.le, hg.fix] at d
    have low := (inv_le_inv₀ yp p).mpr small
    rw [d, le_div_iff₀ (sub_pos.mpr lt)] at low
    have aux : y⁻¹ * (B-3) = y := by unfold B; field_simp; ring
    linarith
  obtain ⟨x, _, h⟩ := intermediate_value_Icc lt.le hg.cont.continuousOn
    (show y ∈ Icc (g 3) (g B) from ⟨hg.fix.le.trans hy, up⟩)
  exact ⟨x,h⟩

lemma notPower {f : ℝ → ℝ} (hg : Good g) (fix : f 3 = 3)
    (hd : ∀ x : ℝ, 3 ≤ x → HasDerivAt f (g^[n] x) x) :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, 3 ≤ x → f x = a * x ^ b := by
  rintro ⟨a,b,h⟩
  have law : ∀ x : ℝ, 3 ≤ x → g^[n] x * x = b * f x := by
    intro x hx
    have nz : x ≠ 0 := by linarith
    have dp := ((hasDerivAt_id' x).rpow_const (p := b) (Or.inl nz)).const_mul a
    have e := UniqueDiffWithinAt.eq_deriv (Ici 3) (uniqueDiffOn_Ici 3 x hx)
      (hd x hx).hasDerivWithinAt (dp.hasDerivWithinAt.congr h (h x hx))
    rw [e, h x hx, Real.rpow_sub_one nz]
    field_simp
  have l := law 3 le_rfl
  rw [fix, Function.iterate_fixed hg.fix] at l
  have eb : b = 3 := by linarith
  subst b
  have a3 := h 3 le_rfl
  have a6 := h 6 (by norm_num)
  rw [fix] at a3
  norm_num [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at a3 a6
  linarith [law 6 (by norm_num), (hg.bounds n (by norm_num : (3:ℝ) ≤ 6)).2]

end Ray
open Ray

theorem OMA.solution : type_of% @OMA.S_mo_361276_c2.main := by
  intro n _
  obtain ⟨g,hg,eq⟩ := fixed n
  have hd : ∀ x, HasDerivAt g (rate n g x) x := by
    intro x
    have d := hg.der n x
    rw [eq] at d
    exact d
  have mono : StrictMono g := by
    intro x y h
    obtain ⟨t, _, e⟩ := exists_hasDerivAt_eq_slope g (rate n g) h
      hg.cont.continuousOn (fun z _ => hd z)
    have ep := (eq_div_iff (sub_pos.mpr h).ne').mp e
    linarith [mul_pos (hg.rpos n t).1 (sub_pos.mpr h)]
  let E := mono.orderIsoOfSurjective g (onto n hg eq hd)
  let f : ℝ → ℝ := E.symm
  have fg : ∀ x, f (g x) = x := fun x => E.symm_apply_apply x
  have gf : ∀ x, g (f x) = x := fun x => E.apply_symm_apply x
  have fix : f 3 = 3 := by simpa only [hg.fix] using fg 3
  have hi : ∀ x, 3 ≤ x → 3 ≤ f x := fun x hx => fix.symm.le.trans (E.symm.monotone hx)
  have derivF : ∀ x : ℝ, 3 ≤ x → HasDerivAt f (g^[n] x) x := by
    intro x hx
    have c : Continuous f := E.symm.continuous
    have d := HasDerivAt.of_local_left_inverse c.continuousAt (hd (f x))
      (hg.rpos n (f x)).1.ne' (Eventually.of_forall gf)
    simpa only [rate, max_eq_right (hi x hx), Function.iterate_succ_apply, gf, inv_inv] using d
  exact ⟨f,g,fix, fun x hx => ⟨hi x hx, gf x⟩,
    fun y hy => ⟨(hg.bounds 1 hy).1, fg y⟩, derivF, notPower n hg fix derivF⟩
