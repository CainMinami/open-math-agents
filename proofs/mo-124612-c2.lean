import OMAStatements.S_mo_124612_c2

open Filter Topology NormedSpace
open OMA.S_mo_124612_c2

noncomputable section
namespace BackwardShift

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma e_zero : opExp (0 : E →L[ℝ] E) = 1 := exp_zero

private lemma op_pow (s : ℝ) (A : E →L[ℝ] E) (n : ℕ) :
    (s • A) ^ n = s ^ n • A ^ n := smul_pow _ _ _

private lemma op_scale (s : ℝ) (A : E →L[ℝ] E) :
    ‖s • A‖ = ‖s‖ * ‖A‖ := norm_smul s A

private lemma op_product (s t : ℝ) (A B : E →L[ℝ] E) :
    (s*t) • (A * B) = (s • A) * (t • B) := by
  rw [smul_mul_assoc, mul_smul_comm, mul_smul]

variable [CompleteSpace E]

private lemma e_add (A : E →L[ℝ] E) (s t : ℝ) :
    opExp ((s + t) • A) = opExp (s • A) * opExp (t • A) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

private lemma e_deriv (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => opExp (s • A) x) (A (opExp (t • A) x)) t :=
  (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)

private lemma e_series (A : E →L[ℝ] E) (x : E) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((A ^ n) x)) (opExp A x) :=
  (exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (ContinuousLinearMap.apply ℝ E x)

private lemma e_bound [Nontrivial E] (A : E →L[ℝ] E) :
    ‖opExp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) A).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖) ?_
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

private lemma e_eigen (A : E →L[ℝ] E) (x : E) (a : ℝ) (h : A x = a • x) :
    opExp A x = Real.exp a • x := by
  have hp : ∀ n : ℕ, (A ^ n) x = a ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  rw [Real.exp_eq_exp_ℝ]
  refine (e_series A x).unique (((exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const x).congr_fun ?_)
  intro n
  rw [hp, smul_smul, smul_eq_mul]
end

private lemma flow_zero (c : ℝ) : flow c 0 = 1 := by
  simp [flow, e_zero]

private lemma flow_add (c s t : ℝ) : flow c (s + t) = flow c s * flow c t := by
  unfold flow
  rw [neg_add, Real.exp_add, e_add, op_product]

private lemma row (c : ℝ) (x : X) (i : ℕ) :
    HasSum (fun j => if j = i then 0 else coeff c i j * x j)
      (c * x (i + 1)) := by
  let f := fun j => if j = i then (0 : ℝ) else coeff c i j * x j
  have h : HasSum f (f (i+1)) := hasSum_single (i+1) (by
    intro j hj
    simp [f, coeff, hj])
  simpa [f, coeff] using h

private lemma deriv (c t : ℝ) (x : X) (i : ℕ) :
    HasDerivAt (fun s => flow c s x i) (-flow c t x i + c * flow c t x (i+1)) t := by
  let y := fun s : ℝ => opExp (s • (c • shift)) x
  have hy : HasDerivAt (fun s => y s i) (c * y t (i+1)) t :=
    (BoundedContinuousFunction.evalCLM (β := ℝ) ℝ i).hasFDerivAt.comp_hasDerivAt t
      (e_deriv (c • shift) t x)
  have he : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t :=
    (hasDerivAt_id' t).neg.exp
  change HasDerivAt (fun s => Real.exp (-s) * y s i)
    (-(Real.exp (-t) * y t i) + c * (Real.exp (-t) * y t (i+1))) t
  rw [show -(Real.exp (-t) * y t i) + c * (Real.exp (-t) * y t (i+1)) =
      Real.exp (-t) * -1 * y t i + Real.exp (-t) * (c * y t (i+1)) by ring]
  exact he.mul hy

private lemma geometric (r : ℝ) (hr : |r| ≤ 1) :
    ∃ v : X, (∀ i : ℕ, v i = r ^ i) ∧ ‖v‖ = 1 := by
  have hb : ∀ i : ℕ, ‖r ^ i‖ ≤ 1 := fun i => by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg r) hr
  let v : X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => r ^ i) 1 hb
  refine ⟨v, fun _ => rfl, le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).2 hb) ?_⟩
  have h : ‖r ^ (0 : ℕ)‖ ≤ ‖v‖ := v.norm_coe_le_norm 0
  simpa using h

private lemma eigen_norm (c t r : ℝ) (v : X) (hv : ∀ i : ℕ, v i = r ^ i) (hn : ‖v‖ = 1) :
    ‖flow c t v‖ = Real.exp ((c*r - 1)*t) := by
  have h : (t • (c • shift)) v = (t * (c*r)) • v := by
    ext i
    change t * (c * v (i+1)) = t * (c*r) * v i
    rw [hv, hv, pow_succ]
    ring
  rw [flow, smul_apply, e_eigen _ _ _ h, norm_smul, norm_smul, hn,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), mul_one, ← Real.exp_add]
  congr 1
  ring

private lemma op_norm (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    ‖flow c t‖ = Real.exp ((c - 1)*t) := by
  obtain ⟨v,hv,hn⟩ := geometric 1 (by simp)
  let : Nontrivial X := ⟨v, 0, by intro e; simp [e] at hn⟩
  have hs : ‖shift‖ ≤ 1 := by
    apply shift.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    exact BoundedContinuousFunction.norm_compContinuous_le x
      (⟨Nat.succ, continuous_of_discreteTopology⟩ : C(ℕ, ℕ))
  apply le_antisymm
  · rw [flow, op_scale, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (e_bound _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, op_scale, op_scale, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg hc]
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg ht hc)]
  · have h := (flow c t).le_opNorm v
    rw [eigen_norm c t 1 v hv hn, hn, mul_one, mul_one] at h
    exact h

private lemma rate (f : ℝ → ℝ) (a : ℝ) (h : ∀ t, 0 ≤ t → f t = Real.exp (a*t)) :
    Tendsto (fun t => Real.log (f t) / t) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h t ht.le, Real.log_exp, mul_div_cancel_right₀ _ ht.ne']

/- 有限支撑序列经足够多次移位后为零，故其轨道是指数衰减因子乘多项式。 -/
private def finiteSeq : Set X := {x | ∃ N : ℕ, ∀ i ≥ N, x i = 0}

private lemma pow_shift (n : ℕ) (x : X) (i : ℕ) :
    (shift ^ n) x i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ n) x (i+1) = _
    rw [ih, show i+1+n = i+n.succ by omega]

private lemma decay (c : ℝ) {x : X} (hx : x ∈ finiteSeq) :
    Tendsto (fun t => flow c t x) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := hx
  let w := fun n : ℕ => (n.factorial : ℝ)⁻¹ • (((c • shift) ^ n) x)
  have hsum (t : ℝ) : flow c t x =
      ∑ n ∈ Finset.range N, (t ^ n * Real.exp (-t)) • w n := by
    have he : opExp (t • (c • shift)) x =
        ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • (((t • (c • shift)) ^ n) x) := by
      refine (e_series _ _).unique (hasSum_sum_of_ne_finset_zero ?_)
      intro n hn
      have hz : (shift ^ n) x = 0 := by
        ext i
        rw [pow_shift, hN (i+n) (by simp at hn; omega)]
        rfl
      rw [op_pow, op_pow, smul_apply, smul_apply, hz]
      simp
    rw [flow, smul_apply, he, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp only [w]
    rw [op_pow t, smul_apply, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hlim := tendsto_finsetSum (f := fun n t => (t ^ n * Real.exp (-t)) • w n)
    (a := fun _ => (0 : X)) (Finset.range N) (fun n _ => by
      simpa only [zero_smul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).smul_const (w n))
  simp only [Finset.sum_const_zero] at hlim
  exact hlim.congr (fun t => (hsum t).symm)

private lemma geometric_closure {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    {v : X} (hv : ∀ i : ℕ, v i = r ^ i) : v ∈ closure finiteSeq := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hu).eventually
    (gt_mem_nhds hε)).exists
  let f := fun i : ℕ => if i < N then v i else (0 : ℝ)
  have hf : ∀ i, ‖f i‖ ≤ ‖v‖ := by
    intro i
    dsimp only [f]
    split
    · exact v.norm_coe_le_norm _
    · simp
  let z : X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f ‖v‖ hf
  refine ⟨z, ⟨N, fun i hi => if_neg (not_lt.mpr hi)⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (pow_nonneg hr N)).2 ?_) hN
  intro i
  change ‖v i - f i‖ ≤ r ^ N
  dsimp only [f]
  split
  · simpa using pow_nonneg hr N
  · rename_i hi
    rw [sub_zero, hv, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _)]
    exact pow_le_pow_of_le_one hr hu.le (le_of_not_gt hi)

private lemma perturb {x v : X} (hx : x ∈ finiteSeq) (hv : v ∈ closure finiteSeq) (a : ℝ) :
    x + a • v ∈ closure finiteSeq := by
  refine map_mem_closure (f := fun z : X => x + a • z)
    (by fun_prop) hv ?_
  rintro z ⟨N,hN⟩
  obtain ⟨M,hM⟩ := hx
  refine ⟨max M N, fun i hi => ?_⟩
  change x i + a * z i = 0
  rw [hN i (le_of_max_le_right hi), hM i (le_of_max_le_left hi), mul_zero, add_zero]

/- 在有限支撑序列的闭包 c₀ 上使用 Baire 定理。 -/
private abbrev Y := ↥(closure finiteSeq)

private def visit (c T : ℝ) (U : Set ℝ) : Set Y :=
  {x | ∃ t ≥ T, ‖flow c t (x : X)‖ ∈ U}

private lemma visit_open (c T : ℝ) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (visit c T U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨t,ht,hx⟩
  have h : Continuous (fun z : Y => ‖flow c t (z : X)‖) :=
    ((flow c t).continuous.comp continuous_subtype_val).norm
  exact Filter.mem_of_superset (h.continuousAt (x := x) (hU.mem_nhds hx))
    (fun y hy => ⟨t,ht,hy⟩)

private lemma visit_small (c T ε : ℝ) (hε : 0 < ε) :
    Dense (visit c T (Set.Iio ε)) := by
  rw [Metric.dense_iff]
  intro y d hd
  obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp y.property d hd
  obtain ⟨t,ht,htx⟩ := ((eventually_ge_atTop T).and
    ((decay c hx).norm.eventually (gt_mem_nhds (by simpa : ‖(0 : X)‖ < ε)))).exists
  exact ⟨⟨x,subset_closure hx⟩, Metric.mem_ball.mpr ((dist_comm x (y : X)).trans_lt hxy), t,ht,htx⟩

private lemma visit_large (c T M : ℝ) (hc : 1 < c) :
    Dense (visit c T (Set.Ioi M)) := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  obtain ⟨r,hr,hu⟩ := exists_between (show 1/c < 1 by rw [div_lt_iff₀ hc0, one_mul]; exact hc)
  have hr0 : 0 ≤ r := le_trans (by positivity : 0 ≤ 1/c) hr.le
  have hpos : 0 < c*r - 1 := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ hc0).mp hr
  obtain ⟨v,hv,hn⟩ := geometric r (by rw [abs_of_nonneg hr0]; exact hu.le)
  have hcl := geometric_closure hr0 hu hv
  rw [Metric.dense_iff]
  intro y d hd
  have hd2 := half_pos hd
  obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp y.property (d/2) hd2
  let z : Y := ⟨x + (d/2) • v, perturb hx hcl _⟩
  have hz : dist z y < d := by
    change dist (x + (d/2) • v) (y : X) < d
    refine (dist_triangle _ x _).trans_lt ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos hd2, dist_comm x]
    linarith
  have hbig : Tendsto (fun t : ℝ => d/2 * Real.exp ((c*r-1)*t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).const_mul_atTop hd2
  obtain ⟨t,ht,h1,h2⟩ := ((eventually_ge_atTop T).and
    (((decay c hx).norm.eventually (gt_mem_nhds (by simp : ‖(0 : X)‖ < 1))).and
      (hbig.eventually (eventually_gt_atTop (M+1))))).exists
  refine ⟨z, Metric.mem_ball.mpr hz, t, ht, ?_⟩
  change M < ‖flow c t (x + (d/2) • v)‖
  rw [map_add, map_smul]
  have h := norm_sub_norm_le ((d/2) • flow c t v) (-flow c t x)
  rw [norm_neg, sub_neg_eq_add, add_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hd2,
    eigen_norm c t r v hv hn] at h
  change ‖flow c t x‖ < 1 at h1
  change M+1 < d/2 * Real.exp ((c*r-1)*t) at h2
  linarith

private lemma irregular (c : ℝ) (hc : 1 < c) :
    ∃ x : X, ∀ ε M T : ℝ, 0 < ε →
      (∃ t ≥ T, ‖flow c t x‖ < ε) ∧ (∃ t ≥ T, M < ‖flow c t x‖) := by
  let : IsClosed (closure finiteSeq) := isClosed_closure
  let : CompleteSpace Y := IsClosed.completeSpace_coe
  have h0 : (0 : X) ∈ finiteSeq := ⟨0,fun _ _ => rfl⟩
  let : Nonempty Y := ⟨⟨0,subset_closure h0⟩⟩
  let U := fun n : ℕ => visit c n (Set.Iio (1 / ((n : ℝ)+1))) ∩ visit c n (Set.Ioi n)
  have ho : ∀ n, IsOpen (U n) := fun n =>
    (visit_open c n isOpen_Iio).inter (visit_open c n isOpen_Ioi)
  have hd : ∀ n, Dense (U n) := fun n =>
    (visit_small c n (1 / ((n : ℝ)+1)) (by positivity)).inter_of_isOpen_left
      (visit_large c n n hc) (visit_open c n isOpen_Iio)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  refine ⟨x, ?_⟩
  intro ε M T hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max T (max M (1 / ε)))
  obtain ⟨hT,hM,he⟩ := (max_lt_iff.mp hn).imp_right max_lt_iff.mp
  have hεn : 1 / ((n : ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at he
    nlinarith
  obtain ⟨⟨s,hs,hxs⟩,t,ht,hxt⟩ := Set.mem_iInter.mp hx n
  exact ⟨⟨s,hT.le.trans hs, lt_trans hxs hεn⟩, ⟨t,hT.le.trans ht, lt_trans hM hxt⟩⟩

private lemma transition (c : ℝ) (hc : 0 ≤ c) : scrambled c ↔ 1 < c := by
  constructor
  · rintro ⟨f,_,hf⟩
    by_contra! h
    obtain ⟨t,ht,hbig⟩ := (hf 0 1 zero_ne_one 1 (dist (f 0) (f 1)) 0 zero_lt_one).2
    have hb : ‖flow c t‖ ≤ 1 := by
      rw [op_norm c hc t ht, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht
    rw [dist_eq_norm, dist_eq_norm, ← map_sub] at hbig
    exact hbig.not_ge ((flow c t).le_opNorm _ |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) hb))
  · intro h
    obtain ⟨x,hx⟩ := irregular c h
    have hx0 : x ≠ 0 := by
      obtain ⟨t,_,ht⟩ := (hx 1 1 0 zero_lt_one).2
      intro he
      norm_num [he] at ht
    refine ⟨fun a => a • x, smul_left_injective ℝ hx0, ?_⟩
    intro a b hab ε M T hε
    have hp : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    have hd (t : ℝ) : dist (flow c t (a • x)) (flow c t (b • x)) =
        |a-b| * ‖flow c t x‖ := by
      rw [dist_eq_norm, ← map_sub, ← sub_smul a b x, map_smul, norm_smul, Real.norm_eq_abs]
    obtain ⟨⟨s,hs,hxs⟩,t,ht,hxt⟩ := hx (ε / |a-b|) (M / |a-b|) T (div_pos hε hp)
    constructor
    · refine ⟨s,hs,?_⟩
      rw [hd, mul_comm]
      exact (lt_div_iff₀ hp).mp hxs
    · refine ⟨t,ht,?_⟩
      rw [hd, mul_comm]
      exact (div_lt_iff₀ hp).mp hxt

end BackwardShift

open BackwardShift

theorem OMA.solution : type_of% @OMA.S_mo_124612_c2.main := by
  intro c hc
  refine ⟨flow_zero c, flow_add c, fun x t i => ⟨row c (flow c t x) i, deriv c t x i⟩,
    op_norm c hc, rate _ _ (op_norm c hc), ?_, transition c hc⟩
  intro r hr
  obtain ⟨v,hv,hn⟩ := geometric r hr
  exact ⟨v,hv,hn,rate _ _ (fun t _ => eigen_norm c t r v hv hn)⟩

end
