import OMAStatements.S_mo_345734_c2

open OMA.S_mo_345734_c2 Filter Topology MeasureTheory Set Submodule
open scoped ComplexConjugate

namespace OMA.S_mo_345734_c2.FourierTests
open TopologicalSpace
noncomputable section
open scoped Classical
variable {J : Type}

local instance torusMeas : MeasurableSpace (Torus J) := borel _
local instance torusBorel : BorelSpace (Torus J) := ⟨rfl⟩
abbrev vol (J : Type) : Measure (Torus J) := Measure.haarMeasure ⊤

local instance prob : IsProbabilityMeasure (vol J) where
  measure_univ := by
    simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Torus J))))

lemma intC {E : Type} [NormedAddCommGroup E] {f : Torus J → E}
    (h : Continuous f) : Integrable f (vol J) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma wave_add (n m : Freq J) (u : Torus J) :
    wave (n + m) u = wave n u * wave m u := by
  simp only [wave, ContinuousMap.coe_mk]
  apply Finsupp.prod_add_index'
  · intro j
    simp
  · intro j a b
    rw [zpow_add, Circle.coe_mul]

lemma wave_neg (n : Freq J) (u : Torus J) : wave (-n) u = conj (wave n u) := by
  simp only [wave, ContinuousMap.coe_mk]
  rw [Finsupp.prod_neg_index (by simp)]
  simp only [Finsupp.prod, map_prod, zpow_neg, Circle.coe_inv_eq_conj]

lemma wave_mul (n : Freq J) (u v : Torus J) :
    wave n (u * v) = wave n u * wave n v := by
  simp only [wave, ContinuousMap.coe_mk, Finsupp.prod, Pi.mul_apply, mul_zpow,
    Circle.coe_mul, Finset.prod_mul_distrib]

lemma wave_ne (n : Freq J) (h : n ≠ 0) : ∃ u, wave n u ≠ 1 := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra! he
    exact h (Finsupp.ext he)
  let z := Circle.exp (Real.pi / (n j : ℝ))
  let u : Torus J := fun i => if i = j then z else 1
  refine ⟨u, ?_⟩
  simp only [wave, ContinuousMap.coe_mk]
  rw [Finsupp.prod_eq_single j (fun b _ hb => by simp [u, hb]) (by simp)]
  have hz : z ^ (n j) = Circle.exp Real.pi := by
    rw [show z = _ from rfl, ← Circle.exp_intCast_mul,
      mul_div_cancel₀ _ (show (n j : ℝ) ≠ 0 by exact_mod_cast hj)]
  simp only [u, if_true, hz]
  exact fun h => Circle.exp_pi_ne_one (Circle.coe_injective h)

lemma int_wave (n : Freq J) :
    (∫ u, wave n u ∂vol J) = if n = 0 then 1 else 0 := by
  split
  · subst n
    simp [wave, measureReal_def]
  · rename_i h
    obtain ⟨v, hv⟩ := wave_ne n h
    have eq := integral_mul_left_eq_self (μ := vol J) (wave n) v
    simp only [wave_mul, integral_const_mul] at eq
    exact (mul_eq_zero.mp (show (wave n v - 1) * (∫ u, wave n u ∂vol J) = 0 by
      rw [sub_mul, one_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr hv)

lemma cont_jet (p : Poly J) (α : J →₀ ℕ) : Continuous (jet p α) := by
  unfold jet Finsupp.sum
  fun_prop

lemma int_wave_jet (p : Poly J) (α : J →₀ ℕ) (n : Freq J) :
    (∫ u, wave n u * jet p α u ∂vol J) = p (-n) * symbol α (-n) := by
  simp only [jet, Finsupp.sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => intC (by fun_prop))]
  simp_rw [mul_left_comm (wave n _) (p _ * symbol α _) _, ← wave_add,
    integral_const_mul, int_wave, add_eq_zero_iff_neg_eq]
  by_cases hn : -n ∈ p.support
  · simp [mul_ite, hn]
  · simp [mul_ite, hn, Finsupp.notMem_support_iff.mp hn]

lemma int_probe (p b : Poly J) (α : J →₀ ℕ) :
    (∫ u, probe b u * jet p α u ∂vol J) = pairing p α b := by
  simp only [probe, pairing, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => intC (by
    exact continuous_const.mul ((wave i).continuous.mul (cont_jet p α))))]
  simp_rw [integral_const_mul, int_wave_jet]

def trig (J : Type) : StarSubalgebra ℂ C(Torus J, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range wave)
  star_mem' := by
    change Algebra.adjoin ℂ (range wave) ≤ star (Algebra.adjoin ℂ (range wave))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    refine Algebra.subset_adjoin ⟨-n, ?_⟩
    ext1 u
    exact wave_neg n u

lemma dense_probe : DenseRange (probe (J := J)) := by
  have spanEq : (trig J).toSubalgebra.toSubmodule = span ℂ (range wave) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_) subset_span
    · ext u
      simp [wave]
    · rintro _ _ _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨n + m, ContinuousMap.ext (wave_add n m)⟩
  have sep : (trig J).SeparatesPoints := by
    intro x y hxy
    rw [Ne, funext_iff, not_forall] at hxy
    obtain ⟨j, hj⟩ := hxy
    let n := Finsupp.single j (1 : ℤ)
    refine ⟨_, ⟨wave n, Algebra.subset_adjoin ⟨n, rfl⟩, rfl⟩, ?_⟩
    have eval (u : Torus J) : wave n u = (u j : ℂ) := by
      simp only [n, wave, ContinuousMap.coe_mk]
      rw [Finsupp.prod_single_index (by simp), zpow_one]
    exact fun h => hj (Circle.coe_injective ((eval x).symm.trans (h.trans (eval y))))
  have sw : (span ℂ (range (wave (J := J)))).topologicalClosure = ⊤ := by
    rw [← spanEq]
    exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
      (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep)
  intro f
  have hf : f ∈ (span ℂ (range (wave (J := J)))).topologicalClosure := by simp [sw]
  refine closure_mono ?_ hf
  intro g hg
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hg


lemma cont_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] :
    Continuous (fun f : C(Torus J, E) => ∫ u, f u ∂vol J) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply continuousAt_of_dominated (bound := fun _ => ‖f‖ + 1)
  · exact Eventually.of_forall fun g => g.continuous.aestronglyMeasurable
  · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (lt_add_one ‖f‖))] with g hg
    exact Eventually.of_forall fun u => (g.norm_coe_le_norm u).trans (le_of_lt hg)
  · exact integrable_const _
  · exact Eventually.of_forall fun u => (continuous_eval_const u).continuousAt

lemma direct (p : Poly J) (N : ℕ) (r : ℝ) (h : BallN p N r) : Test p N r := by
  intro b A
  simp_rw [← int_probe]
  apply le_trans (Finset.sum_le_sum (fun i _ => norm_integral_le_integral_norm _))
  rw [← integral_finsetSum _ (fun i _ => intC (((probe b).continuous.mul
    (cont_jet p i.val)).norm))]
  change _ ≤ r * ∫ u, ‖probe b u‖ ∂vol J
  rw [← integral_const_mul]
  refine integral_mono (intC (continuous_finsetSum _ (fun i _ =>
    ((probe b).continuous.mul (cont_jet p i.val)).norm)))
    (intC (continuous_const.mul (probe b).continuous.norm)) ?_
  intro u
  simp only [norm_mul, ← Finset.mul_sum]
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (h u A) (norm_nonneg _)

lemma continuous_test (p : Poly J) (N : ℕ) (r : ℝ) (h : Test p N r)
    (A : Finset (Index J N)) (g : C(Torus J, ℂ)) :
    (∑ α ∈ A, ‖∫ u, g u * jet p α.val u ∂vol J‖) ≤ r * ∫ u, ‖g u‖ ∂vol J := by
  have hc (a : Index J N) : Continuous (fun q : C(Torus J, ℂ) =>
      ‖∫ u, q u * jet p a.val u ∂vol J‖) := by
    let f : C(Torus J, ℂ) := ⟨_, cont_jet p a.val⟩
    exact (cont_integral.comp (continuous_id.mul (continuous_const (y := f)))).norm
  have hd : Continuous (fun q : C(Torus J, ℂ) => ∫ u, ‖q u‖ ∂vol J) := by
    let L : C(ℂ, ℝ) := ⟨_, continuous_norm⟩
    exact cont_integral.comp (show Continuous (fun q : C(Torus J, ℂ) => L.comp q) by fun_prop)
  refine dense_probe.induction_on g (isClosed_le (continuous_finsetSum _ (fun i _ => hc i))
    (continuous_const.mul hd)) ?_
  intro b
  simp_rw [int_probe]
  exact h b A


/- 用连续非负权函数局部化。 -/
lemma lower (f : Torus J → ℂ) (hf : Continuous f) (t : Torus J)
    (w : Torus J → ℝ) (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u) :
    (∫ u, (‖f t‖ - ‖f t - f u‖) * w u ∂vol J) ≤
      ‖∫ u, (w u : ℂ) * f u ∂vol J‖ := by
  have e : (∫ u, (w u : ℂ) * f t ∂vol J) =
      ((∫ u, w u ∂vol J : ℝ) : ℂ) * f t := by
    rw [integral_mul_const, integral_complex_ofReal]
  have b := norm_integral_le_integral_norm (μ := vol J)
    (fun u => (w u : ℂ) * (f t - f u))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)] at b
  simp_rw [mul_sub] at b
  rw [integral_sub (f := fun u => (w u : ℂ) * f t) (g := fun u => (w u : ℂ) * f u)
    (intC ((Complex.continuous_ofReal.comp hw).mul continuous_const)) (intC ((Complex.continuous_ofReal.comp hw).mul hf)), e] at b
  have d := norm_sub_norm_le (((∫ u, w u ∂vol J : ℝ) : ℂ) * f t)
    (∫ u, (w u : ℂ) * f u ∂vol J)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg hw0)] at d
  simp_rw [mul_comm _ (w _), mul_sub]
  rw [integral_sub (f := fun u => w u * ‖f t‖) (g := fun u => w u * ‖f t - f u‖)
    (intC (hw.mul continuous_const))
    (intC (hw.mul (continuous_const.sub hf).norm)), integral_mul_const]
  linarith only [d, b]

lemma reverse_test (p : Poly J) (N : ℕ) (r : ℝ) (h : Test p N r) : BallN p N r := by
  intro t A
  let g (i : Index J N) (u : Torus J) :=
    ‖jet p i.val t‖ - ‖jet p i.val t - jet p i.val u‖
  have hg (i) : Continuous (g i) :=
    continuous_const.sub (continuous_const.sub (cont_jet p i.val)).norm
  let D (u : Torus J) := (∑ i ∈ A, g i u) - r
  have hd : Continuous D := (continuous_finsetSum _ (fun i _ => hg i)).sub continuous_const
  let w (u : Torus J) := max (D u) 0
  have hw : Continuous w := hd.max continuous_const
  have hw0 (u) : 0 ≤ w u := le_max_right _ _
  have hb := continuous_test p N r h A ⟨fun u => (w u : ℂ), (Complex.continuous_ofReal.comp hw)⟩
  simp only [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw0 _)] at hb
  have hl : (∫ u, D u * w u ∂vol J) ≤ 0 := by
    simp only [D, sub_mul, Finset.sum_mul]
    rw [integral_sub (f := fun u => ∑ i ∈ A, g i u * w u) (g := fun u => r * w u)
      (intC (continuous_finsetSum _ (fun i _ => (hg i).mul hw)))
      (intC (continuous_const.mul hw)), integral_const_mul, sub_nonpos,
      integral_finsetSum A (f := fun i u => g i u * w u) (fun i _ => intC ((hg i).mul hw))]
    exact le_trans (Finset.sum_le_sum (fun i _ => lower _ (cont_jet p i.val) t w hw hw0)) hb
  by_contra! htr
  have ht : 0 < D t := by simpa [D, g] using sub_pos.mpr htr
  have hnn : ∀ u, 0 ≤ D u * w u := by
    intro u
    rcases le_total (D u) 0 with hu | hu
    · simp [w, max_eq_right hu]
    · exact mul_nonneg hu (hw0 u)
  exact hl.not_gt (integral_pos_of_integrable_nonneg_nonzero (hd.mul hw)
    (intC (hd.mul hw)) hnn (mul_pos ht (lt_max_of_lt_left ht)).ne')


lemma cost_nonneg (b : Poly J) : 0 ≤ cost b :=
  integral_nonneg (fun _ => norm_nonneg _)

lemma coeff_le {a : Freq J → ℂ} {r : ℝ} (h : Test a 0 r) (n : Freq J) :
    ‖a n‖ ≤ r := by
  let z : Index J 0 := ⟨0, by simp⟩
  let b : Poly J := Finsupp.single (-n) 1
  have cn : cost b = 1 := by
    change (∫ u, ‖probe b u‖ ∂vol J) = 1
    have hu (u : Torus J) : ‖probe b u‖ = 1 := by
      simp only [b, probe]
      rw [Finsupp.sum_single_index (by simp), one_smul]
      simp only [wave, ContinuousMap.coe_mk, Finsupp.prod, norm_prod,
        Circle.norm_coe, Finset.prod_const_one]
    simp [hu]
  have hh := h b {z}
  rw [cn, mul_one, Finset.sum_singleton] at hh
  simpa [b, pairing, z, symbol] using hh

lemma sub_test {a c : Freq J → ℂ} {N : ℕ} {r s : ℝ}
    (ha : Test a N r) (hc : Test c N s) : Test (a - c) N (r + s) := by
  intro b A
  rw [add_mul]
  apply le_trans _ (add_le_add (ha b A) (hc b A))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : pairing (a - c) i.val b = pairing a i.val b - pairing c i.val b := by
    simp [pairing, Finsupp.sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact norm_sub_le _ _

lemma limit_test {a : ℕ → Freq J → ℂ} {c : Freq J → ℂ} {N : ℕ} {r : ℝ}
    (ha : ∀ n, Tendsto (fun i => a i n) atTop (𝓝 (c n)))
    (hb : ∀ᶠ i in atTop, Test (a i) N r) : Test c N r := by
  intro b A
  refine le_of_tendsto (f := fun i => ∑ α ∈ A, ‖pairing (a i) α.val b‖)
    ?_ (hb.mono (fun i hi => hi b A))
  refine tendsto_finsetSum _ fun α _ => Tendsto.norm ?_
  unfold pairing Finsupp.sum
  exact tendsto_finsetSum _ fun n _ => tendsto_const_nhds.mul
    ((ha (-n)).mul tendsto_const_nhds)


/- 系数测试给出的距离在多项式上等于原题的半范数。 -/
lemma compare_poly {p q : Poly J} {a : Freq J → ℂ} {N : ℕ} {r : ℝ}
    (hp : Test (a - ⇑p) N (r / 2)) (hq : Test (a - ⇑q) N (r / 2)) :
    BallN (p - q) N r := by
  have h := sub_test hq hp
  rw [add_halves, sub_sub_sub_cancel_left] at h
  exact reverse_test _ _ _ h

def Approaches (p : ℕ → Poly J) (a : Freq J → ℂ) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, Test (a - ⇑(p i)) N ε

lemma approaches_cauchy {p : ℕ → Poly J} {a : Freq J → ℂ} (h : Approaches p a) :
    SmoothCauchy p := by
  intro N ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h N (ε / 2) (half_pos hε))
  exact ⟨K, fun i hi j hj => compare_poly (hK i hi) (hK j hj)⟩

lemma approaches_limit {p : ℕ → Poly J} {a : Freq J → ℂ} (h : Approaches p a)
    (n : Freq J) : Tendsto (fun i => p i n) atTop (𝓝 (a n)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h 0 (ε / 2) (half_pos hε)] with i hi
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (coeff_le hi n) (half_lt_self hε)

lemma coeff_cauchy (p : Rep J) (n : Freq J) : CauchySeq (fun i => p.val i n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := p.property 0 (ε / 2) (half_pos hε)
  refine ⟨K, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (coeff_le (direct _ _ _ (hK i hi j hj)) n) (half_lt_self hε)

def coeff (p : Rep J) (n : Freq J) := (cauchySeq_tendsto_of_complete (coeff_cauchy p n)).choose

lemma coeff_lim (p : Rep J) (n : Freq J) :
    Tendsto (fun i => p.val i n) atTop (𝓝 (coeff p n)) :=
  (cauchySeq_tendsto_of_complete (coeff_cauchy p n)).choose_spec

lemma coeff_approach (p : Rep J) : Approaches p.val (coeff p) := by
  intro N ε hε
  obtain ⟨K, hK⟩ := p.property N ε hε
  filter_upwards [eventually_ge_atTop K] with i hi
  apply limit_test (a := fun j => ⇑(p.val j) - ⇑(p.val i))
  · intro n
    exact (coeff_lim p n).sub tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop K] with j hj
    have h := direct (p.val j - p.val i) N ε (hK j hj i hi)
    rw [Finsupp.coe_sub] at h
    exact h


lemma good (p : Rep J) : Criterion (coeff p) := by
  intro k
  have he : ∀ᶠ i in atTop, ∀ N ∈ Finset.range (k + 1),
      Test (coeff p - ⇑(p.val i)) N (1 / ((k : ℝ) + 1)) :=
    (eventually_all_finset _).2 (fun N _ => coeff_approach p N _ (by positivity))
  obtain ⟨i, hi⟩ := he.exists
  exact ⟨p.val i, fun N hN => hi N (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))⟩

lemma recover (a : Freq J → ℂ) (ha : Criterion a) : ∃ p : Rep J, coeff p = a := by
  choose d hd using ha
  have hap : Approaches d a := by
    intro N ε hε
    have hl : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop N, hl.eventually (gt_mem_nhds hε)] with i hi hi'
    intro b A
    exact le_trans (hd i N hi b A) (mul_le_mul_of_nonneg_right hi'.le (cost_nonneg b))
  let p : Rep J := ⟨d, approaches_cauchy hap⟩
  exact ⟨p, funext fun n => tendsto_nhds_unique (coeff_lim p n) (approaches_limit hap n)⟩

lemma same_iff (p q : Rep J) : Same p q ↔ coeff p = coeff q := by
  constructor
  · intro h
    funext n
    have hz : Tendsto (fun i => p.val i n - q.val i n) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h 0 _ (half_pos hε)] with i hi
      rw [dist_zero_right]
      exact lt_of_le_of_lt (coeff_le (direct _ _ _ hi) n) (half_lt_self hε)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((coeff_lim p n).sub (coeff_lim q n)) hz)
  · intro e N ε hε
    filter_upwards [coeff_approach p N _ (half_pos hε), coeff_approach q N _ (half_pos hε)]
      with i hp hq
    rw [e] at hp
    exact compare_poly hp hq

def transform (J : Type) : Smooth J → {a : Freq J → ℂ // Criterion a} :=
  Quot.lift (fun p : Rep J => ⟨coeff p, good p⟩)
    (fun p q h => Subtype.ext ((same_iff p q).mp h))

lemma bij (J : Type) : Function.Bijective (transform J) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro p
    refine Quot.inductionOn y ?_
    intro q h
    exact Quot.sound ((same_iff p q).mpr (congrArg Subtype.val h))
  · intro a
    obtain ⟨p, hp⟩ := recover a.val a.property
    exact ⟨Quot.mk Same p, Subtype.ext hp⟩

end
end OMA.S_mo_345734_c2.FourierTests

open OMA.S_mo_345734_c2.FourierTests in
theorem OMA.solution : type_of% @OMA.S_mo_345734_c2.main := by
  intro J
  exact ⟨Equiv.ofBijective (transform J) (bij J), coeff_lim⟩
