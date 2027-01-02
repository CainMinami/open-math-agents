import OMAStatements.S_arxiv_2311_17052_c2
import Mathlib

/-!
Proof of arxiv-2311.17052-c2. The model, the critical speed and the exponential case: Y. Baryshnikov,
A. L. Stolyar, https://arxiv.org/abs/2311.17052. Existence of waves exactly above a threshold speed for nonlocal monostable
equations: H. Yagisita, https://doi.org/10.2977/prims/1260476648. The argument below is self-contained.

Put u = 1 - φ. By Fubini the wave equation is -v u' = H u, H u (x) = lam (E u(x - Z) - u(x)) + u(x) (1 - u(x)).

Existence for v > v_**. There are ζ < ζ' ≤ 2 ζ with v(ζ) = v and v(ζ') < v (intermediate values and convexity).
The equation is a fixed point equation u = T u with T monotone; min(1, exp(-ζ x)) is a supersolution and
exp(-ζ x) - k exp(-ζ' x) bounds T a from below whenever it bounds a from below. The infimum of all supersolutions
above that lower bound is a fixed point, and its limits at ±∞ are zeros of d (1 - d).
Existence for v = v_**: waves of speeds v + 1/(n+1), shifted to take the value 1/2 at 0, are equi-Lipschitz; a
subsequence converges pointwise and the limit solves the equation.

Nonexistence. For a wave u of speed v let ρ be the supremum of the θ with θ u ≤ -u' near +∞. A Harnack inequality
u(x) ≤ C u(x + h) gives ρ < ∞. If θ is admissible then u(x - z) ≥ exp(θ z) u(x) far to the right, so the equation shows
that (lam E[exp(θ Z); Z ≤ R] - lam + 1 - δ) / v is admissible as well. Hence lam E[exp(ρ Z)] - lam + 1 ≤ v ρ by
Fatou, which is v(ρ) ≤ v, so v_** ≤ v.
-/

open MeasureTheory Filter Topology Set

namespace P2311

/-- average of `u` along `x + c z`, `z ~ κ` -/
noncomputable def A (c : ℝ) (κ : Measure ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, u (x + c * z) ∂κ

structure Adm (C : ℝ) (u : ℝ → ℝ) : Prop where
  anti : Antitone u
  nonneg : ∀ x, 0 ≤ u x
  le : ∀ x, u x ≤ C

/-- right-hand side of the wave equation for `u = 1 - φ` -/
noncomputable def H (lam : ℝ) (ν : Measure ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  lam * (A (-1) ν u x - u x) + u x * (1 - u x)

structure Wave (lam : ℝ) (ν : Measure ℝ) (v : ℝ) (u : ℝ → ℝ) : Prop where
  adm : Adm 1 u
  ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x
  bot : Tendsto u atBot (𝓝 1)
  top : Tendsto u atTop (𝓝 0)

theorem Adm.integrable {C c : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ] {u : ℝ → ℝ} (h : Adm C u) (x : ℝ) :
    Integrable (fun z => u (x + c * z)) κ := by
  refine Integrable.of_bound (C := C) ?_ ?_
  · exact (h.anti.measurable.comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
    exact h.le _

theorem Adm.A {C c : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ] {u : ℝ → ℝ} (h : Adm C u) :
    Adm C (A c κ u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact integral_mono (h.integrable y) (h.integrable x) fun z => h.anti (by linarith)
  · intro x
    exact integral_nonneg fun z => h.nonneg _
  · intro x
    have := integral_mono (h.integrable (c := c) (κ := κ) x) (integrable_const C) fun _ => h.le _
    simpa [P2311.A] using this

theorem A_mono {C c : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ] {u w : ℝ → ℝ} (h : Adm C u) (h' : Adm C w)
    (hle : ∀ x, u x ≤ w x) (x : ℝ) : A c κ u x ≤ A c κ w x :=
  integral_mono (h.integrable x) (h'.integrable x) fun z => hle _

theorem A_tendsto {C c d : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ] {u : ℝ → ℝ} (h : Adm C u)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : ∀ z : ℝ, Tendsto (fun x => x + z) l l)
    (hu : Tendsto u l (𝓝 d)) : Tendsto (A c κ u) l (𝓝 d) := by
  have : Tendsto (fun x => ∫ z, u (x + c * z) ∂κ) l (𝓝 (∫ _, d ∂κ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun x => (h.integrable x).aestronglyMeasurable
    · refine Eventually.of_forall fun x => Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
      exact h.le _
    · exact Eventually.of_forall fun z => hu.comp (hl _)
  change Tendsto (fun x => ∫ z, u (x + c * z) ∂κ) l (𝓝 d)
  simpa using this

theorem A_continuous {C c : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ] {u : ℝ → ℝ} (h : Adm C u)
    (hu : Continuous u) : Continuous (A c κ u) := by
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact fun x => (h.integrable x).aestronglyMeasurable
  · refine fun x => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
    exact h.le _
  · exact Eventually.of_forall fun z => by fun_prop

theorem H_continuous {lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (hu : Continuous u) : Continuous (H lam ν u) := by
  have := A_continuous (c := -1) (κ := ν) h hu
  unfold H
  fun_prop

theorem H_bound {lam : ℝ} (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (x : ℝ) : |H lam ν u x| ≤ lam + 1 := by
  have h1 := (h.A (c := -1) (κ := ν)).nonneg x
  have h2 := (h.A (c := -1) (κ := ν)).le x
  have h3 := h.nonneg x
  have h4 := h.le x
  unfold H
  rw [abs_le]
  constructor <;> nlinarith

theorem ode_integral {lam v : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x) (a b : ℝ) :
    u b - u a = ∫ y in a..b, -(H lam ν u y) / v := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (ode x).continuousAt
  have := H_continuous (lam := lam) (ν := ν) h hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ode x)]
  exact (by fun_prop : Continuous fun y => -(H lam ν u y) / v).intervalIntegrable _ _

theorem ode_of_integral {lam v : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (hc : Continuous u) (hi : ∀ a b, u b - u a = ∫ y in a..b, -(H lam ν u y) / v) (x : ℝ) :
    HasDerivAt u (-(H lam ν u x) / v) x := by
  have := H_continuous (lam := lam) (ν := ν) h hc
  have hc' : Continuous fun y => -(H lam ν u y) / v := by fun_prop
  have h1 : u = fun b => u 0 + ∫ y in (0:ℝ)..b, -(H lam ν u y) / v := by
    funext b; rw [← hi]; ring
  have h2 := (intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable 0 x)
    (hc'.stronglyMeasurableAtFilter _ _) hc'.continuousAt).const_add (u 0)
  rw [← h1] at h2
  exact h2

theorem ode_limit {lam v d : ℝ} (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x) {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    (hl : ∀ z : ℝ, Tendsto (fun x => x + z) l l)
    (hl' : ∀ ξ : ℝ → ℝ, (∀ x, x < ξ x ∧ ξ x < x + 1) → Tendsto ξ l l)
    (hu : Tendsto u l (𝓝 d)) : d * (1 - d) = 0 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (ode x).continuousAt
  have h1 : ∀ x, ∃ ξ, (x < ξ ∧ ξ < x + 1) ∧ -(H lam ν u ξ) / v = u (x + 1) - u x := by
    intro x
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope u (fun x => -(H lam ν u x) / v)
      (by linarith : x < x + 1) hc.continuousOn (fun y _ => ode y)
    exact ⟨ξ, hξ, by rw [e]; simp⟩
  choose ξ hξ e using h1
  have hH : Tendsto (H lam ν u) l (𝓝 (lam * (d - d) + d * (1 - d))) := by
    unfold H
    exact (((A_tendsto h hl hu).sub hu).const_mul _).add (hu.mul (hu.const_sub 1))
  have h2 : Tendsto (fun x => -(H lam ν u (ξ x)) / v) l (𝓝 (-(lam * (d - d) + d * (1 - d)) / v)) :=
    ((hH.comp (hl' ξ hξ)).neg).div_const v
  have h3 : Tendsto (fun x => u (x + 1) - u x) l (𝓝 (d - d)) := (hu.comp (hl 1)).sub hu
  simp_rw [e] at h2
  have h4 := tendsto_nhds_unique h2 h3
  rw [sub_self, mul_zero, zero_add, div_eq_zero_iff, neg_eq_zero] at h4
  exact h4.resolve_right hv.ne'

theorem limit_bot {lam v d : ℝ} (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x)
    (hu : Tendsto u atBot (𝓝 d)) : d * (1 - d) = 0 :=
  ode_limit hv h ode (fun z => tendsto_atBot_add_const_right _ z tendsto_id)
    (fun _ hξ => tendsto_atBot_mono (fun x => (hξ x).2.le) (tendsto_atBot_add_const_right _ 1 tendsto_id)) hu

theorem limit_top {lam v d : ℝ} (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x)
    (hu : Tendsto u atTop (𝓝 d)) : d * (1 - d) = 0 :=
  ode_limit hv h ode (fun z => tendsto_atTop_add_const_right _ z tendsto_id)
    (fun _ hξ => tendsto_atTop_mono (fun x => (hξ x).1.le) tendsto_id) hu

theorem lim_bot {u : ℝ → ℝ} (h : Adm 1 u) : ∃ d, Tendsto u atBot (𝓝 d) ∧ d ≤ 1 ∧ ∀ x, u x ≤ d := by
  have hb : BddAbove (range u) := ⟨1, by rintro _ ⟨x, rfl⟩; exact h.le x⟩
  exact ⟨_, tendsto_atBot_ciSup h.anti hb, ciSup_le h.le, fun x => le_ciSup hb x⟩

theorem lim_top {u : ℝ → ℝ} (h : Adm 1 u) : ∃ d, Tendsto u atTop (𝓝 d) ∧ 0 ≤ d ∧ ∀ x, d ≤ u x := by
  have hb : BddBelow (range u) := ⟨0, by rintro _ ⟨x, rfl⟩; exact h.nonneg x⟩
  exact ⟨_, tendsto_atTop_ciInf h.anti hb, le_ciInf h.nonneg, fun x => ciInf_le hb x⟩

/-- a solution with the value `1/2` at `0` is a wave -/
theorem wave_of_half {lam v : ℝ} (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x) {x₀ : ℝ} (h0 : 0 < u x₀) {x₁ : ℝ} (h1 : u x₁ < 1) :
    Wave lam ν v u := by
  obtain ⟨d, hd, hd1, hd2⟩ := lim_bot h
  obtain ⟨e, he, he1, he2⟩ := lim_top h
  have a1 := limit_bot hv h ode hd
  have a2 := limit_top hv h ode he
  have : d = 1 := by
    rcases mul_eq_zero.1 a1 with h | h
    · have := hd2 x₀; linarith
    · linarith
  subst this
  have : e = 0 := by
    rcases mul_eq_zero.1 a2 with h | h
    · exact h
    · have := he2 x₁; linarith
  subst this
  exact ⟨h, ode, hd, he⟩

theorem Wave.shift {lam v : ℝ} {ν : Measure ℝ} {u : ℝ → ℝ} (h : Wave lam ν v u) (a : ℝ) :
    Wave lam ν v (fun x => u (x + a)) := by
  refine ⟨⟨fun x y hxy => h.adm.anti (by linarith), fun x => h.adm.nonneg _, fun x => h.adm.le _⟩, ?_, ?_, ?_⟩
  · intro x
    have := (h.ode (x + a)).comp_add_const x a
    have e : H lam ν (fun x => u (x + a)) x = H lam ν u (x + a) := by
      have : ∀ z : ℝ, x + -1 * z + a = x + a + -1 * z := fun z => by ring
      simp only [H, P2311.A, this]
    rw [e]; exact this
  · exact h.bot.comp (tendsto_atBot_add_const_right _ a tendsto_id)
  · exact h.top.comp (tendsto_atTop_add_const_right _ a tendsto_id)

theorem Wave.half {lam v : ℝ} {ν : Measure ℝ} {u : ℝ → ℝ} (h : Wave lam ν v u) : ∃ a, u a = 1 / 2 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (h.ode x).continuousAt
  obtain ⟨a, ha⟩ := (h.bot.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))).exists
  obtain ⟨b, hb⟩ := (h.top.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  exact mem_range_of_exists_le_of_exists_ge hc ⟨b, hb.le⟩ ⟨a, ha.le⟩

theorem ode_lip {lam v v₀ : ℝ} (hlam : 0 < lam) (hv₀ : 0 < v₀) (hv : v₀ ≤ v) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {u : ℝ → ℝ} (h : Adm 1 u)
    (ode : ∀ x, HasDerivAt u (-(H lam ν u x) / v) x) (a b : ℝ) :
    |u b - u a| ≤ (lam + 1) / v₀ * |b - a| := by
  rw [ode_integral h ode a b, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
  rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < v)]
  exact div_le_div₀ (by linarith) (H_bound hlam h y) hv₀ hv

theorem compactness {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (w : ℕ → ℝ) (hw : ∀ n, v ≤ w n) (hwl : Tendsto w atTop (𝓝 v)) (hex : ∀ n, ∃ u, Wave lam ν (w n) u) :
    ∃ u, Wave lam ν v u := by
  have h1 : ∀ n, ∃ u, Wave lam ν (w n) u ∧ u 0 = 1 / 2 := by
    intro n
    obtain ⟨u, hu⟩ := hex n
    obtain ⟨a, ha⟩ := hu.half
    exact ⟨_, hu.shift a, by simpa using ha⟩
  choose u hu hu0 using h1
  let U : ℕ → ℚ → Icc (0:ℝ) 1 := fun n q => ⟨u n q, (hu n).adm.nonneg _, (hu n).adm.le _⟩
  obtain ⟨g, -, k, hk, hg⟩ := (isCompact_univ : IsCompact (univ : Set (ℚ → Icc (0:ℝ) 1))).tendsto_subseq
    (x := U) (fun n => mem_univ _)
  have hq : ∀ q : ℚ, Tendsto (fun n => u (k n) q) atTop (𝓝 (g q : ℝ)) := by
    intro q
    exact (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.1 hg) q)
  set L := (lam + 1) / v with hL
  have hLpos : 0 < L := by positivity
  have hlip : ∀ n a b, |u n b - u n a| ≤ L * |b - a| := fun n a b =>
    ode_lip hlam hv (hw n) (hu n).adm (hu n).ode a b
  have hx : ∀ x : ℝ, ∃ y, Tendsto (fun n => u (k n) x) atTop (𝓝 y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε / (4 * L) by
      have : 0 < ε / (4 * L) := by positivity
      linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hq q).cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1 ⊢
    have h2 := hlip (k n) q x
    have h3 := hlip (k N) x q
    have h4 : |x - q| ≤ ε / (4 * L) := by rw [abs_le]; constructor <;> linarith
    have h4' : |q - x| ≤ ε / (4 * L) := by rw [abs_le]; constructor <;> linarith
    have h5 : L * (ε / (4 * L)) = ε / 4 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h4 hLpos.le
    have h7 := mul_le_mul_of_nonneg_left h4' hLpos.le
    rw [h5] at h6 h7
    have e : u (k n) x - u (k N) x = (u (k n) x - u (k n) q) + (u (k n) q - u (k N) q)
      + (u (k N) q - u (k N) x) := by ring
    rw [e]
    have t1 := abs_add_le ((u (k n) x - u (k n) q) + (u (k n) q - u (k N) q)) (u (k N) q - u (k N) x)
    have t2 := abs_add_le (u (k n) x - u (k n) q) (u (k n) q - u (k N) q)
    linarith
  choose u' hu' using hx
  have hadm : Adm 1 u' := by
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
    · exact le_of_tendsto_of_tendsto' (hu' y) (hu' x) fun n => (hu (k n)).adm.anti hxy
    · exact ge_of_tendsto' (hu' x) fun n => (hu (k n)).adm.nonneg x
    · exact le_of_tendsto' (hu' x) fun n => (hu (k n)).adm.le x
  have hlip' : ∀ a b, |u' b - u' a| ≤ L * |b - a| := fun a b =>
    le_of_tendsto' ((hu' b).sub (hu' a)).abs fun n => hlip (k n) a b
  have hcont : Continuous u' := by
    have : LipschitzWith (Real.toNNReal L) u' := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hLpos.le]
      exact hlip' b a
    exact this.continuous
  have hA : ∀ y, Tendsto (fun n => A (-1) ν (u (k n)) y) atTop (𝓝 (A (-1) ν u' y)) := by
    intro y
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
    · exact fun n => ((hu (k n)).adm.integrable y).aestronglyMeasurable
    · refine fun n => Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ((hu (k n)).adm.nonneg _)]
      exact (hu (k n)).adm.le _
    · exact Eventually.of_forall fun z => hu' _
  have hHt : ∀ y, Tendsto (fun n => -(H lam ν (u (k n)) y) / w (k n)) atTop (𝓝 (-(H lam ν u' y) / v)) := by
    intro y
    refine Tendsto.div ?_ (hwl.comp hk.tendsto_atTop) hv.ne'
    exact ((((hA y).sub (hu' y)).const_mul lam).add ((hu' y).mul ((hu' y).const_sub 1))).neg
  have hint : ∀ a b, u' b - u' a = ∫ y in a..b, -(H lam ν u' y) / v := by
    intro a b
    refine tendsto_nhds_unique ((hu' b).sub (hu' a)) ?_
    simp_rw [fun n => ode_integral (hu (k n)).adm (hu (k n)).ode a b]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L) ?_ ?_ (by simp) ?_
    · refine Eventually.of_forall fun n => ?_
      have hc : Continuous (u (k n)) := continuous_iff_continuousAt.2 fun x => ((hu (k n)).ode x).continuousAt
      have := H_continuous (lam := lam) (ν := ν) (hu (k n)).adm hc
      exact (by fun_prop : Continuous fun y => -(H lam ν (u (k n)) y) / w (k n)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun y _ => ?_
      rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hv (hw _))]
      exact div_le_div₀ (by linarith) (H_bound hlam (hu (k n)).adm y) hv (hw _)
    · exact Eventually.of_forall fun y _ => hHt y
  have h0 : u' 0 = 1 / 2 := by
    refine tendsto_nhds_unique (hu' 0) ?_
    simp [hu0]
  exact ⟨u', wave_of_half hv hadm (ode_of_integral hadm hcont hint) (x₀ := 0) (by rw [h0]; norm_num)
    (x₁ := 0) (by rw [h0]; norm_num)⟩

noncomputable def K (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun s => ENNReal.ofReal (r * Real.exp (-r * s)))

theorem K_integral {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ s, f s ∂(K r) = ∫ s in Ioi 0, r * Real.exp (-r * s) * f s := by
  unfold K
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem K_prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (K r) := by
  constructor
  unfold K
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0).const_mul r)
      (Eventually.of_forall fun s => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -r < 0) 0]
  simp [hr.ne']

theorem K_pos (r : ℝ) : ∀ᵐ s ∂(K r), 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem K_exp_integrable {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (x : ℝ) :
    Integrable (fun s => Real.exp (-θ * (x + 1 * s))) (K r) := by
  have := K_prob hr
  refine Integrable.of_bound (C := Real.exp (-θ * x)) (by fun_prop) ?_
  filter_upwards [K_pos r] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith

theorem K_exp {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (x : ℝ) :
    ∫ s, Real.exp (-θ * (x + 1 * s)) ∂(K r) = r / (r + θ) * Real.exp (-θ * x) := by
  rw [K_integral hr]
  have : ∀ s : ℝ, r * Real.exp (-r * s) * Real.exp (-θ * (x + 1 * s))
      = (r * Real.exp (-θ * x)) * Real.exp ((-(r + θ)) * s) := by
    intro s
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  have : r + θ ≠ 0 := by positivity
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp

theorem K_shift {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (x : ℝ) :
    A 1 (K r) f x = r * Real.exp (r * x) * ∫ y in Ioi x, Real.exp (-r * y) * f y := by
  unfold A
  rw [K_integral hr, ← integral_const_mul]
  have := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) (fun y => r * Real.exp (r * x) * (Real.exp (-r * y) * f y)) (Ioi x)
  rw [← this]
  have e : (fun s => x + s) ⁻¹' Ioi x = Ioi 0 := by ext s; simp
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have : Real.exp (-r * s) = Real.exp (r * x) * Real.exp (-r * (x + s)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [this, one_mul]
  ring

/-- nonlinear part -/
noncomputable def g (lam : ℝ) (ν : Measure ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  lam * A (-1) ν u y + (2 * u y - u y ^ 2)

noncomputable def T (lam v : ℝ) (ν : Measure ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  A 1 (K ((lam + 1) / v)) (g lam ν u) x / (lam + 1)

theorem g_mono {lam : ℝ} (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u w : ℝ → ℝ}
    (hu : Adm 1 u) (hw : Adm 1 w) (h : ∀ x, u x ≤ w x) (x : ℝ) : g lam ν u x ≤ g lam ν w x := by
  have h1 := A_mono (c := -1) (κ := ν) hu hw h x
  have h2 := h x
  have h3 := hw.le x
  have h4 := mul_le_mul_of_nonneg_left h1 hlam.le
  unfold g
  nlinarith

theorem g_adm {lam : ℝ} (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ}
    (hu : Adm 1 u) : Adm (lam + 1) (g lam ν u) := by
  have hA := hu.A (c := -1) (κ := ν)
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hA.anti hxy) hlam.le
    have h2 := hu.anti hxy
    have h3 := hu.le x
    unfold g
    nlinarith
  · have h1 := mul_nonneg hlam.le (hA.nonneg x)
    have h2 := hu.nonneg x
    have h3 := hu.le x
    unfold g
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (hA.le x) hlam.le
    unfold g
    nlinarith [sq_nonneg (1 - u x)]

theorem T_mono {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u w : ℝ → ℝ}
    (hu : Adm 1 u) (hw : Adm 1 w) (h : ∀ x, u x ≤ w x) (x : ℝ) : T lam v ν u x ≤ T lam v ν w x := by
  have := K_prob (r := (lam + 1) / v) (by positivity)
  unfold T
  exact div_le_div_of_nonneg_right (A_mono (g_adm hlam hu) (g_adm hlam hw) (g_mono hlam hu hw h) x)
    (by linarith)

theorem T_adm {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ}
    (hu : Adm 1 u) : Adm 1 (T lam v ν u) := by
  have := K_prob (r := (lam + 1) / v) (by positivity)
  have h := (g_adm (ν := ν) hlam hu).A (c := 1) (κ := K ((lam + 1) / v))
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
  · exact div_le_div_of_nonneg_right (h.anti hxy) (by linarith)
  · exact div_nonneg (h.nonneg x) (by linarith)
  · unfold T
    rw [div_le_one (by linarith)]
    exact h.le x

theorem fixed_ode {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ → ℝ}
    (hu : Adm 1 u) (hfix : ∀ x, u x = T lam v ν u x) (x : ℝ) :
    HasDerivAt u (-(H lam ν u x) / v) x := by
  set r := (lam + 1) / v with hr
  have hrpos : 0 < r := by positivity
  have hg := g_adm (ν := ν) hlam hu
  set F : ℝ → ℝ := fun y => Real.exp (-r * y) * g lam ν u y with hF
  have hint : ∀ a, IntegrableOn F (Ioi a) := by
    intro a
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith : -r < 0) a).mul_const (lam + 1)) ?_ ?_
    · exact ((by fun_prop : Measurable fun y => Real.exp (-r * y)).mul hg.anti.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg.nonneg y))]
      exact mul_le_mul_of_nonneg_left (hg.le y) (Real.exp_pos _).le
  have hii : ∀ a b, IntervalIntegrable F volume a b := fun a b =>
    ⟨(hint a).mono_set Ioc_subset_Ioi_self, (hint b).mono_set Ioc_subset_Ioi_self⟩
  have hrep : u = fun x => 1 / v * Real.exp (r * x) * ((∫ y in Ioi 0, F y) - ∫ y in (0:ℝ)..x, F y) := by
    funext x
    rw [hfix x]
    unfold T
    have e1 : r / (lam + 1) = 1 / v := by rw [hr]; field_simp
    have e2 : (∫ y in Ioi x, Real.exp (-r * y) * g lam ν u y) = ∫ y in Ioi x, F y := rfl
    rw [← hr, K_shift hrpos, ← intervalIntegral.integral_Ioi_sub_Ioi' (hint 0) (hint x), sub_sub_cancel, e2,
      ← e1]
    ring
  have hc : Continuous u := by
    rw [hrep]
    have := intervalIntegral.continuous_primitive hii 0
    fun_prop
  have hgc : Continuous (g lam ν u) := by
    have := A_continuous (c := -1) (κ := ν) hu hc
    unfold g
    fun_prop
  have hFc : Continuous F := by rw [hF]; fun_prop
  have h1 : HasDerivAt (fun x => 1 / v * Real.exp (r * x)) (1 / v * (Real.exp (r * x) * r)) x := by
    have : HasDerivAt (fun x => r * x) r x := by simpa using (hasDerivAt_id x).const_mul r
    exact this.exp.const_mul _
  have h2 : HasDerivAt (fun x => (∫ y in Ioi 0, F y) - ∫ y in (0:ℝ)..x, F y) (-F x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 x)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt).const_sub _
  have h3 := h1.mul h2
  have hux := congrFun hrep x
  have h4 := h3.congr_of_eventuallyEq (f₁ := u) (Eventually.of_forall fun y => congrFun hrep y)
  have e1 : Real.exp (r * x) * Real.exp (-r * x) = 1 := by rw [← Real.exp_add]; simp
  have e2 : 1 / v * (Real.exp (r * x) * r) * ((∫ y in Ioi 0, F y) - ∫ y in (0:ℝ)..x, F y) = r * u x := by
    rw [hux]; ring
  have e3 : 1 / v * Real.exp (r * x) * -F x = - (g lam ν u x / v) := by
    rw [hF]
    linear_combination (-(g lam ν u x) / v) * e1
  rw [e2, e3] at h4
  have e4 : -(H lam ν u x) / v = r * u x + - (g lam ν u x / v) := by
    rw [hr]
    unfold H g
    field_simp
    ring
  rw [e4]
  exact h4

section construct

variable {lam v ζ ζ' M M' : ℝ} {ν : Measure ℝ}

theorem A_exp (hM : Integrable (fun z => Real.exp (ζ * z)) ν) (y : ℝ) :
    Integrable (fun z => Real.exp (-ζ * (y + -1 * z))) ν ∧
    ∫ z, Real.exp (-ζ * (y + -1 * z)) ∂ν = Real.exp (-ζ * y) * ∫ z, Real.exp (ζ * z) ∂ν := by
  have : ∀ z, Real.exp (-ζ * (y + -1 * z)) = Real.exp (-ζ * y) * Real.exp (ζ * z) := by
    intro z; rw [← Real.exp_add]; ring_nf
  simp_rw [this]
  exact ⟨hM.const_mul _, integral_const_mul _ _⟩

theorem T_high (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hζ : 0 < ζ)
    (hM : Integrable (fun z => Real.exp (ζ * z)) ν)
    (e : lam * (∫ z, Real.exp (ζ * z) ∂ν) - lam + 1 = v * ζ) {a : ℝ → ℝ} (ha : Adm 1 a)
    (haw : ∀ x, a x ≤ Real.exp (-ζ * x)) (x : ℝ) : T lam v ν a x ≤ Real.exp (-ζ * x) := by
  have hr : 0 < (lam + 1) / v := by positivity
  have := K_prob hr
  have h1 : ∀ y, g lam ν a y ≤ (lam + 1 + v * ζ) * Real.exp (-ζ * y) := by
    intro y
    have h2 : A (-1) ν a y ≤ Real.exp (-ζ * y) * ∫ z, Real.exp (ζ * z) ∂ν := by
      rw [← (A_exp hM y).2]
      exact integral_mono (ha.integrable y) (A_exp hM y).1 fun z => haw _
    have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
    have h4 := haw y
    have h5 : (lam + 1 + v * ζ) * Real.exp (-ζ * y)
      = lam * (Real.exp (-ζ * y) * ∫ z, Real.exp (ζ * z) ∂ν) + 2 * Real.exp (-ζ * y) := by
      rw [← e]; ring
    rw [h5]
    unfold g
    nlinarith [sq_nonneg (a y)]
  have h2 : A 1 (K ((lam + 1) / v)) (g lam ν a) x ≤ (lam + 1) * Real.exp (-ζ * x) := by
    calc A 1 (K ((lam + 1) / v)) (g lam ν a) x
        ≤ ∫ s, (lam + 1 + v * ζ) * Real.exp (-ζ * (x + 1 * s)) ∂(K ((lam + 1) / v)) :=
          integral_mono ((g_adm hlam ha).integrable x) ((K_exp_integrable hr hζ x).const_mul _) fun s => h1 _
      _ = (lam + 1) * Real.exp (-ζ * x) := by
          rw [integral_const_mul, K_exp hr hζ]
          have : lam + 1 + v * ζ ≠ 0 := by positivity
          have : (lam + 1) / v + ζ ≠ 0 := by positivity
          field_simp
  unfold T
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem T_low (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hζ : 0 < ζ) (hζζ : ζ < ζ') (hζ2 : ζ' ≤ 2 * ζ)
    (hM : Integrable (fun z => Real.exp (ζ * z)) ν) (hM' : Integrable (fun z => Real.exp (ζ' * z)) ν)
    (e : lam * (∫ z, Real.exp (ζ * z) ∂ν) - lam + 1 = v * ζ) {k : ℝ} (hk1 : 1 ≤ k)
    (hk : 1 ≤ k * (v * ζ' - (lam * (∫ z, Real.exp (ζ' * z) ∂ν) - lam + 1)))
    {a : ℝ → ℝ} (ha : Adm 1 a)
    (haw : ∀ x, Real.exp (-ζ * x) - k * Real.exp (-ζ' * x) ≤ a x) (x : ℝ) :
    Real.exp (-ζ * x) - k * Real.exp (-ζ' * x) ≤ T lam v ν a x := by
  have hr : 0 < (lam + 1) / v := by positivity
  have := K_prob hr
  have hζ' : 0 < ζ' := by linarith
  set M := ∫ z, Real.exp (ζ * z) ∂ν with hMdef
  set M' := ∫ z, Real.exp (ζ' * z) ∂ν with hMdef'
  have h1 : ∀ y, (lam + 1 + v * ζ) * Real.exp (-ζ * y) - (k * (lam + 1 + v * ζ')) * Real.exp (-ζ' * y)
      ≤ g lam ν a y := by
    intro y
    have h2 : Real.exp (-ζ * y) * M - k * (Real.exp (-ζ' * y) * M') ≤ A (-1) ν a y := by
      rw [hMdef, hMdef', ← (A_exp hM y).2, ← (A_exp hM' y).2, ← integral_const_mul,
        ← integral_sub (A_exp hM y).1 ((A_exp hM' y).1.const_mul _)]
      exact integral_mono ((A_exp hM y).1.sub ((A_exp hM' y).1.const_mul _)) (ha.integrable y) fun z => haw _
    have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
    have hw := Real.exp_pos (-ζ * y)
    have hw' := Real.exp_pos (-ζ' * y)
    have h4 : 2 * (Real.exp (-ζ * y) - k * Real.exp (-ζ' * y)) - Real.exp (-ζ' * y) ≤ 2 * a y - a y ^ 2 := by
      have a0 := ha.nonneg y
      have a1 := ha.le y
      have a2 := haw y
      rcases le_or_gt (Real.exp (-ζ * y) - k * Real.exp (-ζ' * y)) 0 with h | h
      · nlinarith
      · have hy : 0 < y := by
          have : Real.exp (-ζ' * y) < Real.exp (-ζ * y) := by nlinarith
          rw [Real.exp_lt_exp] at this
          by_contra hy
          rw [not_lt] at hy
          nlinarith
        have h5 : Real.exp (-ζ * y) ^ 2 ≤ Real.exp (-ζ' * y) := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          push_cast
          nlinarith
        have h6 : (Real.exp (-ζ * y) - k * Real.exp (-ζ' * y)) ^ 2 ≤ Real.exp (-ζ * y) ^ 2 := by
          apply pow_le_pow_left₀ h.le
          nlinarith
        nlinarith
    have h5 : (lam + 1 + v * ζ) * Real.exp (-ζ * y)
      = lam * (Real.exp (-ζ * y) * M) + 2 * Real.exp (-ζ * y) := by
      rw [← e]; ring
    have h6 := mul_le_mul_of_nonneg_right hk hw'.le
    unfold g
    nlinarith
  have h2 : (lam + 1) * (Real.exp (-ζ * x) - k * Real.exp (-ζ' * x))
      ≤ A 1 (K ((lam + 1) / v)) (g lam ν a) x := by
    calc (lam + 1) * (Real.exp (-ζ * x) - k * Real.exp (-ζ' * x))
        = ∫ s, ((lam + 1 + v * ζ) * Real.exp (-ζ * (x + 1 * s))
            - (k * (lam + 1 + v * ζ')) * Real.exp (-ζ' * (x + 1 * s))) ∂(K ((lam + 1) / v)) := by
          rw [integral_sub ((K_exp_integrable hr hζ x).const_mul _) ((K_exp_integrable hr hζ' x).const_mul _),
            integral_const_mul, integral_const_mul, K_exp hr hζ, K_exp hr hζ']
          have : lam + 1 + v * ζ ≠ 0 := by positivity
          have : (lam + 1) / v + ζ ≠ 0 := by positivity
          have : lam + 1 + v * ζ' ≠ 0 := by positivity
          have : (lam + 1) / v + ζ' ≠ 0 := by positivity
          field_simp
      _ ≤ A 1 (K ((lam + 1) / v)) (g lam ν a) x :=
          integral_mono (((K_exp_integrable hr hζ x).const_mul _).sub ((K_exp_integrable hr hζ' x).const_mul _))
            ((g_adm hlam ha).integrable x) fun s => h1 _
  unfold T
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem exists_wave (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hζ : 0 < ζ) (hζζ : ζ < ζ')
    (hζ2 : ζ' ≤ 2 * ζ)
    (hM : Integrable (fun z => Real.exp (ζ * z)) ν) (hM' : Integrable (fun z => Real.exp (ζ' * z)) ν)
    (e : lam * (∫ z, Real.exp (ζ * z) ∂ν) - lam + 1 = v * ζ)
    (e' : lam * (∫ z, Real.exp (ζ' * z) ∂ν) - lam + 1 < v * ζ') : ∃ u, Wave lam ν v u := by
  set D := v * ζ' - (lam * (∫ z, Real.exp (ζ' * z) ∂ν) - lam + 1) with hD
  have hDpos : 0 < D := by linarith
  set k := max 1 (1 / D) with hkdef
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk : 1 ≤ k * D := by
    have : 1 / D ≤ k := le_max_right _ _
    rwa [div_le_iff₀ hDpos] at this
  set b : ℝ → ℝ := fun x => Real.exp (-ζ * x) - k * Real.exp (-ζ' * x) with hb
  have hb1 : ∀ x, b x ≤ 1 := by
    intro x
    have hw := Real.exp_pos (-ζ * x)
    have hw' := Real.exp_pos (-ζ' * x)
    rcases le_or_gt 0 x with h | h
    · have : Real.exp (-ζ * x) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      simp only [hb]; nlinarith
    · have : Real.exp (-ζ * x) ≤ Real.exp (-ζ' * x) := by rw [Real.exp_le_exp]; nlinarith
      simp only [hb]; nlinarith
  have hbw : ∀ x, b x ≤ Real.exp (-ζ * x) := by
    intro x
    have hw' := Real.exp_pos (-ζ' * x)
    simp only [hb]; nlinarith
  let B : Set (ℝ → ℝ) := {a | Adm 1 a ∧ (∀ x, b x ≤ a x) ∧ ∀ x, T lam v ν a x ≤ a x}
  have hsup : (fun x => min 1 (Real.exp (-ζ * x))) ∈ B := by
    have hadm : Adm 1 (fun x => min 1 (Real.exp (-ζ * x))) := by
      refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => min_le_left _ _⟩
      · exact min_le_min_left _ (by rw [Real.exp_le_exp]; nlinarith)
      · exact le_min zero_le_one (Real.exp_pos _).le
    refine ⟨hadm, fun x => le_min (hb1 x) (hbw x), fun x => le_min ((T_adm hlam hv hadm).le x) ?_⟩
    exact T_high hlam hv hζ hM e hadm (fun x => min_le_right _ _) x
  have : Nonempty B := ⟨⟨_, hsup⟩⟩
  set S : ℝ → ℝ := fun x => ⨅ a : B, a.1 x with hS
  have hbdd : ∀ x, BddBelow (range fun a : B => a.1 x) := fun x =>
    ⟨0, by rintro _ ⟨a, rfl⟩; exact a.2.1.nonneg x⟩
  have hSle : ∀ a ∈ B, ∀ x, S x ≤ a x := fun a ha x => ciInf_le (hbdd x) ⟨a, ha⟩
  have hSadm : Adm 1 S := by
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
    · exact le_ciInf fun a => (hSle a.1 a.2 y).trans (a.2.1.anti hxy)
    · exact le_ciInf fun a => a.2.1.nonneg x
    · exact (hSle _ hsup x).trans (min_le_left _ _)
  have hbS : ∀ x, b x ≤ S x := fun x => le_ciInf fun a => a.2.2.1 x
  have hTS : ∀ x, T lam v ν S x ≤ S x := fun x =>
    le_ciInf fun a => (T_mono hlam hv hSadm a.2.1 (hSle a.1 a.2) x).trans (a.2.2.2 x)
  have hTSmem : T lam v ν S ∈ B :=
    ⟨T_adm hlam hv hSadm, T_low hlam hv hζ hζζ hζ2 hM hM' e hk1 hk hSadm hbS,
      T_mono hlam hv (T_adm hlam hv hSadm) hSadm hTS⟩
  have hfix : ∀ x, S x = T lam v ν S x := fun x => le_antisymm (hSle _ hTSmem x) (hTS x)
  refine ⟨S, wave_of_half hv hSadm (fixed_ode hlam hv hSadm hfix) (x₀ := k / (ζ' - ζ)) ?_ (x₁ := 1) ?_⟩
  · refine lt_of_lt_of_le ?_ (hbS _)
    have hd : 0 < ζ' - ζ := by linarith
    have h1 : Real.exp (-ζ * (k / (ζ' - ζ))) = Real.exp (-ζ' * (k / (ζ' - ζ))) * Real.exp k := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h2 := Real.add_one_le_exp k
    have h3 := Real.exp_pos (-ζ' * (k / (ζ' - ζ)))
    simp only [hb]
    rw [h1]
    nlinarith
  · refine lt_of_le_of_lt ((hSle _ hsup 1).trans (min_le_right _ _)) ?_
    rw [Real.exp_lt_one_iff]; linarith

end construct

section nonexistence

variable {lam v : ℝ} {ν : Measure ℝ} {u : ℝ → ℝ}

theorem A_ge [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z) (h : Adm 1 u) (x : ℝ) : u x ≤ A (-1) ν u x := by
  have : ∫ _, u x ∂ν ≤ A (-1) ν u x := by
    refine integral_mono_ae (integrable_const _) (h.integrable x) ?_
    filter_upwards [hpos] with z hz
    exact h.anti (by linarith)
  simpa using this

theorem wave_pos (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z)
    (h : Wave lam ν v u) (x : ℝ) : 0 < u x := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (h.ode x).continuousAt
  by_contra hx
  have hx0 : u x = 0 := le_antisymm (not_lt.1 hx) (h.adm.nonneg x)
  obtain ⟨a, ha⟩ := (h.bot.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))).exists
  set Z : Set ℝ := {y | u y = 0} with hZ
  have hZc : IsClosed Z := isClosed_eq hc continuous_const
  have hZb : BddBelow Z := by
    refine ⟨a, fun y hy => ?_⟩
    by_contra hya
    have h1 := h.adm.anti (not_le.1 hya).le
    have h2 : u y = 0 := hy
    linarith
  have h0 : u (sInf Z) = 0 := hZc.csInf_mem ⟨x, hx0⟩ hZb
  set y := sInf Z with hy
  have hmin : IsLocalMin u y := Eventually.of_forall fun t => by rw [h0]; exact h.adm.nonneg t
  have hd := hmin.hasDerivAt_eq_zero (h.ode y)
  have hH : H lam ν u y = 0 := by
    rw [div_eq_zero_iff, neg_eq_zero] at hd
    exact hd.resolve_right hv.ne'
  have hA : A (-1) ν u y = 0 := by
    unfold H at hH
    rw [h0] at hH
    have : lam * A (-1) ν u y = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => h.adm.nonneg _) (h.adm.integrable (c := -1) y)).1 hA
  obtain ⟨z, hz1, hz2⟩ := (hae.and hpos).exists
  have : y ≤ y + -1 * z := csInf_le hZb hz1
  linarith

theorem exists_mass [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z) : ∃ a : ℝ, 0 < a ∧ 0 < ν.real (Ici a) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ν (Ici (1 / ((n:ℝ) + 1))) = 0 := by
    intro n
    have := le_antisymm (hcon (1 / ((n:ℝ) + 1)) (by positivity)) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 this
  have h2 : ∀ᵐ z ∂ν, ∀ n : ℕ, z ∉ Ici (1 / ((n:ℝ) + 1)) := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (h1 n)
  obtain ⟨z, hz1, hz2⟩ := (h2.and hpos).exists
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz2
  exact hz1 n hn.le

theorem harnack (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z)
    (h : Wave lam ν v u) : ∃ h₀ C : ℝ, 0 < h₀ ∧ ∀ x, u x ≤ C * u (x + h₀) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (h.ode x).continuousAt
  obtain ⟨a, ha, hp⟩ := exists_mass hpos
  set p := ν.real (Ici a) with hpdef
  refine ⟨a / 2, (lam + v / (a / 2)) / (lam * p), by positivity, fun x => ?_⟩
  have hA : ∀ y, p * u (y - a) ≤ A (-1) ν u y := by
    intro y
    have : ∫ z, (Ici a).indicator (fun _ => u (y - a)) z ∂ν ≤ A (-1) ν u y := by
      refine integral_mono ((integrable_const _).indicator measurableSet_Ici) (h.adm.integrable y) fun z => ?_
      by_cases hz : z ∈ Ici a
      · rw [indicator_of_mem hz]
        have : a ≤ z := hz
        exact h.adm.anti (by linarith)
      · rw [indicator_of_notMem hz]; exact h.adm.nonneg _
    rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul] at this
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope u (fun x => -(H lam ν u x) / v)
      (by linarith : x + a / 2 < x + a) hc.continuousOn (fun y _ => h.ode y)
  have e1 : x + a - (x + a / 2) = a / 2 := by ring
  rw [e1] at e
  have h1 := hA ξ
  have h2 : u x ≤ u (ξ - a) := h.adm.anti (by linarith [hξ.2])
  have h3 : u ξ ≤ u (x + a / 2) := h.adm.anti hξ.1.le
  have h4 := h.adm.nonneg (x + a)
  have h5 : H lam ν u ξ = v / (a / 2) * (u (x + a / 2) - u (x + a)) := by
    field_simp at e ⊢
    linarith
  have h6 : lam * (A (-1) ν u ξ - u ξ) ≤ H lam ν u ξ := by
    unfold H
    nlinarith [h.adm.nonneg ξ, h.adm.le ξ]
  have h7 : 0 < v / (a / 2) := by positivity
  have h8 : p * u x ≤ A (-1) ν u ξ := (mul_le_mul_of_nonneg_left h2 hp.le).trans h1
  have h9 : lam * (p * u x) ≤ (lam + v / (a / 2)) * u (x + a / 2) := by
    have := mul_le_mul_of_nonneg_left h8 hlam.le
    have := mul_le_mul_of_nonneg_left h3 hlam.le
    have := mul_nonneg h7.le h4
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem decay (hv : 0 < v) (h : Wave lam ν v u) {θ X : ℝ}
    (hX : ∀ x, X ≤ x → v * θ * u x ≤ H lam ν u x) {x y : ℝ} (hx : X ≤ x) (hxy : x ≤ y) :
    Real.exp (θ * (y - x)) * u y ≤ u x := by
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (θ * x) * u x)
      (Real.exp (θ * x) * θ * u x + Real.exp (θ * x) * (-(H lam ν u x) / v)) x := by
    intro x
    have : HasDerivAt (fun x => θ * x) θ x := by simpa using (hasDerivAt_id x).const_mul θ
    exact this.exp.mul (h.ode x)
  have hanti : AntitoneOn (fun x => Real.exp (θ * x) * u x) (Ici X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici X)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h1 := hX x (le_of_lt hx)
    have h2 : θ * u x ≤ H lam ν u x / v := by rw [le_div_iff₀ hv]; linarith
    have h3 := Real.exp_pos (θ * x)
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    rw [neg_div]
    linarith
  have h1 := hanti (show x ∈ Ici X from hx) (show y ∈ Ici X from hx.trans hxy) hxy
  simp only at h1
  have h2 : Real.exp (θ * (y - x)) = Real.exp (-(θ * x)) * Real.exp (θ * y) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(θ * x)) * Real.exp (θ * x) = 1 := by rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(θ * x))).le
  rw [h2]
  calc Real.exp (-(θ * x)) * Real.exp (θ * y) * u y = Real.exp (-(θ * x)) * (Real.exp (θ * y) * u y) := by ring
    _ ≤ Real.exp (-(θ * x)) * (Real.exp (θ * x) * u x) := h4
    _ = u x := by rw [← mul_assoc, h3, one_mul]

theorem trunc_integrable [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z) (θ R : ℝ) :
    Integrable (fun z => Real.exp (θ * z)) (ν.restrict (Iic R)) := by
  refine Integrable.of_bound (C := Real.exp (|θ| * R)) (by fun_prop) ?_
  filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem measurableSet_Iic] with z hz hz2
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have : z ≤ R := hz2
  have h1 := le_abs_self θ
  have h2 := abs_nonneg θ
  nlinarith

theorem step (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z)
    (h : Wave lam ν v u) {θ X : ℝ}
    (hX : ∀ x, X ≤ x → v * θ * u x ≤ H lam ν u x) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X', ∀ x, X' ≤ x →
      v * ((lam * (∫ z in Iic R, Real.exp (θ * z) ∂ν) - lam + 1 - δ) / v) * u x ≤ H lam ν u x := by
  obtain ⟨Y, hY⟩ := (h.top.eventually (gt_mem_nhds hδ)).exists
  refine ⟨max Y (X + R), fun x hx => ?_⟩
  have hx1 : Y ≤ x := (le_max_left _ _).trans hx
  have hx2 : X + R ≤ x := (le_max_right _ _).trans hx
  have h1 : u x ≤ δ := (h.adm.anti hx1).trans hY.le
  have h2 : u x * ∫ z in Iic R, Real.exp (θ * z) ∂ν ≤ A (-1) ν u x := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae ((trunc_integrable hpos θ R).const_mul _)
      (h.adm.integrable x).integrableOn ?_)
      (setIntegral_le_integral (h.adm.integrable x) (Eventually.of_forall fun z => h.adm.nonneg _))
    filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem measurableSet_Iic] with z hz hz2
    have hz2' : z ≤ R := hz2
    have := decay hv h hX (x := x + -1 * z) (y := x) (by linarith) (by linarith)
    have e : x - (x + -1 * z) = z := by ring
    rw [e] at this
    linarith
  rw [mul_div_cancel₀ _ hv.ne']
  have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
  have h4 := h.adm.nonneg x
  unfold H
  nlinarith

theorem nonexist (hlam : 0 < lam) (hv : 0 < v) [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z)
    (h : Wave lam ν v u) : ∃ ρ : ℝ, 0 < ρ ∧ Integrable (fun z => Real.exp (ρ * z)) ν ∧
      lam * (∫ z, Real.exp (ρ * z) ∂ν) - lam + 1 ≤ v * ρ := by
  have hup := wave_pos hlam hv hpos h
  obtain ⟨h₀, C, hh, hC⟩ := harnack hlam hv hpos h
  set S : Set ℝ := {θ | ∃ X, ∀ x, X ≤ x → v * θ * u x ≤ H lam ν u x} with hS
  have hbdd : BddAbove S := by
    refine ⟨C / h₀, ?_⟩
    rintro θ ⟨X, hX⟩
    have h1 := decay hv h hX (le_refl X) (by linarith : X ≤ X + h₀)
    have h2 := hC X
    have h3 := hup (X + h₀)
    have h4 : Real.exp (θ * h₀) * u (X + h₀) ≤ C * u (X + h₀) := by
      have e : X + h₀ - X = h₀ := by ring
      rw [e] at h1; exact h1.trans h2
    have h5 := le_of_mul_le_mul_right h4 h3
    have h6 := Real.add_one_le_exp (θ * h₀)
    rw [le_div_iff₀ hh]; linarith
  have hmem : 1 / (2 * v) ∈ S := by
    obtain ⟨Y, hY⟩ := (h.top.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
    refine ⟨Y, fun x hx => ?_⟩
    have h1 : u x ≤ 1 / 2 := (h.adm.anti hx).trans hY.le
    have h2 := mul_le_mul_of_nonneg_left (A_ge hpos h.adm x) hlam.le
    have h3 := hup x
    have e : v * (1 / (2 * v)) = 1 / 2 := by field_simp
    rw [e]
    unfold H
    nlinarith
  set ρ := sSup S with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_csSup hbdd hmem)
  have hlow : ∀ θ, θ < ρ → θ ∈ S := by
    intro θ hθ
    obtain ⟨s, ⟨X, hX⟩, hs⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ hθ
    refine ⟨X, fun x hx => le_trans ?_ (hX x hx)⟩
    have := hup x
    have h1 := mul_le_mul_of_nonneg_left hs.le hv.le
    exact mul_le_mul_of_nonneg_right h1 this.le
  have hE : ∀ θ, θ < ρ → ∀ R, ∫ z in Iic R, Real.exp (θ * z) ∂ν ≤ (v * ρ + lam - 1) / lam := by
    intro θ hθ R
    rw [le_div_iff₀ hlam]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨X, hX⟩ := hlow θ hθ
    have h1 := le_csSup hbdd (step hlam hv hpos h hX R hδ : _ ∈ S)
    rw [← hρ, div_le_iff₀ hv] at h1
    linarith
  have hB0 : 0 ≤ (v * ρ + lam - 1) / lam :=
    (integral_nonneg fun z => (Real.exp_pos _).le).trans (hE (ρ - 1) (by linarith) 0)
  have hfat : ∫⁻ z, ENNReal.ofReal (Real.exp (ρ * z)) ∂ν ≤ ENNReal.ofReal ((v * ρ + lam - 1) / lam) := by
    let f : ℕ → ℝ → ENNReal := fun n =>
      (Iic (n:ℝ)).indicator (fun z => ENNReal.ofReal (Real.exp ((ρ - 1 / ((n:ℝ) + 1)) * z)))
    have hf : ∀ n, Measurable (f n) := fun n => Measurable.indicator (by fun_prop) measurableSet_Iic
    have hlim : ∀ z, liminf (fun n => f n z) atTop = ENNReal.ofReal (Real.exp (ρ * z)) := by
      intro z
      refine Tendsto.liminf_eq ?_
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp ((ρ - 1 / ((n:ℝ) + 1)) * z))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp ((ρ - 0) * z)))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub ρ).mul_const z
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈z⌉₊] with n hn
      have : z ∈ Iic (n:ℝ) := Nat.ceil_le.1 hn
      simp only [f]
      rw [indicator_of_mem this]
    have hfint : ∀ n, ∫⁻ z, f n z ∂ν ≤ ENNReal.ofReal ((v * ρ + lam - 1) / lam) := by
      intro n
      simp only [f]
      rw [lintegral_indicator measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
        (trunc_integrable hpos _ _) (Eventually.of_forall fun z => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal (hE _ ?_ _)
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (ρ * z)) ∂ν = ∫⁻ z, liminf (fun n => f n z) atTop ∂ν := by
          simp_rw [hlim]
      _ ≤ liminf (fun n => ∫⁻ z, f n z ∂ν) atTop := lintegral_liminf_le hf
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((v * ρ + lam - 1) / lam)) atTop :=
          liminf_le_liminf (Eventually.of_forall hfint)
      _ = _ := liminf_const _
  have hint : Integrable (fun z => Real.exp (ρ * z)) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  refine ⟨ρ, hρpos, hint, ?_⟩
  have h1 : ∫ z, Real.exp (ρ * z) ∂ν ≤ (v * ρ + lam - 1) / lam := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (Real.exp_pos _).le) (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hfat
  rw [le_div_iff₀ hlam] at h1
  linarith

end nonexistence

section link

open OMA.S_arxiv_2311_17052_c2 ProbabilityTheory

theorem stieltjes_identity {ν : Measure ℝ} [IsProbabilityMeasure ν] (hpos : ∀ᵐ z ∂ν, 0 < z)
    (ψ : StieltjesFunction ℝ) (h : IsDistribution ψ) (x : ℝ) :
    ∫ y in Iic x, (1 - cdf ν (x - y)) ∂ψ.measure = ψ x - ∫ z, ψ (x + -1 * z) ∂ν := by
  have : IsProbabilityMeasure ψ.measure := ψ.isProbabilityMeasure h.atBot h.atTop
  have h01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1 := fun y =>
    ⟨ψ.mono.le_of_tendsto h.atBot y, ψ.mono.ge_of_tendsto h.atTop y⟩
  let F : ℝ → ℝ → ℝ := fun y z => {p : ℝ × ℝ | x < p.1 + p.2}.indicator (fun _ => (1:ℝ)) (y, z)
  have hS : MeasurableSet {p : ℝ × ℝ | x < p.1 + p.2} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : ∀ y, 1 - cdf ν (x - y) = ∫ z, F y z ∂ν := by
    intro y
    have e : (fun z => F y z) = (Ioi (x - y)).indicator (fun _ => (1:ℝ)) := by
      funext z
      simp only [F, indicator, mem_ofPred_eq, mem_Ioi, sub_lt_iff_lt_add']
    rw [e, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, cdf_eq_real,
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  simp_rw [h1]
  rw [integral_integral_swap]
  · have h2 : ∀ᵐ z ∂ν, ∫ y in Iic x, F y z ∂ψ.measure = ψ x - ψ (x + -1 * z) := by
      filter_upwards [hpos] with z hz
      have e : (fun y => F y z) = (Ioi (x + -1 * z)).indicator (fun _ => (1:ℝ)) := by
        funext y
        simp only [F, indicator, mem_ofPred_eq, mem_Ioi]
        congr 1
        rw [eq_iff_iff]
        constructor <;> intro h <;> linarith
      rw [e, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
        measureReal_restrict_apply measurableSet_Ioi, Ioi_inter_Iic, measureReal_def, ψ.measure_Ioc,
        ENNReal.toReal_ofReal]
      have := ψ.mono (by linarith : x + -1 * z ≤ x)
      linarith
    rw [integral_congr_ae h2, integral_sub (integrable_const _), integral_const]
    · simp
    · refine Integrable.of_bound (C := 1) (ψ.mono.measurable.comp (by fun_prop)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
      exact (h01 _).2
  · refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (measurable_const.indicator hS).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      simp only [F, Function.uncurry, indicator]
      split_ifs <;> simp

theorem wave_to_tws {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ z ∂ν, 0 < z) {u : ℝ → ℝ} (h : Wave lam ν v u) : ∃ φ, IsTWS lam ν v φ := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (h.ode x).continuousAt
  let f : ℝ → StieltjesFunction ℝ := fun t =>
    { toFun := fun x => 1 - u (x - v * t)
      mono' := fun x y hxy => by
        have := h.adm.anti (by linarith : x - v * t ≤ y - v * t)
        simp only; linarith
      right_continuous' := fun x => (by fun_prop : Continuous fun x => 1 - u (x - v * t)).continuousWithinAt }
  have hfx : ∀ t x, f t x = 1 - u (x - v * t) := fun t x => rfl
  have hdist : ∀ t, IsDistribution (f t) := by
    intro t
    constructor
    · have := (h.bot.comp (tendsto_atBot_add_const_right _ (-(v * t)) tendsto_id)).const_sub 1
      rw [sub_self] at this
      exact this
    · have := (h.top.comp (tendsto_atTop_add_const_right _ (-(v * t)) tendsto_id)).const_sub 1
      rw [sub_zero] at this
      exact this
  refine ⟨f 0, hdist 0, f, ⟨fun t _ => hdist t, ?_, ?_, ?_⟩, ?_⟩
  · intro x s _ t _ hst
    have := h.adm.anti (by nlinarith : x - v * t ≤ x - v * s)
    simp only [hfx]
    linarith
  · intro x s t _ _
    have h1 := ode_lip hlam hv le_rfl h.adm h.ode (x - v * t) (x - v * s)
    have e1 : x - v * s - (x - v * t) = v * (t - s) := by ring
    rw [e1, abs_mul, abs_of_pos hv] at h1
    have e2 : (lam + 1) / v * (v * |t - s|) = (lam + 1) * |t - s| := by field_simp
    rw [e2] at h1
    rw [hfx, hfx]
    have e3 : 1 - u (x - v * t) - (1 - u (x - v * s)) = u (x - v * s) - u (x - v * t) := by ring
    rw [e3]
    exact h1
  · intro x t _ _
    have h1 : HasDerivAt (fun s => x - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x
    have h2 : HasDerivAt (fun s => f s x) (-(-(H lam ν u (x - v * t)) / v * -v)) t :=
      ((h.ode (x - v * t)).comp t h1).const_sub 1
    rw [h2.deriv, stieltjes_identity hpos _ (hdist t)]
    have h3 : ∫ z, f t (x + -1 * z) ∂ν = 1 - A (-1) ν u (x - v * t) := by
      have : ∀ z, f t (x + -1 * z) = 1 - u (x - v * t + -1 * z) := by
        intro z; rw [hfx]; congr 2; ring
      simp_rw [this]
      rw [integral_sub (integrable_const _) (h.adm.integrable _)]
      simp [A]
    rw [h3, hfx]
    unfold H
    field_simp
    ring
  · intro t _ x
    rw [hfx, hfx]; simp

theorem tws_to_wave {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ z ∂ν, 0 < z) {φ : StieltjesFunction ℝ} (h : IsTWS lam ν v φ) :
    Wave lam ν v (fun x => 1 - φ x) := by
  obtain ⟨hφ, f, hf, hfφ⟩ := h
  have hadm : Adm 1 (fun x => 1 - φ x) := by
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
    · have := φ.mono hxy; linarith
    · have := φ.mono.ge_of_tendsto hφ.atTop x; linarith
    · have := φ.mono.le_of_tendsto hφ.atBot x; linarith
  have hlip1 : ∀ a b, a ≤ b → |φ b - φ a| ≤ (lam + 1) / v * |b - a| := by
    intro a b hab
    have hs : 0 ≤ (b - a) / v := div_nonneg (by linarith) hv.le
    have h1 := hf.lipschitz b ((b - a) / v) 0 hs le_rfl
    rw [hfφ _ hs, hfφ 0 le_rfl, mul_zero, sub_zero, mul_div_cancel₀ _ hv.ne', sub_sub_cancel, zero_sub,
      abs_neg, abs_div, abs_of_pos hv] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hL : LipschitzWith (Real.toNNReal ((lam + 1) / v)) (fun x => 1 - φ x) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have e : 1 - φ a - (1 - φ b) = φ b - φ a := by ring
    rw [e]
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm a b]; exact hlip1 a b hab
    · rw [abs_sub_comm (φ b)]; exact hlip1 b a hab
  have hderiv : ∀ y, DifferentiableAt ℝ (fun x => 1 - φ x) y →
      deriv (fun x => 1 - φ x) y = -(H lam ν (fun x => 1 - φ x) y) / v := by
    intro y hy
    have hφd : HasDerivAt φ (-deriv (fun x => 1 - φ x) y) y := by
      have := hy.hasDerivAt.const_sub 1
      simpa using this
    have e0 : y + v - v * 1 = y := by ring
    have h1 : HasDerivAt (fun s => y + v - v * s) (-v) 1 := by
      simpa using ((hasDerivAt_id (1:ℝ)).const_mul v).const_sub (y + v)
    have h2 : HasDerivAt (fun s => φ (y + v - v * s)) (-deriv (fun x => 1 - φ x) y * -v) 1 := by
      refine HasDerivAt.comp (1:ℝ) ?_ h1
      rw [e0]; exact hφd
    have h3 : (fun s => f s (y + v)) =ᶠ[𝓝 1] fun s => φ (y + v - v * s) := by
      filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s hs
      exact hfφ s hs.le _
    have h4 := h2.congr_of_eventuallyEq h3
    have h5 := hf.evolution (y + v) 1 one_pos h4.differentiableAt
    rw [h4.deriv, stieltjes_identity hpos _ (hf.distribution 1 zero_le_one)] at h5
    have h6 : ∫ z, f 1 (y + v + -1 * z) ∂ν = 1 - A (-1) ν (fun x => 1 - φ x) y := by
      have : ∀ z, f 1 (y + v + -1 * z) = 1 - (1 - φ (y + -1 * z)) := by
        intro z; rw [hfφ 1 zero_le_one]
        have : y + v + -1 * z - v * 1 = y + -1 * z := by ring
        rw [this]; ring
      simp_rw [this]
      rw [integral_sub (integrable_const _) (hadm.integrable (c := -1) (κ := ν) y)]
      simp [A]
    rw [h6, hfφ 1 zero_le_one, e0] at h5
    rw [eq_div_iff hv.ne']
    unfold H
    linarith
  refine ⟨hadm, ode_of_integral hadm hL.continuous fun a b => ?_, ?_, ?_⟩
  · rw [← (hL.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hL.ae_differentiableAt] with y hy _
    exact hderiv y hy
  · simpa using hφ.atBot.const_sub 1
  · simpa using hφ.atTop.const_sub 1

theorem params {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ z ∂ν, 0 < z) (hcrit : criticalSpeed lam ν < (v : EReal)) : ∃ u, Wave lam ν v u := by
  obtain ⟨⟨ζ₀, hζ₀⟩, h0⟩ := iInf_lt_iff.1 hcrit
  have hζ₀ : 0 < ζ₀ := hζ₀
  unfold speed at h0
  split_ifs at h0 with hint
  swap
  · exact absurd h0 (by simp)
  rw [EReal.coe_lt_coe_iff] at h0
  have hM0 : lam * (∫ z, Real.exp (ζ₀ * z) ∂ν) - lam + 1 < v * ζ₀ := by
    rw [one_div, inv_mul_lt_iff₀ hζ₀] at h0
    linarith
  have hmon : ∀ ζ, ζ ≤ ζ₀ → ∀ᵐ z ∂ν, ‖Real.exp (ζ * z)‖ ≤ Real.exp (ζ₀ * z) := by
    intro ζ hζ
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hζ hz.le
  have hint' : ∀ ζ, ζ ≤ ζ₀ → Integrable (fun z => Real.exp (ζ * z)) ν := fun ζ hζ =>
    Integrable.mono' hint (by fun_prop) (hmon ζ hζ)
  set G : ℝ → ℝ := fun ζ => lam * (∫ z, Real.exp (ζ * z) ∂ν) - lam + 1 - v * ζ with hG
  have hGc : ContinuousOn G (Iic ζ₀) := by
    have : ContinuousOn (fun ζ => ∫ z, Real.exp (ζ * z) ∂ν) (Iic ζ₀) := by
      refine continuousOn_of_dominated (bound := fun z => Real.exp (ζ₀ * z)) ?_ ?_ hint ?_
      · exact fun ζ _ => by fun_prop
      · exact fun ζ hζ => hmon ζ hζ
      · exact Eventually.of_forall fun z => by fun_prop
    rw [hG]
    fun_prop
  set ζ₁ := min (ζ₀ / 2) (1 / (2 * v)) with hζ₁
  have hζ₁0 : 0 < ζ₁ := by positivity
  have hζ₁1 : ζ₁ ≤ ζ₀ := (min_le_left _ _).trans (by linarith)
  have hG1 : 0 ≤ G ζ₁ := by
    have h1 : (1:ℝ) ≤ ∫ z, Real.exp (ζ₁ * z) ∂ν := by
      have : ∫ _, (1:ℝ) ∂ν ≤ ∫ z, Real.exp (ζ₁ * z) ∂ν := by
        refine integral_mono_ae (integrable_const _) (hint' _ hζ₁1) ?_
        filter_upwards [hpos] with z hz
        exact Real.one_le_exp (by positivity)
      simpa using this
    have h2 : v * ζ₁ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (ζ₀ / 2) (1 / (2 * v))) hv.le
      have e : v * (1 / (2 * v)) = 1 / 2 := by field_simp
      rw [e] at this; exact this
    have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
    simp only [hG]; linarith
  have hG0 : G ζ₀ < 0 := by simp only [hG]; linarith
  obtain ⟨ζ, ⟨hζ1, hζ2⟩, hGζ⟩ := intermediate_value_Icc' hζ₁1 (hGc.mono fun x hx => hx.2)
    (show (0:ℝ) ∈ Icc (G ζ₀) (G ζ₁) from ⟨hG0.le, hG1⟩)
  have hζ : 0 < ζ := lt_of_lt_of_le hζ₁0 hζ1
  have hlt : ζ < ζ₀ := lt_of_le_of_ne hζ2 (by rintro rfl; linarith)
  set ζ' := min (2 * ζ) ζ₀ with hζ'
  have h1 : ζ < ζ' := lt_min (by linarith) hlt
  have h2 : ζ' ≤ ζ₀ := min_le_right _ _
  set t := (ζ' - ζ) / (ζ₀ - ζ) with ht
  have hd : 0 < ζ₀ - ζ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
  have hteq : ζ' = (1 - t) * ζ + t * ζ₀ := by
    have : t * (ζ₀ - ζ) = ζ' - ζ := div_mul_cancel₀ _ hd.ne'
    linarith
  have hconv : ∫ z, Real.exp (ζ' * z) ∂ν
      ≤ (1 - t) * (∫ z, Real.exp (ζ * z) ∂ν) + t * ∫ z, Real.exp (ζ₀ * z) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint' ζ hζ2).const_mul _) (hint.const_mul _)]
    refine integral_mono (hint' ζ' h2) (((hint' ζ hζ2).const_mul _).add (hint.const_mul _)) fun z => ?_
    have := convexOn_exp.2 (mem_univ (ζ * z)) (mem_univ (ζ₀ * z)) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul] at this
    have e : ζ' * z = (1 - t) * (ζ * z) + t * (ζ₀ * z) := by rw [hteq]; ring
    simp only [e]
    exact this
  have hGζ' : G ζ' < 0 := by
    have h3 := mul_le_mul_of_nonneg_left hconv hlam.le
    have h4 : G ζ' ≤ (1 - t) * G ζ + t * G ζ₀ := by
      simp only [hG]
      have e : v * ζ' = v * ((1 - t) * ζ + t * ζ₀) := by rw [← hteq]
      rw [e]
      linarith
    rw [hGζ] at h4
    nlinarith
  refine exists_wave hlam hv hζ h1 (min_le_left _ _) (hint' ζ hζ2) (hint' ζ' h2) ?_ ?_
  · simp only [hG] at hGζ; linarith
  · simp only [hG] at hGζ'; linarith

theorem main_aux (lam : ℝ) (hlam : 0 < lam) (ν : Measure ℝ) (hν : IsJumpLaw ν) (v : ℝ) (hv : 0 < v) :
    (∃ φ : StieltjesFunction ℝ, IsTWS lam ν v φ) ↔ criticalSpeed lam ν ≤ (v : EReal) := by
  have := hν.prob
  have hpos : ∀ᵐ z ∂ν, 0 < z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν.pos] with z hz
    exact not_le.1 hz
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ρ, hρ, hint, hle⟩ := nonexist hlam hv hpos (tws_to_wave hlam hv hpos hφ)
    refine (iInf_le _ (⟨ρ, hρ⟩ : Ioi (0:ℝ))).trans ?_
    unfold speed
    rw [if_pos hint, EReal.coe_le_coe_iff, one_div, inv_mul_le_iff₀ hρ]
    linarith
  · intro hle
    have hex : ∀ n : ℕ, ∃ u, Wave lam ν (v + 1 / ((n:ℝ) + 1)) u := by
      intro n
      have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      refine params hlam (by linarith) hpos (lt_of_le_of_lt hle ?_)
      rw [EReal.coe_lt_coe_iff]; linarith
    have hlim : Tendsto (fun n : ℕ => v + 1 / ((n:ℝ) + 1)) atTop (𝓝 v) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add v
    obtain ⟨u, hu⟩ := compactness hlam hv _
      (fun n => by have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                   linarith) hlim hex
    exact wave_to_tws hlam hv hpos hu

end link

end P2311

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052_c2.main := by
  intro lam hlam ν hν v hv
  exact P2311.main_aux lam hlam ν hν v hv
