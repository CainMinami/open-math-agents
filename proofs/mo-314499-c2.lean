import OMAStatements.S_mo_314499_c2
import Mathlib

/-!
Proof of the corrected edition of mo-314499. `exists_v` builds the deterministic function `v` as a
fixed point, `markov` is the Markov property at one later time for the right-continuous augmented
filtration, `markov_cond` its integral over time, `uniq` the uniqueness of solutions, and `core` puts
these together.
-/

namespace OMA.P314499

open MeasureTheory ProbabilityTheory Set Function OMA.S_mo_314499_c2
open scoped NNReal Topology

noncomputable def Q (G : ℝ → ℝ) (τ y : ℝ) : ℝ := ∫ z, G (y + √τ * z) ∂(gaussianReal 0 1)

lemma Q_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {G : X → ℝ → ℝ}
    (hG : Continuous (uncurry G)) {C : ℝ} (hC : ∀ a y, |G a y| ≤ C) {τ y : X → ℝ}
    (hτ : Continuous τ) (hy : Continuous y) : Continuous fun a => Q (G a) (τ a) (y a) := by
  unfold Q
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · intro a
    have : Continuous fun z => G a (y a + √(τ a) * z) :=
      hG.comp (Continuous.prodMk continuous_const (by fun_prop))
    exact this.aestronglyMeasurable
  · intro a
    exact Filter.Eventually.of_forall fun z => by simpa using hC a _
  · refine Filter.Eventually.of_forall fun z => ?_
    exact hG.comp (Continuous.prodMk continuous_id (by fun_prop))

lemma Q_bound {G : ℝ → ℝ} {C : ℝ} (hC : ∀ y, |G y| ≤ C) (τ y : ℝ) : |Q G τ y| ≤ C := by
  unfold Q
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z => G (y + √τ * z)) (C := C)
    (Filter.Eventually.of_forall fun z => by simpa using hC _)
  simpa using this

lemma Q_zero (G : ℝ → ℝ) (y : ℝ) : Q G 0 y = G y := by simp [Q]

lemma Q_sub {G H : ℝ → ℝ} (hG : Continuous G) (hH : Continuous H) {C D : ℝ}
    (hC : ∀ y, |G y| ≤ C) (hD : ∀ y, |H y| ≤ C) (hGH : ∀ y, |G y - H y| ≤ D) (τ y : ℝ) :
    |Q G τ y - Q H τ y| ≤ D := by
  have hi : ∀ {G : ℝ → ℝ}, Continuous G → (∀ y, |G y| ≤ C) →
      Integrable (fun z => G (y + √τ * z)) (gaussianReal 0 1) := by
    intro G hG hC
    refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun z => by simpa using hC _)
    exact (hG.comp (by fun_prop)).aestronglyMeasurable
  have : Q G τ y - Q H τ y = Q (fun y => G y - H y) τ y := by
    unfold Q
    rw [integral_sub (hi hG hC) (hi hH hD)]
  rw [this]
  exact Q_bound hGH _ _

/-- The time integral of the heat semigroup. -/
noncomputable def Psi (T : ℝ) (G : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := ∫ r in t..T, Q (G r) (r - t) y

lemma Q_cont' {G : ℝ → ℝ → ℝ} (hG : Continuous (uncurry G)) {C : ℝ} (hC : ∀ a y, |G a y| ≤ C) :
    Continuous fun p : (ℝ × ℝ) × ℝ => Q (G p.2) (p.2 - p.1.1) p.1.2 :=
  Q_cont (G := fun p : (ℝ × ℝ) × ℝ => G p.2)
    (hG.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) (fun _ _ => hC _ _)
    (by fun_prop) (by fun_prop)

lemma Psi_cont (T : ℝ) {G : ℝ → ℝ → ℝ} (hG : Continuous (uncurry G)) {C : ℝ}
    (hC : ∀ a y, |G a y| ≤ C) : Continuous (uncurry (Psi T G)) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := T)
    (f := fun (p : ℝ × ℝ) r => Q (G r) (r - p.1) p.2) (Q_cont' hG hC) (s := Prod.fst) continuous_fst
  have h2 : uncurry (Psi T G) = fun p : ℝ × ℝ => -∫ r in T..p.1, Q (G r) (r - p.1) p.2 := by
    funext p
    simp only [uncurry, Psi]
    rw [intervalIntegral.integral_symm]
  rw [h2]
  exact h.neg

lemma Psi_bound {T : ℝ} {G : ℝ → ℝ → ℝ} {C : ℝ} (hC : ∀ a y, |G a y| ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (y : ℝ) : |Psi T G t y| ≤ C * T := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := T) (C := C)
    (f := fun r => Q (G r) (r - t) y) (fun r _ => Q_bound (hC r) _ _)
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- The weight integral. -/
lemma weight {l t T : ℝ} (hl : 0 < l) (_htT : t ≤ T) :
    ∫ r in t..T, Real.exp (-(l * r)) ≤ Real.exp (-(l * t)) / l := by
  have h : ∫ r in t..T, Real.exp (-(l * r)) = (Real.exp (-(l * t)) - Real.exp (-(l * T))) / l := by
    have hd : ∀ r ∈ uIcc t T, HasDerivAt (fun r => -Real.exp (-(l * r)) / l)
        (Real.exp (-(l * r))) r := by
      intro r _
      have h1 : HasDerivAt (fun r => -(l * r)) (-l) r := by
        have h0 := ((hasDerivAt_id' r).const_mul l).fun_neg
        rwa [mul_one] at h0
      have h2 := h1.exp.fun_neg.div_const l
      have h3 : -(Real.exp (-(l * r)) * -l) / l = Real.exp (-(l * r)) := by
        rw [mul_neg, neg_neg, mul_div_assoc, div_self hl.ne', mul_one]
      rwa [h3] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [h]
  gcongr
  linarith [Real.exp_pos (-(l * T))]

lemma Psi_sub {T l D : ℝ} (hl : 0 < l) {G H : ℝ → ℝ → ℝ} (hG : Continuous (uncurry G))
    (hH : Continuous (uncurry H)) {C : ℝ} (hC : ∀ a y, |G a y| ≤ C) (hC' : ∀ a y, |H a y| ≤ C)
    (hD : ∀ r y, |G r y - H r y| ≤ D * Real.exp (-(l * r))) {t : ℝ} (htT : t ≤ T) (y : ℝ) :
    |Psi T G t y - Psi T H t y| ≤ D * (Real.exp (-(l * t)) / l) := by
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0 0)
    simpa using this
  have hc : ∀ {G : ℝ → ℝ → ℝ}, Continuous (uncurry G) → (∀ a y, |G a y| ≤ C) →
      Continuous fun r => Q (G r) (r - t) y := fun hG hC =>
    (Q_cont' hG hC).comp (Continuous.prodMk (continuous_const (y := (t, y))) continuous_id)
  unfold Psi
  rw [← intervalIntegral.integral_sub ((hc hG hC).intervalIntegrable _ _)
    ((hc hH hC').intervalIntegrable _ _)]
  have h1 : ‖∫ r in t..T, (Q (G r) (r - t) y - Q (H r) (r - t) y)‖ ≤
      ∫ r in t..T, D * Real.exp (-(l * r)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le htT
      (Filter.Eventually.of_forall fun r _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact Q_sub (hG.comp (Continuous.prodMk continuous_const continuous_id))
      (hH.comp (Continuous.prodMk continuous_const continuous_id)) (hC r) (hC' r) (hD r) _ _
  rw [intervalIntegral.integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (weight hl htT) hD0)

theorem exists_v {T K C : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) (hC : ∀ r y z, |g r y z| ≤ C)
    (hL : ∀ r y z z', |g r y z - g r y z'| ≤ K * |z - z'|) :
    ∃ v : ℝ → ℝ → ℝ, Continuous (uncurry v) ∧ (∃ B, ∀ t y, 0 ≤ t → |v t y| ≤ B) ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ y, v t y = 1 + Psi T (fun r y' => g r y' (v r y')) t y := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * K + 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 0)
  let J : BoundedContinuousFunction (ℝ × ℝ) ℝ → ℝ → ℝ → ℝ := fun w r y =>
    g r y (Real.exp (-(l * r)) * w (r, y))
  have hJ : ∀ w, Continuous (uncurry (J w)) := fun w =>
    hg.comp (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_snd (by fun_prop)))
  have hJC : ∀ w a y, |J w a y| ≤ C := fun w a y => hC _ _ _
  let c : ℝ → ℝ := fun t => max 0 (min t T)
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have hcT : ∀ t, c t ≤ T := fun t => max_le hT (min_le_right _ _)
  have hcc : Continuous c := by fun_prop
  let Phi : BoundedContinuousFunction (ℝ × ℝ) ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => Real.exp (l * c p.1) * (1 + Psi T (J w) (c p.1) p.2))
      (by
        have h := (Psi_cont T (hJ w) (hJC w)).comp
          (Continuous.prodMk (hcc.comp continuous_fst) (continuous_snd (X := ℝ) (Y := ℝ)))
        exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (l * c p.1)).mul
          (continuous_const.add h))
      (Real.exp (l * T) * (1 + C * T))
      (by
        intro p
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
        have h1 := Psi_bound (hJC w) (hc0 p.1) (hcT p.1) p.2
        have h2 : |1 + Psi T (J w) (c p.1) p.2| ≤ 1 + C * T :=
          (abs_add_le _ _).trans (by simpa using h1)
        have h3 := hcT p.1
        gcongr)
  have hPhi : ∀ w p, Phi w p = Real.exp (l * c p.1) * (1 + Psi T (J w) (c p.1) p.2) :=
    fun _ _ => rfl
  have hcon : ContractingWith (1 / 2 : ℝ≥0) Phi := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro p
    rw [Real.dist_eq, hPhi, hPhi, ← mul_sub, abs_mul, Real.abs_exp, add_sub_add_left_eq_sub]
    have hd : ∀ r y, |J w r y - J w' r y| ≤ (K * dist w w') * Real.exp (-(l * r)) := by
      intro r y
      refine (hL _ _ _ _).trans ?_
      rw [← mul_sub, abs_mul, Real.abs_exp]
      have := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := w') (r, y)
      rw [Real.dist_eq] at this
      calc K * (Real.exp (-(l * r)) * |w (r, y) - w' (r, y)|)
          ≤ K * (Real.exp (-(l * r)) * dist w w') := by gcongr
        _ = _ := by ring
    have h := Psi_sub hl0 (hJ w) (hJ w') (hJC w) (hJC w') hd (hcT p.1) p.2
    calc Real.exp (l * c p.1) * |Psi T (J w) (c p.1) p.2 - Psi T (J w') (c p.1) p.2|
        ≤ Real.exp (l * c p.1) * (K * dist w w' * (Real.exp (-(l * c p.1)) / l)) := by gcongr
      _ = (K / l) * dist w w' := by
          rw [Real.exp_neg]
          field_simp
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w w' := by
          gcongr
          rw [div_le_iff₀ hl0]
          push_cast
          linarith
  obtain ⟨w, hw⟩ : ∃ w, Phi w = w := ⟨_, hcon.fixedPoint_isFixedPt⟩
  refine ⟨fun t y => Real.exp (-(l * t)) * w (t, y), ?_, ⟨‖w‖, ?_⟩, ?_⟩
  · change Continuous fun p : ℝ × ℝ => Real.exp (-(l * p.1)) * w (p.1, p.2)
    fun_prop
  · intro t y ht
    rw [abs_mul, Real.abs_exp]
    have h1 : Real.exp (-(l * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hl0.le ht
      linarith)
    calc _ ≤ 1 * ‖w‖ := mul_le_mul h1 (w.norm_coe_le_norm (t, y)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro t ht htT y
    have h := hPhi w (t, y)
    rw [hw] at h
    have hct : c t = t := by simp [c, ht, htT]
    simp only [hct] at h
    change Real.exp (-(l * t)) * w (t, y) = 1 + Psi T (J w) t y
    rw [h, ← mul_assoc, ← Real.exp_add]
    simp

lemma time_int_bound {Ω : Type*} {φ : ℝ → Ω → ℝ} {C : ℝ} (hC : ∀ u ω, |φ u ω| ≤ C) (a b : ℝ) (ω : Ω) :
    ‖∫ u in a..b, φ u ω‖ ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hC u ω

variable {Ω : Type*} [m : MeasurableSpace Ω]

lemma gauss {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W) :
    IsGaussianProcess (fun (q : Iic T) ω => W q.1 ω) P where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJ : ∀ i : I, (i.1.1 : ℝ≥0) ∈ J := fun i =>
      Finset.mem_map.2 ⟨i.1, i.2, rfl⟩
    have h : HasGaussianLaw (fun ω => J.restrict (fun r => W r ω)) P :=
      (hB.2 J (by
        intro r hr
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hr
        exact a.2)).hasGaussianLaw
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x ⟨i.1.1, hJ i⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp }
    exact h.map L

lemma law_sub {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W)
    {r u : ℝ≥0} (hr : r ≤ u) (hu : u ≤ T) :
    HasLaw (fun ω => W u ω - W r ω) (gaussianReal 0 (u - r)) P := by
  classical
  have h := (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily
    {u, r} ⟨u, by simp⟩ ⟨r, by simp⟩).hasLaw.comp (hB.2 {u, r} (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hu
      · exact hr.trans hu))
  have h2 : nndist (u : ℝ) (r : ℝ) = u - r := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hr, abs_of_nonneg]
    exact sub_nonneg.2 (by exact_mod_cast hr)
  change HasLaw _ (gaussianReal 0 (nndist (u : ℝ) (r : ℝ))) P at h
  rw [h2] at h
  exact h

lemma cov_eval {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    cov[fun ω => W s ω, fun ω => W t ω; P] = min s t := by
  classical
  convert (hB.2 {s, t} (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption)).covariance_fun_comp
    (f := Function.eval ⟨s, by simp⟩) (g := fun x ↦ x ⟨t, by simp⟩) ?_ ?_
  · simp
  · simp
  · rw [BrownianReal.covariance_eval_projectiveFamily]
  all_goals exact Measurable.aemeasurable (by fun_prop)

lemma indep_incr {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W)
    {r u : ℝ≥0} (hr : r ≤ u) (hu : u ≤ T) :
    IndepFun (fun ω (q : Iic r) => W q.1 ω) (fun ω => W u ω - W r ω) P := by
  classical
  have hG := gauss hB
  have hP := hG.isProbabilityMeasure
  have hrT := hr.trans hu
  have h : IndepFun (fun ω (q : Iic r) => W q.1 ω) (fun ω (_ : Unit) => W u ω - W r ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
      (X := fun (q : Iic r) ω => W q.1 ω) (Y := fun (_ : Unit) ω => W u ω - W r ω)
    · apply hG.of_isGaussianProcess
      rintro (⟨q, hq⟩ | _)
      · exact ⟨{⟨q, le_trans hq hrT⟩},
          { toFun x := x ⟨⟨q, le_trans hq hrT⟩, by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp }, by simp⟩
      · exact ⟨{⟨u, hu⟩, ⟨r, hrT⟩},
          { toFun x := x ⟨⟨u, hu⟩, by simp⟩ - x ⟨⟨r, hrT⟩, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }, by simp⟩
    · exact fun q => hG.aemeasurable ⟨q.1, le_trans q.2 hrT⟩
    · exact fun _ => (hG.aemeasurable ⟨u, hu⟩).sub (hG.aemeasurable ⟨r, hrT⟩)
    · rintro ⟨q, hq : q ≤ r⟩ _
      have hm : ∀ {a : ℝ≥0}, a ≤ T → MemLp (fun ω => W a ω) 2 P := fun {a} ha =>
        (hG.hasGaussianLaw_eval ⟨a, ha⟩).memLp_two
      rw [covariance_fun_sub_right (hm (hq.trans hrT)) (hm hu) (hm hrT),
        cov_eval hB (hq.trans hrT) hu, cov_eval hB (hq.trans hrT) hrT,
        min_eq_left hq, min_eq_left (hq.trans hr), sub_self]
  exact h.comp (φ := id) (ψ := fun x : Unit → ℝ => x ()) measurable_id (measurable_pi_apply _)

lemma gauss_int {G : ℝ → ℝ} (hG : Continuous G) (τ : ℝ≥0) (y : ℝ) :
    ∫ z, G (y + z) ∂(gaussianReal 0 τ) = Q G τ y := by
  have h : gaussianReal 0 τ = (gaussianReal 0 1).map (√(τ : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp
  have hc : Continuous fun z => G (y + z) := hG.comp (by fun_prop)
  rw [h, integral_map (by fun_prop) hc.aestronglyMeasurable]
  rfl

/-- The Markov property at one later time, for events of the past of the path. -/
lemma markov0 {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W)
    (hW : ∀ r ≤ T, StronglyMeasurable (W r)) {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ y, |G y| ≤ C) {r u : ℝ≥0} (hr : r ≤ u) (hu : u ≤ T) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (q : Iic r) => W q.1 ω) inferInstance] A) :
    ∫ ω in A, G (W u ω) ∂P = ∫ ω in A, Q G ((u : ℝ) - r) (W r ω) ∂P := by
  have hP := (gauss hB).isProbabilityMeasure
  have hrT := hr.trans hu
  obtain ⟨B, hBm, rfl⟩ := hA
  let path : Ω → (Iic r → ℝ) := fun ω q => W q.1 ω
  have hpm : Measurable path := measurable_pi_lambda _ fun q => (hW _ (le_trans q.2 hrT)).measurable
  let Z : Ω → ℝ := fun ω => W u ω - W r ω
  have hZ : Measurable Z := (hW u hu).measurable.sub (hW r hrT).measurable
  let φ : (Iic r → ℝ) × ℝ → ℝ := fun p => (B.indicator (fun _ => (1 : ℝ)) p.1) *
    G (p.1 ⟨r, le_refl r⟩ + p.2)
  have hφ : Measurable φ :=
    ((measurable_const.indicator hBm).comp measurable_fst).mul
      (hG.measurable.comp (((measurable_pi_apply _).comp measurable_fst).add measurable_snd))
  have hφC : ∀ p, ‖φ p‖ ≤ C := by
    intro p
    have hC0 := (abs_nonneg _).trans (hC 0)
    simp only [φ, norm_mul, Real.norm_eq_abs]
    by_cases hp : p.1 ∈ B
    · simpa [hp] using hC _
    · simpa [hp] using hC0
  have hlaw := (indep_incr hB hr hu).map_prod_eq_prod_map_map hpm.aemeasurable hZ.aemeasurable
  have e1 : ∫ ω in path ⁻¹' B, G (W u ω) ∂P = ∫ ω, φ (path ω, Z ω) ∂P := by
    rw [← integral_indicator (hpm hBm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : path ω ∈ B
    · simp [φ, h, Z, path]
    · simp [φ, h]
  have e2 : ∫ ω, φ (path ω, Z ω) ∂P = ∫ p, φ p ∂((P.map path).prod (P.map Z)) := by
    rw [← hlaw, integral_map (hpm.prodMk hZ).aemeasurable hφ.aestronglyMeasurable]
  have hZl : P.map Z = gaussianReal 0 (u - r) := (law_sub hB hr hu).map_eq
  have : IsProbabilityMeasure (P.map path) := Measure.isProbabilityMeasure_map hpm.aemeasurable
  rw [e1, e2, hZl, integral_prod _ (Integrable.of_bound (C := C) hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall hφC)), integral_map hpm.aemeasurable
    (hφ.stronglyMeasurable.integral_prod_right').aestronglyMeasurable,
    ← integral_indicator (hpm hBm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [φ]
  rw [integral_const_mul, gauss_int hG, NNReal.coe_sub hr]
  by_cases h : path ω ∈ B
  · simp [h, path]
  · simp [h]

/-- The augmented filtration before the right-continuous modification. -/
lemma aug_le {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[(⨆ j ≤ r, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔
      nullSigma P] A) :
    ∃ B, MeasurableSet[MeasurableSpace.comap (fun ω (q : Iic r) => W q.1 ω) inferInstance] B ∧
      A =ᵐ[P] B := by
  have h : (⨆ j ≤ r, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔ nullSigma P ≤
      eventuallyMeasurableSpace
        (MeasurableSpace.comap (fun ω (q : Iic r) => W q.1 ω) inferInstance) (ae P) := by
    refine sup_le ?_ ?_
    · refine le_trans ?_ (le_eventuallyMeasurableSpace (l := ae P))
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨B, hB, rfl⟩
      exact ⟨(fun p : Iic r → ℝ => p ⟨min j T, (min_le_left _ _).trans hj⟩) ⁻¹' B,
        measurable_pi_apply _ hB, rfl⟩
    · refine MeasurableSpace.generateFrom_le fun N hN => ?_
      exact ⟨∅, @MeasurableSet.empty _ (_), ae_eq_empty.2 hN⟩
  exact h A hA

lemma filt_le {P : Measure Ω} [P.IsComplete] {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ r ≤ T, StronglyMeasurable (W r)) {s r : ℝ≥0} (hs : s < r) {A : Set Ω}
    (hA : MeasurableSet[standardFiltration P T W hW s] A) :
    MeasurableSet[(⨆ j ≤ r, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔
      nullSigma P] A := by
  rw [standardFiltration, Filtration.rightCont_eq] at hA
  exact iInf₂_le (α := MeasurableSpace Ω) r hs A hA

lemma le_filt {P : Measure Ω} [P.IsComplete] {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ r ≤ T, StronglyMeasurable (W r)) (s : ℝ≥0) :
    (⨆ j ≤ s, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔ nullSigma P ≤
      standardFiltration P T W hW s := by
  have h := Filtration.le_rightCont
    (Filtration.natural (fun r : ℝ≥0 => W (min r T)) (fun r => hW _ (min_le_right r T)) ⊔
      Filtration.const ℝ≥0 (nullSigma P)
        (MeasurableSpace.generateFrom_le fun _ hA => measurableSet_of_null hA)) s
  exact h

/-- The Markov property at one later time, for the right-continuous augmented filtration. -/
lemma markov {P : Measure Ω} [P.IsComplete] {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W)
    (hW : ∀ r ≤ T, StronglyMeasurable (W r)) {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ y, |G y| ≤ C) {s u : ℝ≥0} (hs : s ≤ u) (hu : u ≤ T) {A : Set Ω}
    (hA : MeasurableSet[standardFiltration P T W hW s] A) :
    ∫ ω in A, G (W u ω) ∂P = ∫ ω in A, Q G ((u : ℝ) - s) (W s ω) ∂P := by
  have hP := (gauss hB).isProbabilityMeasure
  rcases hs.eq_or_lt with rfl | hsu
  · simp [Q_zero]
  have key : ∀ r ∈ Ioo s u, ∫ ω in A, G (W u ω) ∂P = ∫ ω in A, Q G ((u : ℝ) - r) (W r ω) ∂P := by
    intro r hr
    obtain ⟨B, hBm, hAB⟩ := aug_le r (filt_le hW hr.1 hA)
    rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
    exact markov0 hB hW hG hC hr.2.le hu hBm
  have hQ : Continuous fun p : ℝ × ℝ => Q G p.1 p.2 :=
    Q_cont (G := fun _ : ℝ × ℝ => G) (hG.comp continuous_snd) (fun _ => hC)
      continuous_fst continuous_snd
  have hmem : Ioo s u ∈ 𝓝[>] s := Ioo_mem_nhdsGT hsu
  have hlim : Filter.Tendsto (fun r : ℝ≥0 => ∫ ω in A, Q G ((u : ℝ) - r) (W r ω) ∂P) (𝓝[>] s)
      (𝓝 (∫ ω in A, Q G ((u : ℝ) - s) (W s ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hmem] with r hr
      exact (hQ.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk
        (hW r (hr.2.le.trans hu)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun r => Filter.Eventually.of_forall fun ω =>
        Q_bound hC _ _
    · refine ae_restrict_of_ae ?_
      filter_upwards [hB.1] with ω hω
      have h1 : Filter.Tendsto (fun r => W r ω) (𝓝[>] s) (𝓝 (W s ω)) := by
        refine (hω s (hsu.le.trans hu)).mono_left ?_
        refine nhdsWithin_le_iff.2 ?_
        filter_upwards [hmem] with r hr
        exact hr.2.le.trans hu
      have h2 : Filter.Tendsto (fun r : ℝ≥0 => (u : ℝ) - r) (𝓝[>] s) (𝓝 ((u : ℝ) - s)) :=
        ((by fun_prop : Continuous fun r : ℝ≥0 => (u : ℝ) - r).tendsto s).mono_left
          nhdsWithin_le_nhds
      exact (hQ.tendsto _).comp (h2.prodMk_nhds h1)
  have hconst : Filter.Tendsto (fun r : ℝ≥0 => ∫ ω in A, Q G ((u : ℝ) - r) (W r ω) ∂P) (𝓝[>] s)
      (𝓝 (∫ ω in A, G (W u ω) ∂P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with r hr using key r hr
  exact tendsto_nhds_unique hconst hlim

lemma swap_int {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ → Ω → ℝ} (hφ : Measurable (uncurry φ))
    {C : ℝ} (hC : ∀ u ω, |φ u ω| ≤ C) (a b : ℝ) :
    ∫ ω, (∫ u in a..b, φ u ω) ∂P = ∫ u in a..b, (∫ ω, φ u ω ∂P) := by
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  refine (intervalIntegral_integral_swap ?_).symm
  exact Integrable.of_bound (C := C) hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC p.1 p.2)

lemma time_int_sm {φ : ℝ → Ω → ℝ} (hφ : Measurable (uncurry φ)) (a b : ℝ) :
    StronglyMeasurable fun ω => ∫ u in a..b, φ u ω := by
  have h : StronglyMeasurable (uncurry fun ω u => φ u ω) :=
    (hφ.comp measurable_swap).stronglyMeasurable
  simp only [intervalIntegral]
  exact h.integral_prod_right.sub h.integral_prod_right

lemma time_int_integrable {P : Measure Ω} [IsFiniteMeasure P] {φ : ℝ → Ω → ℝ}
    (hφ : Measurable (uncurry φ)) {C : ℝ} (hC : ∀ u ω, |φ u ω| ≤ C) (a b : ℝ) :
    Integrable (fun ω => ∫ u in a..b, φ u ω) P :=
  Integrable.of_bound (C := C * |b - a|) (time_int_sm hφ a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => time_int_bound hC a b ω)

lemma ii_bdd {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ u, |h u| ≤ C) (a b : ℝ) :
    IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)
  rw [uIoc]
  exact measure_Ioc_lt_top.ne

/-- Backward Gronwall. -/
lemma gronwall {δ : ℝ → ℝ} (hm : Measurable δ) {M K S : ℝ} (hK : 0 ≤ K) (h0 : ∀ u, 0 ≤ δ u)
    (hM : ∀ u, δ u ≤ M) (h : ∀ u, 0 ≤ u → u ≤ S → δ u ≤ K * ∫ r in u..S, δ r) :
    ∀ u, 0 ≤ u → u ≤ S → δ u = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * K + 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by linarith
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  have hi : ∀ a b, IntervalIntegrable δ volume a b :=
    ii_bdd hm (C := M) fun u => by rw [abs_of_nonneg (h0 u)]; exact hM u
  have key : ∀ n : ℕ, ∀ u, 0 ≤ u → u ≤ S →
      δ u ≤ (M * Real.exp (l * S)) * (1 / 2) ^ n * Real.exp (-(l * u)) := by
    intro n
    induction n with
    | zero =>
      intro u _ huS
      have h1 : 1 ≤ Real.exp (l * S) * Real.exp (-(l * u)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith
      calc δ u ≤ M * 1 := by simpa using hM u
        _ ≤ M * (Real.exp (l * S) * Real.exp (-(l * u))) := by gcongr
        _ = _ := by ring
    | succ n ih =>
      intro u hu huS
      have hc : 0 ≤ (M * Real.exp (l * S)) * (1 / 2) ^ n := by positivity
      have h1 : ∫ r in u..S, δ r ≤
          ∫ r in u..S, (M * Real.exp (l * S)) * (1 / 2) ^ n * Real.exp (-(l * r)) :=
        intervalIntegral.integral_mono_on huS (hi _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun r hr => ih r (hu.trans hr.1) hr.2
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 := weight hl0 huS
      have hKl : K / l ≤ 1 / 2 := by
        rw [div_le_iff₀ hl0]; linarith
      calc δ u ≤ K * ∫ r in u..S, δ r := h u hu huS
        _ ≤ K * ((M * Real.exp (l * S)) * (1 / 2) ^ n * (Real.exp (-(l * u)) / l)) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)
        _ = (K / l) * ((M * Real.exp (l * S)) * (1 / 2) ^ n * Real.exp (-(l * u))) := by ring
        _ ≤ (1 / 2) * ((M * Real.exp (l * S)) * (1 / 2) ^ n * Real.exp (-(l * u))) := by gcongr
        _ = _ := by ring
  intro u hu huS
  refine le_antisymm ?_ (h0 u)
  have hlim : Filter.Tendsto
      (fun n : ℕ => (M * Real.exp (l * S)) * (1 / 2) ^ n * Real.exp (-(l * u))) Filter.atTop
      (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (M * Real.exp (l * S))).mul_const (Real.exp (-(l * u)))
    simpa using this
  exact ge_of_tendsto' hlim fun n => key n u hu huS

/-- Uniqueness, stated for the integrands. -/
lemma uniq {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {S : ℝ≥0}
    {Y Z : ℝ≥0 → Ω → ℝ} {φ ψ : ℝ → Ω → ℝ} (hφ : Measurable (uncurry φ))
    (hψ : Measurable (uncurry ψ)) {C K : ℝ} (hK : 0 ≤ K) (hC : ∀ u ω, |φ u ω| ≤ C)
    (hC' : ∀ u ω, |ψ u ω| ≤ C)
    (hY : ∀ s ≤ S, Y s =ᵐ[P] fun ω => 1 + (P[fun ω => ∫ u in (s : ℝ)..S, φ u ω | F s]) ω)
    (hZ : ∀ s ≤ S, Z s =ᵐ[P] fun ω => 1 + (P[fun ω => ∫ u in (s : ℝ)..S, ψ u ω | F s]) ω)
    (hL : ∀ u ≤ S, ∀ᵐ ω ∂P, |φ u ω - ψ u ω| ≤ K * |Y u ω - Z u ω|) :
    ∀ s ≤ S, Y s =ᵐ[P] Z s := by
  let χ : ℝ → Ω → ℝ := fun u ω => φ u ω - ψ u ω
  have hχ : Measurable (uncurry χ) := hφ.sub hψ
  have hχC : ∀ u ω, |χ u ω| ≤ 2 * C := fun u ω =>
    (abs_sub _ _).trans (by linarith [hC u ω, hC' u ω])
  let aχ : ℝ → Ω → ℝ := fun u ω => |χ u ω|
  have haχ : Measurable (uncurry aχ) := hχ.abs
  have haC : ∀ u ω, |aχ u ω| ≤ 2 * C := fun u ω => by
    simp only [aχ, abs_abs]; exact hχC u ω
  let δ : ℝ → ℝ := fun u => ∫ ω, aχ u ω ∂P
  have hδm : Measurable δ :=
    (haχ.stronglyMeasurable.integral_prod_right (ν := P)).measurable
  have hδ0 : ∀ u, 0 ≤ δ u := fun u => integral_nonneg fun ω => abs_nonneg _
  have hi : ∀ u, Integrable (aχ u) P := fun u =>
    Integrable.of_bound (C := 2 * C) (haχ.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => haC u ω)
  have hδM : ∀ u, δ u ≤ 2 * C := by
    intro u
    have := integral_mono (hi u) (integrable_const (2 * C)) fun ω => hχC u ω
    simpa using this
  have hdiff : ∀ s ≤ S, (fun ω => Y s ω - Z s ω) =ᵐ[P]
      P[fun ω => ∫ u in (s : ℝ)..S, χ u ω | F s] := by
    intro s hs
    have h1 := condExp_sub (time_int_integrable (P := P) hφ hC s S)
      (time_int_integrable (P := P) hψ hC' s S) (F s)
    have h2 : (fun ω => ∫ u in (s : ℝ)..S, χ u ω) =
        (fun ω => ∫ u in (s : ℝ)..S, φ u ω) - fun ω => ∫ u in (s : ℝ)..S, ψ u ω := by
      funext ω
      exact intervalIntegral.integral_sub
        (ii_bdd (hφ.comp measurable_prodMk_right) (fun u => hC u ω) _ _)
        (ii_bdd (hψ.comp measurable_prodMk_right) (fun u => hC' u ω) _ _)
    rw [h2]
    filter_upwards [hY s hs, hZ s hs, h1] with ω e1 e2 e3
    rw [e1, e2, e3, Pi.sub_apply]
    ring
  have hE : ∀ s ≤ S, Integrable (fun ω => |Y s ω - Z s ω|) P ∧
      ∫ ω, |Y s ω - Z s ω| ∂P ≤ ∫ u in (s : ℝ)..S, δ u := by
    intro s hs
    have hsS : (s : ℝ) ≤ S := by exact_mod_cast hs
    refine ⟨((integrable_condExp).congr (hdiff s hs).symm).abs, ?_⟩
    calc ∫ ω, |Y s ω - Z s ω| ∂P
        = ∫ ω, |(P[fun ω => ∫ u in (s : ℝ)..S, χ u ω | F s]) ω| ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hdiff s hs] with ω h
          rw [h]
      _ ≤ ∫ ω, |∫ u in (s : ℝ)..S, χ u ω| ∂P := integral_abs_condExp_le _
      _ ≤ ∫ ω, (∫ u in (s : ℝ)..S, aχ u ω) ∂P := by
          refine integral_mono (time_int_integrable hχ hχC _ _).abs
            (time_int_integrable haχ haC _ _) fun ω => ?_
          exact intervalIntegral.abs_integral_le_integral_abs hsS
      _ = ∫ u in (s : ℝ)..S, δ u := swap_int haχ haC _ _
  have hz := gronwall hδm (M := 2 * C) (S := S) hK hδ0 hδM (by
    intro u hu huS
    lift u to ℝ≥0 using hu
    have hu' : u ≤ S := by exact_mod_cast huS
    calc δ u ≤ ∫ ω, K * |Y u ω - Z u ω| ∂P :=
          integral_mono_ae (hi u) ((hE u hu').1.const_mul K) (hL u hu')
      _ = K * ∫ ω, |Y u ω - Z u ω| ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hE u hu').2 hK)
  intro s hs
  have hsS : (s : ℝ) ≤ S := by exact_mod_cast hs
  have h1 : ∫ u in (s : ℝ)..S, δ u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro u hu
      rw [uIcc_of_le hsS] at hu
      exact hz u (s.2.trans hu.1) hu.2
  have h2 := (hE s hs).2
  rw [h1] at h2
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _) (hE s hs).1).1
    (le_antisymm h2 (integral_nonneg fun ω => abs_nonneg _))
  filter_upwards [h3] with ω h
  exact sub_eq_zero.1 (abs_eq_zero.1 h)

/-- The index of the left grid point before `r`. -/
noncomputable def kk (n : ℕ) (r : ℝ≥0) : ℕ := ⌈r * (n + 1)⌉₊ - 1

/-- The grid points of `[0, S]`. -/
noncomputable def pt (S : ℝ≥0) (n k : ℕ) : Iic S := ⟨min (k / (n + 1)) S, mem_Iic.2 (min_le_right _ _)⟩

lemma kk_set (S : ℝ≥0) (n k : ℕ) : {r : Iic S | kk n r = k} =
    Ioc (pt S n k) (pt S n (k + 1)) ∪ {r | r = ⊥ ∧ k = 0} := by
  ext ⟨r, hr⟩
  have hr' : r ≤ S := hr
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hb : ((⟨r, hr⟩ : Iic S) = ⊥) ↔ r = 0 := by
    rw [Subtype.ext_iff]; rfl
  simp only [mem_ofPred_eq, mem_union, mem_Ioc, hb, pt, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe]
  rcases eq_or_ne r 0 with rfl | h0
  · simp [kk, eq_comm]
  have hpos : 0 < ⌈r * (n + 1)⌉₊ := Nat.ceil_pos.2 (mul_pos (pos_iff_ne_zero.2 h0) hn)
  have h1 : kk n r = k ↔ ⌈r * (n + 1)⌉₊ = k + 1 := by unfold kk; omega
  rw [h1, Nat.ceil_eq_iff (Nat.succ_ne_zero k), min_lt_iff, le_min_iff, div_lt_iff₀ hn,
    le_div_iff₀ hn]
  simp [h0, hr', not_lt.2 hr']

lemma pt_tendsto (S : ℝ≥0) (r : Iic S) :
    Filter.Tendsto (fun n => pt S n (kk n r)) Filter.atTop (𝓝 r) := by
  obtain ⟨r, hr⟩ := r
  have hr' : r ≤ S := hr
  rw [tendsto_subtype_rng]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => r - 1 / ((n : ℝ≥0) + 1))
    (h := fun _ => r) ?_ tendsto_const_nhds ?_ ?_
  · have h : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := r)).sub h
    simpa using this
  · intro n
    have hn : (0 : ℝ≥0) < n + 1 := by positivity
    change r - 1 / ((n : ℝ≥0) + 1) ≤ min ((kk n r : ℝ≥0) / (n + 1)) S
    refine le_min ?_ (tsub_le_self.trans hr')
    rw [tsub_le_iff_right, ← add_div, le_div_iff₀ hn]
    refine (Nat.le_ceil _).trans ?_
    have : ⌈r * (n + 1)⌉₊ ≤ kk n r + 1 := by unfold kk; omega
    exact_mod_cast this
  · intro n
    have hn : (0 : ℝ≥0) < n + 1 := by positivity
    change min ((kk n r : ℝ≥0) / (n + 1)) S ≤ r
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ hn]
    rcases Nat.eq_zero_or_pos ⌈r * (n + 1)⌉₊ with h | h
    · simp [kk, h]
    · have : kk n r < ⌈r * (n + 1)⌉₊ := by unfold kk; omega
      exact (Nat.lt_ceil.1 this).le

/-- A continuous adapted process is predictable. -/
lemma predictable_of_cont {S : ℝ≥0} (𝓕 : Filtration (Iic S) m) {u : Iic S → Ω → ℝ}
    (hc : ∀ ω, Continuous fun r => u r ω) (hu : ∀ r, Measurable[𝓕 r] (u r)) :
    IsStronglyPredictable 𝓕 u := by
  unfold IsStronglyPredictable
  let U : ℕ → Iic S × Ω → ℝ := fun n p => u (pt S n (kk n p.1)) p.2
  have hU : ∀ n, Measurable[𝓕.predictable] (U n) := by
    intro n B hB
    have h : U n ⁻¹' B = ⋃ k, {r : Iic S | kk n r = k} ×ˢ (u (pt S n k) ⁻¹' B) := by
      ext p
      simp [U]
    rw [h]
    refine @MeasurableSet.iUnion _ _ 𝓕.predictable _ _ fun k => ?_
    rw [kk_set, union_prod]
    refine @MeasurableSet.union _ 𝓕.predictable _ _
      (measurableSet_predictable_Ioc_prod _ _ (hu _ hB)) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : pt S n 0 = ⊥ := by
        apply Subtype.ext
        change min ((0 : ℕ) / ((n : ℝ≥0) + 1)) S = 0
        simp
      have e2 : {r : Iic S | r = ⊥ ∧ 0 = 0} = {⊥} := by ext; simp
      rw [e2]
      refine measurableSet_predictable_singleton_bot_prod ?_
      have := hu (pt S n 0) hB
      rwa [e] at this ⊢
    · have e2 : {r : Iic S | r = ⊥ ∧ k = 0} = ∅ := by
        ext; simp [hk.ne']
      rw [e2, empty_prod]
      exact @MeasurableSet.empty _ 𝓕.predictable
  have hlim : Measurable[𝓕.predictable] (uncurry u) := by
    refine @measurable_of_tendsto_metrizable _ _ 𝓕.predictable _ _ _ _ U _ hU ?_
    rw [tendsto_pi_nhds]
    intro p
    exact ((hc p.2).tendsto p.1).comp (pt_tendsto S p.1)
  exact hlim.stronglyMeasurable

lemma memLp_sup {P : Measure Ω} [IsFiniteMeasure P] {S : ℝ≥0} {u : Iic S → Ω → ℝ}
    (hc : ∀ ω, Continuous fun r => u r ω) (hu : ∀ r, Measurable (u r)) {B : ℝ}
    (hB : ∀ r ω, |u r ω| ≤ B) : MemLp (fun ω => ⨆ r, |u r ω|) 2 P := by
  have hbdd : ∀ ω, BddAbove (range fun r => |u r ω|) := fun ω =>
    ⟨B, by rintro _ ⟨r, rfl⟩; exact hB r ω⟩
  have hm : Measurable fun ω => ⨆ r, |u r ω| := by
    refine measurable_of_Iic fun a => ?_
    have : (fun ω => ⨆ r, |u r ω|) ⁻¹' Iic a =
        ⋂ n, {ω | |u (TopologicalSpace.denseSeq (Iic S) n) ω| ≤ a} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
      rw [ciSup_le_iff (hbdd ω)]
      refine ⟨fun h n => h _, fun h r => ?_⟩
      exact (TopologicalSpace.denseRange_denseSeq (Iic S)).induction_on (p := fun r => |u r ω| ≤ a)
        r (isClosed_le (hc ω).abs continuous_const) h
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_le (hu _).abs measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun r => abs_nonneg _)]
  exact ciSup_le fun r => hB r ω

/-- A version of the Brownian motion on `[0, T]` with all paths continuous. -/
lemma exists_mod {P : Measure Ω} [P.IsComplete] {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianOn P T W) (hW : ∀ r ≤ T, StronglyMeasurable (W r)) :
    ∃ V : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun r => V r ω) ∧
      (∀ r, Measurable[standardFiltration P T W hW r] (V r)) ∧
      ∀ ω, ContinuousOn (fun r => W r ω) (Iic T) → ∀ r ≤ T, V r ω = W r ω := by
  classical
  let N : Set Ω := {ω | ContinuousOn (fun r => W r ω) (Iic T)}
  refine ⟨fun r ω => if ω ∈ N then W (min r T) ω else 0, ?_, ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ N
    · simp only [h, if_true]
      exact ContinuousOn.comp_continuous h (by fun_prop) fun r => min_le_right r T
    · simp only [h, if_false]
      exact continuous_const
  · intro r
    refine Measurable.mono (ma := (⨆ j ≤ r, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔
      nullSigma P) ?_ (le_filt hW r) le_rfl
    refine @Measurable.ite _ _ (_) _ _ _ _ _ ?_ ?_ (@measurable_const _ _ _ (_) _)
    · have h1 : MeasurableSet[nullSigma P] Nᶜ :=
        MeasurableSpace.measurableSet_generateFrom hB.1
      have h2 := (nullSigma P).measurableSet_compl _ h1
      rw [compl_compl] at h2
      exact (le_sup_right : nullSigma P ≤ _) _ h2
    · have h1 : MeasurableSpace.comap (W (min r T)) inferInstance ≤
          (⨆ j ≤ r, MeasurableSpace.comap (W (min j T)) inferInstance) ⊔ nullSigma P :=
        le_sup_of_le_left (le_iSup₂_of_le r le_rfl le_rfl)
      exact (comap_measurable (W (min r T))).mono h1 le_rfl
  · intro ω hω r hr
    have : ω ∈ N := hω
    simp [this, hr]

lemma zero_ae {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W) :
    ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have h := (BrownianReal.measurePreserving_eval_projectiveFamily
    (I := {0}) ⟨0, by simp⟩).hasLaw.comp (hB.2 {0} (by simp))
  simp only [gaussianReal_zero_var] at h
  exact h.ae_eq_of_dirac

lemma V_joint {V : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun r => V r ω)
    (hV : ∀ r, Measurable (V r)) : Measurable fun p : ℝ × Ω => V p.1.toNNReal p.2 :=
  (measurable_uncurry_of_continuous_of_measurable hc hV).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- The time integral of a function of the present position has the conditional expectation given by
the heat semigroup. -/
lemma markov_cond {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {T : ℝ≥0}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W) (hW : ∀ r ≤ T, StronglyMeasurable (W r))
    {V : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun r => V r ω)
    (hV : ∀ r, Measurable[standardFiltration P T W hW r] (V r))
    (hVW : ∀ r ≤ T, V r =ᵐ[P] W r)
    {H : ℝ → ℝ → ℝ} (hH : Continuous (uncurry H)) {C : ℝ} (hC : ∀ r y, |H r y| ≤ C)
    {t s : ℝ≥0} (ht : t ≤ T) (hs : s ≤ T - t) (x : ℝ) :
    P[fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ), H (t + u) (x + V u.toNNReal ω) |
        standardFiltration P T W hW s] =ᵐ[P]
      fun ω => Psi T H (t + s) (x + V s ω) := by
  have hS : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub ht
  have hsS : (s : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := by exact_mod_cast hs
  have hVm : ∀ r, Measurable (V r) := fun r => (hV r).mono ((standardFiltration P T W hW).le r) le_rfl
  have hφ : Measurable (uncurry fun (u : ℝ) ω => H (t + u) (x + V u.toNNReal ω)) :=
    hH.measurable.comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.add (V_joint hc hVm)))
  have hPsi : Continuous fun y => Psi T H (t + s) (x + y) :=
    (Psi_cont T hH hC).comp (Continuous.prodMk continuous_const (by fun_prop))
  have hts0 : (0 : ℝ) ≤ t + s := by positivity
  have htsT : (t : ℝ) + s ≤ T := by linarith
  have hQ : Continuous fun p : ℝ × ℝ => Q (H (t + p.1)) (p.1 - s) p.2 :=
    Q_cont (G := fun p : ℝ × ℝ => H (t + p.1))
      (hH.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) (fun _ _ => hC _ _)
      (by fun_prop) (by fun_prop)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((standardFiltration P T W hW).le s)
    (time_int_integrable hφ (fun u ω => hC _ _) _ _) ?_ ?_ ?_
  · intro A _ _
    refine (Integrable.of_bound (C := C * T) (hPsi.measurable.comp (hVm s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)).integrableOn
    exact Psi_bound hC hts0 htsT _
  · intro A hA _
    rw [swap_int hφ (fun u ω => hC _ _)]
    have e1 : ∀ ω, Psi T H (t + s) (x + V s ω) =
        ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ), Q (H (t + u)) (u - s) (x + V s ω) := by
      intro ω
      unfold Psi
      have := intervalIntegral.integral_comp_add_left
        (a := (s : ℝ)) (b := ((T - t : ℝ≥0) : ℝ))
        (fun r => Q (H r) (r - (t + s)) (x + V s ω)) (t : ℝ)
      rw [hS, add_sub_cancel] at this
      rw [← this, hS]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [add_sub_add_left_eq_sub]
    simp only [e1]
    have hψ : Measurable (uncurry fun (u : ℝ) ω => Q (H (t + u)) (u - s) (x + V s ω)) :=
      hQ.measurable.comp (measurable_fst.prodMk (measurable_const.add ((hVm s).comp measurable_snd)))
    rw [swap_int hψ (fun u ω => Q_bound (hC _) _ _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hsS] at hu
    have hu0 : 0 ≤ u := s.2.trans hu.1
    lift u to ℝ≥0 using hu0
    have hsu : s ≤ u := by exact_mod_cast hu.1
    have huT : u ≤ T := by
      have h1 : u ≤ T - t := by exact_mod_cast hu.2
      exact h1.trans tsub_le_self
    have hG : Continuous fun y => H (t + u) (x + y) :=
      hH.comp (Continuous.prodMk continuous_const (by fun_prop))
    have hM := markov hB hW hG (fun y => hC _ _) hsu huT hA
    simp only [Real.toNNReal_coe]
    calc ∫ ω in A, Q (H (t + u)) (u - s) (x + V s ω) ∂P
        = ∫ ω in A, Q (fun y => H (t + u) (x + y)) (u - s) (W s ω) ∂P := by
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hVW s (hsu.trans huT)] with ω h
          rw [h]
          simp only [Q, add_assoc]
      _ = ∫ ω in A, H (t + u) (x + W u ω) ∂P := hM.symm
      _ = ∫ ω in A, H (t + u) (x + V u ω) ∂P := by
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hVW u huT] with ω h
          rw [h]
  · exact (hPsi.measurable.comp (hV s)).stronglyMeasurable.aestronglyMeasurable

/-- The deterministic function `v`, the solution read off from it, and uniqueness. -/
theorem core {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {T : ℝ≥0}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianOn P T W) (hW : ∀ r ≤ T, StronglyMeasurable (W r))
    {f : ℝ≥0 × ℝ × ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K f {p | p.1 ≤ T})
    {C : ℝ} (hC : ∀ p, p.1 ≤ T → |f p| ≤ C)
    {V : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun r => V r ω)
    (hV : ∀ r, Measurable[standardFiltration P T W hW r] (V r))
    (hVW : ∀ ω, ContinuousOn (fun r => W r ω) (Iic T) → ∀ r ≤ T, V r ω = W r ω) :
    ∃ v : ℝ → ℝ → ℝ, Continuous (uncurry v) ∧
      ∀ t ≤ T, ∀ x : ℝ,
        IsBSDESolution P (standardFiltration P T W hW) T W f t x
          (fun s ω => v (t + s) (x + V s ω)) ∧
        ∀ Y, IsBSDESolution P (standardFiltration P T W hW) T W f t x Y →
          ∀ s ≤ T - t, Y s =ᵐ[P] fun ω => v (t + s) (x + V s ω) := by
  let g : ℝ → ℝ → ℝ → ℝ := fun r y z => f (min r.toNNReal T, y, z)
  have hgc : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2 :=
    hK.continuousOn.comp_continuous
      (((continuous_real_toNNReal.comp continuous_fst).min continuous_const).prodMk continuous_snd)
      fun p => (min_le_right p.1.toNNReal T : min p.1.toNNReal T ≤ T)
  have hgC : ∀ r y z, |g r y z| ≤ C := fun r y z => hC _ (min_le_right _ _)
  have hgL : ∀ r y z z', |g r y z - g r y z'| ≤ K * |z - z'| := by
    intro r y z z'
    have hm : min r.toNNReal T ≤ T := min_le_right _ _
    have h := hK.dist_le_mul (min r.toNNReal T, y, z) hm (min r.toNNReal T, y, z') hm
    simpa [Prod.dist_eq, Real.dist_eq] using h
  obtain ⟨v, hvc, ⟨B, hvB⟩, hv⟩ := exists_v (T := T) (K := K) T.2 K.2 hgc hgC hgL
  have hVWa : ∀ r ≤ T, V r =ᵐ[P] W r := fun r hr => by
    filter_upwards [hB.1] with ω h using hVW ω h r hr
  have hVm : ∀ r, Measurable (V r) := fun r => (hV r).mono ((standardFiltration P T W hW).le r) le_rfl
  let H : ℝ → ℝ → ℝ := fun r y => g r y (v r y)
  have hHc : Continuous (uncurry H) :=
    hgc.comp (continuous_fst.prodMk (continuous_snd.prodMk hvc))
  have hHC : ∀ r y, |H r y| ≤ C := fun r y => hgC _ _ _
  refine ⟨v, hvc, fun t ht x => ?_⟩
  have hS : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub ht
  -- rewriting the integrand
  have hfg : ∀ {u : ℝ}, 0 ≤ u → u ≤ ((T - t : ℝ≥0) : ℝ) → ∀ y z,
      f (t + u.toNNReal, y, z) = g (t + u) y z := by
    intro u hu0 hu y z
    lift u to ℝ≥0 using hu0
    have h1 : t + u ≤ T := by
      have : (t : ℝ) + u ≤ T := by linarith
      exact_mod_cast this
    have h2 : ((t : ℝ) + u).toNNReal = t + u := by
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    simp only [g, Real.toNNReal_coe, h2, min_eq_left h1]
  let Z : ℝ≥0 → Ω → ℝ := fun s ω => v (t + s) (x + V s ω)
  have hZc : ∀ ω, Continuous fun s => Z s ω := fun ω =>
    hvc.comp ((by fun_prop : Continuous fun s : ℝ≥0 => (t : ℝ) + s).prodMk
      (continuous_const.add (hc ω)))
  have hvt : ∀ s : ℝ≥0, Continuous fun y => v (t + s) (x + y) := fun s =>
    hvc.comp (continuous_const.prodMk (by fun_prop))
  have hZm : ∀ s, Measurable[standardFiltration P T W hW s] (Z s) := fun s =>
    (hvt s).measurable.comp (hV s)
  have hZm' : ∀ s, Measurable (Z s) := fun s => (hvt s).measurable.comp (hVm s)
  -- the integrand of the candidate, with the continuous version of the path
  let ψ : ℝ → Ω → ℝ := fun u ω => H (t + u) (x + V u.toNNReal ω)
  have hψ : Measurable (uncurry ψ) :=
    hHc.measurable.comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.add (V_joint hc hVm)))
  have hZeq : ∀ s ≤ T - t, Z s =ᵐ[P] fun ω => 1 + (P[fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ),
      ψ u ω | standardFiltration P T W hW s]) ω := by
    intro s hs
    have hsS : (s : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := by exact_mod_cast hs
    filter_upwards [markov_cond hB hW hc hV hVWa hHc hHC ht hs x] with ω h
    rw [h]
    exact hv (t + s) (by positivity) (by linarith) _
  refine ⟨⟨fun ω => (hZc ω).continuousOn, ?_, ?_, ?_⟩, ?_⟩
  · exact predictable_of_cont (filtrationUntil (standardFiltration P T W hW) (T - t))
      (fun ω => (hZc ω).comp continuous_subtype_val) fun r => hZm r.1
  · exact memLp_sup (u := fun r : Iic (T - t) => Z r.1)
      (fun ω => (hZc ω).comp continuous_subtype_val) (fun r => hZm' r.1)
      (fun r ω => hvB _ _ (by positivity))
  · intro s hs
    have hsS : (s : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := by exact_mod_cast hs
    have e : (fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ),
        f (t + u.toNNReal, x + W u.toNNReal ω, Z u.toNNReal ω)) =ᵐ[P]
        fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ), ψ u ω := by
      filter_upwards [hB.1] with ω hω
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hsS] at hu
      have hu0 : 0 ≤ u := s.2.trans hu.1
      have huT : u.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.2 hu.2).trans tsub_le_self
      simp only [ψ, H, Z]
      rw [hfg hu0 hu.2, hVW ω hω _ huT, Real.coe_toNNReal u hu0]
    filter_upwards [hZeq s hs, condExp_congr_ae (m := standardFiltration P T W hW s) e]
      with ω h1 h2
    exact h1.trans (congrArg (1 + ·) h2.symm)
  · rintro Y ⟨hYc, hYp, -, hY⟩
    -- the clamped solution is jointly measurable
    let Y' : ℝ≥0 → Ω → ℝ := fun r ω => Y (min r (T - t)) ω
    have hY'c : ∀ ω, Continuous fun r => Y' r ω := fun ω =>
      (hYc ω).comp_continuous (by fun_prop) fun r => mem_Iic.2 (min_le_right r (T - t))
    have hY'm : ∀ r, Measurable (Y' r) := fun r =>
      ((hYp.stronglyAdapted ⟨min r (T - t), mem_Iic.2 (min_le_right _ _)⟩).mono
        ((filtrationUntil (standardFiltration P T W hW) (T - t)).le _)).measurable
    let φ : ℝ → Ω → ℝ := fun u ω => g (t + u) (x + V u.toNNReal ω) (Y' u.toNNReal ω)
    have hφ : Measurable (uncurry φ) :=
      hgc.measurable.comp ((measurable_const.add measurable_fst).prodMk
        ((measurable_const.add (V_joint hc hVm)).prodMk (V_joint hY'c hY'm)))
    refine uniq (F := standardFiltration P T W hW) (S := T - t) (φ := φ) (ψ := ψ) hφ hψ
      (C := C) (K := K) K.2 (fun u ω => hgC _ _ _) (fun u ω => hHC _ _) ?_ hZeq ?_
    · intro s hs
      have hsS : (s : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := by exact_mod_cast hs
      have e : (fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ),
          f (t + u.toNNReal, x + W u.toNNReal ω, Y u.toNNReal ω)) =ᵐ[P]
          fun ω => ∫ u in (s : ℝ)..((T - t : ℝ≥0) : ℝ), φ u ω := by
        filter_upwards [hB.1] with ω hω
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hsS] at hu
        have hu0 : 0 ≤ u := s.2.trans hu.1
        have huS : u.toNNReal ≤ T - t := Real.toNNReal_le_iff_le_coe.2 hu.2
        simp only [φ, Y']
        rw [hfg hu0 hu.2, hVW ω hω _ (huS.trans tsub_le_self), min_eq_left huS]
      filter_upwards [hY s hs, condExp_congr_ae (m := standardFiltration P T W hW s) e]
        with ω h1 h2
      rw [h1, h2]
    · intro u hu
      refine Filter.Eventually.of_forall fun ω => ?_
      have h := hgL (t + u) (x + V u ω) (Y u ω) (v (t + u) (x + V u ω))
      simpa only [φ, ψ, H, Y', Real.toNNReal_coe, min_eq_left hu] using h

theorem final : type_of% @OMA.S_mo_314499_c2.main := by
  intro Ω m P _ _ T W hW F f hB hF _ hLip hbd
  subst hF
  obtain ⟨K, hK⟩ := hLip
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨V, hc, hV, hVW⟩ := exists_mod hB hW
  obtain ⟨v, hvc, hv⟩ := core hB hW hK hC hc hV hVW
  have hV0 : ∀ᵐ ω ∂P, V 0 ω = 0 := by
    filter_upwards [hB.1, zero_ae hB] with ω h1 h2
    rw [hVW ω h1 0 zero_le, h2]
  have hexp : ∀ Y : ℝ≥0 → ℝ → ℝ≥0 → Ω → ℝ,
      (∀ t ≤ T, ∀ x, IsBSDESolution P (standardFiltration P T W hW) T W f t x (Y t x)) →
      ∀ t ≤ T, ∀ x, ∫ ω', Y t x 0 ω' ∂P = v t x := by
    intro Y hY t ht x
    have h : Y t x 0 =ᵐ[P] fun _ => v t x := by
      filter_upwards [(hv t ht x).2 _ (hY t ht x) 0 zero_le, hV0] with ω h1 h2
      rw [h1, h2]
      simp
    rw [integral_congr_ae h]
    simp
  refine ⟨fun Y hY t ht x => ?_, fun t x s ω => v (t + s) (x + V s ω), fun t ht x => (hv t ht x).1,
    fun ω hω x s t hst => ?_⟩
  · have h1 : ∀ᵐ ω ∂P, ∀ n, Y t x (TopologicalSpace.denseSeq (Iic (T - t)) n).1 ω =
        v (t + (TopologicalSpace.denseSeq (Iic (T - t)) n).1)
          (x + V (TopologicalSpace.denseSeq (Iic (T - t)) n).1 ω) :=
      ae_all_iff.2 fun n => (hv t ht x).2 _ (hY t ht x) _ (mem_Iic.1 (Subtype.prop _))
    filter_upwards [h1, hB.1] with ω h2 hω s hst
    have hs : s ≤ T - t := le_tsub_of_add_le_right hst
    have hcY : Continuous fun r : Iic (T - t) => Y t x r.1 ω :=
      ((hY t ht x).1 ω).comp_continuous continuous_subtype_val fun r => r.2
    have hcZ : Continuous fun r : Iic (T - t) => v (t + r.1) (x + V r.1 ω) :=
      hvc.comp ((by fun_prop : Continuous fun r : Iic (T - t) => (t : ℝ) + r.1).prodMk
        (continuous_const.add ((hc ω).comp continuous_subtype_val)))
    have h3 := (TopologicalSpace.denseRange_denseSeq (Iic (T - t))).equalizer hcY hcZ
      (funext h2)
    have h4 := congrFun h3 ⟨s, hs⟩
    simp only [] at h4
    rw [hexp Y hY (t + s) (by rwa [add_comm]) _, h4, hVW ω hω s (hs.trans tsub_le_self)]
    push_cast
    rfl
  · change v (t + s) (x + V s ω) = _
    have h := hexp (fun t x s ω => v (t + s) (x + V s ω)) (fun t ht x => (hv t ht x).1) (t + s)
      (by rwa [add_comm]) (x + W s ω)
    rw [h, hVW ω hω s ((le_add_of_nonneg_right zero_le).trans hst)]
    push_cast
    rfl

end OMA.P314499

theorem OMA.solution : type_of% @OMA.S_mo_314499_c2.main := @OMA.P314499.final
