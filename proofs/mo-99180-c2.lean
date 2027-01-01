import OMAStatements.S_mo_99180_c2
import Mathlib

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace LorentzErg

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [AddAction E Ω]

/-- Tonelli and invariance: averaging an orbit integral over the space. -/
theorem swap (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (S : Set E) :
    ∫⁻ ω, ∫⁻ y in S, G (y +ᵥ ω) ∂ν ∂μ = ν S * ∫⁻ ω, G ω ∂μ := by
  rw [lintegral_lintegral_swap]
  · have : ∀ y : E, ∫⁻ ω, G (y +ᵥ ω) ∂μ = ∫⁻ ω, G ω ∂μ := fun y =>
      (hp y).lintegral_comp hG
    simp only [this, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [mul_comm]
  · exact ((hG.comp hm).comp measurable_swap).aemeasurable

theorem meas_orbit (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (S : Set E) :
    Measurable fun ω => ∫⁻ y in S, G (y +ᵥ ω) ∂ν :=
  ((hG.comp hm).comp measurable_swap).lintegral_prod_right'

theorem shift (G : Ω → ℝ≥0∞) (y : E) (r : ℝ) (ω : Ω) :
    ∫⁻ z in ball (0 : E) r, G (z +ᵥ (y +ᵥ ω)) ∂ν = ∫⁻ z in ball y r, G (z +ᵥ ω) ∂ν := by
  have h := (measurePreserving_add_right ν y).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight y) (fun z => G (z +ᵥ ω)) (ball y r)
  rw [← h]
  have : (fun z : E => z + y) ⁻¹' ball y r = ball 0 r := by
    ext z; simp [mem_ball, dist_eq_norm]
  rw [this]
  simp only [add_vadd]

theorem ball_scale (x : E) {r : ℝ} (c : ℝ) (hc : 0 < c) :
    ν (ball x (c * r)) = ENNReal.ofReal c ^ Module.finrank ℝ E * ν (ball x r) := by
  rw [ν.addHaar_ball_mul_of_pos x hc r, Measure.addHaar_ball_center ν x r,
    ENNReal.ofReal_pow hc.le]

/-- One orbit: Vitali covering. -/
theorem vitali_orbit {G : Ω → ℝ≥0∞} (s : ℝ≥0∞) (N : ℕ) (ω : Ω) :
    s * ν {y ∈ ball (0 : E) N | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ (y +ᵥ ω)) ∂ν}
      ≤ 5 ^ Module.finrank ℝ E * ∫⁻ z in ball (0 : E) (2 * N), G (z +ᵥ ω) ∂ν := by
  classical
  set A : Set E := {y ∈ ball (0 : E) N | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ (y +ᵥ ω)) ∂ν} with hA
  have hch : ∀ y : E, ∃ n : ℕ, y ∈ A → 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball y n) ≤ ∫⁻ z in ball y n, G (z +ᵥ ω) ∂ν := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨-, n, h1, h2, h3⟩ := hy
      refine ⟨n, fun _ => ⟨h1, h2, ?_⟩⟩
      rw [shift] at h3
      rw [Measure.addHaar_ball_center ν y]
      exact h3.le
    · exact ⟨0, fun h => absurd h hy⟩
  choose n hn using hch
  obtain ⟨u, huA, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball A
    (fun y => y) (fun y => (n y : ℝ)) N (fun a ha => by exact_mod_cast (hn a ha).2.1) 5
    (by norm_num)
  have hpos : ∀ a ∈ A, (0 : ℝ) < n a := fun a ha => by exact_mod_cast (hn a ha).1
  have hcount : u.Countable := hdis.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => ⟨a, mem_ball_self (hpos a (huA ha))⟩)
  have hsub : A ⊆ ⋃ b ∈ u, ball b (5 * (n b : ℝ)) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact mem_iUnion₂.2 ⟨b, hb, hab (mem_ball_self (hpos a ha))⟩
  have : Countable u := hcount.to_subtype
  calc s * ν A ≤ s * ∑' b : u, ν (ball (b : E) (5 * (n b : ℝ))) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le ν hcount _)
    _ = 5 ^ Module.finrank ℝ E * ∑' b : u, s * ν (ball (b : E) (n b : ℝ)) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1; ext b
        rw [ball_scale ν _ 5 (by norm_num)]
        have : ENNReal.ofReal 5 = 5 := by simp
        rw [this]; ring
    _ ≤ 5 ^ Module.finrank ℝ E * ∑' b : u, ∫⁻ z in ball (b : E) (n b : ℝ), G (z +ᵥ ω) ∂ν := by
        gcongr with b
        exact (hn b (huA b.2)).2.2
    _ = 5 ^ Module.finrank ℝ E * ∫⁻ z in ⋃ b ∈ u, ball b (n b : ℝ), G (z +ᵥ ω) ∂ν := by
        rw [lintegral_biUnion hcount (fun _ _ => measurableSet_ball) hdis]
    _ ≤ _ := by
        gcongr
        refine iUnion₂_subset fun b hb => ball_subset_ball' ?_
        have h1 := (huA hb).1
        have h2 : (n b : ℝ) ≤ N := by exact_mod_cast (hn b (huA hb)).2.1
        rw [mem_ball] at h1
        linarith

theorem max_fin (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (s : ℝ≥0∞) (N : ℕ) :
    s * μ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ ω) ∂ν}
      ≤ 10 ^ Module.finrank ℝ E * ∫⁻ ω, G ω ∂μ := by
  set U : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ ω) ∂ν} with hU
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : U = ∅ := by
      ext ω; simp only [hU, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨n, h1, h2, -⟩; omega
    simp [this]
  have hUm : MeasurableSet U := by
    have : U = ⋃ n : ℕ, {ω | 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ ω) ∂ν} := by
      ext ω; simp [hU]
    rw [this]
    refine MeasurableSet.iUnion fun n => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
    exact measurableSet_lt measurable_const (meas_orbit ν hm hG _)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ν (ball (0 : E) N) * (s * μ U) ≤
      ν (ball (0 : E) N) * (10 ^ Module.finrank ℝ E * ∫⁻ ω, G ω ∂μ) := by
    have e1 := swap ν hm hp (measurable_const.indicator hUm : Measurable (U.indicator fun _ => (1 : ℝ≥0∞)))
      (ball (0 : E) N)
    rw [lintegral_indicator_const hUm, one_mul] at e1
    have e2 : ∀ ω : Ω, ∫⁻ y in ball (0 : E) N, U.indicator (fun _ => (1 : ℝ≥0∞)) (y +ᵥ ω) ∂ν
        = ν {y ∈ ball (0 : E) N | y +ᵥ ω ∈ U} := by
      intro ω
      have hS : MeasurableSet {y : E | y +ᵥ ω ∈ U} :=
        (hm.comp (measurable_id.prodMk measurable_const)) hUm
      have : (fun y : E => U.indicator (fun _ => (1 : ℝ≥0∞)) (y +ᵥ ω))
        = {y : E | y +ᵥ ω ∈ U}.indicator fun _ => 1 := by
          ext y; simp [indicator]
      rw [this, lintegral_indicator_const hS, one_mul, Measure.restrict_apply hS]
      congr 1; ext y; simp [and_comm]
    calc ν (ball (0 : E) N) * (s * μ U) = s * (ν (ball (0 : E) N) * μ U) := by ring
      _ = ∫⁻ ω, s * ν {y ∈ ball (0 : E) N | y +ᵥ ω ∈ U} ∂μ := by
          rw [← e1, ← lintegral_const_mul _ (meas_orbit ν hm (measurable_const.indicator hUm) _)]
          simp only [e2]
      _ ≤ ∫⁻ ω, 5 ^ Module.finrank ℝ E * ∫⁻ z in ball (0 : E) (2 * N), G (z +ᵥ ω) ∂ν ∂μ :=
          lintegral_mono fun ω => vitali_orbit ν s N ω
      _ = 5 ^ Module.finrank ℝ E * (ν (ball (0 : E) (2 * N)) * ∫⁻ ω, G ω ∂μ) := by
          rw [lintegral_const_mul _ (meas_orbit ν hm hG _), swap ν hm hp hG]
      _ = _ := by
          rw [ball_scale ν _ 2 (by norm_num)]
          have h2 : ENNReal.ofReal 2 = 2 := by simp
          have h10 : (10 : ℝ≥0∞) = 5 * 2 := by norm_num
          rw [h2, h10, mul_pow]; ring
  exact (ENNReal.mul_le_mul_iff_right (measure_ball_pos ν _ hN').ne' measure_ball_lt_top.ne).1 key

/-- The maximal function over integer radii. -/
noncomputable def maxF (G : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, (ν (ball (0 : E) ((n + 1 : ℕ) : ℝ)))⁻¹ *
    ∫⁻ z in ball (0 : E) ((n + 1 : ℕ) : ℝ), G (z +ᵥ ω) ∂ν

theorem maxF_weak (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (s : ℝ≥0∞) :
    s * μ {ω | s < maxF ν G ω} ≤ 10 ^ Module.finrank ℝ E * ∫⁻ ω, G ω ∂μ := by
  have hsub : {ω | s < maxF ν G ω} = ⋃ N : ℕ, {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ ω) ∂ν} := by
    have aux : ∀ (n : ℕ) (hn : 1 ≤ n) (ω : Ω),
        s < (ν (ball (0 : E) (n : ℝ)))⁻¹ * ∫⁻ z in ball (0 : E) (n : ℝ), G (z +ᵥ ω) ∂ν ↔
        s * ν (ball (0 : E) n) < ∫⁻ z in ball (0 : E) n, G (z +ᵥ ω) ∂ν := by
      intro n hn ω
      rw [← ENNReal.div_eq_inv_mul, ENNReal.lt_div_iff_mul_lt]
      · left; exact (measure_ball_pos ν _ (by exact_mod_cast hn)).ne'
      · left; exact measure_ball_lt_top.ne
    ext ω
    simp only [maxF, lt_iSup_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, n + 1, by omega, le_rfl, (aux _ (by omega) ω).1 hn⟩
    · rintro ⟨N, n, h1, -, h3⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨k, (aux _ h1 ω).2 h3⟩
  rw [hsub, Monotone.measure_iUnion, ENNReal.mul_iSup]
  · exact iSup_le fun N => max_fin ν hm hp hG s N
  · intro N M hNM ω
    rintro ⟨n, h1, h2, h3⟩
    exact ⟨n, h1, h2.trans hNM, h3⟩

theorem avg_le_maxF (G : Ω → ℝ≥0∞) (ω : Ω) {R : ℝ} (hR : 1 ≤ R) :
    (ν (ball (0 : E) R))⁻¹ * ∫⁻ z in ball (0 : E) R, G (z +ᵥ ω) ∂ν ≤
      2 ^ Module.finrank ℝ E * maxF ν G ω := by
  have hR0 : 0 < R := by linarith
  obtain ⟨k, hk⟩ : ∃ k, ⌈R⌉₊ = k + 1 :=
    ⟨⌈R⌉₊ - 1, by have := Nat.ceil_pos.2 hR0; omega⟩
  have h1 : R ≤ ((k + 1 : ℕ) : ℝ) := hk ▸ Nat.le_ceil R
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * R := by
    rw [← hk]; have := (Nat.ceil_lt_add_one hR0.le); linarith
  have h3 : ν (ball (0 : E) ((k + 1 : ℕ) : ℝ)) ≤ 2 ^ Module.finrank ℝ E * ν (ball (0 : E) R) := by
    calc _ ≤ ν (ball (0 : E) (2 * R)) := measure_mono (ball_subset_ball h2)
      _ = _ := by rw [ball_scale ν _ 2 (by norm_num)]; simp
  have hb0 := (measure_ball_pos ν (0 : E) hR0).ne'
  have hbt : ν (ball (0 : E) R) ≠ ∞ := measure_ball_lt_top.ne
  have hc0 := (measure_ball_pos ν (0 : E) (hR0.trans_le h1)).ne'
  have hct : ν (ball (0 : E) ((k + 1 : ℕ) : ℝ)) ≠ ∞ := measure_ball_lt_top.ne
  have h4 : (ν (ball (0 : E) R))⁻¹ ≤
      2 ^ Module.finrank ℝ E * (ν (ball (0 : E) ((k + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← ENNReal.div_eq_inv_mul.trans (mul_comm _ _), ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hct)]
    calc _ ≤ (ν (ball (0 : E) R))⁻¹ * (2 ^ Module.finrank ℝ E * ν (ball (0 : E) R)) := by gcongr
      _ = 2 ^ Module.finrank ℝ E * ((ν (ball (0 : E) R))⁻¹ * ν (ball (0 : E) R)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hb0 hbt, mul_one]
  calc _ ≤ 2 ^ Module.finrank ℝ E * (ν (ball (0 : E) ((k + 1 : ℕ) : ℝ)))⁻¹ *
        ∫⁻ z in ball (0 : E) ((k + 1 : ℕ) : ℝ), G (z +ᵥ ω) ∂ν := by
        gcongr
    _ ≤ _ := by
        rw [mul_assoc]; gcongr
        exact le_iSup (fun n : ℕ => (ν (ball (0 : E) ((n + 1 : ℕ) : ℝ)))⁻¹ *
          ∫⁻ z in ball (0 : E) ((n + 1 : ℕ) : ℝ), G (z +ᵥ ω) ∂ν) k


/-- Ball average of a real function along an orbit. -/
noncomputable def avg (F : Ω → ℝ) (R : ℝ) (ω : Ω) : ℝ :=
  (ν.real (ball (0 : E) R))⁻¹ * ∫ y in ball (0 : E) R, F (y +ᵥ ω) ∂ν

/-- Almost every orbit of an integrable function is integrable on every ball. -/
theorem ae_int (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {F : Ω → ℝ} (hF : Measurable F) (hi : Integrable F μ) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, IntegrableOn (fun y : E => F (y +ᵥ ω)) (ball 0 R) ν := by
  have h : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∫⁻ y in ball (0 : E) n, ‖F (y +ᵥ ω)‖ₑ ∂ν < ∞ := by
    rw [ae_all_iff]
    intro n
    refine ae_lt_top (meas_orbit ν hm hF.enorm _) ?_
    rw [swap ν hm hp hF.enorm]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne hi.2.ne
  filter_upwards [h] with ω hω R
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have : IntegrableOn (fun y : E => F (y +ᵥ ω)) (ball 0 n) ν :=
    ⟨((hF.comp hm).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, hω n⟩
  exact this.mono_set (ball_subset_ball hn)

theorem avg_sub_le {F K : Ω → ℝ} {R : ℝ} (hR : 0 < R) {ω : Ω}
    (h1 : IntegrableOn (fun y : E => F (y +ᵥ ω)) (ball 0 R) ν)
    (h2 : IntegrableOn (fun y : E => K (y +ᵥ ω)) (ball 0 R) ν) :
    ‖avg ν F R ω - avg ν K R ω‖ₑ ≤
      (ν (ball (0 : E) R))⁻¹ * ∫⁻ y in ball (0 : E) R, ‖F (y +ᵥ ω) - K (y +ᵥ ω)‖ₑ ∂ν := by
  have hb : 0 < ν.real (ball (0 : E) R) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ hR).ne' measure_ball_lt_top.ne
  rw [avg, avg, ← mul_sub, ← integral_sub h1 h2, enorm_mul]
  gcongr
  · rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hb, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  · exact enorm_integral_le_lintegral_enorm _

/-- The closure step of the ergodic theorem. -/
theorem closure_step (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {F : Ω → ℝ} (hF : Measurable F) (hi : Integrable F μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Ω → ℝ, Measurable K ∧ Integrable K μ ∧
      ∫⁻ ω, ‖F ω - K ω‖ₑ ∂μ ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂μ, Tendsto (fun R => avg ν K R ω) atTop (𝓝 (∫ ω, K ω ∂μ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun R => avg ν F R ω) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
  have main : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ R in atTop,
      |avg ν F R ω - ∫ ω, F ω ∂μ| ≤ 3 * (1 / ((m : ℝ) + 1)) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    set D := Module.finrank ℝ E
    set s : ℝ≥0∞ := ENNReal.ofReal (δ / 2 ^ D) with hs
    have hs0 : s ≠ 0 := by
      rw [hs]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h2s : 2 ^ D * s = ENNReal.ofReal δ := by
      have : (2 : ℝ≥0∞) ^ D = ENNReal.ofReal (2 ^ D) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      rw [this, hs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    set B : Set Ω := {ω | ¬ ∀ᶠ R in atTop, |avg ν F R ω - ∫ ω, F ω ∂μ| ≤ 3 * δ} with hB
    have bd : ∀ ε : ℝ, 0 < ε → ε ≤ δ → s * μ B ≤ 10 ^ D * ENNReal.ofReal ε := by
      intro ε hε hεδ
      obtain ⟨K, hK, hKi, hFK, hKt⟩ := h ε hε
      have hint : |∫ ω, K ω ∂μ - ∫ ω, F ω ∂μ| ≤ δ := by
        rw [abs_sub_comm, ← integral_sub hi hKi]
        have h1 := enorm_integral_le_lintegral_enorm (μ := μ) (fun ω => F ω - K ω)
        have h2 := (h1.trans hFK).trans (ENNReal.ofReal_le_ofReal hεδ)
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ0.le, Real.norm_eq_abs] at h2
      have hsub : μ B ≤ μ {ω | s < maxF ν (fun ω => ‖F ω - K ω‖ₑ) ω} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_int ν hm hp hF hi, ae_int ν hm hp hK hKi, hKt] with ω h1 h2 h3 hωB
        by_contra hcon
        have hcon' : maxF ν (fun ω => ‖F ω - K ω‖ₑ) ω ≤ s := not_lt.1 hcon
        apply hωB
        have h4 : ∀ᶠ R in atTop, |avg ν K R ω - ∫ ω, K ω ∂μ| < δ := by
          have := (Metric.tendsto_nhds.1 h3) δ hδ0
          simpa [Real.dist_eq] using this
        filter_upwards [h4, eventually_ge_atTop (1 : ℝ)] with R h5 h6
        have h7 : |avg ν F R ω - avg ν K R ω| ≤ δ := by
          have := (avg_sub_le ν (by linarith) (h1 R) (h2 R)).trans
            (avg_le_maxF ν (fun ω => ‖F ω - K ω‖ₑ) ω h6)
          have h8 := this.trans (mul_le_mul_right hcon' (2 ^ D))
          rwa [h2s, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ0.le,
            Real.norm_eq_abs] at h8
        rw [abs_le] at *
        rw [abs_lt] at h5
        constructor <;> linarith [h7.1, h7.2, hint.1, hint.2, h5.1, h5.2]
      calc s * μ B ≤ s * μ {ω | s < maxF ν (fun ω => ‖F ω - K ω‖ₑ) ω} := by gcongr
        _ ≤ _ := maxF_weak ν hm hp (hF.sub hK).enorm s
        _ ≤ _ := by gcongr; exact hFK
    have hz : s * μ B ≤ 0 := by
      have hlim : Tendsto (fun ε : ℝ => 10 ^ D * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
          have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using this
        have := ENNReal.Tendsto.const_mul (a := 10 ^ D) h1 (.inr (by simp))
        simpa using this
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hδ0] with ε hε using bd ε hε.1 hε.2
    have : μ B = 0 := by
      rcases mul_eq_zero.1 (nonpos_iff_eq_zero.1 hz) with h | h
      · exact absurd h hs0
      · exact h
    exact this
  filter_upwards [ae_all_iff.2 main] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  filter_upwards [hω m] with R hR
  rw [Real.dist_eq]
  linarith

/-- Averages of coboundaries of indicator functions go to zero, everywhere. -/
theorem cobound (S : Set Ω) (hS : MeasurableSet S)
    (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2)) (z : E) (ω : Ω) :
    Tendsto (fun R => avg ν (fun ω => S.indicator (fun _ => (1 : ℝ)) (z +ᵥ ω)
      - S.indicator (fun _ => (1 : ℝ)) ω) R ω) atTop (𝓝 0) := by
  set T : Set E := {y | y +ᵥ ω ∈ S} with hT
  have hTm : MeasurableSet T := (hm.comp (measurable_id.prodMk measurable_const)) hS
  set D := Module.finrank ℝ E
  have vol : ∀ r : ℝ, 0 < r → ν.real (ball (0 : E) r) = r ^ D * ν.real (ball (0 : E) 1) := by
    intro r hr
    rw [measureReal_def, Measure.addHaar_ball_of_pos ν _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hv1 : 0 < ν.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_lt_top.ne
  have e1 : ∀ R : ℝ, avg ν (fun ω => S.indicator (fun _ => (1 : ℝ)) (z +ᵥ ω)
      - S.indicator (fun _ => (1 : ℝ)) ω) R ω =
      (ν.real (ball (0 : E) R))⁻¹ * (ν.real (T ∩ ball z R) - ν.real (T ∩ ball 0 R)) := by
    intro R
    have a1 : (fun y : E => S.indicator (fun _ => (1 : ℝ)) (y +ᵥ ω)) = T.indicator fun _ => 1 := by
      rfl
    have a2 : (fun y : E => S.indicator (fun _ => (1 : ℝ)) (z +ᵥ (y +ᵥ ω))) =
        ((fun y => y + z) ⁻¹' T).indicator fun _ => 1 := by
      ext y
      change S.indicator (fun _ => (1 : ℝ)) (z +ᵥ (y +ᵥ ω)) =
        S.indicator (fun _ => (1 : ℝ)) ((y + z) +ᵥ ω)
      rw [add_comm y z, add_vadd]
    have hT' : MeasurableSet ((fun y : E => y + z) ⁻¹' T) := (measurable_add_const z) hTm
    have i1 : IntegrableOn (T.indicator fun _ => (1 : ℝ)) (ball 0 R) ν :=
      (integrableOn_const measure_ball_lt_top.ne).indicator hTm
    have i2 : IntegrableOn (((fun y => y + z) ⁻¹' T).indicator fun _ => (1 : ℝ)) (ball 0 R) ν :=
      (integrableOn_const measure_ball_lt_top.ne).indicator hT'
    have a3 : ν.real ((fun y : E => y + z) ⁻¹' T ∩ ball 0 R) = ν.real (T ∩ ball z R) := by
      have : (fun y : E => y + z) ⁻¹' T ∩ ball 0 R = (fun y => y + z) ⁻¹' (T ∩ ball z R) := by
        ext y; simp [mem_ball, dist_eq_norm]
      rw [this, measureReal_def, measure_preimage_add_right, measureReal_def]
    unfold avg
    congr 1
    rw [integral_sub]
    · rw [a1, a2, integral_indicator hTm, integral_indicator hT', setIntegral_const,
        setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        measureReal_restrict_apply hTm, measureReal_restrict_apply hT', a3]
    · rw [a2]; exact i2
    · rw [a1]; exact i1
  have e2 : ∀ R : ℝ, 0 < R →
      |ν.real (T ∩ ball z R) - ν.real (T ∩ ball 0 R)| ≤
        ((R + ‖z‖) ^ D - R ^ D) * ν.real (ball (0 : E) 1) := by
    intro R hR
    have key : ∀ (a b : E), dist a b = ‖z‖ → ν.real (T ∩ ball a R) ≤ ν.real (T ∩ ball b R) +
        ((R + ‖z‖) ^ D - R ^ D) * ν.real (ball (0 : E) 1) := by
      intro a b hab
      have c1 : T ∩ ball a R ⊆ (T ∩ ball b R) ∪ (ball b (R + ‖z‖) \ ball b R) := by
        rintro y ⟨h1, h2⟩
        by_cases h3 : y ∈ ball b R
        · exact .inl ⟨h1, h3⟩
        · refine .inr ⟨?_, h3⟩
          rw [mem_ball] at *
          linarith [dist_triangle y a b]
      have c2 : ν.real (ball b (R + ‖z‖) \ ball b R) =
          ((R + ‖z‖) ^ D - R ^ D) * ν.real (ball (0 : E) 1) := by
        rw [measureReal_sdiff (ball_subset_ball (by linarith [norm_nonneg z])) measurableSet_ball
          measure_ball_lt_top.ne, Measure.addHaar_real_ball_center, Measure.addHaar_real_ball_center ν b R,
          vol R hR, vol _ (by positivity)]
        ring
      rw [← c2]
      refine (measureReal_mono c1 ?_).trans (measureReal_union_le _ _)
      exact ((measure_mono (union_subset (inter_subset_right.trans
        (ball_subset_ball (by linarith [norm_nonneg z]))) sdiff_subset)).trans_lt
          (measure_ball_lt_top (x := b) (r := R + ‖z‖))).ne
    have k1 := key z 0 (by simp)
    have k2 := key 0 z (by simp)
    rw [abs_le]; constructor <;> linarith
  have lim : Tendsto (fun R : ℝ => (1 + ‖z‖ / R) ^ D - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => ‖z‖ / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := ((h1.const_add 1).pow D).sub_const 1
    simpa using this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [e1, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
    vol R hR]
  calc _ ≤ (R ^ D * ν.real (ball (0 : E) 1))⁻¹ *
        (((R + ‖z‖) ^ D - R ^ D) * ν.real (ball (0 : E) 1)) := by gcongr; exact e2 R hR
    _ = _ := by
        have : 1 + ‖z‖ / R = (R + ‖z‖) / R := by field_simp
        rw [this, div_pow]
        field_simp


/-- An invariant function is almost surely constant. -/
theorem const_of_inv (he : ErgodicVAdd E Ω μ) {v : Ω → ℝ} (hv : AEStronglyMeasurable v μ)
    (h : ∀ z : E, (fun ω => v (z +ᵥ ω)) =ᵐ[μ] v) : ∃ c : ℝ, v =ᵐ[μ] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have h1 : EventuallyConst (v ⁻¹' U) (ae μ) := by
    refine aeconst_of_forall_preimage_vadd_ae_eq E (hv.aemeasurable.nullMeasurable hU) fun z => ?_
    filter_upwards [h z] with ω hω
    change (v (z +ᵥ ω) ∈ U) = (v ω ∈ U)
    rw [show v (z +ᵥ ω) = v ω from hω]
  rwa [eventuallyConst_set] at h1

/-- Bounded measurable functions with vanishing mean are close, in mean, to bounded functions
whose ball averages go to zero along every orbit. -/
theorem bounded_approx (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {F : Ω → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) (h0 : ∫ ω, F ω ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Ω → ℝ, Measurable K ∧ Integrable K μ ∧ ∫ ω, K ω ∂μ = 0 ∧
      ∫⁻ ω, ‖F ω - K ω‖ₑ ∂μ ≤ ENNReal.ofReal ε ∧
      ∀ ω, Tendsto (fun R => avg ν K R ω) atTop (𝓝 0) := by
  classical
  have hFm : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM)
  let gen : E → {S : Set Ω // MeasurableSet S} → Lp ℝ 2 μ := fun z S =>
    indicatorConstLp 2 (μ := μ) ((hp z).measurable S.2) (measure_ne_top μ _) (1 : ℝ) -
      indicatorConstLp 2 (μ := μ) S.2 (measure_ne_top μ _) (1 : ℝ)
  let V : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (range fun p : E × {S : Set Ω // MeasurableSet S} =>
    gen p.1 p.2)
  -- the orthogonal complement consists of constants
  have orth : ∀ v ∈ Vᗮ, ∃ c : ℝ, (v : Ω → ℝ) =ᵐ[μ] fun _ => c := by
    intro v hv
    have hvi : Integrable v μ := (Lp.memLp v).integrable (by norm_num)
    refine const_of_inv he (Lp.aestronglyMeasurable v) fun z => ?_
    have hvz : Integrable (fun ω => v (z +ᵥ ω)) μ := (hp z).integrable_comp_of_integrable hvi
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hvz hvi fun S hS _ => ?_
    set S' : Set Ω := (fun ω => (-z) +ᵥ ω) ⁻¹' S with hS'
    have hSm : MeasurableSet S' := (hp (-z)).measurable hS
    have o := (Submodule.mem_orthogonal V v).1 hv (gen (-z) ⟨S, hS⟩)
      (Submodule.subset_span ⟨(-z, ⟨S, hS⟩), rfl⟩)
    rw [inner_sub_left, L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, sub_eq_zero] at o
    change ∫ ω in S', v ω ∂μ = ∫ ω in S, v ω ∂μ at o
    rw [← o]
    have h1 : (fun ω => z +ᵥ ω) ⁻¹' S' = S := by
      ext ω; simp [hS']
    have hemb : MeasurableEmbedding (fun ω : Ω => z +ᵥ ω) :=
      MeasurableEquiv.measurableEmbedding
        { toFun := fun ω => z +ᵥ ω
          invFun := fun ω => (-z) +ᵥ ω
          left_inv := fun ω => by simp
          right_inv := fun ω => by simp
          measurable_toFun := (hp z).measurable
          measurable_invFun := (hp (-z)).measurable }
    have h2 := (hp z).setIntegral_preimage_emb hemb v S'
    rw [h1] at h2
    exact h2
  -- F lies in the closure
  have hcl : hFm.toLp F ∈ V.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨c, hc⟩ := orth v hv
    rw [L2.inner_def]
    have : ∫ ω, inner ℝ ((v : Ω → ℝ) ω) ((hFm.toLp F : Ω → ℝ) ω) ∂μ = ∫ ω, c * F ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hc, hFm.coeFn_toLp] with ω h1 h2
      rw [h1, h2]; simp [mul_comm]
    rw [this, integral_const_mul, h0, mul_zero]
  -- every element of the span has a good representative
  have good : ∀ h ∈ V, ∃ K : Ω → ℝ, Measurable K ∧ (∃ M, ∀ ω, |K ω| ≤ M) ∧ ∫ ω, K ω ∂μ = 0 ∧
      (h : Ω → ℝ) =ᵐ[μ] K ∧ ∀ ω, Tendsto (fun R => avg ν K R ω) atTop (𝓝 0) := by
    have bint : ∀ (K : Ω → ℝ), Measurable K → (∃ M, ∀ ω, |K ω| ≤ M) → Integrable K μ :=
      fun K h1 ⟨M, h2⟩ => Integrable.of_bound h1.aestronglyMeasurable M (ae_of_all _ h2)
    have oint : ∀ (K : Ω → ℝ), Measurable K → (∃ M, ∀ ω, |K ω| ≤ M) → ∀ ω R,
        IntegrableOn (fun y : E => K (y +ᵥ ω)) (ball 0 R) ν := by
      intro K h1 ⟨M, h2⟩ ω R
      have : IsFiniteMeasure (ν.restrict (ball (0 : E) R)) := ⟨by simpa using measure_ball_lt_top⟩
      exact Integrable.of_bound
        (h1.comp (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable M
        (ae_of_all _ fun y => h2 _)
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨z, S, hS⟩, rfl⟩ := hx
      refine ⟨fun ω => S.indicator (fun _ => (1 : ℝ)) (z +ᵥ ω) - S.indicator (fun _ => (1 : ℝ)) ω,
        ((measurable_const.indicator hS).comp (hp z).measurable).sub
          (measurable_const.indicator hS), ⟨1, fun ω => ?_⟩, ?_, ?_, cobound ν S hS hm z⟩
      · by_cases a : z +ᵥ ω ∈ S <;> by_cases b : ω ∈ S <;> simp [a, b]
      · have i1 : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hS
        refine (integral_sub ((hp z).integrable_comp_of_integrable i1) i1).trans ?_
        rw [sub_eq_zero]
        have := integral_map (hp z).aemeasurable (f := S.indicator fun _ => (1 : ℝ))
          (by rw [(hp z).map_eq]; exact i1.1)
        rw [(hp z).map_eq] at this
        exact this.symm
      · change ((gen z ⟨S, hS⟩ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
        filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 (μ := μ) ((hp z).measurable hS)
            (measure_ne_top μ _) (1 : ℝ)) (indicatorConstLp 2 (μ := μ) hS (measure_ne_top μ _) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := (hp z).measurable hS)
            (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hS)
            (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with ω h1 h2 h3
        refine h1.trans ?_
        rw [Pi.sub_apply, h2, h3]
        rfl
    | zero =>
      refine ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, by simp, Lp.coeFn_zero _ _ _, fun ω => ?_⟩
      simp [avg]
    | add x y _ _ hx hy =>
      obtain ⟨K, a1, a2, a3, a4, a5⟩ := hx
      obtain ⟨L, b1, b2, b3, b4, b5⟩ := hy
      refine ⟨fun ω => K ω + L ω, a1.add b1, ?_, ?_, ?_, fun ω => ?_⟩
      · obtain ⟨M1, h1⟩ := a2
        obtain ⟨M2, h2⟩ := b2
        exact ⟨M1 + M2, fun ω => (abs_add_le _ _).trans (add_le_add (h1 ω) (h2 ω))⟩
      · rw [integral_add (bint K a1 a2) (bint L b1 b2), a3, b3, add_zero]
      · filter_upwards [Lp.coeFn_add x y, a4, b4] with ω h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
      · have : ∀ R, avg ν (fun ω => K ω + L ω) R ω = avg ν K R ω + avg ν L R ω := by
          intro R
          rw [avg, avg, avg, integral_add (oint K a1 a2 ω R) (oint L b1 b2 ω R), mul_add]
        simp only [this]
        simpa using (a5 ω).add (b5 ω)
    | smul c x _ hx =>
      obtain ⟨K, a1, a2, a3, a4, a5⟩ := hx
      refine ⟨fun ω => c * K ω, a1.const_mul c, ?_, ?_, ?_, fun ω => ?_⟩
      · obtain ⟨M1, h1⟩ := a2
        exact ⟨|c| * M1, fun ω => by rw [abs_mul]; gcongr; exact h1 ω⟩
      · rw [integral_const_mul, a3, mul_zero]
      · filter_upwards [Lp.coeFn_smul c x, a4] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      · have : ∀ R, avg ν (fun ω => c * K ω) R ω = c * avg ν K R ω := by
          intro R
          rw [avg, avg, integral_const_mul]; ring
        simp only [this]
        simpa using (a5 ω).const_mul c
  obtain ⟨h, hhV, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨K, a1, ⟨M', a2⟩, a3, a4, a5⟩ := good h hhV
  refine ⟨K, a1, Integrable.of_bound a1.aestronglyMeasurable M' (ae_of_all _ a2), a3, ?_, a5⟩
  have e1 : ∫⁻ ω, ‖F ω - K ω‖ₑ ∂μ = eLpNorm (fun ω => F ω - K ω) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
  rw [e1]
  have e2 : eLpNorm (fun ω => F ω - K ω) 1 μ ≤ eLpNorm (fun ω => F ω - K ω) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hF.sub a1).aestronglyMeasurable
  have e3 : eLpNorm (fun ω => F ω - K ω) 2 μ = edist (hFm.toLp F) h := by
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hFm.coeFn_toLp, a4] with ω h1 h2
    rw [Pi.sub_apply, h1, h2]
  rw [e3, edist_dist] at e2
  exact e2.trans (ENNReal.ofReal_le_ofReal hdist.le)

theorem avg_const {R : ℝ} (hR : 0 < R) (c : ℝ) (ω : Ω) : avg ν (fun _ => c) R ω = c := by
  have hb : 0 < ν.real (ball (0 : E) R) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ hR).ne' measure_ball_lt_top.ne
  rw [avg, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- The pointwise ergodic theorem for bounded functions. -/
theorem ergodic_bounded (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {F : Ω → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun R => avg ν F R ω) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM)
  refine closure_step ν hm hp hF hi fun ε hε => ?_
  set c := ∫ ω, F ω ∂μ with hc
  obtain ⟨K, a1, a2, a3, a4, a5⟩ := bounded_approx ν hm hp he (F := fun ω => F ω - c)
    (hF.sub_const c) (M := M + |c|) (fun ω => (abs_sub _ _).trans (by gcongr; exact hM ω))
    (by rw [integral_sub hi (integrable_const c)]; simp [hc]) hε
  refine ⟨fun ω => c + K ω, a1.const_add c, (integrable_const c).add a2, ?_, ?_⟩
  · simpa only [sub_sub] using a4
  · rw [integral_add (integrable_const c) a2, a3]
    filter_upwards [ae_int ν hm hp a1 a2] with ω hω
    have : (fun R => avg ν (fun ω => c + K ω) R ω) =ᶠ[atTop] fun R => c + avg ν K R ω := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have h1 := avg_const ν hR c ω
      rw [avg] at h1
      have h2 : Integrable (fun _ : E => c) (ν.restrict (ball 0 R)) :=
        integrableOn_const measure_ball_lt_top.ne
      rw [avg, integral_add h2 (hω R), mul_add, h1, avg]
    rw [tendsto_congr' this]
    simpa using (a5 ω).const_add c

/-- The pointwise ergodic theorem for nonnegative integrable functions. -/
theorem ergodic_nonneg (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {F : Ω → ℝ} (hF : Measurable F) (hi : Integrable F μ) (h0 : ∀ ω, 0 ≤ F ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun R => avg ν F R ω) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
  refine closure_step ν hm hp hF hi fun ε hε => ?_
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, ‖F ω - min (F ω) n‖ₑ ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ∫⁻ ω, ‖F ω - min (F ω) n‖ₑ ∂μ) atTop (𝓝 (∫⁻ _ω, 0 ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun ω => ‖F ω‖ₑ)
        (fun n => (hF.sub (hF.min measurable_const)).enorm) (fun n => ae_of_all _ fun ω => ?_)
        hi.2.ne (ae_of_all _ fun ω => ?_)
      · refine enorm_le_iff_norm_le.2 ?_
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 ω),
          abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        linarith [le_min (h0 ω) this]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (F ω)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [min_eq_left (hN.trans (by exact_mod_cast hn))]; simp
    simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have hb : ∀ ω, |min (F ω) n| ≤ (n : ℝ) := fun ω => by
    rw [abs_of_nonneg (le_min (h0 ω) n.cast_nonneg)]; exact min_le_right _ _
  have hk : Measurable fun ω => min (F ω) (n : ℝ) := hF.min measurable_const
  exact ⟨fun ω => min (F ω) n, hk, Integrable.of_bound hk.aestronglyMeasurable n (ae_of_all _ hb),
    hn, ergodic_bounded ν hm hp he hk hb⟩

/-- The same with values in the extended nonnegative reals. -/
theorem ergodic_ennreal (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {F : Ω → ℝ} (hF : Measurable F) (hi : Integrable F μ) (h0 : ∀ ω, 0 ≤ F ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun R => (ν (ball (0 : E) R))⁻¹ *
      ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (F (y +ᵥ ω)) ∂ν) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ)) := by
  filter_upwards [ergodic_nonneg ν hm hp he hF hi h0, ae_int ν hm hp hF hi] with ω h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hb : 0 < ν.real (ball (0 : E) R) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ hR).ne' measure_ball_lt_top.ne
  rw [← ofReal_integral_eq_lintegral_ofReal (h2 R) (ae_of_all _ fun y => h0 _), Function.comp_apply,
    avg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hb, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
end Orbits

theorem two_pow_rpow (p : ℝ) (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ^ p = (2 ^ p) ^ n := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

/-- The constant in Kolmogorov's inequality. -/
noncomputable def kC (p : ℝ) : ℝ≥0∞ := 1 + ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1)) ^ p * (2 ^ k)⁻¹

theorem kC_ne_top {p : ℝ} (hp1 : p < 1) : kC p ≠ ∞ := by
  have h : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1)) ^ p * (2 ^ k)⁻¹ = 2 ^ p * (2 ^ p * 2⁻¹) ^ k := by
    intro k
    rw [two_pow_rpow, pow_succ, mul_pow, ENNReal.inv_pow]; ring
  have h2 : (2 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)
  have h3 : (2 : ℝ≥0∞) ^ p * 2⁻¹ < 1 := by
    rw [← ENNReal.div_eq_inv_mul.trans (mul_comm _ _)]
    refine (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 ?_
    rw [one_mul]
    calc (2 : ℝ≥0∞) ^ p < 2 ^ (1 : ℝ) :=
          ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) hp1
      _ = 2 := ENNReal.rpow_one 2
  unfold kC
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top h2 ?_⟩
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt h3).ne'

/-- Kolmogorov's inequality: a weak type bound controls the integral of a small power. -/
theorem kolmogorov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (m : ℝ≥0∞) (hw : ∀ s, s * μ {ω | s < X ω} ≤ m)
    {p : ℝ} (hp0 : 0 < p) : ∫⁻ ω, X ω ^ p ∂μ ≤ kC p * m ^ p := by
  have hC1 : 1 ≤ kC p := le_self_add
  rcases eq_or_ne m ∞ with rfl | hmt
  · rw [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (one_pos.trans_le hC1).ne']
    exact le_top
  rcases eq_or_ne m 0 with rfl | hm0
  · have h1 : ∀ n : ℕ, μ {ω | ((n : ℝ≥0∞) + 1)⁻¹ < X ω} = 0 := by
      intro n
      have := hw ((n : ℝ≥0∞) + 1)⁻¹
      rcases mul_eq_zero.1 (nonpos_iff_eq_zero.1 this) with h | h
      · exact absurd h (ENNReal.inv_ne_zero.2 (by finiteness))
      · exact h
    have h2 : ∀ᵐ ω ∂μ, X ω = 0 := by
      have : ∀ᵐ ω ∂μ, ∀ n : ℕ, ¬ ((n : ℝ≥0∞) + 1)⁻¹ < X ω :=
        ae_all_iff.2 fun n => by simpa only [ae_iff, not_not] using h1 n
      filter_upwards [this] with ω hω
      by_contra h0
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
      exact hω n (lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hn)
    have : ∫⁻ ω, X ω ^ p ∂μ = ∫⁻ _ω, 0 ∂μ := lintegral_congr_ae <| by
      filter_upwards [h2] with ω hω
      rw [hω, ENNReal.zero_rpow_of_pos hp0]
    rw [this]; simp
  have hmp0 : m ^ p ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hm0, hmt]
  have hS : ∀ k : ℕ, MeasurableSet {ω | 2 ^ k * m < X ω} := fun k =>
    measurableSet_lt measurable_const hX
  have pt : ∀ ω, X ω ^ p ≤ m ^ p + ∑' k : ℕ,
      {ω | 2 ^ k * m < X ω}.indicator (fun _ => (2 ^ (k + 1) * m) ^ p) ω := by
    intro ω
    by_cases h1 : X ω ≤ m
    · exact (ENNReal.rpow_le_rpow h1 hp0.le).trans le_self_add
    rcases eq_or_ne (X ω) ∞ with ht | ht
    · have : (∑' k : ℕ, {ω | 2 ^ k * m < X ω}.indicator (fun _ => (2 ^ (k + 1) * m) ^ p) ω) = ∞ := by
        rw [← top_le_iff, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hmp0]
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [indicator_of_mem]
        · refine ENNReal.rpow_le_rpow ?_ hp0.le
          exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
        · change 2 ^ k * m < X ω
          rw [ht]; exact (ENNReal.mul_ne_top (by finiteness) hmt).lt_top
      rw [this]; simp
    · have hex : ∃ k : ℕ, X ω ≤ 2 ^ k * m := by
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hm0 ht
        refine ⟨n, hn.le.trans ?_⟩
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      classical
      have hk := Nat.find_spec hex
      have hmin := fun j => Nat.find_min hex (m := j)
      set k := Nat.find hex
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := by
        refine ⟨k - 1, ?_⟩
        have : k ≠ 0 := by
          intro h0; rw [h0] at hk; exact h1 (by simpa using hk)
        omega
      have hj' : 2 ^ j * m < X ω := not_le.1 (hmin j (by omega))
      rw [hj] at hk
      calc X ω ^ p ≤ (2 ^ (j + 1) * m) ^ p := ENNReal.rpow_le_rpow hk hp0.le
        _ = {ω | 2 ^ j * m < X ω}.indicator (fun _ => (2 ^ (j + 1) * m) ^ p) ω := by
            rw [indicator_of_mem]; exact hj'
        _ ≤ ∑' k : ℕ, {ω | 2 ^ k * m < X ω}.indicator (fun _ => (2 ^ (k + 1) * m) ^ p) ω :=
            ENNReal.le_tsum j
        _ ≤ _ := le_add_self
  calc ∫⁻ ω, X ω ^ p ∂μ ≤ ∫⁻ ω, (m ^ p + ∑' k : ℕ,
      {ω | 2 ^ k * m < X ω}.indicator (fun _ => (2 ^ (k + 1) * m) ^ p) ω) ∂μ := lintegral_mono pt
    _ = m ^ p + ∑' k : ℕ, (2 ^ (k + 1) * m) ^ p * μ {ω | 2 ^ k * m < X ω} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k => (measurable_const.indicator (hS k)).aemeasurable]
        congr 1; congr 1; ext k
        rw [lintegral_indicator_const (hS k)]
    _ ≤ m ^ p + ∑' k : ℕ, m ^ p * (((2 : ℝ≥0∞) ^ (k + 1)) ^ p * (2 ^ k)⁻¹) := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
        have h2k0 : (2 : ℝ≥0∞) ^ k ≠ 0 := by positivity
        have h2kt : (2 : ℝ≥0∞) ^ k ≠ ∞ := by finiteness
        have : μ {ω | 2 ^ k * m < X ω} ≤ (2 ^ k)⁻¹ := by
          have h := hw (2 ^ k * m)
          rw [ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_le_mul_iff_right hm0 hmt, mul_one]
          calc _ = 2 ^ k * m * μ {ω | 2 ^ k * m < X ω} := by ring
            _ ≤ m := h
        rw [ENNReal.mul_rpow_of_nonneg (2 ^ (k + 1)) m hp0.le]
        calc _ ≤ (2 ^ (k + 1)) ^ p * m ^ p * ((2 : ℝ≥0∞) ^ k)⁻¹ := by gcongr
          _ = _ := by ring
    _ = kC p * m ^ p := by
        rw [ENNReal.tsum_mul_left, kC]; ring

section Levels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [AddAction E Ω]

/-- The indicator function of the event that `|f|` is at least `t`. -/
noncomputable def lev (f : Ω → ℝ) (t : ℝ) : Ω → ℝ≥0∞ := {ω | t ≤ |f ω|}.indicator fun _ => 1

/-- The fraction of the ball on which the orbit function is at least `t` in absolute value. -/
noncomputable def frac (f : Ω → ℝ) (R : ℝ) (ω : Ω) (t : ℝ) : ℝ≥0∞ :=
  (ν (ball (0 : E) R))⁻¹ * ν.restrict (ball (0 : E) R) {y | t ≤ |f (y +ᵥ ω)|}

theorem lev_meas {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) : Measurable (lev f t) :=
  measurable_const.indicator (measurableSet_le measurable_const hf.abs)

theorem lev_int {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    ∫⁻ ω, lev f t ω ∂μ = μ {ω | t ≤ |f ω|} := by
  rw [lev, lintegral_indicator_const (measurableSet_le measurable_const hf.abs), one_mul]

theorem frac_eq (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2)) {f : Ω → ℝ} (hf : Measurable f)
    (R : ℝ) (ω : Ω) (t : ℝ) :
    frac ν f R ω t = (ν (ball (0 : E) R))⁻¹ * ∫⁻ y in ball (0 : E) R, lev f t (y +ᵥ ω) ∂ν := by
  have hS : MeasurableSet {y : E | t ≤ |f (y +ᵥ ω)|} :=
    measurableSet_le measurable_const (hf.comp (hm.comp (measurable_id.prodMk measurable_const))).abs
  rw [frac, ← one_mul (ν.restrict _ _), ← lintegral_indicator_const hS]
  rfl

theorem frac_anti (f : Ω → ℝ) (R : ℝ) (ω : Ω) : Antitone (frac ν f R ω : ℝ → ℝ≥0∞) := by
  intro s t hst
  unfold frac
  gcongr

/-- For almost every orbit the distribution functions converge at almost every level. -/
theorem frac_tendsto (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {f : Ω → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ, Tendsto (fun R => frac ν f R ω t) atTop (𝓝 (μ {ω | t ≤ |f ω|})) := by
  have hq : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      Tendsto (fun R => frac ν f R ω q) atTop (𝓝 (μ {ω | (q : ℝ) ≤ |f ω|})) := by
    rw [ae_all_iff]
    intro q
    have hS : MeasurableSet {ω | (q : ℝ) ≤ |f ω|} := measurableSet_le measurable_const hf.abs
    have h := ergodic_ennreal ν hm hp he (F := {ω | (q : ℝ) ≤ |f ω|}.indicator fun _ => 1)
      (measurable_const.indicator hS) ((integrable_const 1).indicator hS)
      (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    have e : ∀ ω, ENNReal.ofReal ({ω | (q : ℝ) ≤ |f ω|}.indicator (fun _ => 1) ω) = lev f q ω := by
      intro ω
      by_cases hω : ω ∈ {ω | (q : ℝ) ≤ |f ω|}
      · rw [lev, indicator_of_mem hω, indicator_of_mem hω, ENNReal.ofReal_one]
      · rw [lev, indicator_of_notMem hω, indicator_of_notMem hω, ENNReal.ofReal_zero]
    simp only [e, lev_int hf] at h
    filter_upwards [h] with ω hω
    simpa only [frac_eq ν hm hf] using hω
  have hanti : Antitone fun t : ℝ => μ {ω | t ≤ |f ω|} := fun s t hst =>
    measure_mono fun ω (h : t ≤ _) => hst.trans h
  filter_upwards [hq] with ω hω
  filter_upwards [hanti.countable_not_continuousAt.ae_notMem volume] with t ht
  have hc : ContinuousAt (fun t : ℝ => μ {ω | t ≤ |f ω|}) t := by simpa using ht
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨l, u, ⟨h1, h2⟩, h3⟩ :=
      (mem_nhds_iff_exists_Ioo_subset.1 (hc.eventually (lt_mem_nhds ha)))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
    have : a < μ {ω | (q : ℝ) ≤ |f ω|} := h3 ⟨by linarith, hq2⟩
    filter_upwards [(hω q).eventually (lt_mem_nhds this)] with R hR
    exact hR.trans_le (frac_anti ν f R ω hq1.le)
  · obtain ⟨l, u, ⟨h1, h2⟩, h3⟩ :=
      (mem_nhds_iff_exists_Ioo_subset.1 (hc.eventually (gt_mem_nhds ha)))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    have : μ {ω | (q : ℝ) ≤ |f ω|} < a := h3 ⟨hq1, by linarith⟩
    filter_upwards [(hω q).eventually (gt_mem_nhds this)] with R hR
    exact (frac_anti ν f R ω hq2.le).trans_lt hR

/-- An integrable majorant for almost every orbit, for exponents below one. -/
theorem majorant (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {f : Ω → ℝ} (hf : Measurable f) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfin : ∫⁻ t in Ici (0 : ℝ), μ {ω | t ≤ |f ω|} ^ p ≠ ∞) :
    ∀ᵐ ω ∂μ, ∫⁻ t in Ici (0 : ℝ), (2 ^ Module.finrank ℝ E * maxF ν (lev f t) ω) ^ p ≠ ∞ := by
  have hlev : Measurable fun q : (Ω × ℝ) × E => lev f q.1.2 (q.2 +ᵥ q.1.1) := by
    have hS : MeasurableSet {q : (Ω × ℝ) × E | q.1.2 ≤ |f (q.2 +ᵥ q.1.1)|} :=
      measurableSet_le (by fun_prop)
        (hf.comp (hm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).abs
    exact measurable_const.indicator hS
  have hmax : Measurable fun q : Ω × ℝ => maxF ν (lev f q.2) q.1 := by
    unfold maxF
    exact Measurable.iSup fun n => (hlev.lintegral_prod_right' (ν := ν.restrict _)).const_mul _
  have hD : (2 : ℝ≥0∞) ^ Module.finrank ℝ E ≠ ∞ := by finiteness
  have hmain : ∫⁻ ω, (∫⁻ t in Ici (0 : ℝ), (maxF ν (lev f t) ω) ^ p) ∂μ ≠ ∞ := by
    rw [lintegral_lintegral_swap (hmax.pow_const p).aemeasurable]
    have hle : ∀ t : ℝ, ∫⁻ ω, (maxF ν (lev f t) ω) ^ p ∂μ ≤
        kC p * (10 ^ Module.finrank ℝ E) ^ p * μ {ω | t ≤ |f ω|} ^ p := by
      intro t
      have := kolmogorov (μ := μ) (X := maxF ν (lev f t))
        (hmax.comp (measurable_id.prodMk measurable_const)) _
        (fun s => maxF_weak ν hm hp (lev_meas hf t) s) hp0
      rwa [lev_int hf, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc] at this
    have hc : kC p * (10 ^ Module.finrank ℝ E) ^ p ≠ ∞ :=
      ENNReal.mul_ne_top (kC_ne_top hp1) (ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness))
    refine ((lintegral_mono hle).trans_lt ?_).ne
    rw [lintegral_const_mul' _ _ hc]
    exact (ENNReal.mul_ne_top hc hfin).lt_top
  have hm2 : Measurable fun ω => ∫⁻ t in Ici (0 : ℝ), (maxF ν (lev f t) ω) ^ p :=
    (hmax.pow_const p).lintegral_prod_right'
  filter_upwards [ae_lt_top hm2 hmain] with ω hω
  have hc : ((2 : ℝ≥0∞) ^ Module.finrank ℝ E) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hD
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_ne_top hc hω.ne

/-- The layer cake formula with a closed half line. -/
theorem layer {X : Type*} [MeasurableSpace X] (ρ : Measure X) {g : X → ℝ} (hg : Measurable g) :
    ∫⁻ t in Ici (0 : ℝ), ρ {x | t ≤ |g x|} = ∫⁻ x, ENNReal.ofReal |g x| ∂ρ := by
  rw [lintegral_eq_lintegral_meas_le ρ (ae_of_all _ fun x => abs_nonneg (g x)) hg.abs.aemeasurable]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- Convergence of the level integrals. -/
theorem core (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) (he : ErgodicVAdd E Ω μ)
    {f : Ω → ℝ} (hf : Measurable f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun R => ∫⁻ t in Ici (0 : ℝ), frac ν f R ω t ^ p) atTop
      (𝓝 (∫⁻ t in Ici (0 : ℝ), μ {ω | t ≤ |f ω|} ^ p)) := by
  have hmeas : ∀ (ω : Ω) (R : ℝ), Measurable fun t => frac ν f R ω t ^ p := fun ω R =>
    (frac_anti ν f R ω).measurable.pow_const p
  have hpt := frac_tendsto ν hm hp he hf
  by_cases hfin : ∫⁻ t in Ici (0 : ℝ), μ {ω | t ≤ |f ω|} ^ p = ∞
  · filter_upwards [hpt] with ω hω
    have hω' : ∀ᵐ t : ℝ ∂(volume.restrict (Ici 0)),
        Tendsto (fun R => frac ν f R ω t ^ p) atTop (𝓝 (μ {ω | t ≤ |f ω|} ^ p)) := by
      filter_upwards [ae_restrict_of_ae hω] with t ht using ht.ennrpow_const p
    have h1 : ∫⁻ t in Ici (0 : ℝ), μ {ω | t ≤ |f ω|} ^ p ≤
        liminf (fun R => ∫⁻ t in Ici (0 : ℝ), frac ν f R ω t ^ p) atTop := by
      refine le_trans (le_of_eq ?_) (lintegral_liminf_le (hmeas ω))
      exact lintegral_congr_ae (hω'.mono fun t ht => ht.liminf_eq.symm)
    refine tendsto_of_le_liminf_of_limsup_le h1 ?_
    rw [hfin]; exact le_top
  rcases hp1.lt_or_eq with hp1 | rfl
  · filter_upwards [hpt, majorant ν hm hp hf hp0 hp1 hfin] with ω hω hM
    refine tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall (hmeas ω)) ?_ hM ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      refine ae_of_all _ fun t => ENNReal.rpow_le_rpow ?_ hp0.le
      rw [frac_eq ν hm hf]
      exact avg_le_maxF ν (lev f t) ω hR
    · filter_upwards [ae_restrict_of_ae hω] with t ht using ht.ennrpow_const p
  · simp only [ENNReal.rpow_one] at hfin ⊢
    rw [layer μ hf] at hfin ⊢
    have hi : Integrable (fun ω => |f ω|) μ := by
      refine ⟨hf.abs.aestronglyMeasurable, ?_⟩
      have : ∀ ω, ‖|f ω|‖ₑ = ENNReal.ofReal |f ω| := fun ω => Real.enorm_of_nonneg (abs_nonneg _)
      simp only [HasFiniteIntegral, this]
      exact lt_top_iff_ne_top.2 hfin
    filter_upwards [ergodic_ennreal ν hm hp he hf.abs hi fun ω => abs_nonneg _] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hg : Measurable fun y : E => f (y +ᵥ ω) :=
      hf.comp (hm.comp (measurable_id.prodMk measurable_const))
    unfold frac
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (measure_ball_pos ν _ hR).ne'),
      layer _ hg]

/-- Null sets are null along almost every orbit. -/
theorem ae_orbit (hm : Measurable (fun p : E × Ω => p.1 +ᵥ p.2))
    (hp : ∀ y : E, MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ)
    {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) : ∀ᵐ ω ∂μ, ∀ᵐ y ∂ν, P (y +ᵥ ω) := by
  set N := toMeasurable μ {ω | ¬ P ω} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have hG : Measurable (N.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hNm
  have h1 := swap ν hm hp hG univ
  rw [lintegral_indicator_const hNm, hN0, mul_zero, mul_zero,
    lintegral_eq_zero_iff (meas_orbit ν hm hG univ)] at h1
  filter_upwards [h1] with ω hω
  have h2 : Measurable fun y : E => N.indicator (fun _ => (1 : ℝ≥0∞)) (y +ᵥ ω) :=
    hG.comp (hm.comp (measurable_id.prodMk measurable_const))
  rw [Pi.zero_apply, Measure.restrict_univ, lintegral_eq_zero_iff h2] at hω
  filter_upwards [hω] with y hy
  by_contra hcon
  have : y +ᵥ ω ∈ N := subset_toMeasurable _ _ hcon
  rw [Pi.zero_apply, indicator_of_mem this] at hy
  exact one_ne_zero hy

end Levels

theorem scaled_eq {d : ℕ} (hd : 0 < d) {Ω : Type*} [AddAction (EuclideanSpace ℝ (Fin d)) Ω]
    (f : Ω → ℝ) (ω : Ω) {R : ℝ} (hR : 0 < R) :
    OMA.S_mo_99180_c2.scaledNorm d f ω R = OMA.S_mo_99180_c2.ballConst d * ((d : ℝ≥0∞) * ∫⁻ t in Ici (0 : ℝ),
      frac (volume : Measure (EuclideanSpace ℝ (Fin d))) f R ω t ^ (1 / (d : ℝ))) := by
  set p : ℝ := 1 / (d : ℝ) with hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := by positivity
  set b := volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) with hb
  have hb0 : b ≠ 0 := (measure_ball_pos volume _ hR).ne'
  have hbt : b ≠ ∞ := measure_ball_lt_top.ne
  have e1 : ∀ t : ℝ, (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R))
      {y | t ≤ |f (y +ᵥ ω)|} ^ p = b ^ p *
        frac (volume : Measure (EuclideanSpace ℝ (Fin d))) f R ω t ^ p := by
    intro t
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, frac, ← mul_assoc, ENNReal.mul_inv_cancel hb0 hbt,
      one_mul]
  have e2 : b ^ p = ENNReal.ofReal R * OMA.S_mo_99180_c2.ballConst d := by
    rw [hb, Measure.addHaar_ball_of_pos volume _ hR, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      finrank_euclideanSpace_fin, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hR.le, hp, mul_one_div_cancel hd'.ne', Real.rpow_one]
    rfl
  have hbp : b ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hbt
  unfold OMA.S_mo_99180_c2.scaledNorm OMA.S_mo_99180_c2.lorentzNorm
  simp only [← hp, e1]
  rw [lintegral_const_mul' _ _ hbp, e2]
  have h1 : ENNReal.ofReal R⁻¹ * ENNReal.ofReal R = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal R⁻¹ * ENNReal.ofReal R * (OMA.S_mo_99180_c2.ballConst d * ((d : ℝ≥0∞) *
        ∫⁻ t in Ici (0 : ℝ), frac (volume : Measure (EuclideanSpace ℝ (Fin d))) f R ω t ^ p)) := by
        ring
    _ = _ := by rw [h1, one_mul]

theorem ballConst_ne_top (d : ℕ) : OMA.S_mo_99180_c2.ballConst d ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne

theorem norm_one {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    OMA.S_mo_99180_c2.lorentzNorm d μ (fun _ : Ω => (1 : ℝ)) = d := by
  have hp0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have h : ∀ t : ℝ, μ {_x : Ω | t ≤ |(1 : ℝ)|} ^ (1 / (d : ℝ)) =
      (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro t
    by_cases ht : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Iic (1 : ℝ) from ht)]
      simp [ht]
    · rw [indicator_of_notMem (show t ∉ Iic (1 : ℝ) from ht)]
      simp only [abs_one, ht]
      simp [hd]
  unfold OMA.S_mo_99180_c2.lorentzNorm
  simp only [h]
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    inter_comm, Ici_inter_Iic]
  simp

end LorentzErg

theorem OMA.solution : type_of% @OMA.S_mo_99180_c2.main := by
  intro d hd Ω _ μ _ _ hm hp he
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hp1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd']; exact_mod_cast hd
  have conv : ∀ f : Ω → ℝ, AEMeasurable f μ →
      ∀ᵐ ω ∂μ, Tendsto (OMA.S_mo_99180_c2.scaledNorm d f ω) atTop
        (nhds (OMA.S_mo_99180_c2.ballConst d * OMA.S_mo_99180_c2.lorentzNorm d μ f)) := by
    intro f hf
    have hg := hf.measurable_mk
    have e1 : OMA.S_mo_99180_c2.lorentzNorm d μ f =
        OMA.S_mo_99180_c2.lorentzNorm d μ (hf.mk f) := by
      unfold OMA.S_mo_99180_c2.lorentzNorm
      congr 1
      refine lintegral_congr fun t => ?_
      congr 1
      refine measure_congr ?_
      filter_upwards [hf.ae_eq_mk] with ω hω
      change (t ≤ |f ω|) = (t ≤ |hf.mk f ω|)
      rw [hω]
    rw [e1]
    filter_upwards [LorentzErg.core volume hm hp he hg hp0 hp1,
      LorentzErg.ae_orbit volume hm hp hf.ae_eq_mk] with ω h1 h2
    have h3 := ENNReal.Tendsto.const_mul (a := OMA.S_mo_99180_c2.ballConst d)
      (ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) h1 (.inr (ENNReal.natCast_ne_top d)))
      (.inr (LorentzErg.ballConst_ne_top d))
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [LorentzErg.scaled_eq hd f ω hR]
    congr 2
    refine lintegral_congr fun t => ?_
    congr 1
    unfold LorentzErg.frac
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae h2] with y hy
    change (t ≤ |hf.mk f (y +ᵥ ω)|) = (t ≤ |f (y +ᵥ ω)|)
    rw [hy]
  refine ⟨conv, fun c hc => ?_⟩
  obtain ⟨ω, h1, h2⟩ := (hc.and (conv (fun _ => 1) aemeasurable_const)).exists
  have h3 := tendsto_nhds_unique h1 h2
  rw [LorentzErg.norm_one hd μ] at h3
  exact (ENNReal.mul_left_inj (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)).1 h3
