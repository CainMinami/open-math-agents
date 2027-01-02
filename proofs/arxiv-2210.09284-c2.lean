import OMAStatements.S_arxiv_2210_09284_c2
import Mathlib

namespace GeoP
open MeasureTheory

theorem ae_part {E : Set ℝ} {a q r : ℝ} (hq : 0 < q)
    (h : ∑' n : ℕ, ENNReal.ofReal (q ^ n)⁻¹ * volume (Set.Ioc a (a + r * q ^ n) \ E) ≠ ⊤) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 r)), ∀ᶠ n : ℕ in Filter.atTop, a + t * q ^ n ∈ E := by
  let F : ℕ → Set ℝ := fun n => (fun t => t * q ^ n) ⁻¹' ((fun s => a + s) ⁻¹' (Set.Ioc a (a + r * q ^ n) \ E))
  have hF : ∀ n, volume (F n) = ENNReal.ofReal (q ^ n)⁻¹ * volume (Set.Ioc a (a + r * q ^ n) \ E) := by
    intro n
    have hpos : 0 < q ^ n := pow_pos hq n
    rw [Real.volume_preimage_mul_right hpos.ne', measure_preimage_add, abs_of_pos (inv_pos.2 hpos)]
  have h0 : volume.restrict (Set.Ioc 0 r) (Filter.limsup F Filter.atTop) = 0 := by
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) bot_le
    rw [measure_limsup_atTop_eq_zero (by simpa only [hF] using h)]
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 r)), t ∉ Filter.limsup F Filter.atTop :=
    compl_mem_ae_iff.2 h0
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at ht
  filter_upwards [ht] with n hn
  have hpos : 0 < q ^ n := pow_pos hq n
  by_contra hE
  refine hn ⟨⟨?_, ?_⟩, hE⟩
  · have := mul_pos ht'.1 hpos
    show a < a + t * q ^ n
    linarith
  · have := mul_le_mul_of_nonneg_right ht'.2 hpos.le
    show a + t * q ^ n ≤ a + r * q ^ n
    linarith

theorem all_part {E : Set ℝ} {a q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 r)), ∀ᶠ n : ℕ in Filter.atTop, a + t * q ^ n ∈ E) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, a + t * q ^ n ∈ E := by
  haveI : Filter.NeBot (ae (volume.restrict (Set.Ioc 0 r))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    simpa using hr
  obtain ⟨t, ht, ht'⟩ := (h.and (ae_restrict_mem measurableSet_Ioc)).exists
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  refine ⟨t * q ^ N, mul_pos ht'.1 (pow_pos hq N), fun n => ?_⟩
  have := hN (N + n) (by omega)
  rwa [pow_add, ← mul_assoc] at this

theorem finite_part {E : Set ℝ} (hE : MeasurableSet E) (h0 : 0 < volume E) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (N : ℕ) : ∃ a ∈ E, ∃ t : ℝ, 0 < t ∧ ∀ n < N, a + t * q ^ n ∈ E := by
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact h0
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  set ε : ENNReal := volume K / (N + 1) with hε
  have hN1 : (N + 1 : ENNReal) ≠ 0 := by simp
  have hN2 : (N + 1 : ENNReal) ≠ ⊤ := by simp
  have hε0 : ε ≠ 0 := by rw [hε, Ne, ENNReal.div_eq_zero_iff]; simp [hKpos.ne']
  have hεfin : ε ≠ ⊤ := ENNReal.div_ne_top hKfin hN1
  have hεK : N * ε + ε = volume K := by
    rw [← ENNReal.mul_div_cancel hN1 hN2 (b := volume K), ← hε]; ring
  obtain ⟨U, hKU, hU, hUK⟩ := K.exists_isOpen_lt_add hKfin hε0
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  let s : ℕ → ℝ := fun n => δ / 2 * q ^ n
  have hs : ∀ n, 0 < s n ∧ s n < δ := fun n => by
    have h1 : 0 < q ^ n := pow_pos hq n
    have h2 : q ^ n ≤ 1 := pow_le_one₀ hq.le hq1.le
    constructor
    · positivity
    · show δ / 2 * q ^ n < δ
      nlinarith
  have hbad : ∀ n, volume (K \ ((fun x => x + s n) ⁻¹' K)) ≤ ε := by
    intro n
    have hsub : (fun x => x + s n) ⁻¹' K ⊆ U := by
      intro x hx
      apply hδU
      rw [Metric.mem_thickening_iff]
      refine ⟨x + s n, hx, ?_⟩
      rw [Real.dist_eq, show x - (x + s n) = -s n by ring, abs_neg, abs_of_pos (hs n).1]
      exact (hs n).2
    have hm : volume ((fun x => x + s n) ⁻¹' K) = volume K := measure_preimage_add_right _ _ _
    calc volume (K \ ((fun x => x + s n) ⁻¹' K)) ≤ volume (U \ ((fun x => x + s n) ⁻¹' K)) :=
          measure_mono (Set.diff_subset_diff_left hKU)
      _ = volume U - volume K := by
          rw [measure_diff hsub ((measurable_add_const _) hK.measurableSet).nullMeasurableSet
            (by rw [hm]; exact hKfin), hm]
      _ ≤ ε := by rw [tsub_le_iff_left]; exact hUK.le
  obtain ⟨x, hxK, hx⟩ : ∃ x ∈ K, ∀ n < N, x + s n ∈ K := by
    by_contra hcon
    push Not at hcon
    have hcov : K ⊆ ⋃ n ∈ Finset.range N, K \ ((fun x => x + s n) ⁻¹' K) := by
      intro x hx
      obtain ⟨n, hn, hn'⟩ := hcon x hx
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn)) ⟨hx, hn'⟩
    have h1 : volume K ≤ N * ε :=
      calc volume K ≤ _ := measure_mono hcov
        _ ≤ ∑ n ∈ Finset.range N, volume (K \ ((fun x => x + s n) ⁻¹' K)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ n ∈ Finset.range N, ε := Finset.sum_le_sum fun n _ => hbad n
        _ = N * ε := by simp
    have h2 : N * ε < N * ε + ε :=
      ENNReal.lt_add_right (ENNReal.mul_ne_top (by simp) hεfin) hε0
    rw [hεK] at h2
    exact absurd h1 (not_le.2 h2)
  exact ⟨x, hKE hxK, δ / 2, by positivity, fun n hn => hKE (hx n hn)⟩

end GeoP

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09284_c2.main := by
  intro E hE
  refine ⟨fun a q r hq _ hr h => ?_, fun h0 q hq hq1 N => GeoP.finite_part hE h0 hq hq1 N⟩
  have h1 := GeoP.ae_part hq h
  exact ⟨h1, GeoP.all_part hq hr h1⟩
