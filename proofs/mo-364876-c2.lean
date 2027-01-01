import OMAStatements.S_mo_364876_c2

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
open OMA.S_mo_364876_c2

namespace WeakMeanExample

noncomputable def recip (u : I) : ℝ := 1 / (u : ℝ)

lemma meas : Measurable recip := by
  unfold recip
  fun_prop

lemma tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → I}
    (hU : HasLaw U volume P) (t : ℝ) (ht : 1 ≤ t) :
    P.real {ω | t ≤ recip (U ω)} = 1 / t := by
  have hp : 0 < t := by linarith
  let a : I := ⟨1 / t, by
    constructor
    · positivity
    · rw [div_le_iff₀ hp, one_mul]
      exact ht⟩
  have he : {u : I | t ≤ recip u} = Ioc 0 a := by
    ext u
    change t ≤ 1 / (u : ℝ) ↔ 0 < (u : ℝ) ∧ (u : ℝ) ≤ 1 / t
    rcases u.property.1.eq_or_lt with hu | hu
    · rw [← hu]
      simp [hp.not_ge]
    rw [le_div_iff₀ hu, le_div_iff₀ hp, mul_comm t, and_iff_right hu]
  rw [hU.measureReal_eq (p := fun u => t ≤ recip u) (measurableSet_le measurable_const meas),
    he, measureReal_def, unitInterval.volume_Ioc]
  change (ENNReal.ofReal (1 / t - 0)).toReal = _
  rw [sub_zero, ENNReal.toReal_ofReal (by positivity)]

lemma population {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (h : ∀ t : ℝ, 1 ≤ t → P.real {ω | t ≤ Y ω} = 1 / t) :
    IsLUB (tailValues P Y) 1 := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total 1 t with he | he
    · rw [h t he, mul_one_div, div_self ht.ne']
    · exact (mul_le_of_le_one_right ht.le measureReal_le_one).trans he
  · intro b hb
    exact hb (show (1 : ℝ) ∈ tailValues P Y from
      ⟨1, one_pos, by rw [h 1 le_rfl]; norm_num⟩)

lemma spike {Ω : Type} (X : ℕ → Ω → ℝ) (hx : ∀ i ω, 0 ≤ X i ω)
    (ω : Ω) (n : ℕ) (t : ℝ) (ht : 0 < t) (h : t ≤ X n ω) :
    t / (↑(n+1 : ℕ) : ℝ) ≤ weakSampleMean X ω (n+1) := by
  classical
  unfold weakSampleMean
  refine le_trans ?_ (le_csSup ?_ ⟨t, ht, rfl⟩)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_mul_of_one_le_right ht.le
    exact_mod_cast Finset.card_pos.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), h⟩⟩
  · refine ⟨(∑ i ∈ Finset.range (n+1), X i ω) / (↑(n+1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hx i ω))

lemma excursions {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hx : ∀ i ω, 0 ≤ X i ω)
    (hi : iIndepFun X P)
    (ht : ∀ i (t : ℝ), 1 ≤ t → P.real {ω | t ≤ X i ω} = 1 / t) (k : ℕ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, (k : ℝ) < weakSampleMean X ω n := by
  let b : ℝ := k + 1
  have hb : 1 ≤ b := by unfold b; simp
  have bp : 0 < b := by linarith
  let t (n : ℕ) : ℝ := b * (↑(n+1 : ℕ) : ℝ)
  let E (n : ℕ) := {ω | t n ≤ X n ω}
  have em : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le measurable_const (hm n)
  have ei : iIndepSet E P := by
    apply (iIndepSet_iff_meas_biInter em).2
    intro s
    apply (iIndepFun_iff _ _ _).1 hi s
    exact fun i _ => ⟨Ici (t i), measurableSet_Ici, rfl⟩
  have es : ∑' n, P (E n) = ∞ := by
    by_contra h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    refine ((ENNReal.summable_toReal h).mul_left b).congr ?_
    intro n
    change b * P.real {ω | t n ≤ X n ω} = 1 / (↑(n+1 : ℕ) : ℝ)
    rw [ht n _ (one_le_mul_of_one_le_of_one_le hb (by simp))]
    field_simp
  have ha : limsup E atTop ∈ ae P :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup em)).2
      (measure_limsup_eq_one em ei es)
  filter_upwards [ha] with ω hw
  have hf := mem_limsup_iff_frequently_mem.mp hw
  intro hbad
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbad
  obtain ⟨n, hn, hE⟩ := (hf.and_eventually (eventually_ge_atTop N)).exists
  have hl := spike X hx ω n (t n) (by unfold t; positivity) hn
  unfold t at hl
  rw [mul_div_cancel_right₀ _ (by positivity)] at hl
  exact hN (n+1) (by omega) (lt_of_lt_of_le (by unfold b; linarith) hl)

end WeakMeanExample

open WeakMeanExample

theorem OMA.solution : type_of% @OMA.S_mo_364876_c2.main := by
  obtain ⟨Ω, m, P, U, hm, hl, hi, hp⟩ := exists_iid ℕ (volume : Measure I)
  let X (i : ℕ) := recip ∘ U i
  have xm : ∀ i, Measurable (X i) := fun i => meas.comp (hm i)
  have xn : ∀ i ω, 0 ≤ X i ω := fun i ω => div_nonneg zero_le_one (U i ω).property.1
  have xi : iIndepFun X P := hi.comp (fun _ => recip) (fun _ => meas)
  refine ⟨Ω, m, P, X, hp, xm, xn, xi, fun i => ((hl i).identDistrib (hl 0)).comp meas,
    population (tail (hl 0)), ?_⟩
  have hall := ae_all_iff.2 (excursions X xm xn xi (fun i => tail (hl i)))
  filter_upwards [hall] with ω hw
  refine ⟨fun h => ?_, hw⟩
  obtain ⟨n, h₁, h₂⟩ := ((hw 2).and_eventually (h.eventually (gt_mem_nhds
    (show (1 : ℝ) < 2 by norm_num)))).exists
  norm_num at h₁
  exact (not_lt_of_ge h₁.le) h₂
