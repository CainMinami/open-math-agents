import OMAStatements.S_arxiv_1801_03351_c2
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1801_03351_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03351_c2.main := by
  intro Ω _ P _ W M μ ρ σ T hM hσ hT hW hlaw
  have hE : ∀ ω, Continuous (fun t => M * Real.exp ((μ - σ ^ 2 / 2) * t + σ * W ω t)) := by
    intro ω; have := hW ω; fun_prop
  have key : ∀ ω, ¬ ContinuousOn (akConj W M μ ρ σ T ω) (Set.Icc 0 T) ↔
      thr μ ρ σ T < W ω T ∧ W ω T ≤ thr μ ρ σ T + σ * T := by
    intro ω
    set c := thr μ ρ σ T
    set x := W ω T
    constructor
    · intro hnc
      by_contra hno
      apply hnc
      rcases le_or_gt x c with h1 | h1
      · refine (continuousOn_const (c := (0:ℝ))).congr ?_
        intro t ht
        have : ¬ (x - σ * t > c) := by
          have := mul_nonneg hσ.le ht.1; intro h; linarith
        simp [akConj, c, x, this]
      · have h2 : c + σ * T < x := by
          by_contra h3; exact hno ⟨h1, not_lt.mp h3⟩
        refine (hE ω).continuousOn.congr ?_
        intro t ht
        have : x - σ * t > c := by
          have := mul_le_mul_of_nonneg_left ht.2 hσ.le; linarith
        simp [akConj, c, x, this]
    · rintro ⟨h1, h2⟩ hc
      set ts := (x - c) / σ with hts
      have hts0 : 0 < ts := div_pos (by linarith) hσ
      have htsT : ts ≤ T := by
        rw [hts, div_le_iff₀ hσ]; linarith
      have hσts : σ * ts = x - c := by rw [hts]; field_simp
      let h : ℝ → ℝ := fun t => akConj W M μ ρ σ T ω t /
        (M * Real.exp ((μ - σ ^ 2 / 2) * t + σ * W ω t))
      have hEpos : ∀ t, 0 < M * Real.exp ((μ - σ ^ 2 / 2) * t + σ * W ω t) :=
        fun t => mul_pos hM (Real.exp_pos _)
      have hh : ContinuousOn h (Set.Icc 0 T) :=
        hc.div (hE ω).continuousOn (fun t _ => (hEpos t).ne')
      have hval : ∀ t, h t = if x - σ * t > c then M / M else 0 := by
        intro t
        simp only [h, akConj]
        split_ifs with hh
        · rw [div_self (hEpos t).ne', div_self hM.ne']
        · simp
      have h0 : h 0 = M / M := by rw [hval]; simp [h1]
      have hs : h ts = 0 := by rw [hval]; simp [hσts]
      have hsub := isPreconnected_Icc.intermediate_value (a := ts) (b := (0:ℝ))
        ⟨hts0.le, htsT⟩ ⟨le_refl 0, hT.le⟩ hh
      rw [hs, h0, div_self hM.ne'] at hsub
      obtain ⟨t, -, ht⟩ := hsub (show (1/2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)
      rw [hval, div_self hM.ne'] at ht
      split_ifs at ht <;> norm_num at ht
  refine ⟨?_, key, ?_⟩
  · intro ω
    unfold rvSol
    split_ifs
    · exact (hE ω).continuousOn
    · exact continuousOn_const
  · have hset : {ω | ¬ ContinuousOn (akConj W M μ ρ σ T ω) (Set.Icc 0 T)} =
        (fun ω => W ω T) ⁻¹' Set.Ioc (thr μ ρ σ T) (thr μ ρ σ T + σ * T) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc]; exact key ω
    have hae : AEMeasurable (fun ω => W ω T) P := by
      by_contra hn
      have h0 := Measure.map_of_not_aemeasurable hn (μ := P)
      rw [h0] at hlaw
      have := congrArg (fun m : Measure ℝ => m Set.univ) hlaw
      simp at this
    rw [hset, ← Measure.map_apply_of_aemeasurable hae measurableSet_Ioc, hlaw]
    have hv : (T.toNNReal) ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
    have hac := gaussianReal_absolutelyContinuous' (0:ℝ) hv
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have := hac h0
    rw [Real.volume_Ioc] at this
    have hp : 0 < thr μ ρ σ T + σ * T - thr μ ρ σ T := by nlinarith
    exact (ENNReal.ofReal_pos.mpr hp).ne' this
