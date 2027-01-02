import OMAStatements.S_mo_314439_c2

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace OMA.S_mo_314439_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

lemma unit_dist (p q : M) :
    distance (E := E) (fun _ => 1) p q = riemannianEDist 𝓘(ℝ, E) p q := by
  unfold distance
  simp only [speed, ENNReal.ofReal_one, one_mul, ← pathELength_eq_lintegral_mfderiv_Icc]
  refine le_antisymm (le_of_not_gt fun h => ?_) ?_
  · obtain ⟨γ, h0, h1, hc, hlt⟩ := exists_lt_of_riemannianEDist_lt h
    apply not_lt_of_ge _ hlt
    exact iInf₂_le γ ⟨h0, h1, hc⟩
  · exact le_iInf₂ fun γ h => riemannianEDist_le_pathELength h.2.2 h.1 h.2.1 zero_le_one

lemma dist_mono {w z : M → ℝ} (h : ∀ x, w x ≤ z x) (p q : M) :
    distance (E := E) w p q ≤ distance (E := E) z p q := by
  unfold distance
  exact iInf_mono fun γ => iInf_mono fun _ => lintegral_mono fun t =>
    by
      unfold speed
      gcongr
      exact h _

lemma const_dist {a : ℝ} (ha : 0 < a) (p q : M) :
    distance (E := E) (fun _ => a) p q = ENNReal.ofReal a * distance (E := E) (fun _ => 1) p q := by
  have hn := (ENNReal.ofReal_pos.mpr ha).ne'
  unfold distance
  simp only [speed, ENNReal.ofReal_one, one_mul,
    ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma exp_bound {w : M → ℝ} {p q : M} {v : TangentSpace 𝓘(ℝ, E) p}
    (h : ExpGraph (E := E) w p v q) :
    distance (E := E) w p q ≤ ENNReal.ofReal (w p) * ‖v‖ₑ := by
  obtain ⟨γ, h0, h1, hc, _, hs, _⟩ := h
  have hγ : CMDiff[Icc (0 : ℝ) 1] 1 γ := (hc.of_le (by simp)).contMDiffOn
  unfold distance
  refine (iInf₂_le γ ⟨h0, h1, hγ⟩).trans ?_
  rw [setLIntegral_congr_fun measurableSet_Icc hs]
  simp [Real.volume_Icc]

lemma const_exp {a : ℝ} (ha : 0 < a) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (q : M) :
    ExpGraph (E := E) (fun _ => a) p v q ↔ ExpGraph (E := E) (fun _ => 1) p v q := by
  have cancel (x y : ℝ≥0∞) : ENNReal.ofReal a * x = ENNReal.ofReal a * y ↔ x = y := by
    simp only [le_antisymm_iff, ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
  have swap (x y : ℝ≥0∞) : x * (ENNReal.ofReal a * y) = ENNReal.ofReal a * (x * y) :=
    mul_left_comm _ _ _
  simp only [ExpGraph, const_dist (E := E) ha, speed, ENNReal.ofReal_one, one_mul, swap, cancel]

end OMA.S_mo_314439_c2

open OMA.S_mo_314439_c2

theorem OMA.solution : type_of% @OMA.S_mo_314439_c2.main := by
  intro E _ _ _ M _ _ _ _ _ _ _ φ hφ hp w p
  have hw : Continuous w := hφ.continuous.sqrt
  have pos (x : M) : 0 < w x := Real.sqrt_pos.2 (hp x)
  have ne : (univ : Set M).Nonempty := ⟨p, mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn ne hw.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn ne hw.continuousOn
  have bounds (q : M) :
      ENNReal.ofReal (w a) * riemannianEDist 𝓘(ℝ, E) p q ≤ distance (E := E) w p q ∧
      distance (E := E) w p q ≤ ENNReal.ofReal (w b) * riemannianEDist 𝓘(ℝ, E) p q := by
    rw [← unit_dist, ← const_dist (pos a), ← const_dist (pos b)]
    exact ⟨dist_mono (fun x => ha (mem_univ x)) p q,
      dist_mono (fun x => hb (mem_univ x)) p q⟩
  refine ⟨w a, w b, pos a, pos b, bounds, ?_, ?_⟩
  · intro r _
    have scale (x : M) (d : ℝ≥0∞) :
        ENNReal.ofReal (w x) * d < ENNReal.ofReal r ↔ d < ENNReal.ofReal (r / w x) := by
      rw [← ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (pos x)).ne'
        ENNReal.ofReal_ne_top (b := d) (c := ENNReal.ofReal (r / w x)),
        ← ENNReal.ofReal_mul (pos x).le, mul_div_cancel₀ _ (pos x).ne']
    constructor
    · intro q hq
      exact (bounds q).2.trans_lt ((scale b _).mpr hq)
    · intro q hq
      exact (scale a _).mp ((bounds q).1.trans_lt hq)
  · intro v q
    refine ⟨fun h => (bounds q).1.trans (exp_bound h), ?_, ?_⟩
    · intro h
      have hv := exp_bound h
      rw [unit_dist, ENNReal.ofReal_one, one_mul] at hv
      exact (bounds q).2.trans (by gcongr)
    · intro h
      have he : w = fun _ => w p := funext fun x => congrArg Real.sqrt (h x)
      rw [he]
      exact const_exp (pos p) p v q
