import OMAStatements.S_mo_513908_c2

open MeasureTheory Function Filter
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_513908_c2.main := by
  intro H _ _ _ _ T _ E
  have mass (x : H) : (E.μ x).real Set.univ = ‖x‖ ^ 2 := by
    rw [Measure.real, E.mass x _ MeasurableSet.univ, E.total, ENNReal.toReal_ofReal (by positivity)]
  have band (a r : ℝ) (hr : 0 ≤ r) (s : Set ℝ) (hs : MeasurableSet s)
      (hb : ∀ t ∈ s, |t - a| ≤ r) (x : H) :
      ‖T (E.P s x) - a • E.P s x‖ ≤ r * ‖E.P s x‖ := by
    have restr : E.μ (E.P s x) = (E.μ x).restrict s := by
      ext t ht
      rw [Measure.restrict_apply ht, E.mass _ _ ht, E.mul t s ht hs,
        E.mass _ _ (ht.inter hs)]
    let y := E.P s x
    have : IsFiniteMeasure (E.μ y) := ⟨by
      rw [E.mass _ _ MeasurableSet.univ]
      exact ENNReal.ofReal_lt_top⟩
    have mem : ∀ᵐ t ∂E.μ y, t ∈ s := by
      change ∀ᵐ t ∂E.μ (E.P s x), t ∈ s
      rw [restr]
      exact ae_restrict_mem hs
    have bound : ‖T y - a • y‖ ^ 2 ≤ (r * ‖y‖)^2 := by
      rw [(E.moment y a).2]
      calc
        _ ≤ ∫ _t, r^2 ∂E.μ y := by
          apply integral_mono_ae (E.moment y a).1 (integrable_const _)
          filter_upwards [mem] with t ht
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb t ht) 2
        _ = _ := by rw [integral_const, mass, smul_eq_mul, mul_pow, mul_comm]
    exact le_of_sq_le_sq bound (by positivity)
  refine ⟨?_, band, ?_⟩
  · intro s hs hd hc
    constructor
    · intro x
      simpa only [hc, E.total] using E.add s hs hd x
    · intro i j hij x y
      have zero : E.P ∅ y = 0 := by
        have h := E.mass y ∅ MeasurableSet.empty
        rw [measure_empty, eq_comm, ENNReal.ofReal_eq_zero] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
      rw [E.symm _ (hs i), E.mul _ _ (hs i) (hs j),
        Set.disjoint_iff_inter_eq_empty.mp (hd hij), zero, inner_zero_right]
  · intro a x
    have ha := measurableSet_singleton a
    constructor
    · intro hx
      have hz := (E.moment x a).2.symm
      rw [hx, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
      have ae0 := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (t - a))
        (E.moment x a).1).mp hz
      have he : ({a} : Set ℝ) =ᵐ[E.μ x] Set.univ := by
        filter_upwards [ae0] with t ht
        change (t - a)^2 = 0 at ht
        have et : t = a := sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
        exact propext ⟨fun _ => Set.mem_univ t, fun _ => Set.mem_singleton_iff.mpr et⟩
      have hn := mass x
      rw [Measure.real, ← measure_congr he, E.mass _ _ ha,
        ENNReal.toReal_ofReal (by positivity)] at hn
      have hi : ⟪E.P {a} x, x⟫_ℂ = ⟪E.P {a} x, E.P {a} x⟫_ℂ := by
        rw [E.symm _ ha x (E.P {a} x), E.mul _ _ ha ha, Set.inter_self, E.symm _ ha]
      have h : ‖E.P {a} x - x‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hi, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          RCLike.ofReal_re, hn]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
    · intro hx
      have h := band a 0 le_rfl {a} ha (by simp) x
      rw [hx, zero_mul] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
