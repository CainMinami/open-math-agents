import OMAStatements.S_mo_262133_c2
open OMA.S_mo_262133_c2 MeasureTheory ProbabilityTheory Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_262133_c2.main := by
  intro Ω m P hp W h
  have H := h.toIsPreBrownianReal
  let X := fun t : ℝ => W t.toNNReal
  let Y := fun (t : ℝ) (u : Ω) => X t u + ∫ s in Ioc 0 t, Z W s u
  have y : ∀ u, Y 2 u = W 2 u + W 1 u := by
    intro u
    have e : (fun s => Z W s u) = (Ioi (1 : ℝ)).indicator (fun _ => W 1 u) := by
      ext s
      simp [Z, indicator]
    have a : Ioc (0 : ℝ) 2 ∩ Ioi 1 = Ioc 1 2 := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> first | tauto | constructor <;> linarith
    unfold Y X
    rw [e, setIntegral_indicator measurableSet_Ioi, a, setIntegral_const]
    norm_num [Measure.real, Real.volume_Ioc]
  have L := fun t => (H.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨contDiff_snd, contDiff_id.pow 2, fun _ => Z W, X, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t _
    refine ⟨?_, rfl⟩
    unfold Z
    by_cases ht : 1 < t
    · simpa [ht] using H.aemeasurable 1
    · simp [ht]
  · intro t _ u
    have f : ∀ s x, F P W s x = 0 := by
      intro s x
      by_cases hs : 1 < s <;> simp [F, b, Z, hs, H.integral_eval]
    simp [X, f]
  · norm_num [φ, X, sq]
    exact (L 2).integrable_mul (L 2)
  · simp only [φ, y, sq]
    exact ((L 2).add (L 1)).integrable_mul ((L 2).add (L 1))
  intro N hN
  constructor
  · intro t _ u
    have e : ∀ s x, empirical (fun _ => Z W) N s x u = Z W s u := by
      intro s x
      simp [empirical, b, nsmul_eq_mul, mul_div_cancel_left₀, hN.ne']
    simp only [e, Y, X]
  · have c (s t : ℝ≥0) : (∫ u, W s u * W t u ∂P) = ↑(min s t) := by
      simpa [covariance, H.integral_eval] using H.covariance_eval s t
    have e (u : Ω) : (W 2 u + W 1 u)^2 =
        W 2 u * W 2 u + W 2 u * W 1 u + W 2 u * W 1 u + W 1 u * W 1 u := by ring
    have A := (L 2).integrable_mul (L 2)
    have B := (L 2).integrable_mul (L 1)
    have C := (L 1).integrable_mul (L 1)
    simp only [φ, y, e, X, sq]
    erw [integral_add ((A.add B).add B) C, integral_add (A.add B) B, integral_add A B]
    norm_num [c, min_def]
