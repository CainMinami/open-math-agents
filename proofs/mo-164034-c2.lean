import OMAStatements.S_mo_164034_c2

open Filter Topology Real

private lemma slope_pos (a b : ℝ) (ha : a ≠ 0) :
    0 < (sigmoid (a + b) - sigmoid b) / a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (sigmoid_strictMono (by linarith))) h
  · exact div_pos (sub_pos.mpr (sigmoid_strictMono (by linarith))) h

private lemma realize (a d : ℝ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ b : ℝ,
      sigmoid (a + b) - sigmoid b = t * (d * a) := by
  by_cases ha : a = 0
  · exact Eventually.of_forall fun t => ⟨0, by simp [ha]⟩
  let f := fun b : ℝ => (sigmoid (a + b) - sigmoid b) / a / d
  have hp : 0 < f 0 := div_pos (slope_pos a 0 ha) hd
  have hc : Continuous sigmoid := by
    simp only [show sigmoid = fun x : ℝ => (1 + exp (-x))⁻¹ from funext sigmoid_def]
    exact (continuous_const.add (continuous_neg.rexp)).inv₀ (fun x => (add_pos one_pos (Real.exp_pos (-x))).ne')
  have cf : Continuous f :=
    ((hc.comp (continuous_const.add continuous_id)).sub hc).div_const a |>.div_const d
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun b : ℝ => a + b) atTop atTop :=
      tendsto_atTop.2 fun c => (eventually_ge_atTop (c - a)).mono fun b hb => by linarith
    simpa [f, Function.comp_def] using
      (((tendsto_sigmoid_atTop.comp h).sub tendsto_sigmoid_atTop).div_const a).div_const d
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds hp).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht0 ht1
  obtain ⟨r, hr, hr'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (show 0 < t from ht0)))).exists
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc' hr cf.continuousOn
    (show t ∈ Set.Icc (f r) (f 0) from ⟨le_of_lt hr', ht1.le⟩)
  refine ⟨b, ?_⟩
  dsimp [f] at hb
  rw [← mul_assoc]
  exact (div_eq_iff ha).mp ((div_eq_iff hd.ne').mp hb)

theorem OMA.solution : type_of% @OMA.S_mo_164034_c2.main := by
  intro n p _ A B
  constructor
  · intro hinj d hd x hx
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ∃ b : ℝ,
        sigmoid (A.mulVec x i + b) - sigmoid b = t * (d i * A.mulVec x i) :=
      eventually_all.mpr fun i => realize _ _ (hd i)
    obtain ⟨t, ht⟩ := h.exists
    choose b hb using ht
    apply hinj b
    dsimp
    rw [Matrix.mulVec_zero]
    simp only [Pi.zero_apply, zero_add]
    apply sub_eq_zero.mp
    rw [← Matrix.mulVec_sub, show (fun i => sigmoid (A.mulVec x i + b i)) -
        (fun i => sigmoid (b i)) = t • (fun i => d i * A.mulVec x i) from funext hb,
      Matrix.mulVec_smul, hx, smul_zero]
  · intro h b x y he
    have hs (a z : ℝ) : ∃ d : ℝ, 0 < d ∧
        d * a = sigmoid (a + z) - sigmoid z := by
      by_cases ha : a = 0
      · exact ⟨1, one_pos, by simp [ha]⟩
      exact ⟨_, slope_pos a z ha, div_mul_cancel₀ _ ha⟩
    choose d hd hd' using fun i => hs (A.mulVec (x - y) i) (A.mulVec y i + b i)
    apply sub_eq_zero.mp
    apply h d hd
    dsimp at he
    have e : (fun i => d i * A.mulVec (x - y) i) =
        (fun i => sigmoid (A.mulVec x i + b i)) -
        (fun i => sigmoid (A.mulVec y i + b i)) := by
      funext i
      rw [hd' i, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
      ring_nf
    rw [e, Matrix.mulVec_sub, he, sub_self]
