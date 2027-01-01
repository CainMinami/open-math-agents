import OMAStatements.S_mo_129506_c2
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_129506_c2
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_129506_c2.main := by
  intro Ω m P hP W U hW hU hind hu α a T hα ha hsmall hT
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (inv_pos.mpr hα)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have ht : 0 < T := zero_lt_one.trans hT
  let g := fun x : ℝ => Real.log x / x ^ α
  have geq (x : ℝ) (hx : a ≤ x) : g x = x ^ (-α) * Real.log x := by
    rw [Real.rpow_neg (ha0.le.trans hx), mul_comm, ← div_eq_mul_inv]
  have ga : g a < 1 := (geq a le_rfl).trans_lt hsmall
  have anti : AntitoneOn g (Ici a) :=
    (Real.log_div_self_rpow_antitoneOn hα).mono (Ici_subset_Ici.mpr ha)
  -- Inverse tail with the residual mass placed at d.
  let S := fun (d : ℝ) (u : Ioi (0 : ℝ)) => {z : ℝ | z = d ∨ a ≤ z ∧ u.val < g z}
  let q := fun d u => sSup (S d u)
  have ne (d u) : (S d u).Nonempty := ⟨d, Or.inl rfl⟩
  have bd (d u) : BddAbove (S d u) := by
    have lim : Tendsto g atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    obtain ⟨B,hB⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds u.property))
    refine ⟨max d B, ?_⟩
    rintro z (rfl | ⟨_,hz⟩)
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_of_not_ge fun h => (hB z h).not_ge hz.le)
  have mq (d : ℝ) : Measurable (q d) := by
    apply Antitone.measurable
    intro u v huv
    apply csSup_le_csSup (bd d u) (ne d v)
    rintro z (hz | ⟨hz,hv⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hz, lt_of_le_of_lt huv hv⟩
  have tail (d : ℝ) (hd : d ≤ a) (x : ℝ) (hx : a ≤ x) :
      P.real {ω | x < q d (U ω)} = x ^ (-α) * Real.log x := by
    have xp := ha0.trans_le hx
    have eq : {ω | x < q d (U ω)} = {ω | (U ω).val < g x} := by
      ext ω
      change x < sSup (S d (U ω)) ↔ _
      rw [lt_csSup_iff (bd _ _) (ne _ _)]
      constructor
      · rintro ⟨z, rfl | ⟨hz,hu'⟩, h⟩
        · exact False.elim ((hd.trans hx).not_gt h)
        · exact hu'.trans_le (anti hx hz h.le)
      · intro h
        have hc : ContinuousAt g x :=
          (Real.continuousAt_log xp.ne').div (continuousAt_id.rpow_const (Or.inl xp.ne'))
            (Real.rpow_pos_of_pos xp α).ne'
        have ev : ∀ᶠ z in 𝓝[>] x, (U ω).val < g z :=
          (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
        obtain ⟨z,hz,hxz⟩ := (ev.and self_mem_nhdsWithin).exists
        exact ⟨z, Or.inr ⟨hx.trans (le_of_lt hxz), hz⟩, hxz⟩
    rw [eq, ← geq x hx]
    exact hu _ ⟨div_nonneg (Real.log_nonneg (ha1.le.trans hx))
      (Real.rpow_pos_of_pos xp α).le, (anti (mem_Ici.mpr le_rfl) hx hx).trans ga.le⟩
  let X := fun (d : ℝ) (_ : ℝ) (ω : Ω) => q d (U ω)
  have sol (d : ℝ) : Diffusion P W 0 0 (X d) := by
    refine ⟨hW, (mq d).comp hU, hind.comp (mq d) measurable_id, ?_⟩
    intro t _ ω
    simp [X]
  refine ⟨0, 0, id, X 0, X a, continuous_id, sol 0, sol a,
    fun _ _ x hx => ⟨tail 0 ha0.le x hx, tail a le_rfl x hx⟩, ?_⟩
  rintro x ⟨hax,hx⟩
  have calcTail (d : ℝ) : integralTail P id (X d) T x =
      P.real {ω | x < T * q d (U ω)} := by
    simp [integralTail, X, intervalIntegral.integral_const, smul_eq_mul]
  have low : {ω | x < T * q 0 (U ω)} = {ω | (U ω).val < g a} := by
    ext ω
    change x < T * sSup (S 0 (U ω)) ↔ _
    rw [← div_lt_iff₀' ht, lt_csSup_iff (bd _ _) (ne _ _)]
    constructor
    · rintro ⟨z, hz | ⟨hz,hu'⟩, h⟩
      · exact False.elim ((div_pos (ha0.trans_le hax) ht).not_ge (h.le.trans_eq hz))
      · exact hu'.trans_le (anti (mem_Ici.mpr le_rfl) hz hz)
    · exact fun h => ⟨a, Or.inr ⟨le_rfl,h⟩, (div_lt_iff₀' ht).mpr hx⟩
  have high : {ω | x < T * q a (U ω)} = univ := by
    apply eq_univ_of_forall
    intro ω
    exact hx.trans_le (mul_le_mul_of_nonneg_left
      (le_csSup (bd a (U ω)) (show a ∈ S a (U ω) from Or.inl rfl)) ht.le)
  rw [calcTail, calcTail, low, high, probReal_univ,
    hu _ ⟨div_nonneg (Real.log_nonneg ha1.le) (Real.rpow_pos_of_pos ha0 α).le, ga.le⟩]
  exact ga
