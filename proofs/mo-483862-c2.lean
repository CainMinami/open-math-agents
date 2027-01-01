import OMAStatements.S_mo_483862_c2

open scoped NNReal
open OMA.S_mo_483862_c2

private theorem rational (v : Valuation ℝ ℝ≥0)
    (h : ∀ q : ℚ, (q : ℝ) ∈ v.valuationSubring) : TrivialOnQ v := by
  intro q hq
  have hi := h q⁻¹
  rw [Valuation.mem_valuationSubring_iff, Rat.cast_inv, map_inv₀] at hi
  exact le_antisymm (h q) ((inv_le_one₀ (v.pos_iff.mpr (Rat.cast_ne_zero.mpr hq))).mp hi)

private theorem realize (A : ValuationSubring ℝ) (h : Admissible A) :
    ∃ v : Valuation ℝ ℝ≥0, v.valuationSubring = A := by
  classical
  by_cases ht : A = ⊤
  · exact ⟨1, (((1 : Valuation ℝ ℝ≥0).valuationSubring_eq_top_iff).mpr
      Valuation.not_isNontrivial_one).trans ht.symm⟩
  have : A.valuation.IsNontrivial := by
    by_contra hn
    exact ht (A.eq_top_iff.mpr hn)
  have : MulArchimedean A.ValueGroup := by
    constructor
    intro b d hd
    obtain ⟨x, rfl⟩ := A.valuation_surjective d
    obtain ⟨y, rfl⟩ := A.valuation_surjective b
    obtain ⟨n, a, ha⟩ := h.2 x (mt (A.valuation_le_one_iff x).mpr hd.not_ge) y
    exact ⟨n, by rw [← map_pow, A.valuation_le_iff]; exact ⟨a, ha⟩⟩
  have : MulArchimedean (MonoidWithZeroHom.ValueGroup₀ (.ofClass A.valuation)) :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  let : A.valuation.RankOne := A.valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    inferInstance |>.some
  refine ⟨A.valuation.restrict.map (Valuation.RankOne.hom A.valuation)
    (Valuation.RankOne.strictMono A.valuation).monotone, ?_⟩
  apply Eq.trans _ A.valuationSubring_valuation
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mp
  intro x y
  exact (Valuation.RankOne.strictMono A.valuation).le_iff_le.trans A.valuation.restrict_le_iff

private noncomputable def av (v : Valuation ℝ ℝ≥0) : AbsoluteValue ℝ ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' x := (v x).property
  eq_zero' x := by simp [v.zero_iff]
  add_le' x y := by
    have h := NNReal.coe_le_coe.mpr (v.map_add x y)
    rw [NNReal.coe_max] at h
    exact h.trans (max_le (le_add_of_nonneg_right (v y).property)
      (le_add_of_nonneg_left (v x).property))

theorem OMA.solution : type_of% @OMA.S_mo_483862_c2.main := by
  refine ⟨fun A => ⟨?_, ?_⟩, fun v w => ?_, ?_⟩
  · intro h
    obtain ⟨v, hv⟩ := realize A h
    exact ⟨v, rational v (hv.symm ▸ h.1), hv⟩
  · rintro ⟨v, hv, rfl⟩
    constructor
    · intro q
      rw [Valuation.mem_valuationSubring_iff]
      by_cases hq : q = 0
      · simp [hq]
      exact (hv q hq).le
    · intro x hx y
      have hx' : 1 < v x := lt_of_not_ge hx
      obtain ⟨n, hn⟩ := MulArchimedean.arch (v y) hx'
      refine ⟨n, (v.valuationSubring.valuation_le_iff y (x ^ n)).mp ?_⟩
      exact (v.isEquiv_valuation_valuationSubring y (x ^ n)).mp (by rwa [map_pow])
  · rw [← Valuation.isEquiv_iff_valuationSubring]
    have he : v.IsEquiv w ↔ (av v).IsEquiv (av w) := by
      constructor
      · intro h x y
        exact NNReal.coe_le_coe.trans ((h x y).trans NNReal.coe_le_coe.symm)
      · intro h x y
        exact NNReal.coe_le_coe.symm.trans ((h x y).trans NNReal.coe_le_coe)
    rw [he, AbsoluteValue.isEquiv_iff_exists_rpow_eq]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, congrFun h⟩,
      fun ⟨c, hc, h⟩ => ⟨c, hc, funext h⟩⟩
  · intro v hv c hc
    let f : ℝ≥0 →*₀ ℝ≥0 :=
      { NNReal.rpowMonoidHom c with map_zero' := NNReal.zero_rpow hc.ne' }
    have hf : StrictMono f := NNReal.strictMono_rpow_of_pos hc
    refine ⟨v.map f hf.monotone, ?_, ?_, fun x => (NNReal.coe_rpow (v x) c).symm⟩
    · intro q hq
      rw [Valuation.map_apply, hv q hq, map_one]
    · exact (Valuation.isEquiv_iff_valuationSubring _ _).mp (fun x y => hf.le_iff_le)
