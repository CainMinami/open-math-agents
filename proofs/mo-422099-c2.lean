import OMAStatements.S_mo_422099_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_422099_c2
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_422099_c2.main := by
  intro ε δ _ _ Ω _ P _ X _ _ _ _ F hF hmono a t h q p r _ hh ht hp T _ hT
  classical
  let u (k : ℕ) := (k : ℝ) * h
  let A (k : ℕ) := {ω | F (u k) ω ≤ a ∧ a < F (u k + h) ω}
  let W (k : ℕ) := if 0 ≤ q then mass F (u k) (u k + h + t)
                    else mass F (u k + h) (u k + t)
  let f (k : ℕ) (ω : Ω) := W k ω ^ q
  let g (k : ℕ) := (A k).indicator (1 : Ω → ℝ≥0∞)
  have mF (x : ℝ) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have mA (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_le (mF _) measurable_const).inter (measurableSet_lt measurable_const (mF _))
  have mW (k : ℕ) : Measurable (W k) := by
    unfold W
    split <;> exact ((mF _).sub (mF _)).ennreal_ofReal
  have mf (k : ℕ) : Measurable (f k) := (mW k).pow_const q
  have mg (k : ℕ) : Measurable (g k) := measurable_one.indicator (mA k)

  refine le_trans (b := ∫⁻ ω, ∑' k, (f k * g k) ω ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hT] with ω hω
    obtain ⟨h0, he⟩ := hω
    let k := ⌊T ω / h⌋₊
    have hu : 0 ≤ u k := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hl : u k ≤ T ω := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg h0 hh.le))
    have hr : T ω < u k + h := by
      have H : T ω < ((k : ℝ) + 1) * h :=
        (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
      rwa [add_mul, one_mul] at H
    have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F x ω ≤ F y ω :=
      (hmono ω).monotoneOn hx (hx.trans hxy) hxy
    have ha : ω ∈ A k :=
      ⟨(mono hu hl).trans_eq he, he.symm.trans_lt (hmono ω h0 (h0.trans hr.le) hr)⟩
    refine le_trans ?_ (ENNReal.le_tsum (f := fun i => (f i * g i) ω) k)
    rw [Pi.mul_apply, show g k ω = 1 from Set.indicator_of_mem ha _, mul_one]
    dsimp only [f, W]
    split
    · next hq =>
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (sub_le_sub (mono (by linarith) (add_le_add_left hr.le t)) (mono hu hl))) hq
    · next hq =>
        rw [← neg_neg q, ENNReal.rpow_neg _ (-q), ENNReal.rpow_neg _ (-q), ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (sub_le_sub (mono (by linarith) (add_le_add_left hl t)) (mono h0 hr.le)))
          (neg_nonneg.mpr (le_of_not_ge hq))
  · rw [lintegral_tsum (f := fun k => f k * g k)
        (fun k => ((mf k).mul (mg k)).aemeasurable)]
    apply ENNReal.tsum_le_tsum
    intro k
    have hg : (∫⁻ ω, g k ω ^ r ∂P) = P (A k) := by
      refine Eq.trans ?_ (lintegral_indicator_one (mA k))
      apply lintegral_congr
      intro ω
      by_cases ha : ω ∈ A k <;>
        simp [g, ha, ENNReal.zero_rpow_of_pos hp.symm.pos]
    have bound := ENNReal.lintegral_mul_le_Lp_mul_Lq P hp
      (mf k).aemeasurable (mg k).aemeasurable
    rw [hg] at bound
    simp only [f, ← ENNReal.rpow_mul] at bound
    exact bound
