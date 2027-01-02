import OMAStatements.S_mo_366228_c2

section
open MeasureTheory OMA.S_mo_366228_c2
open scoped ENNReal NNReal

variable {l : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] (m : Race l Ω)

theorem meas : ∀ n s, Measurable (elapsed m true n s)
  | 0, _ => measurable_const
  | n+1, s => .ite (.const _) measurable_const
      (((m.measurable_clock s).ennreal_ofReal.div_const _).add (m.measurable_step s _ (meas n)))

theorem mean : ∀ n s, ∫⁻ ω, elapsed m true n s ω ∂m.μ = approxMean l n s
  | 0, _ => lintegral_zero
  | n+1, s => by
    have := m.prob
    have h := m.joint s 1 _ measurable_one (meas m n)
    simp [mean n] at h
    have u : ∫⁻ ω, ENNReal.ofReal (m.clock s ω) ∂m.μ = 1 := by
      rw [lintegral_eq_lintegral_meas_lt m.μ (.of_forall (m.positive s · |>.le))
          (m.measurable_clock s).aemeasurable,
        setLIntegral_congr_fun measurableSet_Ioi fun t h => m.exponential s t (le_of_lt h),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
          (.of_forall fun _ => Real.exp_nonneg _), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
    cases hs : s.diff s.pos <;> simp [elapsed, approxMean, hs, h, u, div_eq_mul_inv, add_mul,
      lintegral_add_right _ (m.measurable_step s _ (meas m n)),
      lintegral_mul_const _ (m.measurable_clock s).ennreal_ofReal]

theorem increasing : ∀ n s ω, elapsed m true n s ω ≤ elapsed m true (n+1) s ω
  | 0, _, _ => bot_le
  | n+1, s, ω => by
    simp only [elapsed]
    split
    exacts [le_rfl, add_le_add le_rfl (increasing n _ _)]

theorem before_hit : ∀ n k s ω, opposite m n s ω → elapsed m true k s ω ≤ elapsed m false n s ω
  | _, 0, _, _, _ => bot_le
  | 0, _+1, _, _, h => (if_pos h).trans_le bot_le
  | n+1, k+1, s, ω, h => by
    simp [elapsed]
    split
    exacts [bot_le, add_le_add le_rfl (before_hit n k _ _ h)]

theorem run : ∀ n s ω, (∀ j < n, ¬opposite m j s ω) → elapsed m true n s ω = elapsed m false n s ω
  | 0, _, _, _ => rfl
  | n+1, s, ω, h => by
    simp [elapsed, show ¬s.diff s.pos from h 0 n.succ_pos, run n _ _ fun j _ => h (j+1) (by omega)]

theorem encounter_eq (hne : Nonexplosive m) :
    firstEncounter m =ᵐ[m.μ] fun ω => ⨆ n, elapsed m true n initial ω := by
  filter_upwards [hne] with ω hω
  refine le_antisymm ?_ (iSup_le fun n => le_iInf₂ fun k => before_hit m k n initial ω)
  by_cases h : ∃ k, opposite m k initial ω
  · exact iInf₂_le_of_le _ (Nat.find_spec h)
      (le_iSup_of_le _ (run m _ _ _ fun _ => Nat.find_min h).ge)
  · simp [fun n => run m n initial ω fun j _ => not_exists.1 h j, hω]

theorem bounded {c : ℝ≥0∞} (hc : c * l = 1) : ∀ n s, approxMean l n s ≤ c
  | 0, _ => bot_le
  | n+1, s => by
    rw [approxMean]
    split_ifs
    · exact bot_le
    apply ENNReal.div_le_of_le_mul
    grw [weights, show approxMean l n (flipAt s s.pos) = 0 by cases n <;> simp_all [approxMean, flipAt],
      bounded hc n, bounded hc n, bounded hc n, bounded hc n,
      Finset.sum_le_sum fun x _ => bounded hc n (flipAt s x)]
    rw [show c + c + c + c = c * 4 by ring, ENNReal.mul_div_cancel_right (by simp) (by simp),
      rate, mul_add, mul_add, hc, Finset.sum_const]
    ring_nf
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_366228_c2.main := by
  intro l hl Ω inst m hne
  have he : ∫⁻ ω, firstEncounter m ω ∂m.μ = ⨆ n, approxMean l n initial := by
    simp only [lintegral_congr_ae (encounter_eq m hne),
      lintegral_iSup (meas m · initial) (monotone_nat_of_le_succ (increasing m · initial)), mean]
  have hb := iSup_le fun n =>
    bounded (c := 1 / l) (ENNReal.div_mul_cancel (by positivity) (by simp)) n initial
  exact ⟨he, hb, he.trans_lt (hb.trans_lt (ENNReal.div_lt_top (by simp) (by positivity)))⟩
end
