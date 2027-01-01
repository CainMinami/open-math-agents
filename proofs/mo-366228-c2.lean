import OMAStatements.S_mo_366228_c2

open MeasureTheory OMA.S_mo_366228_c2
open scoped ENNReal NNReal
noncomputable section
namespace OMA.S_mo_366228_c2

variable {l : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] (m : Race l Ω)

private theorem unitMean (s : State) :
    (∫⁻ ω, ENNReal.ofReal (m.clock s ω) ∂m.μ) = 1 := by
  rw [lintegral_eq_lintegral_meas_lt m.μ
    (Filter.Eventually.of_forall fun ω => (m.positive s ω).le)
    (m.measurable_clock s).aemeasurable]
  calc
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact m.exponential s t (le_of_lt ht)
    _ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi]
      simp

private theorem meas (n : ℕ) (s : State) : Measurable (elapsed m true n s) := by
  induction n generalizing s with
  | zero => simp [elapsed, measurable_const]
  | succ n ih =>
    simp only [elapsed, Bool.true_and]
    split
    · exact measurable_const
    · exact ((m.measurable_clock s).ennreal_ofReal.div_const _).add
        (m.measurable_step s _ ih)

private theorem mean (n : ℕ) (s : State) :
    (∫⁻ ω, elapsed m true n s ω ∂m.μ) = approxMean l n s := by
  induction n generalizing s with
  | zero => simp [elapsed, approxMean]
  | succ n ih =>
    have := m.prob
    have h := m.joint s (fun _ => 1) (elapsed m true n) measurable_const (meas m n)
    simp only [one_mul, lintegral_const, measure_univ, ih] at h
    cases hs : s.diff s.pos
    · simp only [elapsed, approxMean, hs, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [lintegral_add_left ((m.measurable_clock s).ennreal_ofReal.div_const _), h]
      simp only [div_eq_mul_inv, add_mul]
      rw [lintegral_mul_const _ (m.measurable_clock s).ennreal_ofReal, unitMean]
    · simp [elapsed, approxMean, hs]

private theorem increasing (s : State) : Monotone (fun n => elapsed m true n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero => intro ω; exact bot_le
  | succ n ih =>
    intro ω
    simp only [elapsed]
    split
    · exact le_rfl
    · exact add_le_add le_rfl (ih _ _)

private theorem before_hit (n k : ℕ) (s : State) (ω : Ω)
    (h : opposite m n s ω = true) :
    elapsed m true k s ω ≤ elapsed m false n s ω := by
  induction n generalizing k s ω with
  | zero =>
    change s.diff s.pos = true at h
    cases k <;> simp [elapsed, h]
  | succ n ih =>
    cases k with
    | zero => exact bot_le
    | succ k =>
      cases hs : s.diff s.pos
      · simp only [elapsed, hs, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact add_le_add le_rfl (ih k _ _ h)
      · simp [elapsed, hs]

private theorem stopped_or_running (n : ℕ) (s : State) (ω : Ω) :
    elapsed m true n s ω = elapsed m false n s ω ∨
    ∃ k, opposite m k s ω = true ∧ elapsed m true n s ω = elapsed m false k s ω := by
  induction n generalizing s ω with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases hs : s.diff s.pos
    · rcases ih (m.nextState s ω) (m.rest s ω) with he | ⟨k, hk, he⟩
      · left
        simp [elapsed, hs, he]
      · right
        exact ⟨k+1, hk, by simp [elapsed, hs, he]⟩
    · exact Or.inr ⟨0, hs, by simp [elapsed, hs]⟩

private theorem encounter_eq (hne : Nonexplosive m) :
    firstEncounter m =ᵐ[m.μ] fun ω => ⨆ n, elapsed m true n initial ω := by
  filter_upwards [hne] with ω hω
  apply le_antisymm
  · by_cases hr : ∀ n, elapsed m true n initial ω = elapsed m false n initial ω
    · simp only [hr, hω, le_top]
    · push Not at hr
      obtain ⟨n, hn⟩ := hr
      obtain ⟨k, hk, he⟩ := (stopped_or_running m n initial ω).resolve_left hn
      apply le_trans _ (le_iSup (fun j => elapsed m true j initial ω) n)
      rw [he]
      exact iInf_le_of_le k (iInf_le _ hk)
  · exact iSup_le fun n => le_iInf fun k => le_iInf fun hk => before_hit m k n initial ω hk

private theorem killed (n : ℕ) (s : State) (h : s.diff s.pos = false) :
    approxMean l n (flipAt s s.pos) = 0 := by
  cases n <;> simp [approxMean, flipAt, h]

private theorem bounded (hl : 0 < l) (n : ℕ) (s : State) :
    approxMean l n s ≤ 1 / (l : ℝ≥0∞) := by
  let c := 1 / (l : ℝ≥0∞)
  have hl0 : (l : ℝ≥0∞) ≠ 0 := by positivity
  have hc : c * (l : ℝ≥0∞) = 1 :=
    ENNReal.div_mul_cancel hl0 ENNReal.coe_ne_top
  induction n generalizing s with
  | zero => exact bot_le
  | succ n ih =>
    cases hs : s.diff s.pos with
    | true => simp [approxMean, hs]
    | false =>
      simp only [approxMean, hs, Bool.false_eq_true, ↓reduceIte, weights, killed n s hs,
        mul_zero, add_zero]
      apply (ENNReal.div_le_iff (by unfold rate; positivity) (by unfold rate; finiteness)).2
      have hw : (c + c + c + c) / 4 = c := by
        rw [show c + c + c + c = c * 4 by ring,
          div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      calc
        _ ≤ 1 + ((c + c + c + c) / 4 +
            (l : ℝ≥0∞) * (∑ _x ∈ away s, c)) := by
          gcongr
          all_goals apply ih
        _ = c * rate l s := by
          rw [hw, Finset.sum_const, nsmul_eq_mul, rate, mul_add, hc]
          ring

end OMA.S_mo_366228_c2

theorem OMA.solution : type_of% @OMA.S_mo_366228_c2.main := by
  intro l hl Ω inst m hne
  have he : (∫⁻ ω, firstEncounter m ω ∂m.μ) = ⨆ n, approxMean l n initial := by
    rw [lintegral_congr_ae (encounter_eq m hne)]
    rw [lintegral_iSup (fun n => meas m n initial) (increasing m initial)]
    simp only [mean]
  have hb := iSup_le (fun n => bounded hl n initial)
  refine ⟨he, hb, ?_⟩
  rw [he]
  exact lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr (ENNReal.div_ne_top ENNReal.one_ne_top
    (by positivity)))
