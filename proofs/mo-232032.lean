import OMAStatements.S_mo_232032

/-!
# A binary counterexample to the ordering of JS and KL divergence

Keep the first coin at 1/3 and change the second from 2/3 to 91/30.
All three coins assign positive mass to both outcomes. The measure-theoretic
divergences reduce to binary logarithm formulas. Multiplying by a common
denominator converts each strict comparison to one between rational products.
-/

namespace N0

open MeasureTheory ProbabilityTheory InformationTheory OMA.S_mo_232032 unitInterval
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def Q0 (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

noncomputable def Q2 (p q : ℝ) : ℝ :=
  (Q0 p ((p + q) / 2) + Q0 q ((p + q) / 2)) / 2

/-- On an atom of positive mass the likelihood ratio is the ratio of masses. -/
lemma Q7 [MeasurableSingletonClass Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν) (x : Ω) (hx : 0 < ν.real {x}) :
    llr μ ν x = Real.log (μ.real {x} / ν.real {x}) := by
  have h := congrArg (fun m : Measure Ω => m {x}) (Measure.withDensity_rnDeriv_eq μ ν hac)
  change ν.withDensity (μ.rnDeriv ν) {x} = μ {x} at h
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton] at h
  unfold llr
  apply congrArg Real.log
  apply (eq_div_iff hx.ne').mpr
  simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h

lemma Q9 (x y : Ω) (p q : unitInterval)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) : Ber(x, y, p) ≪ Ber(x, y, q) := by
  classical
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  have hr := congrArg ENNReal.toReal hz
  change Ber(x,y,q).real s = _ at hr
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [hs,hx,hy] at hr ⊢
  · exact (hq₀.ne' (congrArg Subtype.val hr)).elim
  · linarith

lemma Q3 [MeasurableSingletonClass Ω] (x y : Ω) (hxy : x ≠ y) (p q : unitInterval)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) :
    (klDiv Ber(x, y, p) Ber(x, y, q)).toReal = Q0 p q ∧
      klDiv Ber(x, y, p) Ber(x, y, q) ≠ ⊤ := by
  have hac := Q9 x y p q hq₀ hq₁
  constructor
  · rw [toReal_klDiv_of_measure_eq hac (by simp), integral_bernoulliMeasure]
    rw [Q7 _ _ hac x (by simpa [hxy.symm] using hq₀),
      Q7 _ _ hac y (by simpa [hxy] using sub_pos.mpr hq₁)]
    simp [Q0, hxy, hxy.symm, smul_eq_mul]
  · exact klDiv_ne_top hac (integrable_bernoulliMeasure _ _ _ _)

lemma Q4 (x y : Ω) (p q m : unitInterval)
    (hm : (m : ℝ) = ((p : ℝ) + q) / 2) :
    mixture Ber(x, y, p) Ber(x, y, q) = Ber(x, y, m) := by
  have heads : (2 : ℝ≥0)⁻¹ * (toNNReal p + toNNReal q) = toNNReal m := by
    ext; push_cast; simp; linarith
  have tails : (2 : ℝ≥0)⁻¹ * (toNNReal (σ p) + toNNReal (σ q)) = toNNReal (σ m) := by
    ext; push_cast; simp; linarith
  simp only [mixture, bernoulliMeasure_def]
  rw [← heads, ← tails, ← smul_smul, ← smul_smul, ← smul_add]
  congr 1
  rw [add_smul, add_smul]
  abel

lemma Q8 [MeasurableSingletonClass Ω] (x y : Ω) (hxy : x ≠ y)
    (p q m : unitInterval) (hm : (m : ℝ) = ((p : ℝ) + q) / 2)
    (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1) :
    (jsDiv Ber(x, y, p) Ber(x, y, q)).toReal = Q2 p q ∧
      jsDiv Ber(x, y, p) Ber(x, y, q) ≠ ⊤ := by
  rw [jsDiv, Q4 x y p q m hm]
  obtain ⟨hp, hpfin⟩ := Q3 x y hxy p m hm₀ hm₁
  obtain ⟨hq, hqfin⟩ := Q3 x y hxy q m hm₀ hm₁
  constructor
  · rw [ENNReal.toReal_div, ENNReal.toReal_add hpfin hqfin, hp, hq, Q2, ← hm]
    norm_num
  · exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hpfin, hqfin⟩) (by norm_num)

lemma Q5 : Q0 (1 / 3) (2 / 3) < Q0 (1 / 3) (1 / 12) := by
  have cert : Real.log ((1 / 2 : ℝ) * 2 ^ 2) <
      Real.log ((4 : ℝ) * (8 / 11) ^ 2) := Real.log_lt_log (by positivity) (by norm_num)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at cert
  norm_num [Q0] at cert ⊢
  linarith only [cert]

lemma Q6 : Q2 (1 / 3) (1 / 12) < Q2 (1 / 3) (2 / 3) := by
  have cert :
      Real.log ((8 / 5 : ℝ) ^ 4 * (16 / 19) ^ 8 * (2 / 5) * (22 / 19) ^ 11) <
      Real.log ((2 / 3 : ℝ) ^ 8 * (4 / 3) ^ 16) :=
    Real.log_lt_log (by positivity) (by norm_num)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at cert
  norm_num [Q2, Q0] at cert ⊢
  linarith only [cert]

end N0

open N0 MeasureTheory ProbabilityTheory InformationTheory OMA.S_mo_232032
open scoped ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232032.main) := by
  intro h
  let : MeasurableSingletonClass (ULift.{_} Bool) := ⟨fun _ => trivial⟩
  let x : ULift.{_} Bool := ⟨true⟩
  let y : ULift.{_} Bool := ⟨false⟩
  have hxy : x ≠ y := by simp [x,y]
  let p : unitInterval := ⟨1 / 3, by norm_num [unitInterval]⟩
  let q : unitInterval := ⟨2 / 3, by norm_num [unitInterval]⟩
  let r : unitInterval := ⟨1 / 12, by norm_num [unitInterval]⟩
  let m : unitInterval := ⟨1 / 2, by norm_num [unitInterval]⟩
  let m' : unitInterval := ⟨5 / 24, by norm_num [unitInterval]⟩
  let P : ProbabilityMeasure _ := ⟨Ber(x, y, p), inferInstance⟩
  let B (a : unitInterval) : ProbabilityMeasure _ := ⟨Ber(x, y, a), inferInstance⟩
  refine (not_lt_of_gt ?_) (h _ P (B q) P (B r) ?_)
  · obtain ⟨hs, hsfin⟩ := Q3 x y hxy p q (by norm_num [q]) (by norm_num [q])
    obtain ⟨ht, htfin⟩ := Q3 x y hxy p r (by norm_num [r]) (by norm_num [r])
    exact (ENNReal.toReal_lt_toReal hsfin htfin).mp (by rw [hs, ht]; exact Q5)
  · obtain ⟨hs, hsfin⟩ := Q8 x y hxy p q m (by norm_num [p, q, m])
      (by norm_num [m]) (by norm_num [m])
    obtain ⟨ht, htfin⟩ := Q8 x y hxy p r m' (by norm_num [p, r, m'])
      (by norm_num [m']) (by norm_num [m'])
    exact (ENNReal.toReal_lt_toReal htfin hsfin).mp (by rw [ht, hs]; exact Q6)

