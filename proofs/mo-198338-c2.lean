import OMAStatements.S_mo_198338_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_198338_c2

private theorem cancelSigns (m : ℕ) (μ : Measure ℝ) : rad m μ = 0 := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun σ i => !(σ i), fun σ i => !(σ i), by intro σ; funext i; simp,
      by intro σ; funext i; simp⟩
  have hz (z : Fin m → ℝ) :
      (∑ σ : Fin m → Bool, (m : ℝ)⁻¹ * ∑ i, (if σ i then (1 : ℝ) else -1) * z i) = 0 := by
    let f := fun σ : Fin m → Bool =>
      (m : ℝ)⁻¹ * ∑ i, (if σ i then (1 : ℝ) else -1) * z i
    have h : ∑ σ, f σ = -(∑ σ, f σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv e (by simp) ?_
      intro σ _
      dsimp [f, e]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h]
    change ∑ σ, f σ = 0
    linarith
  simp only [rad, hz, mul_zero, integral_zero]

theorem OMA.solution : type_of% @OMA.S_mo_198338_c2.main := by
  intro Ω _ P _ μ _ m hm Z hz hi _ a b hab hb S d
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ (i : Fin m) : MemLp (Z i) 2 P := by
    refine MemLp.of_bound (hz i).aestronglyMeasurable (|a| + |b|) ?_
    filter_upwards [hb i] with ω h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2, neg_le_abs a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have hA : MemLp (avg Z) 2 P :=
    (memLp_finsetSum Finset.univ (f := Z) (fun i _ => hZ i)).const_mul _
  have hS : MemLp S 2 P :=
    (hA.sub (memLp_const (∫ x, avg Z x ∂P))).abs
  have hd : 0 ≤ d := integral_nonneg fun _ => abs_nonneg _
  have hv : d ^ 2 ≤ Var[avg Z; P] := by
    have hn := variance_nonneg S P
    rw [variance_eq_sub hS, sub_nonneg] at hn
    rw [variance_eq_integral hA.aestronglyMeasurable.aemeasurable]
    simpa only [Pi.pow_apply, S, sq_abs, d] using hn
  have hu : Var[avg Z; P] ≤ (((b-a)/2) / Real.sqrt m)^2 := by
    have he : avg Z = fun ω => (m : ℝ)⁻¹ * (∑ i, Z i) ω := by
      ext ω
      simp [avg, Finset.sum_apply]
    rw [he, variance_const_mul, IndepFun.variance_sum (fun i _ => hZ i)
      (fun i _ j _ hij => hi.indepFun hij)]
    calc
      _ ≤ (m : ℝ)⁻¹ ^ 2 * ∑ _i : Fin m, ((b-a)/2)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          variance_le_sq_of_bounded (hb i) (hz i).aemeasurable) (sq_nonneg _)
      _ = _ := by
        simp only [div_pow, Real.sq_sqrt hp.le]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  refine ⟨cancelSigns m μ, fun ε hε => by simp [cancelSigns, hε.le], hd,
    le_of_sq_le_sq (hv.trans hu) (by positivity), ?_⟩
  intro ε hε
  refine ⟨⟨by rintro ⟨t, ht, rfl⟩; linarith, fun h => ⟨ε-d, by linarith, by ring⟩⟩, ?_⟩
  intro h
  unfold tail
  constructor
  · apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (by nlinarith : (ε-d)^2 ≤ ε^2) (by nlinarith)
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_mul
      (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, ← sub_le_iff_le_add,
      ← sub_div]
    ring_nf
