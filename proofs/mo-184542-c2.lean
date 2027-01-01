import OMAStatements.S_mo_184542_c2

open MeasureTheory Filter Matrix
open scoped ENNReal Topology
noncomputable section
namespace OMA.S_mo_184542_c2

variable {n : ℕ}

private def w (t : ℝ) (i : Side 2 n) : ℝ := if i.1 = 0 then t else 1

private def model (t : ℝ) (n : ℕ) : Hamiltonian 2 2 n :=
  ⟨1, fun k => -Real.log (w t k.1)⟩

private def prob (t : ℝ) (n : ℕ) (i : Side 2 n) : ℝ :=
  w t i / ((t+1)*n)

private lemma marginal (t : ℝ) (ht : 0 < t) (hn : 0 < n) :
    thermal (model t n) 1 = diagonal (fun i => (prob t n i : ℂ)) := by
  have hw (i : Side 2 n) : 0 < w t i := by unfold w; split <;> positivity
  have hz : (∑ k : Joint 2 2 n, w t k.1) = (t+1)*n*(2*n) := by
    simp [Fintype.sum_prod_type, w, Fin.sum_univ_two]
    ring
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htC : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (show t+1 ≠ 0 by positivity)
  ext i l
  simp only [thermal, of_apply, model, neg_mul, one_mul, neg_neg, Real.exp_log (hw _),
    hz, show (1 : Matrix.unitaryGroup (Joint 2 2 n) ℂ).val = 1 from rfl, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases h : i = l
  · subst l
    simp [prob]
    field_simp
  · simp [h, Ne.symm h]

private lemma ent (t : ℝ) (ht : 0 < t) (hn : 0 < n) :
    entropy (prob t n) = Real.log (t+1) + Real.log n - t/(t+1)*Real.log t := by
  have hp : (0 : ℝ) < n := by positivity
  have hu : 0 < t+1 := by positivity
  simp [entropy, Fintype.sum_prod_type, Fin.sum_univ_two, prob, w,
    Real.log_div ht.ne' (mul_pos hu hp).ne', Real.log_mul hu.ne' hp.ne',
    Real.log_mul (inv_ne_zero hp.ne') (inv_ne_zero hu.ne'), Real.log_inv]
  field_simp
  ring


private abbrev area (n : ℕ) : Measure (State 2 2 n) :=
  (volume : Measure (EuclideanSpace ℂ (Joint 2 2 n))).toSphere

private lemma bounds (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 3) (ψ : State 2 2 n) :
    1 ≤ Real.exp (-1 * energy (model t n) ψ) ∧
    Real.exp (-1 * energy (model t n) ψ) ≤ 3 := by
  have hs : (∑ k, ‖ψ.val k‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, show ‖ψ.val‖ = 1 by simpa [Metric.mem_sphere] using ψ.property, one_pow]
  have he : -1 * energy (model t n) ψ =
      ∑ k, Real.log (w t k.1) * ‖ψ.val k‖ ^ 2 := by
    simp [model, energy, neg_mul, Finset.sum_neg_distrib]
  rw [he]
  constructor
  · apply Real.one_le_exp
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (sq_nonneg _)
    apply Real.log_nonneg
    unfold w
    split <;> linarith
  · apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)).mp
    calc
      _ ≤ ∑ k, Real.log 3 * ‖ψ.val k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply Real.log_le_log
        · unfold w; split <;> linarith
        · unfold w; split <;> linarith
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

private lemma compareMass (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 3) (s : Set (State 2 2 n)) :
    (area n).real s ≤ (tilted (model t n) 1).real s ∧
    (tilted (model t n) 1).real s ≤ 3 * (area n).real s := by
  let μ := area n
  let ν := tilted (model t n) 1
  have lo : μ ≤ ν := by
    have h : μ.withDensity (fun _ => (1 : ℝ≥0∞)) ≤ ν :=
      withDensity_mono (Filter.Eventually.of_forall fun ψ => by
        simpa using ENNReal.ofReal_le_ofReal (bounds t ht ht' ψ).1)
    simpa [withDensity_const] using h
  have hi : ν ≤ (3 : ℝ≥0∞) • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun ψ => by
      simpa using ENNReal.ofReal_le_ofReal (bounds t ht ht' ψ).2)
  have hfin : ((3 : ℝ≥0∞) • μ) s ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    finiteness
  constructor
  · exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (hi s)) (lo s)
  · simpa [Measure.smul_apply, measureReal_def, ENNReal.toReal_mul, μ, ν] using
      ENNReal.toReal_mono hfin (hi s)

private def gap : ℝ := 3/4 * Real.log 3 - Real.log 2

private lemma gap_pos : 0 < gap := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^4)
    (by norm_num : (2:ℝ)^4 < 3^3)
  rw [Real.log_pow, Real.log_pow] at h
  unfold gap
  norm_num at h
  linarith

private lemma difference (hn : 0 < n) :
    entropy (prob 1 n) - entropy (prob 3 n) = gap := by
  rw [ent 1 (by norm_num) hn, ent 3 (by norm_num) hn, Real.log_one,
    show (3:ℝ)+1 = 2^2 by norm_num, Real.log_pow, show (1:ℝ)+1 = 2 by norm_num]
  unfold gap
  push_cast
  ring

private def bad (t δ : ℝ) (n : ℕ) : Set (State 2 2 n) :=
  {ψ | δ ≤ |entanglement ψ - entropy (prob t n)|}

private lemma small (t δ : ℝ) (ht : 1 ≤ t) (hu : t ≤ 3) (hn : 0 < n)
    (hd : 0 < δ) (hd' : δ < 1/8) (h : tail (model t n) 1 δ) :
    (area n).real (bad t δ n) < (area n).real Set.univ / 2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < (area n).real Set.univ := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  have hb := h 1 (prob t n) (by simpa using marginal t (by linarith) hn)
  calc
    _ ≤ _ := (compareMass t ht hu (bad t δ n)).1
    _ ≤ _ := hb
    _ ≤ δ * (3 * (area n).real Set.univ) :=
      mul_le_mul_of_nonneg_left (compareMass t ht hu Set.univ).2 hd.le
    _ < _ := by nlinarith

private lemma decay (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-(c * n)) < min (1/8) (gap/2) := by
  have h : Tendsto (fun n : ℕ => C * Real.exp (-(c * n))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
  exact h.eventually (gt_mem_nhds (lt_min (by norm_num) (half_pos gap_pos)))

end OMA.S_mo_184542_c2

open OMA.S_mo_184542_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184542_c2.main) := by
  intro h
  specialize h 2 2 (by decide) (by decide) 1 (by norm_num)
  obtain ⟨C, c, hC, hc, h₁⟩ := h (model 1)
  obtain ⟨D, d, hD, hd, h₃⟩ := h (model 3)
  obtain ⟨n, hn, ha, hb, hu, hv⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (h₁.and (h₃.and
      ((decay C c hc).and (decay D d hd))))).exists
  let u := C * Real.exp (-(c * n))
  let v := D * Real.exp (-(d * n))
  have su := small 1 u (by norm_num) (by norm_num) hn (by unfold u; positivity)
    (lt_min_iff.mp hu).1 ha
  have sv := small 3 v (by norm_num) (by norm_num) hn (by unfold v; positivity)
    (lt_min_iff.mp hv).1 hb
  have cover : Set.univ ⊆ bad 1 u n ∪ bad 3 v n := by
    intro ψ _
    change u ≤ |entanglement ψ - entropy (prob 1 n)| ∨
      v ≤ |entanglement ψ - entropy (prob 3 n)|
    by_contra! hbad
    have hu' : u < gap/2 := (lt_min_iff.mp hu).2
    have hv' : v < gap/2 := (lt_min_iff.mp hv).2
    linarith [(abs_lt.mp hbad.1).1, (abs_lt.mp hbad.2).2, difference hn]
  have hm := (measureReal_mono (μ := area n) cover).trans (measureReal_union_le _ _)
  linarith
