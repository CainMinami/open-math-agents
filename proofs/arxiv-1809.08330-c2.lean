import OMAStatements.S_arxiv_1809_08330_c2
import Mathlib

/-! Proof: replacing one null p-value by `0` gives a rejection number that is independent of that p-value and agrees with
the original one whenever the index is selected; the expectation then splits into a sum over the rejection number. -/

namespace BHProof
open MeasureTheory ProbabilityTheory OMA.S_arxiv_1809_08330_c2
open scoped NNReal

variable {n : ℕ}

lemma count_mono (p : Fin n → ℝ) {s t : ℝ} (h : s ≤ t) : count p s ≤ count p t := by
  classical
  unfold count
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans h

lemma count_le_count (p q : Fin n → ℝ) (s t : ℝ) (h : ∀ j, p j ≤ s → q j ≤ t) : count p s ≤ count q t := by
  unfold count
  exact Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, h j (Finset.mem_filter.1 hj).2⟩

lemma count_le (p : Fin n → ℝ) (t : ℝ) : count p t ≤ n := by
  classical
  unfold count
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma rej_le (α : ℝ) (p : Fin n → ℝ) : rejections α p ≤ n := by
  classical
  exact Nat.findGreatest_le n

lemma rej_spec (α : ℝ) (p : Fin n → ℝ) : rejections α p ≤ count p (α * rejections α p / n) := by
  classical
  exact Nat.findGreatest_spec (P := fun k => k ≤ count p (α * k / n)) (Nat.zero_le n) (Nat.zero_le _)

lemma le_rej (α : ℝ) (p : Fin n → ℝ) {k : ℕ} (hk : k ≤ count p (α * k / n)) : k ≤ rejections α p := by
  classical
  exact Nat.le_findGreatest (hk.trans (count_le _ _)) hk

lemma thr_mono {α : ℝ} (hα : 0 < α) {k l : ℕ} (h : k ≤ l) : α * k / n ≤ α * l / n := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  gcongr

lemma card_BH {α : ℝ} (hα : 0 < α) (p : Fin n → ℝ) : (BH α p).card = rejections α p := by
  classical
  have h1 : (BH α p).card = count p (α * rejections α p / n) := rfl
  rw [h1]
  refine le_antisymm (le_rej α p ?_) (rej_spec α p)
  exact count_mono p (thr_mono hα (rej_spec α p))

/-- the vector with the `i`-th entry set to zero -/
noncomputable def zeroAt (p : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := fun j => if j = i then 0 else p j

lemma loo {α : ℝ} (hα : 0 < α) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (i : Fin n) :
    1 ≤ rejections α (zeroAt p i) ∧ (p i ≤ α * rejections α p / n ↔ p i ≤ α * rejections α (zeroAt p i) / n) ∧
      (p i ≤ α * rejections α (zeroAt p i) / n → rejections α (zeroAt p i) = rejections α p) := by
  classical
  have hc : ∀ t, count p t ≤ count (zeroAt p i) t := by
    intro t
    refine count_le_count _ _ _ _ fun j hj => ?_
    unfold zeroAt
    split_ifs
    · exact (hp j).trans hj
    · exact hj
  have hle : rejections α p ≤ rejections α (zeroAt p i) := le_rej _ _ ((rej_spec α p).trans (hc _))
  have h1 : 1 ≤ rejections α (zeroAt p i) := by
    refine le_rej _ _ (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)
    rw [zeroAt, if_pos rfl]
    positivity
  have h2 : p i ≤ α * rejections α (zeroAt p i) / n → rejections α (zeroAt p i) = rejections α p := by
    intro h
    refine le_antisymm (le_rej _ _ ?_) hle
    refine (rej_spec α (zeroAt p i)).trans ?_
    refine count_le_count _ _ _ _ fun j hj => ?_
    unfold zeroAt at hj
    split_ifs at hj with h'
    · rw [h']; exact h
    · exact hj
  exact ⟨h1, ⟨fun h => h.trans (thr_mono hα hle), fun h => by rw [← h2 h]; exact h⟩, h2⟩

open Classical in
lemma fdp_eq {α : ℝ} (hα : 0 < α) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (H₀ : Finset (Fin n)) :
    FDP H₀ (BH α p) = ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 n,
      (1 / (k : ℝ)) * (if p i ≤ α * k / n ∧ rejections α (zeroAt p i) = k then 1 else 0) := by
  have h1 : ((BH α p ∩ H₀).card : ℝ) = ∑ i ∈ H₀, if p i ≤ α * rejections α p / n then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext i
    simp [BH, and_comm]
  rw [FDP, card_BH hα, h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h2, h3, h4⟩ := loo hα p hp i
  rw [Finset.sum_eq_single (rejections α (zeroAt p i))]
  · by_cases h : p i ≤ α * rejections α (zeroAt p i) / n
    · rw [if_pos (h3.2 h), if_pos ⟨h, rfl⟩, mul_one, ← h4 h, max_eq_left h2]
    · rw [if_neg (fun h' => h (h3.1 h')), if_neg (fun h' => h h'.1)]; simp
  · intro k _ hk
    rw [if_neg (fun h => hk h.2.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨h2, rej_le _ _⟩) h

lemma meas_rej {β : Type} [MeasurableSpace β] (α : ℝ) (f : β → Fin n → ℝ) (hf : ∀ j, Measurable fun b => f b j) :
    Measurable fun b => rejections α (f b) := by
  classical
  have hc : ∀ t, Measurable fun b => count (f b) t := by
    intro t
    simp only [count, Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_le (hf j) measurable_const)
      measurable_const measurable_const
  exact measurable_findGreatest fun k _ => measurableSet_le measurable_const (hc _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma indep {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hi : iIndepFun p P) (α : ℝ) (i : Fin n) (t : ℝ) (k : ℕ) :
    P.real {ω | p i ω ≤ t ∧ rejections α (zeroAt (fun j => p j ω) i) = k} =
      P.real {ω | p i ω ≤ t} * P.real {ω | rejections α (zeroAt (fun j => p j ω) i) = k} := by
  classical
  let S : Finset (Fin n) := {i}
  let T : Finset (Fin n) := Finset.univ.erase i
  have hST : Disjoint S T := by simp [S, T]
  have h := hi.indepFun_finset S T hST hm
  let g : (T → ℝ) → ℕ := fun w => rejections α (fun j => if h : j ∈ T then w ⟨j, h⟩ else 0)
  have hg : Measurable g := by
    refine meas_rej α _ fun j => ?_
    by_cases hj : j ∈ T
    · simp only [hj, dif_pos]; exact measurable_pi_apply _
    · simp only [hj, dif_neg, not_false_iff]; exact measurable_const
  have hiS : i ∈ S := Finset.mem_singleton_self i
  have hφ : Measurable (fun w : S → ℝ => w ⟨i, hiS⟩) := measurable_pi_apply (⟨i, hiS⟩ : S)
  have h2 := h.comp hφ hg
  have h3 : ∀ ω, rejections α (zeroAt (fun j => p j ω) i) = g (fun j : T => p j ω) := by
    intro ω
    simp only [g]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [zeroAt, T, hj]
  have h4 := h2.measure_inter_preimage_eq_mul (Set.Iic t) {k} measurableSet_Iic (measurableSet_singleton k)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  congr 1
  simp only [h3]
  exact h4

lemma fdr_formula {α : ℝ} (hα : 0 < α) {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hi : iIndepFun p P)
    (hp : ∀ i ω, 0 ≤ p i ω) (H₀ : Finset (Fin n)) :
    ∫ ω, FDP H₀ (BH α fun i => p i ω) ∂P = ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 n,
      (1 / (k : ℝ)) * (P.real {ω | p i ω ≤ α * k / n} *
        P.real {ω | rejections α (zeroAt (fun j => p j ω) i) = k}) := by
  classical
  have hmr : ∀ i, Measurable fun ω => rejections α (zeroAt (fun j => p j ω) i) := by
    intro i
    refine meas_rej α _ fun j => ?_
    by_cases hj : j = i <;> simp only [zeroAt, hj, if_true, if_false]
    · exact measurable_const
    · exact hm j
  have hms : ∀ i (k : ℕ), MeasurableSet {ω | p i ω ≤ α * k / n ∧ rejections α (zeroAt (fun j => p j ω) i) = k} :=
    fun i k => (measurableSet_le (hm i) measurable_const).inter (hmr i (measurableSet_singleton k))
  have e : ∀ i (k : ℕ), (fun ω => if p i ω ≤ α * k / n ∧ rejections α (zeroAt (fun j => p j ω) i) = k then (1 : ℝ) else 0) =
      Set.indicator {ω | p i ω ≤ α * k / n ∧ rejections α (zeroAt (fun j => p j ω) i) = k} 1 := by
    intro i k; funext ω; simp [Set.indicator_apply]
  have hint : ∀ i (k : ℕ), Integrable (fun ω => (1 / (k : ℝ)) *
      (if p i ω ≤ α * k / n ∧ rejections α (zeroAt (fun j => p j ω) i) = k then (1 : ℝ) else 0)) P := by
    intro i k
    refine Integrable.const_mul ?_ _
    rw [e]
    exact (integrable_const (1 : ℝ)).indicator (hms i k)
  simp only [fun ω => fdp_eq hα (fun i => p i ω) (fun i => hp i ω) H₀]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hint i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, e, integral_indicator_one (hms i k), indep hm hi]

lemma total {α : ℝ} (hα : 0 < α) {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hp : ∀ i ω, 0 ≤ p i ω) (i : Fin n) :
    ∑ k ∈ Finset.Icc 1 n, P.real {ω | rejections α (zeroAt (fun j => p j ω) i) = k} = 1 := by
  classical
  have hmr : Measurable fun ω => rejections α (zeroAt (fun j => p j ω) i) := by
    refine meas_rej α _ fun j => ?_
    by_cases hj : j = i <;> simp only [zeroAt, hj, if_true, if_false]
    · exact measurable_const
    · exact hm j
  rw [← measureReal_biUnion_finset]
  · have : (⋃ k ∈ Finset.Icc 1 n, {ω | rejections α (zeroAt (fun j => p j ω) i) = k}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨_, Finset.mem_Icc.2 ⟨(loo hα (fun j => p j ω) (fun j => hp j ω) i).1, rej_le _ _⟩, rfl⟩
    rw [this]; simp
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact Eq.trans (Eq.symm h1) h2
  · exact fun k _ => hmr (measurableSet_singleton k)

lemma fdr_le {α : ℝ} (hα : 0 < α) {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hi : iIndepFun p P)
    (hp : ∀ i ω, 0 ≤ p i ω) (H₀ : Finset (Fin n))
    (h : ∀ i ∈ H₀, ∀ t, 0 < t → t ≤ α → P.real {ω | p i ω ≤ t} ≤ t) :
    ∫ ω, FDP H₀ (BH α fun i => p i ω) ∂P ≤ α * H₀.card / n := by
  rw [fdr_formula hα hm hi hp, mul_comm α, mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi0 => ?_
  have etot : α / n = ∑ k ∈ Finset.Icc 1 n, α / n * P.real {ω | rejections α (zeroAt (fun j => p j ω) i) = k} := by
    rw [← Finset.mul_sum, total hα hm hp i, mul_one]
  rw [etot]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk1.trans hk2
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk2
  have h1 := h i hi0 (α * k / n) (by positivity) (by rw [div_le_iff₀ hn0]; gcongr)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  calc (1 / (k : ℝ)) * _ ≤ (1 / (k : ℝ)) * (α * k / n) := by gcongr
    _ = α / n := by field_simp

lemma fdr_eq {α : ℝ} (hα : 0 < α) {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hi : iIndepFun p P)
    (hp : ∀ i ω, 0 ≤ p i ω) (H₀ : Finset (Fin n))
    (h : ∀ i ∈ H₀, ∀ t, 0 < t → t ≤ α → P.real {ω | p i ω ≤ t} = t) :
    ∫ ω, FDP H₀ (BH α fun i => p i ω) ∂P = α * H₀.card / n := by
  rw [fdr_formula hα hm hi hp, mul_comm α, mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun i hi0 => ?_
  have etot : α / n = ∑ k ∈ Finset.Icc 1 n, α / n * P.real {ω | rejections α (zeroAt (fun j => p j ω) i) = k} := by
    rw [← Finset.mul_sum, total hα hm hp i, mul_one]
  rw [etot]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk1.trans hk2
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk2
  rw [h i hi0 (α * k / n) (by positivity) (by rw [div_le_iff₀ hn0]; gcongr)]
  field_simp

/-! ### the normal tail -/


lemma cdf_cont : Continuous (cdf (gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf (gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf] at h
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_singleton] at h
  have h1 := ENNReal.ofReal_eq_zero.1 h.symm
  exact le_antisymm ((monotone_cdf (gaussianReal 0 1)).leftLim_le le_rfl) (by linarith)

lemma cdf_strict : StrictMono (cdf (gaussianReal 0 1)) := by
  intro a b hab
  have h := (cdf (gaussianReal 0 1)).measure_Ioc a b
  rw [measure_cdf] at h
  have h1 : (gaussianReal 0 1) (Set.Ioc a b) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [h] at h1
  have := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h1)
  linarith

lemma upper_meas : Measurable upperTail := (measurable_const.sub cdf_cont.measurable)
lemma upper_nonneg (x : ℝ) : 0 ≤ upperTail x := sub_nonneg.2 (cdf_le_one _ _)
lemma upper_anti : StrictAnti upperTail := fun _ _ h => sub_lt_sub_left (cdf_strict h) _

lemma upper_unif {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : (gaussianReal 0 1).real {x | upperTail x ≤ t} = t := by
  have hex : ∃ q, cdf (gaussianReal 0 1) q = 1 - t := by
    refine mem_range_of_exists_le_of_exists_ge cdf_cont ?_ ?_
    · exact ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds (show (0:ℝ) < 1 - t by linarith))).exists.imp fun _ h => h.le
    · exact ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (show 1 - t < (1:ℝ) by linarith))).exists.imp fun _ h => h.le
  obtain ⟨q, hq⟩ := hex
  have hq' : upperTail q = t := by rw [upperTail, hq]; ring
  have e : {x | upperTail x ≤ t} = Set.Ici q := by
    ext x
    rw [Set.mem_ofPred_eq, ← hq', upper_anti.le_iff_ge]; rfl
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [e, measureReal_congr Ioi_ae_eq_Ici.symm, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, hq]; ring

lemma upper_zero : upperTail 0 = 1 / 2 := by
  have h1 : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [← this]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real] at h1
  rw [upperTail]; linarith

lemma null_law {Y : Ω → ℝ} (hY : Measurable Y) {θ : ℝ} {σ : ℝ≥0} (hσ : 0 < σ) (h : P.map Y = gaussianReal θ (σ ^ 2))
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : P.real {ω | upperTail ((Y ω - θ) / σ) ≤ t} = t := by
  have hm : P.map (fun ω => (Y ω - θ) / σ) = (gaussianReal 0 1) := by
    have e : (fun ω => (Y ω - θ) / σ) = (fun x => x / (σ : ℝ)) ∘ (fun x => x - θ) ∘ Y := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) hY, h,
      gaussianReal_map_sub_const, gaussianReal_map_div_const, sub_self, zero_div]
    congr 1
    have : (σ ^ 2 : ℝ≥0) ≠ 0 := (pow_pos hσ 2).ne'
    rw [div_eq_one_iff_eq]
    · ext; simp
    · intro h; apply this; ext; simpa using congrArg NNReal.toReal h
  have h2 := upper_unif h0 h1
  rw [← hm, map_measureReal_apply (s := {x | upperTail x ≤ t}) (by fun_prop) (upper_meas measurableSet_Iic)] at h2
  exact h2

omit [IsProbabilityMeasure P] in
lemma pval_indep {Y : Fin n → Ω → ℝ} (hi : iIndepFun Y P) (u s : ℝ) :
    iIndepFun (fun i ω => pval u s (fun i => Y i ω) i) P :=
  hi.comp (fun _ x => upperTail ((x - u) / s)) fun _ => upper_meas.comp (by fun_prop)

lemma pval_meas {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (u s : ℝ) (i : Fin n) :
    Measurable (fun ω => pval u s (fun i => Y i ω) i) := upper_meas.comp (by have := hY i; fun_prop)

end BHProof

open BHProof OMA.S_arxiv_1809_08330_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330_c2.main := by
  intro n Ω _ P _ Y H₀ θ σ α hY hi hσ hnull hα hα1
  refine ⟨fdr_eq hα (pval_meas hY θ σ) (pval_indep hi θ σ) (fun _ _ => upper_nonneg _) H₀
    fun i hi0 t h0 h1 => null_law (hY i) hσ (hnull i hi0) h0 (h1.trans_lt hα1), ?_⟩
  intro hα2 u s hu hs
  refine fdr_le hα (pval_meas hY u s) (pval_indep hi u s) (fun _ _ => upper_nonneg _) H₀ fun i hi0 t h0 h1 => ?_
  refine le_trans (measureReal_mono fun ω hω => ?_) (null_law (hY i) hσ (hnull i hi0) h0 (h1.trans_lt hα1)).le
  have hσ' : (0 : ℝ) < σ := hσ
  have hω' : upperTail ((Y i ω - u) / s) ≤ t := hω
  have h2 : 0 ≤ (Y i ω - u) / s := by
    rw [← upper_anti.le_iff_ge, upper_zero]; linarith
  have h3 : 0 ≤ Y i ω - u := by
    have := mul_nonneg h2 (hσ'.le.trans hs)
    rwa [div_mul_cancel₀ _ (hσ'.trans_le hs).ne'] at this
  refine le_trans (upper_anti.antitone ?_) hω'
  exact div_le_div₀ (by linarith) (by linarith) hσ' hs
