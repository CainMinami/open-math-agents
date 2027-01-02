import OMAStatements.S_arxiv_2610_35760_c2
import Mathlib

namespace TailSharp

open MeasureTheory Filter Topology OMA.S_arxiv_2610_35760_c2

lemma cover {ℓ L q a : ℝ} {n : ℕ} (hn : L * q ^ n ≤ ℓ) (hn0 : 0 < n) (ha : a ∈ Set.Icc ℓ L) :
    ∃ j ∈ Finset.range n, a ∈ Set.Icc (L * q ^ (j + 1)) (L * q ^ j) := by
  classical
  have hex : ∃ k, L * q ^ (k + 1) ≤ a := ⟨n - 1, by
    rw [Nat.sub_add_cancel hn0]; exact hn.trans ha.1⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have : Nat.find hex ≤ n - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel hn0]; exact hn.trans ha.1)
    simp only [Finset.mem_range]; omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; simpa using ha.2
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      exact (not_le.mp this).le

lemma upper {ℓ L h : ℝ} {n : ℕ} (hL : 0 < L) (h0 : 0 < h) (h1 : h < 1) (hn0 : 0 < n)
    (hn : L * (1 - h) ^ n ≤ ℓ) (σ : Measure ℝ) (hσ : σ (Set.Icc ℓ L)ᶜ = 0) :
    tailIntegral L h σ ≤ n := by
  set C : ℕ → Set ℝ := fun j => Set.Icc (L * (1 - h) ^ (j + 1)) (L * (1 - h) ^ j) with hC
  have hae : ∀ᵐ a ∂σ, a ∈ ⋃ j ∈ Finset.range n, C j := by
    have : ∀ᵐ a ∂σ, a ∈ Set.Icc ℓ L := by rw [ae_iff]; exact hσ
    filter_upwards [this] with a ha
    obtain ⟨j, hj, hj'⟩ := cover hn hn0 ha
    exact Set.mem_biUnion hj hj'
  have hcell : ∀ j, ∫⁻ a in C j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ 1 := by
    intro j
    calc ∫⁻ a in C j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ ∫⁻ _ in C j, (σ (C j))⁻¹ ∂σ := by
          refine setLIntegral_mono' measurableSet_Icc fun a ha => ?_
          rw [one_div]
          refine ENNReal.inv_le_inv.mpr (measure_mono fun b hb => ⟨?_, ?_⟩)
          · refine le_trans ?_ hb.1
            rw [pow_succ, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ha.2 (by linarith)
          · refine hb.2.trans ?_
            exact mul_le_of_le_one_right hL.le (pow_le_one₀ (by linarith) (by linarith))
      _ = (σ (C j))⁻¹ * σ (C j) := by rw [setLIntegral_const]
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  unfold tailIntegral
  calc ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
      = ∫⁻ a in ⋃ j ∈ Finset.range n, C j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ := by
        rw [Measure.restrict_eq_self_of_ae_mem hae]
    _ ≤ ∑ j ∈ Finset.range n, ∫⁻ a in C j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ :=
        by
        rw [← lintegral_finsetSum_measure]
        refine lintegral_mono' ?_ le_rfl
        refine Measure.le_iff.mpr fun s hs => ?_
        rw [Measure.restrict_apply hs, Set.inter_iUnion₂, Measure.finsetSum_apply]
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [Measure.restrict_apply hs]
    _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ => hcell j
    _ = n := by simp

lemma geo {M : ℝ} (hM : 1 < M) (j : ℕ) :
    (1 - 1 / M) * ∑ i ∈ Finset.range (j + 1), M ^ i ≤ M ^ j := by
  rw [geom_sum_eq hM.ne']
  have h1 : 0 < M - 1 := by linarith
  have h2 : 0 < M := by linarith
  have : (1 - 1 / M) * ((M ^ (j + 1) - 1) / (M - 1)) = M ^ j - 1 / M := by
    field_simp
    ring
  rw [this]
  have : 0 < 1 / M := by positivity
  linarith

/-- Atoms of mass `M ^ j` at `L r ^ j`. -/
noncomputable def atoms (L r M : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ j ∈ Finset.range n, ENNReal.ofReal (M ^ j) • Measure.dirac (L * r ^ j)

lemma atoms_apply (L r M : ℝ) (n : ℕ) (s : Set ℝ) :
    atoms L r M n s = ∑ j ∈ Finset.range n, ENNReal.ofReal (M ^ j) * s.indicator 1 (L * r ^ j) := by
  simp [atoms, Measure.finsetSum_apply]

lemma lower {L h r M : ℝ} {n : ℕ} (hL : 0 < L) (hr0 : 0 < r) (hr : r < 1 - h) (h0 : 0 < h)
    (hM : 1 < M) : n * ENNReal.ofReal (1 - 1 / M) ≤ tailIntegral L h (atoms L r M n) := by
  have hM0 : 0 < M := by linarith
  have key : ∀ j ∈ Finset.range n, ENNReal.ofReal (1 - 1 / M) ≤
      ENNReal.ofReal (M ^ j) * (1 / atoms L r M n (Set.Icc (L * r ^ j * (1 - h)) L)) := by
    intro j hj
    have hW : atoms L r M n (Set.Icc (L * r ^ j * (1 - h)) L) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range (j + 1), M ^ i) := by
      rw [atoms_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => i < j + 1)]
      have hz : ∑ i ∈ (Finset.range n).filter (fun i => ¬ i < j + 1), ENNReal.ofReal (M ^ i) *
          (Set.Icc (L * r ^ j * (1 - h)) L).indicator 1 (L * r ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : j + 1 ≤ i := by simpa using (Finset.mem_filter.mp hi).2
        rw [Set.indicator_of_notMem, mul_zero]
        intro hmem
        have h1 : r ^ i ≤ r ^ (j + 1) := pow_le_pow_of_le_one hr0.le (by linarith) hi'
        have h2 : L * r ^ i ≤ L * r ^ j * r := by
          rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_left h1 hL.le
        have h3 : L * r ^ j * r < L * r ^ j * (1 - h) := mul_lt_mul_of_pos_left hr (by positivity)
        linarith [hmem.1]
      rw [hz, add_zero]
      calc _ ≤ ∑ i ∈ (Finset.range n).filter (fun i => i < j + 1), ENNReal.ofReal (M ^ i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine mul_le_of_le_one_right' ?_
            exact Set.indicator_le_self' (fun _ _ => bot_le) _
        _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi => by
            simpa using (Finset.mem_filter.mp hi).2
    have hS : 0 < ∑ i ∈ Finset.range (j + 1), M ^ i :=
      Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp⟩
    calc ENNReal.ofReal (1 - 1 / M)
        ≤ ENNReal.ofReal (M ^ j) / ENNReal.ofReal (∑ i ∈ Finset.range (j + 1), M ^ i) := by
          rw [← ENNReal.ofReal_div_of_pos hS]
          exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hS).mpr (geo hM j))
      _ ≤ ENNReal.ofReal (M ^ j) / atoms L r M n (Set.Icc (L * r ^ j * (1 - h)) L) :=
          ENNReal.div_le_div_left hW _
      _ = _ := by rw [one_div, div_eq_mul_inv]
  calc (n : ENNReal) * ENNReal.ofReal (1 - 1 / M)
      = ∑ _j ∈ Finset.range n, ENNReal.ofReal (1 - 1 / M) := by simp
    _ ≤ ∑ j ∈ Finset.range n,
        ENNReal.ofReal (M ^ j) * (1 / atoms L r M n (Set.Icc (L * r ^ j * (1 - h)) L)) :=
        Finset.sum_le_sum key
    _ = tailIntegral L h (atoms L r M n) := by
        unfold tailIntegral
        generalize hf : (fun a => 1 / atoms L r M n (Set.Icc (a * (1 - h)) L)) = f
        have : ∀ j, 1 / atoms L r M n (Set.Icc (L * r ^ j * (1 - h)) L) = f (L * r ^ j) := by
          intro j; rw [← hf]
        simp only [this]
        rw [atoms, lintegral_finsetSum_measure]
        simp [lintegral_smul_measure, lintegral_dirac]

lemma lub {ℓ L h : ℝ} {n : ℕ} (hl : 0 < ℓ) (hL : ℓ < L) (h0 : 0 < h) (h1 : h < 1) (hn0 : 0 < n)
    (hn : L * (1 - h) ^ n ≤ ℓ) (hn' : ℓ < L * (1 - h) ^ (n - 1)) :
    IsLUB (tailValues ℓ L h) (n : ENNReal) := by
  have hL0 : 0 < L := hl.trans hL
  refine ⟨?_, ?_⟩
  · rintro _ ⟨σ, _, hσ, rfl⟩
    exact upper hL0 h0 h1 hn0 hn σ hσ
  · intro b hb
    obtain ⟨r, hr0, hr, hrl⟩ : ∃ r, 0 < r ∧ r < 1 - h ∧ ℓ < L * r ^ (n - 1) := by
      have hc : ContinuousAt (fun r : ℝ => L * r ^ (n - 1)) (1 - h) := by fun_prop
      have e1 : ∀ᶠ r in 𝓝[<] (1 - h), ℓ < L * r ^ (n - 1) :=
        (hc.eventually (lt_mem_nhds hn')).filter_mono nhdsWithin_le_nhds
      have e2 : ∀ᶠ r in 𝓝[<] (1 - h), r ∈ Set.Ioo 0 (1 - h) :=
        Ioo_mem_nhdsLT (by linarith)
      obtain ⟨r, a, c⟩ := (e1.and e2).exists
      exact ⟨r, c.1, c.2, a⟩
    have hbd : ∀ M : ℝ, 1 < M → n * ENNReal.ofReal (1 - 1 / M) ≤ b := by
      intro M hM
      refine (lower hL0 hr0 hr h0 hM).trans (hb ⟨atoms L r M n, ⟨?_⟩, ?_, rfl⟩)
      · rw [atoms_apply]
        exact ENNReal.sum_lt_top.mpr fun i _ => by simp
      · rw [atoms_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Set.indicator_of_notMem, mul_zero]
        intro hmem
        refine hmem ⟨?_, ?_⟩
        · refine hrl.le.trans (mul_le_mul_of_nonneg_left ?_ hL0.le)
          refine pow_le_pow_of_le_one hr0.le (by linarith) ?_
          have := Finset.mem_range.mp hi
          omega
        · exact mul_le_of_le_one_right hL0.le (pow_le_one₀ hr0.le (by linarith))
    have hlim : Tendsto (fun M : ℝ => (n : ENNReal) * ENNReal.ofReal (1 - 1 / M)) atTop
        (𝓝 (n * ENNReal.ofReal (1 - 0))) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (Or.inr (by simp))
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop tendsto_id
    have := le_of_tendsto hlim ((eventually_gt_atTop 1).mono hbd)
    simpa using this

lemma pow_iff {ℓ L q : ℝ} (hl : 0 < ℓ) (hL : 0 < L) (q0 : 0 < q) (q1 : q < 1) (m : ℕ) :
    L * q ^ m ≤ ℓ ↔ Real.log (L / ℓ) / -Real.log q ≤ m := by
  have hq : 0 < -Real.log q := by linarith [Real.log_neg q0 q1]
  rw [div_le_iff₀ hq, Real.log_div hL.ne' hl.ne',
    ← Real.log_le_log_iff (by positivity) hl, Real.log_mul hL.ne' (by positivity), Real.log_pow]
  constructor <;> intro h <;> linarith

end TailSharp

open TailSharp OMA.S_arxiv_2610_35760_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760_c2.main := by
  intro ℓ L h hl hL h0 h1
  have hL0 : 0 < L := hl.trans hL
  have q0 : 0 < 1 - h := by linarith
  have q1 : 1 - h < 1 := by linarith
  have hlog : 0 < Real.log (L / ℓ) := Real.log_pos ((one_lt_div hl).mpr hL)
  have hq : 0 < -Real.log (1 - h) := by linarith [Real.log_neg q0 q1]
  have hx : 0 < Real.log (L / ℓ) / -Real.log (1 - h) := div_pos hlog hq
  have hn0 : 0 < sharpConst ℓ L h := Nat.ceil_pos.mpr hx
  refine ⟨lub hl hL h0 h1 hn0 ((pow_iff hl hL0 q0 q1 _).mpr (Nat.le_ceil _)) ?_, ?_, ?_⟩
  · refine not_le.mp fun hc => ?_
    have h2 := (pow_iff hl hL0 q0 q1 _).mp hc
    have h3 : sharpConst ℓ L h ≤ sharpConst ℓ L h - 1 := Nat.ceil_le.mpr h2
    omega
  · have h2 : (sharpConst ℓ L h : ℝ) < Real.log (L / ℓ) / -Real.log (1 - h) + 1 :=
      Nat.ceil_lt_add_one hx.le
    have h3 : h ≤ -Real.log (1 - h) := by linarith [Real.log_le_sub_one_of_pos q0]
    have h4 := div_le_div_of_nonneg_left hlog.le h0 h3
    linarith
  · intro hh
    refine le_trans ?_ (Nat.le_ceil _)
    refine div_le_div_of_nonneg_left hlog.le hq ?_
    have h3 := Real.one_sub_inv_le_log_of_pos q0
    have h4 : (1 - h)⁻¹ ≤ 1 + 2 * h := by
      rw [inv_le_iff_one_le_mul₀ q0]; nlinarith
    linarith
