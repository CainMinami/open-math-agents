import OMAStatements.S_mo_371759_c2
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.P_mo_371759_c2

lemma ind_set (S : Set ℝ) (ε : ENNReal) :
    {x | ε ≤ edist (S.indicator (1 : ℝ → ℝ) x) 0} =
      if ε = 0 then Set.univ else if ε ≤ 1 then S else ∅ := by
  ext x
  by_cases hx : x ∈ S <;> split_ifs with h0 h1 <;> simp_all

lemma ind_eq (μ : Measure ℝ) (S T : Set ℝ) (h : μ S = μ T) (ε : ENNReal) :
    μ {x | ε ≤ edist (S.indicator (1 : ℝ → ℝ) x) 0} =
      μ {x | ε ≤ edist (T.indicator (1 : ℝ → ℝ) x) 0} := by
  rw [ind_set, ind_set]
  split_ifs <;> simp [h]

noncomputable def ell (n : ℕ) : ℝ := 1 / (2 * (Nat.sqrt n : ℝ) + 1)

noncomputable def cc (n : ℕ) : ℝ :=
  ((n : ℝ) - (Nat.sqrt n : ℝ) ^ 2) / (2 * (Nat.sqrt n : ℝ) + 1)

lemma ell_pos (n : ℕ) : 0 < ell n := by unfold ell; positivity

lemma ell_le_one (n : ℕ) : ell n ≤ 1 := by
  unfold ell
  rw [div_le_one (by positivity)]
  have : (0:ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
  linarith

lemma cc_nonneg (n : ℕ) : 0 ≤ cc n := by
  unfold cc
  apply div_nonneg _ (by positivity)
  have h := Nat.sqrt_le' n
  have : ((Nat.sqrt n ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this
  linarith

lemma cc_add_le (n : ℕ) : cc n + ell n ≤ 1 := by
  unfold cc ell
  rw [← add_div, div_le_one (by positivity)]
  have h := Nat.lt_succ_sqrt' n
  have h' : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := h
  have : (n : ℝ) + 1 ≤ ((Nat.sqrt n + 1) ^ 2 : ℕ) := by exact_mod_cast h'
  push_cast at this
  nlinarith

lemma sqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun M => ⟨M ^ 2, fun _ hn => Nat.le_sqrt'.2 hn⟩

lemma ell_tendsto : Tendsto ell atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((Nat.sqrt n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp sqrt_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => (ell_pos n).le) (fun n => ?_)
  unfold ell
  apply one_div_le_one_div_of_le (by positivity)
  have : (0:ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
  linarith

theorem part1 : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : ℕ → Ω → ℝ) (X : Ω → ℝ), (∀ n, Measurable (A n)) →
      (∀ n, Measurable (B n)) → Measurable X →
      (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (X ω))) →
      TendstoInMeasure μ B atTop X →
      TendstoInMeasure μ A atTop X ∧
      (∀ᵐ ω ∂μ, ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
        Tendsto (fun n => A (s n) ω) atTop (𝓝 (X ω))) ∧
      (∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => A (s (t n)) ω) atTop (𝓝 (X ω)) ∧
          Tendsto (fun n => B (s (t n)) ω) atTop (𝓝 (X ω))) := by
  intro Ω _ μ _ A B X hA hB hX hAX hBX
  refine ⟨tendstoInMeasure_of_tendsto_ae (fun n => (hA n).aestronglyMeasurable) hAX,
    hAX.mono fun ω h s hs => h.comp hs, fun s hs => ?_⟩
  obtain ⟨t, ht, hae⟩ := (hBX.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨t, ht, ?_⟩
  filter_upwards [hAX, hae] with ω h1 h2
  exact ⟨h1.comp (hs.comp ht).tendsto_atTop, h2⟩

theorem part2 : ∃ (μ : Measure ℝ) (A B : ℕ → ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, Measurable (A n) ∧ Measurable (B n)) ∧
      (∀ n ε, μ {x | ε ≤ edist (A n x) 0} = μ {x | ε ≤ edist (B n x) 0}) ∧
      TendstoInMeasure μ A atTop (fun _ => 0) ∧
      TendstoInMeasure μ B atTop (fun _ => 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, A n x = 0) ∧ (∃ᶠ n in atTop, B n x = 1) ∧
        ¬ Tendsto (fun n => B n x) atTop (𝓝 0) := by
  set μ : Measure ℝ := volume.restrict (Set.Ico 0 1) with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by simp [μ, Measure.restrict_apply, Real.volume_Ico]⟩
  let A : ℕ → ℝ → ℝ := fun n => (Set.Ico (1 - ell n) 1).indicator 1
  let B : ℕ → ℝ → ℝ := fun n => (Set.Ico (cc n) (cc n + ell n)).indicator 1
  have hmA : ∀ n, Measurable (A n) := fun n => measurable_one.indicator measurableSet_Ico
  have hmB : ∀ n, Measurable (B n) := fun n => measurable_one.indicator measurableSet_Ico
  have hdist : ∀ n ε, μ {x | ε ≤ edist (A n x) 0} = μ {x | ε ≤ edist (B n x) 0} := by
    intro n ε
    apply ind_eq
    have h1 : Set.Ico (1 - ell n) 1 ⊆ Set.Ico 0 1 :=
      Set.Ico_subset_Ico (by linarith [ell_le_one n]) le_rfl
    have h2 : Set.Ico (cc n) (cc n + ell n) ⊆ Set.Ico 0 1 :=
      Set.Ico_subset_Ico (cc_nonneg n) (cc_add_le n)
    rw [hμ, Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 h1, Set.inter_eq_left.2 h2, Real.volume_Ico, Real.volume_Ico]
    congr 1
    ring
  have hae : ∀ᵐ x ∂μ, (∀ᶠ n in atTop, A n x = 0) ∧ (∃ᶠ n in atTop, B n x = 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    refine ⟨?_, ?_⟩
    · filter_upwards [(tendsto_order.1 ell_tendsto).2 (1 - x) (by linarith [hx.2])] with n hn
      exact Set.indicator_of_notMem (fun h => by linarith [h.1]) _
    · rw [Filter.frequently_atTop]
      intro a
      have hpos : (0:ℝ) < 2 * (a:ℝ) + 1 := by positivity
      have hx0 : (0:ℝ) ≤ x * (2 * (a:ℝ) + 1) := mul_nonneg hx.1 hpos.le
      have hj1 : (⌊x * (2 * (a:ℝ) + 1)⌋₊ : ℝ) ≤ x * (2 * a + 1) := Nat.floor_le hx0
      have hj2 : x * (2 * a + 1) < ⌊x * (2 * (a:ℝ) + 1)⌋₊ + 1 := Nat.lt_floor_add_one _
      have hlt : x * (2 * (a:ℝ) + 1) < 2 * a + 1 := by nlinarith [hx.2]
      have hj3 : ⌊x * (2 * (a:ℝ) + 1)⌋₊ ≤ a + a := by
        have : (⌊x * (2 * (a:ℝ) + 1)⌋₊ : ℝ) < 2 * a + 1 := lt_of_le_of_lt hj1 hlt
        have : ⌊x * (2 * (a:ℝ) + 1)⌋₊ < 2 * a + 1 := by exact_mod_cast this
        omega
      set j := ⌊x * (2 * (a:ℝ) + 1)⌋₊ with hj
      refine ⟨a ^ 2 + j, ?_, ?_⟩
      · nlinarith
      · have hs : Nat.sqrt (a ^ 2 + j) = a := Nat.sqrt_add_eq' a hj3
        have e1 : cc (a ^ 2 + j) = j / (2 * (a:ℝ) + 1) := by
          simp only [cc, hs]
          push_cast
          ring
        have e2 : ell (a ^ 2 + j) = 1 / (2 * (a:ℝ) + 1) := by
          simp only [ell, hs]
        have hmem : x ∈ Set.Ico (cc (a ^ 2 + j)) (cc (a ^ 2 + j) + ell (a ^ 2 + j)) := by
          rw [e1, e2, ← add_div]
          constructor
          · rw [div_le_iff₀ hpos]
            linarith
          · rw [lt_div_iff₀ hpos]
            linarith
        show (Set.Ico (cc (a ^ 2 + j)) (cc (a ^ 2 + j) + ell (a ^ 2 + j))).indicator 1 x = 1
        rw [Set.indicator_of_mem hmem]
        rfl
  have hA : TendstoInMeasure μ A atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hmA n).aestronglyMeasurable)
      (hae.mono fun x hx => tendsto_const_nhds.congr' (hx.1.mono fun n hn => hn.symm))
  refine ⟨μ, A, B, inferInstance, fun n => ⟨hmA n, hmB n⟩, hdist, hA, ?_, ?_⟩
  · intro ε hε
    exact Tendsto.congr (fun n => hdist n ε) (hA ε hε)
  · filter_upwards [hae] with x hx
    refine ⟨tendsto_const_nhds.congr' (hx.1.mono fun n hn => hn.symm), hx.1, hx.2, fun ht => ?_⟩
    obtain ⟨n, h1, h2⟩ :=
      (hx.2.and_eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)))).exists
    norm_num [h1] at h2

end OMA.P_mo_371759_c2

open OMA.P_mo_371759_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_371759_c2.main :=
  ⟨part1, part2⟩
