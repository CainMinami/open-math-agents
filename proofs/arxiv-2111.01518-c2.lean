import OMAStatements.S_arxiv_2111_01518_c2
import Mathlib

namespace P2111_01518
open OMA.S_arxiv_2111_01518_c2 MeasureTheory

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Increasing times with all differences at least `M` and good for `T`. -/
lemma times (T : X → X) (hT : MeasurePreserving T μ μ) (A : Set X) (hA : MeasurableSet A)
    (h : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M, μ.real (symmDiff A (T^[n] ⁻¹' A)) < ε)
    (ε : ℝ) (hε : 0 < ε) (M K : ℕ) :
    ∃ n : ℕ → ℕ, ∀ i j, i < j → j ≤ K → n i + M ≤ n j ∧
      μ.real (symmDiff A (T^[n j - n i] ⁻¹' A)) < ε := by
  have hK : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨r, hrM, hr⟩ := h (ε / (K + 1)) (by positivity) M
  -- a single good time repeated: n i = i * r
  have hmul : ∀ m : ℕ, μ.real (symmDiff A (T^[m * r] ⁻¹' A)) ≤ m * (ε / (K + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : T^[(m + 1) * r] ⁻¹' A = T^[m * r] ⁻¹' (T^[r] ⁻¹' A) := by
        rw [← Set.preimage_comp, ← Function.iterate_add]
        congr 2; ring
      have hTm := hT.iterate (m * r)
      have hTr := hT.iterate r
      have h2 : μ.real (symmDiff (T^[m * r] ⁻¹' A) (T^[m * r] ⁻¹' (T^[r] ⁻¹' A)))
          = μ.real (symmDiff A (T^[r] ⁻¹' A)) := by
        rw [← Set.preimage_symmDiff]
        simp only [Measure.real]
        rw [hTm.measure_preimage (hA.symmDiff (hTr.measurable hA)).nullMeasurableSet]
      rw [h1]
      refine (measureReal_symmDiff_le (μ := μ) (s := A) (t := T^[m * r] ⁻¹' A) (T^[m * r] ⁻¹' (T^[r] ⁻¹' A)) (measure_ne_top μ _) (measure_ne_top μ _)).trans ?_
      rw [h2]
      push_cast
      linarith
  refine ⟨fun i => i * r, fun i j hij hj => ⟨?_, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    show i * r + M ≤ (i + d + 1) * r
    nlinarith
  · show μ.real (symmDiff A (T^[j * r - i * r] ⁻¹' A)) < ε
    rw [← Nat.sub_mul]
    refine (hmul (j - i)).trans_lt ?_
    have : ((j - i : ℕ) : ℝ) < K + 1 := by
      have : j - i < K + 1 := by omega
      exact_mod_cast this
    calc ((j - i : ℕ) : ℝ) * (ε / (K + 1)) < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ = ε := by field_simp

lemma recurrence (T S : X → X) (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A)
    (h : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M, μ.real (symmDiff A (T^[n] ⁻¹' A)) < ε) (M : ℕ) :
    ∃ n ≥ M, 0 < μ (A ∩ T^[n] ⁻¹' A ∩ S^[n] ⁻¹' A) := by
  by_contra hcon
  push Not at hcon
  have hcon : ∀ n ≥ M, μ (A ∩ T^[n] ⁻¹' A ∩ S^[n] ⁻¹' A) = 0 := fun n hn => le_antisymm (hcon n hn) bot_le
  set a := μ.real A with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / a)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  obtain ⟨n, hn⟩ := times T hT A hA h (a / (2 * K)) (by positivity) M K
  let D : ℕ → Set X := fun i => S^[n i] ⁻¹' A
  have hSm : ∀ m, Measurable S^[m] := fun m => hS.measurable.iterate m
  have hTm : ∀ m, Measurable T^[m] := fun m => hT.measurable.iterate m
  have hD : ∀ i, MeasurableSet (D i) := fun i => hSm _ hA
  have hDa : ∀ i, μ.real (D i) = a := fun i => by
    simp only [Measure.real, D, a]
    rw [(hS.iterate (n i)).measure_preimage hA.nullMeasurableSet]
  have hinter : ∀ i j, i < j → j ≤ K → μ.real (D i ∩ D j) ≤ a / (2 * K) := by
    intro i j hij hj
    obtain ⟨h1, h2⟩ := hn i j hij hj
    have h3 : D i ∩ D j = S^[n i] ⁻¹' (A ∩ S^[n j - n i] ⁻¹' A) := by
      have : S^[n j] = S^[n j - n i] ∘ S^[n i] := by
        rw [← Function.iterate_add]; congr 1; omega
      simp only [D, this, Set.preimage_inter, Set.preimage_comp]
    have h4 : μ.real (D i ∩ D j) = μ.real (A ∩ S^[n j - n i] ⁻¹' A) := by
      rw [h3]; simp only [Measure.real]
      rw [(hS.iterate (n i)).measure_preimage (hA.inter (hSm _ hA)).nullMeasurableSet]
    have h5 := hcon (n j - n i) (by omega)
    have h6 : A ∩ S^[n j - n i] ⁻¹' A ⊆
        (A ∩ T^[n j - n i] ⁻¹' A ∩ S^[n j - n i] ⁻¹' A) ∪ symmDiff A (T^[n j - n i] ⁻¹' A) := by
      intro x hx
      by_cases hxT : x ∈ T^[n j - n i] ⁻¹' A
      · exact Or.inl ⟨⟨hx.1, hxT⟩, hx.2⟩
      · exact Or.inr (Or.inl ⟨hx.1, hxT⟩)
    rw [h4]
    refine (measureReal_mono h6).trans ((measureReal_union_le _ _).trans ?_)
    rw [Measure.real, h5]
    simpa using h2.le
  -- union bound
  have hU : ∀ m, m ≤ K → m * (a / 2) ≤ μ.real (⋃ i ∈ Finset.range m, D i) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      set U := ⋃ i ∈ Finset.range m, D i with hUdef
      have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun i _ => hD i
      have h2 : ⋃ i ∈ Finset.range (m + 1), D i = U ∪ D m := by
        rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
      have h3 : μ.real (U ∩ D m) ≤ m * (a / (2 * K)) := by
        have : U ∩ D m = ⋃ i ∈ Finset.range m, (D i ∩ D m) := by
          rw [hUdef, Set.iUnion₂_inter]
        rw [this]
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (a / (2 * K)) fun i hi => ?_).trans ?_
        · exact hinter i m (Finset.mem_range.1 hi) (by omega)
        · simp
      have h4 := measureReal_union_add_inter (μ := μ) (s := U) (hD m) (measure_ne_top _ _) (measure_ne_top _ _)
      rw [hDa] at h4
      have h5 : (m : ℝ) * (a / (2 * K)) ≤ a / 2 := by
        have : (m : ℝ) ≤ K := by exact_mod_cast (by omega : m ≤ K)
        calc (m : ℝ) * (a / (2 * K)) ≤ K * (a / (2 * K)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = a / 2 := by field_simp
      rw [h2]
      push_cast
      linarith
  have h1 := hU K le_rfl
  have h2 : μ.real (⋃ i ∈ Finset.range K, D i) ≤ 1 := measureReal_le_one
  have h3 : 1 < K * (a / 2) := by
    rw [div_lt_iff₀ ha0] at hK
    linarith
  linarith

lemma rotation_rigid (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [μ.Regular] (g : G) : Rigid μ (fun x => g * x) := by
  intro A hA ε hε M
  let f : G → C(G, G) := fun y => ⟨fun x => y * x, by fun_prop⟩
  have hf : Continuous f := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_mul
  have h1 := tendsto_measure_symmDiff_preimage_nhds_zero (μ := μ) (ν := μ) (s := A) (hf.tendsto 1)
    (.of_forall fun y => measurePreserving_mul_left μ y) (measurePreserving_mul_left μ 1)
    hA.nullMeasurableSet (measure_ne_top _ _)
  have h2 : ∀ᶠ y in nhds (1 : G), μ (symmDiff (f y ⁻¹' A) (f 1 ⁻¹' A)) < ENNReal.ofReal ε :=
    h1.eventually (gt_mem_nhds (by simpa using hε))
  have h3 := (mapClusterPt_one_atTop_pow g).frequently h2
  obtain ⟨n, hnM, hn⟩ := Filter.frequently_atTop.1 h3 M
  refine ⟨n, hnM, ?_⟩
  have h4 : (fun x => g * x)^[n] ⁻¹' A = f (g ^ n) ⁻¹' A := by
    rw [mul_left_iterate]; rfl
  have h5 : f 1 ⁻¹' A = A := by
    ext x; simp [f]
  rw [h4, symmDiff_comm, Measure.real]
  rw [h5] at hn
  exact ENNReal.toReal_lt_of_lt_ofReal hn

end P2111_01518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518_c2.main := by
  refine ⟨fun X _ μ _ T S hT hS hR A hA hpos M =>
    P2111_01518.recurrence T S hT hS A hA hpos (hR A hA) M, ?_⟩
  intro G _ _ _ _ _ _ μ _ _ _ g S hS
  have hR := P2111_01518.rotation_rigid G μ g
  exact ⟨hR, fun A hA hpos M => P2111_01518.recurrence _ S
    (MeasureTheory.measurePreserving_mul_left μ g) hS A hA hpos (hR A hA) M⟩
