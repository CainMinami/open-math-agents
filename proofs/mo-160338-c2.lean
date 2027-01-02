import OMAStatements.S_mo_160338_c2
import Mathlib

/-!
Proof of the c2 edition.
* Finite measures (Halmos, with Buch): split off countably many disjoint atoms by a greedy choice
  (`greedy`, `atoms`: each chosen atom has at least half the largest measure still available, so
  none is left outside them); on the rest, every value in between is taken (`small`, `sierp`, the
  Sierpinski argument). The range is then the image of the compact set (Cantor space) x [0, c]
  under the continuous map (S, t) to the sum of the chosen atoms plus t, so it is compact
  (`range_compact`).
* Signed measures: with the Jordan decomposition s = P - Q and a set carrying P and missing Q,
  the range of s is the range of P minus the range of Q, a compact set (`signed_closed`).
* `parent` is the earlier edition's disproof (proofs/mo-160338.lean, PR 248705 by @dreadloop, after
  PR 45356 by @ceejcake), copied with credit.
-/

namespace OMA.P_mo_160338_c2

open MeasureTheory Set Filter Topology

variable {α : Type} [MeasurableSpace α]

theorem pick_exists (μ : Measure α) [IsFiniteMeasure μ] (Q : Set α → Prop) :
    ∃ C, (C = ∅ ∨ Q C) ∧ ∀ D, Q D → μ D ≤ 2 * μ C := by
  set s := ⨆ (D : Set α) (_ : Q D), μ D with hs
  by_cases h0 : s = 0
  · refine ⟨∅, Or.inl rfl, fun D hD => ?_⟩
    have : μ D ≤ s := le_iSup₂ (f := fun D (_ : Q D) => μ D) D hD
    simp [h0] at this; simp [this]
  · have hfin : s ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
      exact iSup₂_le fun D _ => measure_mono (subset_univ D)
    have hlt : s / 2 < s := ENNReal.half_lt_self h0 hfin
    rw [hs, lt_iSup_iff] at hlt
    obtain ⟨C, hC⟩ := hlt
    rw [lt_iSup_iff] at hC
    obtain ⟨hQ, hC⟩ := hC
    refine ⟨C, Or.inr hQ, fun D hD => ?_⟩
    have h1 : μ D ≤ s := le_iSup₂ (f := fun D (_ : Q D) => μ D) D hD
    have h2 : s ≤ 2 * μ C := by
      rw [← hs] at hC
      have := ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top) |>.1 hC
      rw [mul_comm]; exact this.le
    exact h1.trans h2

noncomputable def step (μ : Measure α) [IsFiniteMeasure μ] (Q : Set α → Set α → Prop)
    (U : Set α) : Set α :=
  Classical.choose (pick_exists μ (Q U))

noncomputable def used (μ : Measure α) [IsFiniteMeasure μ] (Q : Set α → Set α → Prop) :
    ℕ → Set α
  | 0 => ∅
  | n + 1 => used μ Q n ∪ step μ Q (used μ Q n)

theorem greedy (μ : Measure α) [IsFiniteMeasure μ] (Q : Set α → Set α → Prop)
    (hQ : ∀ U C, Q U C → MeasurableSet C ∧ Disjoint C U) :
    ∃ C U : ℕ → Set α, U 0 = ∅ ∧ (∀ n, U (n + 1) = U n ∪ C n) ∧
      (∀ n, C n = ∅ ∨ Q (U n) (C n)) ∧ (∀ n, MeasurableSet (C n)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (∀ n, U n ⊆ ⋃ k, C k) ∧
      (∀ D, (∀ n, Q (U n) D) → μ D = 0) := by
  set U := used μ Q
  set C := fun n => step μ Q (U n)
  have hspec (n : ℕ) := Classical.choose_spec (pick_exists μ (Q (U n)))
  have hC1 (n : ℕ) : C n = ∅ ∨ Q (U n) (C n) := (hspec n).1
  have hmeas (n : ℕ) : MeasurableSet (C n) := by
    rcases hC1 n with h | h
    · rw [h]; exact MeasurableSet.empty
    · exact (hQ _ _ h).1
  have hdisjU (n : ℕ) : Disjoint (C n) (U n) := by
    rcases hC1 n with h | h
    · rw [h]; exact Set.empty_disjoint _
    · exact (hQ _ _ h).2
  have hUsucc (n : ℕ) : U (n + 1) = U n ∪ C n := rfl
  have hmono : Monotone U := monotone_nat_of_le_succ fun n => by
    rw [hUsucc]; exact subset_union_left
  have hCU (m n : ℕ) (h : m < n) : C m ⊆ U n := by
    have : C m ⊆ U (m + 1) := by rw [hUsucc]; exact subset_union_right
    exact this.trans (hmono h)
  have hpair : Pairwise (Function.onFun Disjoint C) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact Disjoint.mono_left (hCU m n h) (hdisjU n).symm
    · exact Disjoint.mono_right (hCU n m h) (hdisjU m)
  have hUsub (n : ℕ) : U n ⊆ ⋃ k, C k := by
    induction n with
    | zero => exact empty_subset _
    | succ n ih =>
      rw [hUsucc]; exact union_subset ih (subset_iUnion C n)
  refine ⟨C, U, rfl, hUsucc, hC1, hmeas, hpair, hUsub, fun D hD => ?_⟩
  have hsum : ∑' n, μ (C n) ≠ ⊤ := by
    rw [← measure_iUnion hpair hmeas]; exact measure_ne_top _ _
  have ht : Tendsto (fun n => μ (C n)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  have ht2 : Tendsto (fun n => 2 * μ (C n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofNat_ne_top)
  have hle : μ D ≤ 0 := ge_of_tendsto' ht2 fun n => (hspec n).2 D (hD n)
  exact le_antisymm hle (zero_le)


def IsAt (μ : Measure α) (E : Set α) : Prop :=
  MeasurableSet E ∧ 0 < μ E ∧ ∀ B ⊆ E, MeasurableSet B → μ B = 0 ∨ μ B = μ E

theorem atoms (μ : Measure α) [IsFiniteMeasure μ] :
    ∃ C : ℕ → Set α, (∀ n, MeasurableSet (C n)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (∀ n, ∀ B ⊆ C n, MeasurableSet B → μ B = 0 ∨ μ B = μ (C n)) ∧
      (∀ E ⊆ (⋃ n, C n)ᶜ, ¬ IsAt μ E) := by
  obtain ⟨C, U, -, -, h1, hm, hp, hU, hz⟩ :=
    greedy μ (fun U E => IsAt μ E ∧ Disjoint E U) (fun U E h => ⟨h.1.1, h.2⟩)
  refine ⟨C, hm, hp, fun n B hB hBm => ?_, fun E hE hat => ?_⟩
  · rcases h1 n with h | h
    · left; rw [h] at hB; rw [subset_empty_iff.1 hB, measure_empty]
    · exact h.1.2.2 B hB hBm
  · have : μ E = 0 := hz E fun n =>
      ⟨hat, Disjoint.mono_right (hU n) (subset_compl_iff_disjoint_right.1 hE)⟩
    exact (ne_of_gt hat.2.1) this

theorem small (μ : Measure α) [IsFiniteMeasure μ] {N : Set α} (hN : ∀ E ⊆ N, ¬ IsAt μ E)
    {Z : Set α} (hZN : Z ⊆ N) (hZ : MeasurableSet Z) (hpos : 0 < μ Z) {ε : ENNReal}
    (hε : 0 < ε) : ∃ D ⊆ Z, MeasurableSet D ∧ 0 < μ D ∧ μ D ≤ ε := by
  have half : ∀ k : ℕ, ∃ D ⊆ Z, MeasurableSet D ∧ 0 < μ D ∧ μ D * 2 ^ k ≤ μ Z := by
    intro k
    induction k with
    | zero => exact ⟨Z, subset_rfl, hZ, hpos, by simp⟩
    | succ k ih =>
      obtain ⟨D, hDZ, hDm, hDp, hDk⟩ := ih
      have hna := hN D (hDZ.trans hZN)
      simp only [IsAt, not_and, not_forall, not_or] at hna
      obtain ⟨B, hBD, hBm, hB0, hBD'⟩ := hna hDm hDp
      have hlt : μ B < μ D := lt_of_le_of_ne (measure_mono hBD) hBD'
      have hsum : μ B + μ (D \ B) = μ D :=
        (measure_add_sdiff hBm.nullMeasurableSet D).trans (by rw [union_eq_self_of_subset_left hBD])
      have hdpos : 0 < μ (D \ B) := by
        rw [measure_sdiff hBD hBm.nullMeasurableSet (measure_ne_top μ B)]
        exact tsub_pos_of_lt hlt
      have key : ∀ X ⊆ D, MeasurableSet X → 0 < μ X → μ X * 2 ≤ μ D →
          ∃ D ⊆ Z, MeasurableSet D ∧ 0 < μ D ∧ μ D * 2 ^ (k + 1) ≤ μ Z := by
        intro X hXD hXm hXp hX2
        refine ⟨X, hXD.trans hDZ, hXm, hXp, ?_⟩
        calc μ X * 2 ^ (k + 1) = μ X * 2 * 2 ^ k := by rw [pow_succ]; ring
          _ ≤ μ D * 2 ^ k := by gcongr
          _ ≤ μ Z := hDk
      rcases le_total (μ B) (μ (D \ B)) with h | h
      · refine key B hBD hBm (pos_iff_ne_zero.2 hB0) ?_
        calc μ B * 2 = μ B + μ B := by ring
          _ ≤ μ B + μ (D \ B) := by gcongr
          _ = μ D := hsum
      · refine key (D \ B) sdiff_subset (hDm.diff hBm) hdpos ?_
        calc μ (D \ B) * 2 = μ (D \ B) + μ (D \ B) := by ring
          _ ≤ μ B + μ (D \ B) := by gcongr
          _ = μ D := hsum
  have hfin : μ Z / ε ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top μ Z) hε.ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
  obtain ⟨D, hDZ, hDm, hDp, hDk⟩ := half n
  refine ⟨D, hDZ, hDm, hDp, ?_⟩
  have h2 : μ Z < ε * 2 ^ n := by
    have h3 : μ Z / ε < 2 ^ n := by
      refine hn.trans_le ?_
      have : (n : ENNReal) ≤ ((2 ^ n : ℕ) : ENNReal) := by exact_mod_cast (Nat.lt_two_pow_self).le
      simpa using this
    rw [ENNReal.div_lt_iff (Or.inl hε.ne') (Or.inr (measure_ne_top μ Z))] at h3
    rwa [mul_comm] at h3
  have h4 : μ D * 2 ^ n ≤ ε * 2 ^ n := hDk.trans h2.le
  exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h4


theorem sierp (μ : Measure α) [IsFiniteMeasure μ] {N : Set α} (hNm : MeasurableSet N)
    (hN : ∀ E ⊆ N, ¬ IsAt μ E) {t : ENNReal} (ht : t ≤ μ N) :
    ∃ B ⊆ N, MeasurableSet B ∧ μ B = t := by
  obtain ⟨C, U, hU0, hUs, h1, hm, -, hU, hz⟩ :=
    greedy μ (fun U E => MeasurableSet E ∧ E ⊆ N ∧ Disjoint E U ∧ μ U + μ E ≤ t)
      (fun U E h => ⟨h.1, h.2.2.1⟩)
  have inv : ∀ n, U n ⊆ N ∧ MeasurableSet (U n) ∧ μ (U n) ≤ t := by
    intro n
    induction n with
    | zero => rw [hU0]; exact ⟨empty_subset _, MeasurableSet.empty, by simp⟩
    | succ n ih =>
      rw [hUs]
      rcases h1 n with h | h
      · rw [h, union_empty]; exact ih
      · refine ⟨union_subset ih.1 h.2.1, ih.2.1.union h.1, ?_⟩
        rw [measure_union h.2.2.1.symm h.1]; exact h.2.2.2
  have hmono : Monotone U := monotone_nat_of_le_succ fun n => by
    rw [hUs]; exact subset_union_left
  set B := ⋃ n, U n with hB
  have hBN : B ⊆ N := iUnion_subset fun n => (inv n).1
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (inv n).2.1
  have hBt : μ B ≤ t := le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun n => (inv n).2.2
  refine ⟨B, hBN, hBm, ?_⟩
  by_contra hne
  have hlt : μ B < t := lt_of_le_of_ne hBt hne
  have hpos : 0 < μ (N \ B) := by
    rw [measure_sdiff hBN hBm.nullMeasurableSet (measure_ne_top μ B)]
    exact tsub_pos_of_lt (hlt.trans_le ht)
  obtain ⟨D, hD, hDm, hDp, hDle⟩ :=
    small μ hN sdiff_subset (hNm.diff hBm) hpos (tsub_pos_of_lt hlt)
  have hz' : μ D = 0 := by
    refine hz D fun n => ⟨hDm, hD.trans sdiff_subset, ?_, ?_⟩
    · exact Disjoint.mono_right (subset_iUnion U n) (disjoint_sdiff_left.mono_left hD)
    · calc μ (U n) + μ D ≤ μ B + (t - μ B) := add_le_add (measure_mono (subset_iUnion U n)) hDle
        _ = t := add_tsub_cancel_of_le hBt
  exact hDp.ne' hz'


theorem range_compact (μ : Measure α) [IsFiniteMeasure μ] :
    IsCompact {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ μ.real A = x} := by
  obtain ⟨C, hm, hp, hat, hN⟩ := atoms μ
  set N := (⋃ n, C n)ᶜ with hNdef
  have hNm : MeasurableSet N := (MeasurableSet.iUnion hm).compl
  set a : ℕ → ℝ := fun n => μ.real (C n) with ha
  set c := μ.real N with hc
  have hsumE : ∑' n, μ (C n) ≠ ⊤ := by
    rw [← measure_iUnion hp hm]; exact measure_ne_top _ _
  have hsum : Summable a := ENNReal.summable_toReal hsumE
  have formula : ∀ (D : ℕ → Set α), (∀ n, D n ⊆ C n) → (∀ n, MeasurableSet (D n)) →
      ∀ B ⊆ N, MeasurableSet B → μ.real ((⋃ n, D n) ∪ B) = ∑' n, μ.real (D n) + μ.real B := by
    intro D hDC hDm B hBN hBm
    have hdisj : Disjoint (⋃ n, D n) B := by
      refine Disjoint.mono_left (iUnion_mono hDC) ?_
      exact Disjoint.mono_right hBN disjoint_compl_right
    have hpD : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
      (hp hij).mono (hDC i) (hDC j)
    rw [measureReal_union hdisj hBm, measureReal_def, measure_iUnion hpD hDm,
      ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ _)]
    rfl
  set F : (ℕ → Bool) × ℝ → ℝ := fun p => ∑' n, (if p.1 n then a n else 0) + p.2 with hF
  have hFc : Continuous F := by
    refine Continuous.add ?_ continuous_snd
    refine (continuous_tsum (u := a)
      (f := fun n (S : ℕ → Bool) => if S n then a n else 0)
      (fun n => ?_) hsum (fun n S => ?_)).comp continuous_fst
    · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then a n else (0 : ℝ))).comp
        (continuous_apply n : Continuous fun S : ℕ → Bool => S n)
    · split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      · simp [a, measureReal_nonneg]
  have heq : {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ μ.real A = x} =
      F '' ((univ : Set (ℕ → Bool)) ×ˢ Icc 0 c) := by
    ext x
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨(fun n => decide (μ (A ∩ C n) ≠ 0), μ.real (A ∩ N)),
        ⟨mem_univ _, measureReal_nonneg, measureReal_mono inter_subset_right⟩, ?_⟩
      have hAeq : A = (⋃ n, A ∩ C n) ∪ (A ∩ N) := by
        rw [← inter_iUnion, ← inter_union_distrib_left, hNdef, union_compl_self, inter_univ]
      have := formula (fun n => A ∩ C n) (fun n => inter_subset_right) (fun n => hA.inter (hm n))
        (A ∩ N) inter_subset_right (hA.inter hNm)
      rw [← hAeq] at this
      rw [this, hF]
      beta_reduce
      congr 1
      refine tsum_congr fun n => ?_
      rcases hat n (A ∩ C n) inter_subset_right (hA.inter (hm n)) with h | h
      · simp [h, measureReal_def]
      · by_cases h0 : μ (A ∩ C n) = 0
        · simp [h0, measureReal_def]
        · have h0' : μ (C n) ≠ 0 := h ▸ h0
          simp [h0', a, measureReal_def, h]
    · rintro ⟨⟨S, t⟩, ⟨-, ht0, htc⟩, rfl⟩
      have htle : ENNReal.ofReal t ≤ μ N :=
        ENNReal.ofReal_le_of_le_toReal htc
      obtain ⟨B, hBN, hBm, hB⟩ := sierp μ hNm hN htle
      refine ⟨(⋃ n, if S n then C n else ∅) ∪ B, ?_, ?_⟩
      · refine (MeasurableSet.iUnion fun n => ?_).union hBm
        split_ifs
        · exact hm n
        · exact MeasurableSet.empty
      · rw [formula (fun n => if S n then C n else ∅) (fun n => by split_ifs <;> simp)
          (fun n => by split_ifs; exacts [hm n, MeasurableSet.empty]) B hBN hBm, hF]
        simp only
        congr 1
        · refine tsum_congr fun n => ?_
          split_ifs <;> simp [a]
        · rw [measureReal_def, hB, ENNReal.toReal_ofReal ht0]
  rw [heq]
  exact (isCompact_univ.prod isCompact_Icc).image hFc


theorem signed_closed (s : SignedMeasure α) :
    IsClosed {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ s A = x} := by
  set j := s.toJordanDecomposition
  set P := j.posPart
  set Q := j.negPart
  have hval : ∀ A, MeasurableSet A → s A = P.real A - Q.real A := by
    intro A hA
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA]
  obtain ⟨S, hSm, hPS, hQS⟩ := j.mutuallySingular
  have heq : {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ s A = x} =
      (fun p : ℝ × ℝ => p.1 - p.2) ''
        ({x : ℝ | ∃ A : Set α, MeasurableSet A ∧ P.real A = x} ×ˢ
          {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ Q.real A = x}) := by
    ext x
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨(P.real A, Q.real A), ⟨⟨A, hA, rfl⟩, ⟨A, hA, rfl⟩⟩, (hval A hA).symm⟩
    · rintro ⟨⟨y, z⟩, ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩, rfl⟩
      refine ⟨(A ∩ Sᶜ) ∪ (B ∩ S), (hA.inter hSm.compl).union (hB.inter hSm), ?_⟩
      have hPc : P Sᶜᶜ = 0 := by rw [compl_compl]; exact hPS
      have e1 : ((A ∩ Sᶜ) ∪ (B ∩ S)) ∩ Sᶜ = A ∩ Sᶜ := by
        ext w; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
      have e2 : ((A ∩ Sᶜ) ∪ (B ∩ S)) ∩ S = B ∩ S := by
        ext w; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
      rw [hval _ ((hA.inter hSm.compl).union (hB.inter hSm))]
      simp only [measureReal_def]
      rw [← measure_inter_conull (s := (A ∩ Sᶜ) ∪ (B ∩ S)) hPc, e1, measure_inter_conull hPc,
        ← measure_inter_conull (s := (A ∩ Sᶜ) ∪ (B ∩ S)) hQS, e2, measure_inter_conull hQS]
  rw [heq]
  exact (((range_compact P).prod (range_compact Q)).image
    (continuous_fst.sub continuous_snd)).isClosed


/-- The earlier edition's disproof (PR 248705 by @dreadloop, after PR 45356 by @ceejcake). -/
theorem parent : ¬ (∀ (α : Type) [MeasurableSpace α] (μ : Measure α),
    IsClosed {x : ENNReal | ∃ A : Set α, MeasurableSet A ∧ μ A = x}) := fun h => by
  let μ : Measure ℕ := Measure.count.withDensity fun n => 1 + (n : ENNReal)⁻¹
  have hs (n : ℕ) : μ {n} = 1 + (n : ENNReal)⁻¹ := by simp [μ]
  obtain ⟨A, -, hA⟩ := (h ℕ μ).closure_subset (mem_closure_of_tendsto
    (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.const_add 1)
    (.of_forall fun n => ⟨{n}, measurableSet_singleton n, hs n⟩))
  rcases A.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · simp at hA
  · have := measure_mono (μ := μ) (Set.singleton_subset_iff.2 hn)
    rw [hs, hA] at this
    exact this.not_gt (ENNReal.lt_add_right ENNReal.one_ne_top (by simp))

end OMA.P_mo_160338_c2

theorem OMA.solution : type_of% @OMA.S_mo_160338_c2.main :=
  ⟨fun _ _ s => OMA.P_mo_160338_c2.signed_closed s, OMA.P_mo_160338_c2.parent⟩
