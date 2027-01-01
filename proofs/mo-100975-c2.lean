import OMAStatements.S_mo_100975_c2
import Mathlib

open MeasureTheory Filter Topology
open scoped symmDiff

namespace MSBall
open OMA.S_mo_100975_c2

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

lemma inner (U W : MSets X) (r : ENNReal) (h : W ∈ ball μ U r) :
    0 < r - μ (U.val ∆ W.val) ∧ ball μ W (r - μ (U.val ∆ W.val)) ⊆ ball μ U r := by
  refine ⟨tsub_pos_of_lt h, fun Z hZ => ?_⟩
  have h1 : μ (W.val ∆ Z.val) < r - μ (U.val ∆ W.val) := hZ
  exact lt_of_le_of_lt (measure_symmDiff_le _ _ _) (lt_tsub_iff_left.1 h1)

lemma self_mem (W : MSets X) {r : ENNReal} (h : 0 < r) : W ∈ ball μ W r := by
  simpa [ball] using h

lemma basis : @TopologicalSpace.IsTopologicalBasis _ (ballTopology μ) (balls μ) := by
  let _ := ballTopology μ
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨U, r, rfl⟩ _ ⟨V, s, rfl⟩ W ⟨h1, h2⟩
    obtain ⟨p1, q1⟩ := inner μ U W r h1
    obtain ⟨p2, q2⟩ := inner μ V W s h2
    refine ⟨_, ⟨W, min (r - μ (U.val ∆ W.val)) (s - μ (V.val ∆ W.val)), rfl⟩,
      self_mem μ W (lt_min p1 p2), fun Z hZ => ⟨q1 ?_, q2 ?_⟩⟩
    · exact lt_of_lt_of_le (show μ _ < _ from hZ) (min_le_left _ _)
    · exact lt_of_lt_of_le (show μ _ < _ from hZ) (min_le_right _ _)
  · refine Set.eq_univ_of_forall fun W => ⟨_, ⟨W, 1, rfl⟩, self_mem μ W one_pos⟩

lemma isOpen_ball (U : MSets X) (r : ENNReal) : @IsOpen _ (ballTopology μ) (ball μ U r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, r, rfl⟩

/-- Every open set around `U` contains a ball centred at `U`. -/
lemma exists_ball {S : Set (MSets X)} (hS : @IsOpen _ (ballTopology μ) S) {U : MSets X} (hU : U ∈ S) :
    ∃ r : ENNReal, 0 < r ∧ ball μ U r ⊆ S := by
  let _ := ballTopology μ
  obtain ⟨_, ⟨W, r, rfl⟩, h1, h2⟩ := (basis μ).exists_subset_of_mem_open hU hS
  obtain ⟨p, q⟩ := inner μ W U r h1
  exact ⟨_, p, q.trans h2⟩

lemma half (U V : MSets X) (h : μ (U.val ∆ V.val) = 0) (S : Set (MSets X))
    (hS : @IsOpen _ (ballTopology μ) S) (hU : U ∈ S) : V ∈ S := by
  obtain ⟨r, hr, h2⟩ := exists_ball μ hS hU
  apply h2
  change μ (U.val ∆ V.val) < r
  rwa [h]

lemma complete (U : ℕ → MSets X)
    (h : ∀ ε : ENNReal, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, μ ((U m).val ∆ (U n).val) < ε) :
    ∃ V : MSets X, ∀ ε : ENNReal, 0 < ε → ∃ N, ∀ n ≥ N, μ (V.val ∆ (U n).val) < ε := by
  obtain ⟨δ, δpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero (α := ENNReal)) ℕ
  choose N hN using fun k => h (δ k) (δpos k)
  let g : ℕ → ℕ := fun k => (Finset.range (k+1)).sup fun i => N i + i
  have hg : ∀ k, N k ≤ g k := fun k =>
    (Nat.le_add_right _ k).trans (Finset.le_sup (f := fun i => N i + i) (by simp))
  have hg' : ∀ k, k ≤ g k := fun k =>
    (Nat.le_add_left _ (N k)).trans (Finset.le_sup (f := fun i => N i + i) (by simp))
  have hmono : ∀ k, g k ≤ g (k+1) := fun k => Finset.sup_mono (by simp)
  have hstep : ∀ k, μ ((U (g k)).val ∆ (U (g (k+1))).val) < δ k := fun k =>
    hN k _ (hg k) _ ((hg k).trans (hmono k))
  let A : ℕ → Set X := fun k => (U (g k)).val ∆ (U (g (k+1))).val
  let V : Set X := ⋃ n, ⋂ k, (U (g (n + k))).val
  have hVm : MeasurableSet V := .iUnion fun n => .iInter fun k => (U _).2
  have hsub : ∀ n, V ∆ (U (g n)).val ⊆ ⋃ k, A (k + n) := by
    intro n x hx
    by_contra hc
    simp only [Set.mem_iUnion, not_exists] at hc
    have hconst : ∀ k, (x ∈ (U (g (k + n))).val ↔ x ∈ (U (g n)).val) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hc k
        rw [← ih]
        simp only [A, Set.mem_symmDiff] at this
        rw [show k + 1 + n = k + n + 1 by ring]
        tauto
    have : x ∈ V ↔ x ∈ (U (g n)).val := by
      simp only [V, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · rintro ⟨m, hm⟩
        exact (hconst m).1 (by simpa [add_comm] using hm n)
      · intro hx
        exact ⟨n, fun k => by rw [add_comm]; exact (hconst k).2 hx⟩
    rw [Set.mem_symmDiff] at hx
    tauto
  have htail : Tendsto (fun n => ∑' k, δ (k + n)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add δ (hδ.trans ENNReal.one_lt_top).ne
  refine ⟨⟨V, hVm⟩, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn1⟩ := ((tendsto_order.1 htail).2 _ hε2).exists_forall_of_atTop
  obtain ⟨M, hM⟩ := h _ hε2
  refine ⟨M, fun m hm => ?_⟩
  have h1 : μ (V ∆ (U (g (max n M))).val) < ε/2 :=
    calc μ (V ∆ (U (g (max n M))).val) ≤ μ (⋃ k, A (k+max n M)) := measure_mono (hsub _)
      _ ≤ ∑' k, μ (A (k+max n M)) := measure_iUnion_le _
      _ ≤ ∑' k, δ (k+max n M) := ENNReal.tsum_le_tsum fun k => (hstep _).le
      _ < ε/2 := hn1 _ (le_max_left _ _)
  have h2 := hM (g (max n M)) ((le_max_right _ _).trans (hg' _)) m hm
  calc μ (V ∆ (U m).val) ≤ _ := measure_symmDiff_le _ (U (g (max n M))).val _
    _ < ε/2 + ε/2 := ENNReal.add_lt_add h1 h2
    _ = ε := ENNReal.add_halves ε

end MSBall

open OMA.S_mo_100975_c2 MSBall in
theorem OMA.solution : type_of% @OMA.S_mo_100975_c2.main := by
  intro X _ μ
  refine ⟨basis μ, ?_, ?_, ?_, ?_⟩
  · intro U V
    constructor
    · intro h
      by_contra hc
      have := (h _ (isOpen_ball μ U _)).1 (self_mem μ U (pos_iff_ne_zero.2 hc))
      exact lt_irrefl _ (show μ (U.val ∆ V.val) < μ (U.val ∆ V.val) from this)
    · intro h S hS
      exact ⟨half μ U V h S hS, half μ V U (by rwa [symmDiff_comm]) S hS⟩
  · intro U h
    obtain ⟨V, hV⟩ := complete μ U h
    refine ⟨V, ?_⟩
    let _ := ballTopology μ
    rw [tendsto_nhds]
    intro S hS hVS
    obtain ⟨r, hr, h2⟩ := exists_ball μ hS hVS
    obtain ⟨N, hN⟩ := hV r hr
    exact mem_atTop_sets.2 ⟨N, fun n hn => h2 (hN n hn)⟩
  · intro U U' V V'
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x
    simp only [Set.mem_symmDiff, Set.mem_union]
    tauto
  · intro h
    have hu : 0 < μ Set.univ := by
      rw [pos_iff_ne_zero]; simpa using h
    refine ⟨_, isOpen_ball μ ⟨Set.univ, .univ⟩ (μ Set.univ), ⟨_, self_mem μ _ hu⟩, ?_⟩
    simp [ball, symmDiff_def]
