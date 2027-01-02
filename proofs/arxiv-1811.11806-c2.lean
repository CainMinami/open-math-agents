import OMAStatements.S_arxiv_1811_11806_c2

/-!
# Proof of core theorems of arXiv:1811.11806

Self-contained Lean 4 proof of `OMA.S_arxiv_1811_11806_c2.main` covering
Theorem 2.1, Proposition 1.4, Section 1.1 remarks, Proposition 3.3,
Lemma 3.4, Proposition 1.5, Lemma 3.5, Lemma 3.6, Lemma 5.4, Lemma 6.3,
Lemma 6.4, and the matching-polytope inequalities for Theorems 2.7 and 6.1
from Kelly and Postle (https://arxiv.org/abs/1811.11806).
-/

open scoped BigOperators
open MeasureTheory

namespace OMA.P_arxiv_1811_11806_c2

open OMA.S_arxiv_1811_11806_c2

/-! ## Section 1: Atomless Lebesgue measure partition helpers -/

private lemma exists_subset_volume_eq {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {r : ℝ} (hr0 : 0 ≤ r) (hrA : ENNReal.ofReal r ≤ volume A) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ A ∧ volume B = ENNReal.ofReal r := by
  by_cases h0 : r = 0
  · subst h0; exact ⟨∅, MeasurableSet.empty, Set.empty_subset A, by simp⟩
  have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
  let total : ℝ := (volume A).toReal
  have htot_eq : ENNReal.ofReal total = volume A := ENNReal.ofReal_toReal hAfin
  have hr_le_tot : r ≤ total := by
    have := (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp (htot_eq ▸ hrA)
    exact this
  by_cases heq : r = total
  · subst heq; exact ⟨A, hAm, Set.Subset.rfl, htot_eq.symm⟩
  have hr_lt_tot : r < total := lt_of_le_of_ne hr_le_tot heq
  let F : ℝ → ℝ := fun t => (volume (A ∩ Set.Iic t)).toReal
  have hF_fin : ∀ t : ℝ, volume (A ∩ Set.Iic t) ≠ ⊤ :=
    fun t => ne_top_of_le_ne_top hAfin (measure_mono Set.inter_subset_left)
  have hF_mono : Monotone F := fun a b hab =>
    ENNReal.toReal_mono (hF_fin b) (measure_mono (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hab)))
  have hF_lip : ∀ a b : ℝ, a ≤ b → F b - F a ≤ b - a := by
    intro a b hab
    have hsplit : A ∩ Set.Iic b = (A ∩ Set.Iic a) ∪ (A ∩ Set.Ioc a b) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hxA, hxb⟩
        by_cases hxa : x ≤ a
        · exact Or.inl ⟨hxA, hxa⟩
        · exact Or.inr ⟨hxA, lt_of_not_ge hxa, hxb⟩
      · rintro (⟨hxA, hxa⟩ | ⟨hxA, _, hxb⟩)
        · exact ⟨hxA, le_trans hxa hab⟩
        · exact ⟨hxA, hxb⟩
    have hle : volume (A ∩ Set.Iic b) ≤ volume (A ∩ Set.Iic a) + volume (A ∩ Set.Ioc a b) := by
      rw [hsplit]; exact measure_union_le _ _
    have hIoc : volume (A ∩ Set.Ioc a b) ≤ ENNReal.ofReal (b - a) :=
      le_trans (measure_mono Set.inter_subset_right) (by rw [Real.volume_Ioc])
    have hfin1 := hF_fin a
    have hfin2 : volume (A ∩ Set.Ioc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIoc
    have hreal : F b ≤ F a + (volume (A ∩ Set.Ioc a b)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
      rwa [ENNReal.toReal_add hfin1 hfin2] at this
    have hIoc_r : (volume (A ∩ Set.Ioc a b)).toReal ≤ b - a := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hIoc
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at this
    linarith
  have hF_cont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (hF_mono hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith [hF_lip a b hab]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith [hF_lip b a hba]
  -- Find a with F a ≤ r via tendsto_measure_iInter_atTop
  have hbot : Filter.Tendsto (fun n : ℕ => volume (A ∩ Set.Iic (-(n : ℝ)))) Filter.atTop (nhds 0) := by
    have hanti : Antitone (fun n : ℕ => A ∩ Set.Iic (-(n : ℝ))) := fun m n hmn =>
      Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hmn))))
    have hemp : (⋂ n : ℕ, A ∩ Set.Iic (-(n : ℝ))) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      intro h; obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      linarith [(h n).2]
    have hmeas : ∀ n : ℕ, NullMeasurableSet (A ∩ Set.Iic (-(n : ℝ))) volume :=
      fun n => (hAm.inter measurableSet_Iic).nullMeasurableSet
    have hfin0 : ∃ n : ℕ, volume (A ∩ Set.Iic (-(n : ℝ))) ≠ ⊤ := ⟨0, by simpa using hF_fin 0⟩
    have htend := tendsto_measure_iInter_atTop hmeas hanti hfin0
    rw [hemp, measure_empty] at htend
    exact htend
  have htop : Filter.Tendsto (fun n : ℕ => volume (A ∩ Set.Iic (n : ℝ))) Filter.atTop (nhds (volume A)) := by
    have hmono : Monotone (fun n : ℕ => A ∩ Set.Iic (n : ℝ)) := fun m n hmn =>
      Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr (by exact_mod_cast hmn))
    have hunion : (⋃ n : ℕ, A ∩ Set.Iic (n : ℝ)) = A := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hx, hn⟩
    have htend := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion] at htend
    exact htend
  have hna : ∃ n : ℕ, F (-(n : ℝ)) ≤ r := by
    have hmem : ∀ᶠ n : ℕ in Filter.atTop, volume (A ∩ Set.Iic (-(n : ℝ))) < ENNReal.ofReal r :=
      hbot.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos))
    obtain ⟨n, hn⟩ := hmem.exists
    refine ⟨n, le_of_lt ?_⟩
    have := (ENNReal.toReal_lt_toReal (hF_fin (-(n : ℝ))) ENNReal.ofReal_ne_top).mpr hn
    rwa [ENNReal.toReal_ofReal hr0] at this
  have hnb : ∃ n : ℕ, r ≤ F (n : ℝ) := by
    have hmem : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal r < volume (A ∩ Set.Iic (n : ℝ)) :=
      htop.eventually (lt_mem_nhds (by rw [← htot_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr0 hr_lt_tot)).mpr hr_lt_tot))
    obtain ⟨n, hn⟩ := hmem.exists
    refine ⟨n, le_of_lt ?_⟩
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hF_fin (n : ℝ))).mpr hn
    rwa [ENNReal.toReal_ofReal hr0] at this
  obtain ⟨na, hna'⟩ := hna
  obtain ⟨nb, hnb'⟩ := hnb
  have hab : -(na : ℝ) ≤ (nb : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) na, Nat.cast_nonneg (α := ℝ) nb]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hF_cont.continuousOn ⟨hna', hnb'⟩
  refine ⟨A ∩ Set.Iic t, hAm.inter measurableSet_Iic, Set.inter_subset_left, ?_⟩
  rw [← ht, ENNReal.ofReal_toReal (hF_fin t)]

private lemma exists_partition_of_measurable {α : Type} [Fintype α] {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) (w : α → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hsum : ENNReal.ofReal (∑ i, w i) ≤ volume A) :
    ∃ P : α → Set ℝ,
      (∀ i, MeasurableSet (P i)) ∧
      (∀ i, P i ⊆ A) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i, volume (P i) = ENNReal.ofReal (w i)) := by
  classical
  have hfin : ∀ n : ℕ, ∀ (A : Set ℝ), MeasurableSet A → volume A ≠ ⊤ →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ENNReal.ofReal (∑ i, w i) ≤ volume A →
      ∃ P : Fin n → Set ℝ,
        (∀ i, MeasurableSet (P i)) ∧
        (∀ i, P i ⊆ A) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ i, volume (P i) = ENNReal.ofReal (w i)) := by
    intro n
    induction n with
    | zero =>
      intro A _ _ _ _ _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro A hAm hAfin w hw0 hsum
      have hsum_split : ∑ i : Fin (m + 1), w i = w 0 + ∑ i : Fin m, w i.succ := Fin.sum_univ_succ w
      have h0_le : ENNReal.ofReal (w 0) ≤ volume A :=
        le_trans (ENNReal.ofReal_le_ofReal (by
          rw [hsum_split]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun i _ => hw0 i.succ])) hsum
      obtain ⟨B, hBm, hBA, hBvol⟩ := exists_subset_volume_eq hAm hAfin (hw0 0) h0_le
      have hrem_m : MeasurableSet (A \ B) := hAm.diff hBm
      have hrem_fin : volume (A \ B) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono Set.diff_subset)
      have hrem_vol : volume (A \ B) = volume A - volume B :=
        measure_diff hBA hBm.nullMeasurableSet (by rw [hBvol]; exact ENNReal.ofReal_ne_top)
      have hrest_le : ENNReal.ofReal (∑ i : Fin m, w i.succ) ≤ volume (A \ B) := by
        rw [hrem_vol, hBvol]
        refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
        rw [← ENNReal.ofReal_add (hw0 0) (Finset.sum_nonneg fun i _ => hw0 i.succ), ← hsum_split]
        exact hsum
      obtain ⟨P', hP'm, hP'sub, hP'disj, hP'vol⟩ :=
        ih (A \ B) hrem_m hrem_fin (fun i => w i.succ) (fun i => hw0 i.succ) hrest_le
      refine ⟨Fin.cons B P', ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hBm hP'm i
      · intro i; refine Fin.cases hBA (fun j => (hP'sub j).trans Set.diff_subset) i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro hij; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · exact Set.disjoint_left.mpr fun x hxB hxP => (hP'sub j' hxP).2 hxB
        · intro hij; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact Set.disjoint_left.mpr fun x hxP hxB => (hP'sub i' hxP).2 hxB
          · exact hP'disj i' j' (fun h => hij (congrArg Fin.succ h))
      · intro i; refine Fin.cases hBvol hP'vol i
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hsum_e : ∑ j : Fin (Fintype.card α), w (e.symm j) = ∑ i : α, w i :=
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  obtain ⟨P, hPm, hPsub, hPdisj, hPvol⟩ :=
    hfin (Fintype.card α) A hAm hAfin (fun j => w (e.symm j)) (fun j => hw0 _) (by rwa [hsum_e])
  refine ⟨fun i => P (e i), fun i => hPm _, fun i => hPsub _,
    fun i j hij => hPdisj _ _ (fun h => hij (e.injective h)),
    fun i => by simpa using hPvol (e i)⟩

private lemma truncate_lists_finite {V : Type} [Fintype V] (L : V → Set ℝ)
    (hLm : ∀ v, MeasurableSet (L v)) (B : ℝ) :
    ∃ L' : V → Set ℝ,
      (∀ v, MeasurableSet (L' v)) ∧
      (∀ v, L' v ⊆ L v) ∧
      (∀ v, volume (L' v) ≠ ⊤) ∧
      (∀ v, volume (L v) ≠ ⊤ → L' v = L v) ∧
      (∀ v, volume (L v) = ⊤ → ENNReal.ofReal B ≤ volume (L' v)) := by
  have hex : ∀ v : V, ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ L v ∧ volume S ≠ ⊤ ∧
      (volume (L v) ≠ ⊤ → S = L v) ∧
      (volume (L v) = ⊤ → ENNReal.ofReal B ≤ volume S) := by
    intro v
    by_cases hfin : volume (L v) = ⊤
    · have hmono : Monotone (fun n : ℕ => L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) := fun m n hmn =>
        Set.inter_subset_inter_right (L v) (Set.Icc_subset_Icc
          (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hmn)) (by exact_mod_cast hmn))
      have hunion : (⋃ n : ℕ, L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) = L v := by
        ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_, hx, _⟩; exact hx
        · intro hx; obtain ⟨n, hn⟩ := exists_nat_ge |x|
          have h := abs_le.mp hn; exact ⟨n, hx, h.1, h.2⟩
      have htop : Filter.Tendsto (fun n : ℕ => volume (L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ)))
          Filter.atTop (nhds ⊤) := by
        have htend := tendsto_measure_iUnion_atTop (μ := volume) hmono
        rw [hunion, hfin] at htend
        exact htend
      have hev : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal B < volume (L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
        htop.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
      obtain ⟨n, hn⟩ := hev.exists
      have hSfin : volume (L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      exact ⟨L v ∩ Set.Icc (-(n : ℝ)) (n : ℝ), (hLm v).inter measurableSet_Icc,
        Set.inter_subset_left, hSfin, fun h => absurd hfin h, fun _ => le_of_lt hn⟩
    · exact ⟨L v, hLm v, Set.Subset.rfl, hfin, fun _ => rfl, fun h => absurd h hfin⟩
  exact ⟨fun v => Classical.choose (hex v),
    fun v => (Classical.choose_spec (hex v)).1,
    fun v => (Classical.choose_spec (hex v)).2.1,
    fun v => (Classical.choose_spec (hex v)).2.2.1,
    fun v => (Classical.choose_spec (hex v)).2.2.2.1,
    fun v => (Classical.choose_spec (hex v)).2.2.2.2⟩

private def vennAtom {V : Type} [Fintype V] [DecidableEq V] (L : V → Set ℝ) (T : Finset V) : Set ℝ :=
  (⋂ v ∈ T, L v) \ (⋃ v ∈ Tᶜ, L v)

private lemma vennAtom_measurable {V : Type} [Fintype V] [DecidableEq V]
    {L : V → Set ℝ} (hLm : ∀ v, MeasurableSet (L v)) (T : Finset V) :
    MeasurableSet (vennAtom L T) :=
  (MeasurableSet.biInter (Finset.countable_toSet T) fun v _ => hLm v).diff
    (MeasurableSet.biUnion (Finset.countable_toSet Tᶜ) fun v _ => hLm v)

private lemma vennAtom_pairwiseDisjoint {V : Type} [Fintype V] [DecidableEq V]
    (L : V → Set ℝ) {T₁ T₂ : Finset V} (hne : T₁ ≠ T₂) :
    Disjoint (vennAtom L T₁) (vennAtom L T₂) := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
  apply hne; ext v; constructor <;> intro hv
  · by_contra hv2
    exact hx2.2 (Set.mem_biUnion (Finset.mem_compl.mpr hv2) (Set.mem_iInter₂.mp hx1.1 v hv))
  · by_contra hv1
    exact hx1.2 (Set.mem_biUnion (Finset.mem_compl.mpr hv1) (Set.mem_iInter₂.mp hx2.1 v hv))

private lemma vennAtom_subset {V : Type} [Fintype V] [DecidableEq V]
    (L : V → Set ℝ) {T : Finset V} {v : V} (hv : v ∈ T) :
    vennAtom L T ⊆ L v :=
  fun _ hx => Set.mem_iInter₂.mp hx.1 v hv

private lemma biUnion_eq_vennAtom_union {V : Type} [Fintype V] [DecidableEq V]
    (L : V → Set ℝ) (S : Finset V) :
    (⋃ v ∈ S, L v) = ⋃ T ∈ Finset.univ.filter (fun T : Finset V => (T ∩ S).Nonempty), vennAtom L T := by
  classical
  ext x; constructor
  · intro hx
    obtain ⟨v, hvS, hxv⟩ := Set.mem_iUnion₂.mp hx
    let T : Finset V := Finset.univ.filter (fun u => x ∈ L u)
    refine Set.mem_iUnion₂.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hvS⟩⟩, ?_⟩
    refine ⟨Set.mem_iInter₂.mpr fun u hu => (Finset.mem_filter.mp hu).2, ?_⟩
    intro hu
    obtain ⟨u, huC, hxu⟩ := Set.mem_iUnion₂.mp hu
    exact (Finset.mem_compl.mp huC) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩)
  · intro hx
    obtain ⟨T, hTf, hxT⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hvTS⟩ := (Finset.mem_filter.mp hTf).2
    exact Set.mem_iUnion₂.mpr ⟨v, (Finset.mem_inter.mp hvTS).2,
      vennAtom_subset L (Finset.mem_inter.mp hvTS).1 hxT⟩

private lemma volume_biUnion_venn {V : Type} [Fintype V] [DecidableEq V]
    {L : V → Set ℝ} (hLm : ∀ v, MeasurableSet (L v)) (S : Finset V) :
    volume (⋃ v ∈ S, L v) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset V => (T ∩ S).Nonempty), volume (vennAtom L T) := by
  rw [biUnion_eq_vennAtom_union L S]
  exact measure_biUnion_finset
    (fun T₁ _ T₂ _ hne => vennAtom_pairwiseDisjoint L hne)
    (fun T _ => vennAtom_measurable hLm T)

/-! ## Section 2: Proposition 1.4 (`equivalent definitions`) -/

private lemma prop14_b_imp_a {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hf : HasDiscreteFColoring G f) : HasAnalyticFColoring G f := by
  obtain ⟨N, hNpos, _, colors, hcard, hdisj⟩ := hf
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let cell : Fin N → Set ℝ := fun j => Set.Ico ((j.1 : ℝ) / N) (((j.1 : ℝ) + 1) / N)
  let φ : V → Set ℝ := fun v => ⋃ j ∈ colors v, cell j
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro v; exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Ico
  · intro v x hx
    obtain ⟨j, _, hj1, hj2⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨le_trans (by positivity) hj1, le_of_lt (lt_of_lt_of_le hj2 ?_)⟩
    rw [div_le_one hNposR]; exact_mod_cast j.isLt
  · intro v
    have hpw : (colors v : Set (Fin N)).PairwiseDisjoint cell := by
      intro i _ j _ hij
      change Disjoint _ _
      refine Set.disjoint_left.mpr fun x ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ => ?_
      have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne this with hlt | hgt
      · have hle : ((i.1 : ℝ) + 1) / N ≤ (j.1 : ℝ) / N := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : ((j.1 : ℝ) + 1) / N ≤ (i.1 : ℝ) / N := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    have hvol : volume (φ v) = ∑ j ∈ colors v, volume (cell j) :=
      measure_biUnion_finset hpw fun _ _ => measurableSet_Ico
    have hcell : ∀ j : Fin N, volume (cell j) = ENNReal.ofReal (1 / (N : ℝ)) := by
      intro j
      change volume (Set.Ico _ _) = _
      rw [Real.volume_Ico]
      congr 1; field_simp [ne_of_gt hNposR]; ring
    rw [hvol]
    simp_rw [hcell, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : (N : ℝ) * (f v : ℝ) ≤ ((colors v).card : ℝ) := by exact_mod_cast hcard v
    have : (f v : ℝ) ≤ ((colors v).card : ℝ) / (N : ℝ) := (le_div_iff₀ hNposR).mpr (by linarith)
    simpa [div_eq_mul_inv] using this
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hxu hxv => ?_
    obtain ⟨i, hi, hi1, hi2⟩ := Set.mem_iUnion₂.mp hxu
    obtain ⟨j, hj, hj1, hj2⟩ := Set.mem_iUnion₂.mp hxv
    by_cases hij : i = j
    · subst hij; exact Finset.disjoint_left.mp (hdisj u v huv) hi hj
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((i.1 : ℝ) + 1) / N ≤ (j.1 : ℝ) / N := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : ((j.1 : ℝ) + 1) / N ≤ (i.1 : ℝ) / N := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
        linarith

private lemma prop14_a_imp_e {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hf : HasAnalyticFColoring G f) : HasWeightedIndep G f := by
  classical
  obtain ⟨φ, hφm, hφsub, hφvol, hφdisj⟩ := hf
  intro w hw0
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hIcc_vol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hfin : ∀ v : V, volume (φ v) ≠ ⊤ :=
    fun v => ne_top_of_le_ne_top (by rw [hIcc_vol]; simp) (measure_mono (hφsub v))
  have hind : ∀ x : ℝ, G.IsIndepSet (↑(Finset.univ.filter fun v : V => x ∈ φ v) : Set V) := by
    intro x u hu v hv _ hadj
    exact Set.disjoint_left.mp (hφdisj u v hadj)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  by_contra hno; push Not at hno
  let g : ℝ → ℝ := fun x => ∑ v : V, w v * Set.indicator (φ v) (fun _ => (1 : ℝ)) x
  have hgm : Measurable g :=
    Finset.measurable_sum _ fun v _ => (measurable_const.indicator (hφm v)).const_mul (w v)
  have hg_lt : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x < ∑ v : V, w v * (f v : ℝ) := by
    intro x _
    let I := Finset.univ.filter fun v : V => x ∈ φ v
    have hgx : g x = ∑ v ∈ I, w v := by
      dsimp only [g]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hx : x ∈ φ v <;> simp [Set.indicator, hx]
    rw [hgx]; exact hno I (hind x)
  have hgi : ∀ v : V, Integrable (fun x => w v * Set.indicator (φ v) (fun _ => (1 : ℝ)) x) μ := by
    intro v
    have hi : Integrable (Set.indicator (φ v) (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff (hφm v)).mpr (integrableOn_const (hs := hfin v))
    exact (hi.const_mul (w v)).mono_measure Measure.restrict_le_self
  have hge : ∑ v : V, w v * (f v : ℝ) ≤ ∫ x, g x ∂μ := by
    rw [integral_finset_sum _ fun v _ => hgi v]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [integral_const_mul]
    have hset : ∫ x, Set.indicator (φ v) (fun _ => (1 : ℝ)) x ∂μ = (volume (φ v)).toReal := by
      rw [integral_indicator (hφm v), integral_const, smul_eq_mul, mul_one]
      have : μ (φ v) = volume (φ v) := by
        simp [μ, Measure.restrict_apply (hφm v), Set.inter_eq_left.mpr (hφsub v)]
      simp [Measure.real, this]
    rw [hset]
    have hfv : (f v : ℝ) ≤ (volume (φ v)).toReal := by
      by_cases h0 : (f v : ℝ) ≤ 0
      · exact le_trans h0 ENNReal.toReal_nonneg
      · have := ENNReal.toReal_mono (hfin v) (hφvol v)
        rwa [ENNReal.toReal_ofReal (le_of_not_ge h0)] at this
    exact mul_le_mul_of_nonneg_left hfv (hw0 v)
  have hconst_int : Integrable (fun _ : ℝ => ∑ v : V, w v * (f v : ℝ)) μ :=
    integrable_const _
  have hg_int : Integrable g μ := integrable_finset_sum _ fun v _ => hgi v
  have hμ_pos : 0 < μ Set.univ := by simp [μ, hIcc_vol]
  have hdiff_int : Integrable (fun x => (∑ v : V, w v * (f v : ℝ)) - g x) μ := hconst_int.sub hg_int
  have hdiff_pos : ∀ᵐ x ∂μ, 0 < (∑ v : V, w v * (f v : ℝ)) - g x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx => sub_pos.mpr (hg_lt x hx)
  have hdiff_nn : 0 ≤ᵐ[μ] fun x => (∑ v : V, w v * (f v : ℝ)) - g x :=
    hdiff_pos.mono fun _ h => le_of_lt h
  have hint_pos : 0 < ∫ x, ((∑ v : V, w v * (f v : ℝ)) - g x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    have hsupp : ∀ᵐ x ∂μ, x ∈ Function.support (fun x => (∑ v : V, w v * (f v : ℝ)) - g x) :=
      hdiff_pos.mono fun _ h => ne_of_gt h
    have : μ (Function.support (fun x => (∑ v : V, w v * (f v : ℝ)) - g x)) = μ Set.univ :=
      measure_congr (Filter.eventuallyEq_univ.mpr hsupp)
    rw [this]; exact hμ_pos
  rw [integral_sub hconst_int hg_int, integral_const] at hint_pos
  simp [Measure.real, μ, hIcc_vol] at hint_pos
  linarith

private lemma prop14_e_imp_d {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (he : HasWeightedIndep G f) :
    InStableSetPolytope G f := by
  classical
  let Ind := {I : Finset V // G.IsIndepSet (I : Set V)}
  let simpSet : Set (Ind → ℝ) := {p | (∀ I, 0 ≤ p I) ∧ ∑ I, p I = 1}
  let eval : (Ind → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun p v => ∑ I : Ind, p I * (if v ∈ I.1 then (1 : ℝ) else 0)
      map_add' := fun p q => by
        funext v; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let K : Set (V → ℝ) := eval '' simpSet
  have hsimp_compact : IsCompact simpSet := by
    have hcl : IsClosed simpSet := by
      have heq : simpSet = (⋂ I : Ind, {p : Ind → ℝ | 0 ≤ p I}) ∩ {p | ∑ I : Ind, p I = 1} := by
        ext p; simp [simpSet]
      rw [heq]
      exact IsClosed.inter
        (isClosed_iInter fun I => isClosed_le continuous_const (continuous_apply I))
        (isClosed_eq (continuous_finset_sum _ fun I _ => continuous_apply I) continuous_const)
    have hsub : simpSet ⊆ Set.univ.pi fun _ : Ind => Set.Icc (0 : ℝ) 1 := by
      intro p ⟨hp0, hp1⟩ I _
      exact ⟨hp0 I, by linarith [Finset.single_le_sum (fun J _ => hp0 J) (Finset.mem_univ I)]⟩
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hK_compact : IsCompact K := hsimp_compact.image eval.toContinuousLinearMap.continuous
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩ _ ⟨q, ⟨hq0, hq1⟩, rfl⟩ a b ha hb hab
    refine ⟨a • p + b • q, ⟨fun I => add_nonneg (mul_nonneg ha (hp0 I)) (mul_nonneg hb (hq0 I)), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp1, hq1, mul_one, hab]
    · simp [map_add, map_smul]
  let fR : V → ℝ := fun v => (f v : ℝ)
  by_contra hnot
  have hnotK : fR ∉ K := by
    rintro ⟨p, ⟨hp0, hp1⟩, hp_eq⟩
    exact hnot ⟨p, hp0, hp1, fun v => (congrFun hp_eq v).symm⟩
  obtain ⟨ℓ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_compact.isClosed hnotK
  let w : V → ℝ := fun v => ℓ (Pi.single v 1)
  have hℓ_eq : ∀ x : V → ℝ, ℓ x = ∑ v : V, w v * x v := by
    intro x
    have hx : x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  let wpos : V → ℝ := fun v => max (w v) 0
  obtain ⟨I, hIind, hIge⟩ := he wpos (fun v => le_max_right _ _)
  let I' : Finset V := I.filter fun v => 0 ≤ w v
  have hI'ind : G.IsIndepSet (I' : Set V) :=
    hIind.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  let e' : Ind := ⟨I', hI'ind⟩
  let x' : V → ℝ := eval (fun J => if J = e' then 1 else 0)
  have hx'K : x' ∈ K :=
    ⟨fun J => if J = e' then 1 else 0,
      ⟨fun J => by by_cases hJ : J = e' <;> simp [hJ],
       by rw [Finset.sum_eq_single e'] <;> simp⟩, rfl⟩
  have hℓx' : ℓ x' = ∑ v ∈ I', w v := by
    rw [hℓ_eq]
    have hx'v : ∀ v : V, x' v = if v ∈ I' then (1 : ℝ) else 0 := by
      intro v; dsimp only [x', eval, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single e']
      · simp [e']
      · intro J _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hx'v, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]; simp
  have hsum_eq : ∑ v ∈ I', w v = ∑ v ∈ I, wpos v := by
    dsimp only [I', wpos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 ≤ w v
    · simp [hv, max_eq_left hv]
    · simp [hv, max_eq_right (le_of_not_ge hv)]
  have hle_pos : ℓ fR ≤ ∑ v : V, wpos v * fR v := by
    rw [hℓ_eq]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Rat.cast_nonneg.mpr (hf0 v).1)
  linarith [hlt x' hx'K, hgt, hℓx', hsum_eq, hIge, hle_pos]

private lemma prop14_d_imp_c {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hd : InStableSetPolytope G f) : HasIndepDist G f := by
  obtain ⟨p, hp0, hp1, hpeq⟩ := hd
  refine ⟨p, hp0, hp1, fun v => le_of_eq ?_⟩
  rw [hpeq v]
  refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring

private lemma prop14_c_imp_d {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hc : HasIndepDist G f) : InStableSetPolytope G f := by
  classical
  have hd : HasWeightedIndep G f := by
    obtain ⟨p, hp0, hp1, hple⟩ := hc
    intro w hw0
    have hsum_le : ∑ v : V, w v * (f v : ℝ) ≤ ∑ I : {I : Finset V // G.IsIndepSet (I : Set V)},
        p I * (∑ v ∈ I.1, w v) := by
      calc ∑ v : V, w v * (f v : ℝ)
          ≤ ∑ v : V, w v * (∑ I, if v ∈ I.1 then p I else 0) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hple v) (hw0 v)
        _ = ∑ v : V, ∑ I, p I * (if v ∈ I.1 then w v else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
        _ = ∑ I, p I * (∑ v : V, if v ∈ I.1 then w v else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ I, p I * (∑ v ∈ I.1, w v) := by
            refine Finset.sum_congr rfl fun I _ => by congr 1; rw [← Finset.sum_filter]; simp
    by_contra hno; push Not at hno
    have hlt : ∑ I : {I : Finset V // G.IsIndepSet (I : Set V)}, p I * (∑ v ∈ I.1, w v) <
        ∑ v : V, w v * (f v : ℝ) := by
      calc ∑ I, p I * (∑ v ∈ I.1, w v)
          < ∑ I, p I * (∑ v : V, w v * (f v : ℝ)) := by
            obtain ⟨I0, hI0⟩ : ∃ I0, 0 < p I0 := by
              by_contra hall; push Not at hall
              have : ∑ I, p I = 0 := Finset.sum_eq_zero fun I _ => le_antisymm (hall I) (hp0 I)
              linarith
            exact Finset.sum_lt_sum
              (fun I _ => mul_le_mul_of_nonneg_left (le_of_lt (hno I.1 I.2)) (hp0 I))
              ⟨I0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno I0.1 I0.2) hI0⟩
        _ = (∑ I, p I) * (∑ v : V, w v * (f v : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = ∑ v : V, w v * (f v : ℝ) := by rw [hp1, one_mul]
    linarith
  exact prop14_e_imp_d G f hf0 hd

private lemma prop14_d_imp_b {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hd : InStableSetPolytope G f) : HasDiscreteFColoring G f := by
  classical
  let Ind := {I : Finset V // G.IsIndepSet (I : Set V)}
  let Valid (p : Ind → ℝ) : Prop :=
    (∀ I, 0 ≤ p I) ∧ (∑ I, p I = 1) ∧
    ∀ v : V, (f v : ℝ) = ∑ I, p I * (if v ∈ I.1 then (1 : ℝ) else 0)
  -- Pick valid p minimizing support size
  let suppCard (p : Ind → ℝ) : ℕ := (Finset.univ.filter fun I : Ind => 0 < p I).card
  obtain ⟨k, ⟨p, hpV, hpk⟩, hkmin⟩ :=
    Nat.findX (p := fun k => ∃ p : Ind → ℝ, Valid p ∧ suppCard p = k)
      (by obtain ⟨p, hp1, hp2, hp3⟩ := hd; exact ⟨suppCard p, p, ⟨hp1, hp2, hp3⟩, rfl⟩)
  let S : Finset Ind := Finset.univ.filter fun I : Ind => 0 < p I
  let cQ : S → Option V → ℚ := fun I r =>
    match r with
    | none => 1
    | some v => if v ∈ I.1.1 then 1 else 0
  let cR : S → Option V → ℝ := fun I r => (cQ I r : ℝ)
  -- Columns on support S are linearly independent over ℝ
  have hliR : LinearIndependent ℝ cR := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne; push Not at hne
    obtain ⟨I0, hI0⟩ := hne
    have hno : ∀ b : S → ℝ, ∑ I : S, b I • cR I = 0 → (∃ I : S, 0 < b I) → False := by
      intro b hb ⟨Ib, hIb⟩
      let posS : Finset S := Finset.univ.filter fun I : S => 0 < b I
      have hpos_ne : posS.Nonempty := ⟨Ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIb⟩⟩
      obtain ⟨Im, hIm, hIm_min⟩ := posS.exists_min_image (fun I : S => p I.1 / b I) hpos_ne
      have hbIm : 0 < b Im := (Finset.mem_filter.mp hIm).2
      have hpIm : 0 < p Im.1 := (Finset.mem_filter.mp Im.2).2
      let t : ℝ := p Im.1 / b Im
      have ht_pos : 0 < t := div_pos hpIm hbIm
      let p' : Ind → ℝ := fun J => if hJ : J ∈ S then p J - t * b ⟨J, hJ⟩ else 0
      have hp'_nn : ∀ J : Ind, 0 ≤ p' J := by
        intro J; dsimp only [p']
        split_ifs with hJ
        · by_cases hbJ : 0 < b ⟨J, hJ⟩
          · have hle : t ≤ p J / b ⟨J, hJ⟩ := hIm_min ⟨J, hJ⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbJ⟩)
            have : t * b ⟨J, hJ⟩ ≤ p J := (le_div_iff₀ hbJ).mp hle
            linarith
          · have : t * b ⟨J, hJ⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (le_of_not_gt hbJ)
            linarith [(Finset.mem_filter.mp hJ).2]
        · exact le_refl 0
      have hsum_zero : ∀ r : Option V, ∑ I : S, b I * cR I r = 0 := by
        intro r
        have := congrFun hb r
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hp'_eq_zero : ∀ J : Ind, J ∉ S → p J = 0 := fun J hJ =>
        le_antisymm (by by_contra h; exact hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)) (hpV.1 J)
      have hp'_sum : ∑ J : Ind, p' J = 1 := by
        have h1 : ∑ J : Ind, p' J = ∑ J : S, (p J.1 - t * b J) := by
          rw [← Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => by simp [p', hJ]]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun I _ => by simp [p', I.2]
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : ∑ J : S, p J.1 = ∑ J : Ind, p J := by
          rw [Finset.sum_coe_sort S p]
          exact Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => hp'_eq_zero J hJ
        have h3 : ∑ J : S, b J = ∑ J : S, b J * cR J none :=
          Finset.sum_congr rfl fun J _ => by simp [cR, cQ]
        rw [h2, h3, hpV.2.1, hsum_zero none, mul_zero, sub_zero]
      have hp'_v : ∀ v : V, (f v : ℝ) = ∑ J : Ind, p' J * (if v ∈ J.1 then (1 : ℝ) else 0) := by
        intro v
        rw [hpV.2.2 v]
        have h1 : ∑ J : Ind, p' J * (if v ∈ J.1 then (1 : ℝ) else 0) =
            ∑ J : S, (p J.1 - t * b J) * (if v ∈ J.1.1 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => by simp [p', hJ]]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun J _ => by simp [p', J.2]
        have h2 : ∑ J : Ind, p J * (if v ∈ J.1 then (1 : ℝ) else 0) =
            ∑ J : S, p J.1 * (if v ∈ J.1.1 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => by simp [hp'_eq_zero J hJ]]
          exact (Finset.sum_attach S _).symm
        rw [h1, h2]
        have hsub : ∑ J : S, (p J.1 - t * b J) * (if v ∈ J.1.1 then (1 : ℝ) else 0) =
            ∑ J : S, p J.1 * (if v ∈ J.1.1 then (1 : ℝ) else 0) -
            t * ∑ J : S, b J * cR J (some v) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun J _ => by
            dsimp only [cR, cQ]; split_ifs <;> simp
        rw [hsub, hsum_zero (some v), mul_zero, sub_zero]
      have hp'_supp_lt : suppCard p' < k := by
        rw [← hpk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro J hJ
          have hpos : 0 < p' J := (Finset.mem_filter.mp hJ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnotS
          have : J ∉ S := fun h => hnotS (Finset.mem_filter.mp h).2
          simp [p', this] at hpos
        · intro heq
          have hmem : Im.1 ∈ Finset.univ.filter fun J : Ind => 0 < p' J := by
            rw [heq]; exact Im.2
          have hpos : 0 < p' Im.1 := (Finset.mem_filter.mp hmem).2
          simp [p', Im.2, t, div_mul_cancel₀ _ (ne_of_gt hbIm)] at hpos
      exact hkmin (suppCard p') hp'_supp_lt ⟨p', ⟨hp'_nn, hp'_sum, hp'_v⟩, rfl⟩
    rcases lt_or_gt_of_ne hI0 with hlt | hgt
    · exact hno (-a) (by
        ext r; have := congrFun ha r; simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply,
          Pi.zero_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib] at this ⊢; linarith)
        ⟨I0, by simp [hlt]⟩
    · exact hno a ha ⟨I0, hgt⟩
  -- Linear independence over ℚ and rationality of the unique solution
  let TQ : (S → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
    { toFun := fun q r => ∑ I : S, q I * cQ I r
      map_add' := fun q1 q2 => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by ext r; simp [mul_assoc, Finset.mul_sum] }
  let TR : (S → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := fun q r => ∑ I : S, q I * cR I r
      map_add' := fun q1 q2 => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by ext r; simp [mul_assoc, Finset.mul_sum] }
  have hliQ : LinearIndependent ℚ cQ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hqR : ∑ I : S, (q I : ℝ) • cR I = 0 := by
      ext r
      have := congrFun hq r
      have hc : (∑ I : S, (q I : ℝ) * (cQ I r : ℝ)) = ((∑ I : S, q I * cQ I r : ℚ) : ℝ) := by
        push_cast; rfl
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cR, hc] using congrArg (fun x : ℚ => (x : ℝ)) this
    have h0 := Fintype.linearIndependent_iff.mp hliR (fun I => (q I : ℝ)) hqR
    intro I; exact_mod_cast h0 I
  let bQ : Option V → ℚ := fun r => match r with | none => 1 | some v => f v
  let bR : Option V → ℝ := fun r => (bQ r : ℝ)
  have hTR_p : TR (fun I : S => p I.1) = bR := by
    ext r
    have hp_zero : ∀ J : Ind, J ∉ S → p J = 0 := fun J hJ =>
      le_antisymm (by by_contra h; exact hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)) (hpV.1 J)
    cases r with
    | none =>
      dsimp only [TR, bR, bQ, cR, cQ]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_one, mul_one]
      rw [Finset.sum_coe_sort S p, Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => hp_zero J hJ]
      exact hpV.2.1
    | some v =>
      dsimp only [TR, bR, bQ, cR, cQ]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∑ I : S, p I.1 * (((if v ∈ I.1.1 then (1 : ℚ) else 0) : ℚ) : ℝ) =
          ∑ J : Ind, p J * (if v ∈ J.1 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => by simp [hp_zero J hJ]]
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      have hcast_eq : ∑ I : S, p I.1 * ((if v ∈ I.1.1 then (1 : ℚ) else 0 : ℚ) : ℝ) =
          ∑ I : S, p I.1 * (if v ∈ I.1.1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      rw [show (∑ x : S, p x.1 * ↑(if v ∈ x.1.1 then (1 : ℚ) else 0)) =
        ∑ I : S, p I.1 * (((if v ∈ I.1.1 then (1 : ℚ) else 0) : ℚ) : ℝ) from rfl]
      exact h1.trans (hpV.2.2 v).symm
  have hbQ_mem : bQ ∈ LinearMap.range TQ := by
    by_contra hnot
    obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let α : Option V → ℚ := fun r => ψ (Pi.single r 1)
    have hα_col : ∀ I : S, ∑ r : Option V, α r * cQ I r = 0 := by
      intro I
      have hmem : cQ I ∈ LinearMap.range TQ :=
        ⟨Pi.single I 1, by
          funext r; dsimp only [TQ, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single I]
          · simp
          · intro J _ hne; simp [Pi.single_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
      have hz : ψ (cQ I) = 0 := by
        have := (Submodule.eq_bot_iff _).mp hψ_ker (ψ (cQ I)) ⟨cQ I, hmem, rfl⟩
        exact this
      have hc : cQ I = ∑ r : Option V, cQ I r • Pi.single r (1 : ℚ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have : ψ (cQ I) = ∑ r : Option V, α r * cQ I r := by
        conv_lhs => rw [hc]
        simp [map_sum, map_smul, smul_eq_mul, α, mul_comm]
      linarith
    have hα_b : ∑ r : Option V, α r * bQ r ≠ 0 := by
      have hb : bQ = ∑ r : Option V, bQ r • Pi.single r (1 : ℚ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have : ψ bQ = ∑ r : Option V, α r * bQ r := by
        conv_lhs => rw [hb]
        simp [map_sum, map_smul, smul_eq_mul, α, mul_comm]
      rw [← this]
      exact hψ_ne
    have hsumR0 : ∑ r : Option V, (α r : ℝ) * bR r = 0 := by
      rw [← hTR_p]
      calc ∑ r : Option V, (α r : ℝ) * (∑ I : S, p I.1 * cR I r)
          = ∑ I : S, p I.1 * (∑ r : Option V, (α r : ℝ) * (cQ I r : ℝ)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun r _ => by dsimp only [cR]; ring
        _ = 0 := Finset.sum_eq_zero fun I _ => by
            have : (∑ r : Option V, (α r : ℝ) * (cQ I r : ℝ)) = ((∑ r : Option V, α r * cQ I r : ℚ) : ℝ) := by
              push_cast; rfl
            rw [this, hα_col I]; simp
    have : (∑ r : Option V, (α r : ℝ) * bR r) = ((∑ r : Option V, α r * bQ r : ℚ) : ℝ) := by
      push_cast [bR]; rfl
    rw [this] at hsumR0
    exact hα_b (by exact_mod_cast hsumR0)
  obtain ⟨q, hq⟩ := hbQ_mem
  have hTR_q : TR (fun I : S => (q I : ℝ)) = bR := by
    ext r
    have hq_r : ∑ I : S, q I * cQ I r = bQ r := congrFun hq r
    dsimp only [TR, cR, bR, LinearMap.coe_mk, AddHom.coe_mk]
    exact_mod_cast hq_r
  have hq_eq_p : ∀ I : S, (q I : ℝ) = p I.1 := by
    have hdiff : ∑ I : S, ((q I : ℝ) - p I.1) • cR I = 0 := by
      ext r
      have h1 := congrFun hTR_q r
      have h2 := congrFun hTR_p r
      simp only [TR, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      linarith
    have h0 := Fintype.linearIndependent_iff.mp hliR (fun I => (q I : ℝ) - p I.1) hdiff
    intro I; linarith [h0 I]
  have hq_pos : ∀ I : S, 0 < q I := fun I => by
    have : (0 : ℝ) < (q I : ℝ) := by rw [hq_eq_p I]; exact (Finset.mem_filter.mp I.2).2
    exact_mod_cast this
  -- Clear denominators to obtain an exact integer (f, N)-coloring
  let N : ℕ := ∏ I : S, (q I).den
  have hNpos : 0 < N := Finset.prod_pos fun I _ => (q I).pos
  have hm_eq : ∀ I : S, ∃ m : ℕ, (m : ℚ) = (N : ℚ) * q I := by
    intro I
    have hdvd : (q I).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ I)
    obtain ⟨t, ht⟩ := hdvd
    have hnum_nn : 0 ≤ (q I).num := Rat.num_nonneg.mpr (le_of_lt (hq_pos I))
    refine ⟨(q I).num.toNat * t, ?_⟩
    have hq_mul : ((q I).den : ℚ) * q I = ((q I).num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc (((q I).num.toNat * t : ℕ) : ℚ) = ((q I).num : ℚ) * (t : ℚ) := by
          rw [Nat.cast_mul, show ((q I).num.toNat : ℚ) = ((q I).num : ℚ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum_nn]]
      _ = ((q I).den : ℚ) * (t : ℚ) * q I := by rw [← hq_mul]; ring
      _ = (N : ℚ) * q I := by rw [← Nat.cast_mul, ← ht]
  let m : S → ℕ := fun I => Classical.choose (hm_eq I)
  have hm_spec : ∀ I : S, (m I : ℚ) = (N : ℚ) * q I := fun I => Classical.choose_spec (hm_eq I)
  have hm_sum : ∑ I : S, m I = N := by
    have hq1 : ∑ I : S, q I = 1 := by simpa [TQ, cQ, bQ] using congrFun hq none
    have hcast : ((∑ I : S, m I : ℕ) : ℚ) = (N : ℚ) := by
      push_cast; simp_rw [hm_spec, ← Finset.mul_sum, hq1, mul_one]
    exact_mod_cast hcast
  have hfv_int : ∀ v : V, (∑ I : S, if v ∈ I.1.1 then m I else 0 : ℕ) = (N : ℚ) * f v := by
    intro v
    have hqv : ∑ I : S, q I * (if v ∈ I.1.1 then (1 : ℚ) else 0) = f v := by
      simpa [TQ, cQ, bQ] using congrFun hq (some v)
    calc ((∑ I : S, if v ∈ I.1.1 then m I else 0 : ℕ) : ℚ)
        = ∑ I : S, (m I : ℚ) * (if v ∈ I.1.1 then (1 : ℚ) else 0) := by
          push_cast; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      _ = (N : ℚ) * ∑ I : S, q I * (if v ∈ I.1.1 then (1 : ℚ) else 0) := by
          simp_rw [hm_spec, mul_assoc, ← Finset.mul_sum]
      _ = (N : ℚ) * f v := by rw [hqv]
  -- Partition Fin N into blocks of size m I
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let pref : ℕ → ℕ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card S) => i.1 < j), m (eS.symm i)
  let block : S → Finset (Fin N) := fun I =>
    Finset.univ.filter fun c : Fin N => pref (eS I).1 ≤ c.1 ∧ c.1 < pref (eS I).1 + m I
  have hpref_succ : ∀ j : Fin (Fintype.card S), pref (j.1 + 1) = pref j.1 + m (eS.symm j) := by
    intro j
    have hset : Finset.univ.filter (fun i : Fin (Fintype.card S) => i.1 < j.1 + 1) =
        insert j (Finset.univ.filter fun i : Fin (Fintype.card S) => i.1 < j.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi; by_cases h : i = j
        · exact Or.inl h
        · exact Or.inr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun he => h (Fin.ext he))
      · rintro (rfl | hi); omega; omega
    dsimp only [pref]; rw [hset, Finset.sum_insert (by simp), add_comm]
  have hpref_mono : Monotone pref := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩)
      fun _ _ _ => Nat.zero_le _
  have hpref_top : pref (Fintype.card S) = N := by
    have hset : Finset.univ.filter (fun i : Fin (Fintype.card S) => i.1 < Fintype.card S) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
    dsimp only [pref]; rw [hset]
    exact (Fintype.sum_equiv eS.symm _ _ fun _ => rfl).trans hm_sum
  have hblock_card : ∀ I : S, (block I).card = m I := by
    intro I
    have hbound : pref (eS I).1 + m I ≤ N := by
      rw [← hpref_top, show pref (eS I).1 + m I = pref ((eS I).1 + 1) by
        rw [hpref_succ]; simp]
      exact hpref_mono (eS I).isLt
    let off := pref (eS I).1
    rw [← Finset.card_fin (m I)]
    refine Finset.card_bij (fun c hc => (⟨c.1 - off, by
      have h := (Finset.mem_filter.mp hc).2; omega⟩ : Fin (m I))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c1 h1 c2 h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hv : c1.1 - off = c2.1 - off := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro d _
      have hdlt : off + d.1 < N := by have := d.isLt; omega
      refine ⟨⟨off + d.1, hdlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
        show off + d.1 < off + m I; exact Nat.add_lt_add_left d.isLt off⟩,
        Fin.ext (by dsimp only; omega)⟩
  have hblock_disj : ∀ I J : S, I ≠ J → Disjoint (block I) (block J) := by
    intro I J hIJ
    refine Finset.disjoint_left.mpr fun c hcI hcJ => ?_
    have hI := (Finset.mem_filter.mp hcI).2
    have hJ := (Finset.mem_filter.mp hcJ).2
    have hne : (eS I).1 ≠ (eS J).1 := fun h => hIJ (eS.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : pref (eS I).1 + m I ≤ pref (eS J).1 := by
        rw [show pref (eS I).1 + m I = pref ((eS I).1 + 1) by rw [hpref_succ]; simp]
        exact hpref_mono (Nat.succ_le_of_lt hlt)
      omega
    · have hle : pref (eS J).1 + m J ≤ pref (eS I).1 := by
        rw [show pref (eS J).1 + m J = pref ((eS J).1 + 1) by rw [hpref_succ]; simp]
        exact hpref_mono (Nat.succ_le_of_lt hgt)
      omega
  let colors : V → Finset (Fin N) := fun v =>
    (Finset.univ.filter fun I : S => v ∈ I.1.1).biUnion block
  refine ⟨N, hNpos, fun v => ⟨(∑ I : S, if v ∈ I.1.1 then m I else 0 : ℕ), by exact_mod_cast hfv_int v⟩,
    colors, ?_, ?_⟩
  · intro v
    have hcard_eq : (colors v).card = ∑ I : S, if v ∈ I.1.1 then m I else 0 := by
      dsimp only [colors]
      rw [Finset.card_biUnion (fun I _ J _ hne => hblock_disj I J hne)]
      simp_rw [hblock_card, Finset.sum_filter]
    rw [hcard_eq]; exact le_of_eq (hfv_int v).symm
  · intro u v huv
    refine Finset.disjoint_left.mpr fun c hcu hcv => ?_
    obtain ⟨I, hIu, hcI⟩ := Finset.mem_biUnion.mp hcu
    obtain ⟨J, hJv, hcJ⟩ := Finset.mem_biUnion.mp hcv
    by_cases hIJ : I = J
    · subst hIJ
      exact I.1.2 (Finset.mem_filter.mp hIu).2 (Finset.mem_filter.mp hJv).2 huv.ne huv
    · exact Finset.disjoint_left.mp (hblock_disj I J hIJ) hcI hcJ

private lemma prop14_equiv {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    (HasAnalyticFColoring G f ↔ HasDiscreteFColoring G f) ∧
    (HasDiscreteFColoring G f ↔ HasIndepDist G f) ∧
    (HasIndepDist G f ↔ InStableSetPolytope G f) ∧
    (InStableSetPolytope G f ↔ HasWeightedIndep G f) := by
  have hba : HasDiscreteFColoring G f → HasAnalyticFColoring G f := prop14_b_imp_a G f
  have hae : HasAnalyticFColoring G f → HasWeightedIndep G f := prop14_a_imp_e G f
  have hed : HasWeightedIndep G f → InStableSetPolytope G f := prop14_e_imp_d G f hf0
  have hdc : InStableSetPolytope G f → HasIndepDist G f := prop14_d_imp_c G f
  have hcd : HasIndepDist G f → InStableSetPolytope G f := prop14_c_imp_d G f hf0
  have hdb : InStableSetPolytope G f → HasDiscreteFColoring G f := prop14_d_imp_b G f
  have hde : InStableSetPolytope G f → HasWeightedIndep G f := fun h => hae (hba (hdb h))
  exact ⟨⟨fun h => hdb (hed (hae h)), hba⟩,
    ⟨fun h => hdc (hed (hae (hba h))), fun h => hdb (hcd h)⟩,
    ⟨hcd, hdc⟩,
    ⟨hde, hed⟩⟩

/-! ## Section 3: Theorem 2.1 (Local Fractional Greedy Bound) and §1.1 remarks -/

private lemma thm21_analytic (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℚ) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1 / ((G.degree v : ℚ) + 1)) :
    HasAnalyticFColoring G f := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (g : W → ℚ), Fintype.card W = n → (∀ v, 0 ≤ g v) →
      (∀ v, g v ≤ 1 / ((H.degree v : ℚ) + 1)) → HasAnalyticFColoring H g by
    exact h (Fintype.card V) V G f rfl hf0 hf1
  intro n
  induction n with
  | zero =>
    intro W _ H _ g hcard _ _
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun _ => ∅, fun v => isEmptyElim v, fun v => isEmptyElim v,
      fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  | succ m ih =>
    intro W _ H _ g hcard hg0 hg1
    haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0, _, hv0_min⟩ := Finset.univ.exists_min_image (fun v : W => H.degree v) Finset.univ_nonempty
    let W' := {w : W // w ≠ v0}
    let H' : SimpleGraph W' := H.induce {w : W | w ≠ v0}
    have hcard' : Fintype.card W' = m := by
      have := Fintype.card_subtype_compl (fun w : W => w = v0)
      rw [hcard, show Fintype.card {w : W // w = v0} = 1 from
        Fintype.card_eq_one_iff.mpr ⟨⟨v0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩] at this
      exact this
    have hdeg_le : ∀ w : W', H'.degree w ≤ H.degree w.1 := by
      intro w
      have hsub : (H'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H.neighborFinset w.1 := by
        intro u hu
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        exact (H.mem_neighborFinset w.1 u'.1).mpr ((H'.mem_neighborFinset w u').mp hu')
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
    have hg1' : ∀ w : W', g w.1 ≤ 1 / ((H'.degree w : ℚ) + 1) := by
      intro w
      refine le_trans (hg1 w.1) (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right (hdeg_le w) 1
    obtain ⟨φ', hφ'm, hφ'sub, hφ'vol, hφ'disj⟩ := ih W' H' (fun w => g w.1) hcard' (fun w => hg0 w.1) hg1'
    have hIcc_vol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    -- Trim each φ' u via exists_subset_volume_eq before taking the union:
    have htrim : ∀ u : W', ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ φ' u ∧
        volume S = ENNReal.ofReal (g u.1 : ℝ) := fun u =>
      exists_subset_volume_eq (hφ'm u)
        (ne_top_of_le_ne_top (by rw [hIcc_vol]; simp) (measure_mono (hφ'sub u)))
        (by exact_mod_cast hg0 u.1) (hφ'vol u)
    let ψ : W' → Set ℝ := fun u => Classical.choose (htrim u)
    have hψm : ∀ u, MeasurableSet (ψ u) := fun u => (Classical.choose_spec (htrim u)).1
    have hψsub : ∀ u, ψ u ⊆ φ' u := fun u => (Classical.choose_spec (htrim u)).2.1
    have hψvol : ∀ u, volume (ψ u) = ENNReal.ofReal (g u.1 : ℝ) := fun u => (Classical.choose_spec (htrim u)).2.2
    let bad' : Set ℝ := ⋃ u ∈ Finset.univ.filter (fun u : W' => H.Adj v0 u.1), ψ u
    have hbad'_m : MeasurableSet bad' :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun u _ => hψm u
    have hbad'_le : volume bad' ≤ ENNReal.ofReal ((H.degree v0 : ℝ) / ((H.degree v0 : ℝ) + 1)) := by
      have hnb_card : (Finset.univ.filter fun u : W' => H.Adj v0 u.1).card = H.degree v0 := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; exact (H.mem_neighborFinset v0 u.1).mpr (Finset.mem_filter.mp hu).2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu
          have hadj : H.Adj v0 u := (H.mem_neighborFinset v0 u).mp hu
          exact ⟨⟨u, hadj.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      calc volume bad'
          ≤ ∑ u ∈ Finset.univ.filter (fun u : W' => H.Adj v0 u.1), volume (ψ u) :=
            measure_biUnion_finset_le _ _
        _ = ∑ u ∈ Finset.univ.filter (fun u : W' => H.Adj v0 u.1), ENNReal.ofReal (g u.1 : ℝ) := by
            simp_rw [hψvol]
        _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : W' => H.Adj v0 u.1),
              ENNReal.ofReal (1 / ((H.degree v0 : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun u _ => ENNReal.ofReal_le_ofReal ?_
            have h1 : (g u.1 : ℝ) ≤ 1 / ((H.degree u.1 : ℝ) + 1) := by
              have := Rat.cast_le (K := ℝ).mpr (hg1 u.1)
              simpa [one_div] using this
            have h2 : H.degree v0 ≤ H.degree u.1 := hv0_min u.1 (Finset.mem_univ _)
            refine le_trans h1 (one_div_le_one_div_of_le (by positivity) ?_)
            exact_mod_cast Nat.add_le_add_right h2 1
        _ = ENNReal.ofReal ((H.degree v0 : ℝ) / ((H.degree v0 : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hnb_card, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
    have havail'_m : MeasurableSet (Set.Icc (0 : ℝ) 1 \ bad') := measurableSet_Icc.diff hbad'_m
    have havail'_fin : volume (Set.Icc (0 : ℝ) 1 \ bad') ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hIcc_vol]; simp) (measure_mono Set.diff_subset)
    have hgv0_le : ENNReal.ofReal (g v0 : ℝ) ≤ volume (Set.Icc (0 : ℝ) 1 \ bad') := by
      have hbad'_sub : bad' ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx; obtain ⟨u, _, hxu⟩ := Set.mem_iUnion₂.mp hx; exact hφ'sub u (hψsub u hxu)
      have hbad'_fin : volume bad' ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hIcc_vol]; simp) (measure_mono hbad'_sub)
      have hdiff : volume (Set.Icc (0 : ℝ) 1 \ bad') = volume (Set.Icc (0 : ℝ) 1) - volume bad' :=
        measure_diff hbad'_sub hbad'_m.nullMeasurableSet hbad'_fin
      rw [hdiff, hIcc_vol]
      refine ENNReal.le_sub_of_add_le_left hbad'_fin ?_
      calc volume bad' + ENNReal.ofReal (g v0 : ℝ)
          ≤ ENNReal.ofReal ((H.degree v0 : ℝ) / ((H.degree v0 : ℝ) + 1)) +
            ENNReal.ofReal (1 / ((H.degree v0 : ℝ) + 1)) :=
            add_le_add hbad'_le (ENNReal.ofReal_le_ofReal (by
          have := Rat.cast_le (K := ℝ).mpr (hg1 v0); simpa [one_div] using this))
        _ = ENNReal.ofReal (((H.degree v0 : ℝ) + 1) / ((H.degree v0 : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
        _ = 1 := by
            have hne : (H.degree v0 : ℝ) + 1 ≠ 0 := by positivity
            rw [div_self hne, ENNReal.ofReal_one]
    obtain ⟨B, hBm, hBsub, hBvol⟩ :=
      exists_subset_volume_eq havail'_m havail'_fin (by exact_mod_cast hg0 v0) hgv0_le
    let φ : W → Set ℝ := fun w => if hw : w = v0 then B else ψ ⟨w, hw⟩
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro w; dsimp only [φ]; split_ifs with hw; exact hBm; exact hψm ⟨w, hw⟩
    · intro w; dsimp only [φ]; split_ifs with hw
      · exact hBsub.trans Set.diff_subset
      · exact (hψsub ⟨w, hw⟩).trans (hφ'sub ⟨w, hw⟩)
    · intro w; dsimp only [φ]; split_ifs with hw
      · subst hw; exact le_of_eq hBvol.symm
      · exact le_of_eq (hψvol ⟨w, hw⟩).symm
    · intro u v huv
      dsimp only [φ]
      by_cases hu : u = v0
      · subst hu
        have hv : v ≠ u := huv.ne'
        simp only [dif_pos rfl, dif_neg hv]
        refine Set.disjoint_left.mpr fun x hxB hxv => ?_
        exact (hBsub hxB).2 (Set.mem_iUnion₂.mpr ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, hxv⟩)
      · by_cases hv : v = v0
        · subst hv
          simp only [dif_neg hu, dif_pos rfl]
          refine Set.disjoint_left.mpr fun x hxu hxB => ?_
          exact (hBsub hxB).2 (Set.mem_iUnion₂.mpr ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩, hxu⟩)
        · simp only [dif_neg hu, dif_neg hv]
          exact (hφ'disj ⟨u, hu⟩ ⟨v, hv⟩ huv).mono (hψsub _) (hψsub _)

private lemma thm21_discrete (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℚ) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1 / ((G.degree v : ℚ) + 1)) :
    HasDiscreteFColoring G f := by
  have hf01 : ∀ v, 0 ≤ f v ∧ f v ≤ 1 := fun v =>
    ⟨hf0 v, le_trans (hf1 v) (by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left 1 (G.degree v))⟩
  exact (prop14_equiv G f hf01).1.mp (thm21_analytic V G f hf0 hf1)

private lemma convex_combination_fcoloring (V : Type) [Fintype V] (G : SimpleGraph V)
    (f g : V → ℚ) (lam : ℚ)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hg0 : ∀ v, 0 ≤ g v ∧ g v ≤ 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hf : HasAnalyticFColoring G f) (hg : HasAnalyticFColoring G g) :
    HasAnalyticFColoring G (fun v => lam * f v + (1 - lam) * g v) := by
  have hfg0 : ∀ v, 0 ≤ lam * f v + (1 - lam) * g v ∧ lam * f v + (1 - lam) * g v ≤ 1 :=
    fun v => ⟨by nlinarith [hf0 v, hg0 v, hlam], by nlinarith [hf0 v, hg0 v, hlam]⟩
  have hwf : HasWeightedIndep G f := prop14_a_imp_e G f hf
  have hwg : HasWeightedIndep G g := prop14_a_imp_e G g hg
  have hcomb : HasWeightedIndep G (fun v => lam * f v + (1 - lam) * g v) := by
    intro w hw0
    obtain ⟨If, hIf_ind, hIf_le⟩ := hwf w hw0
    obtain ⟨Ig, hIg_ind, hIg_le⟩ := hwg w hw0
    have hl0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam.1
    have hl1 : (0 : ℝ) ≤ 1 - (lam : ℝ) := by exact_mod_cast sub_nonneg.mpr hlam.2
    have hsplit : ∑ v : V, w v * ((lam * f v + (1 - lam) * g v : ℚ) : ℝ) =
        (lam : ℝ) * (∑ v : V, w v * (f v : ℝ)) + (1 - (lam : ℝ)) * (∑ v : V, w v * (g v : ℝ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by push_cast; ring
    by_cases hcmp : ∑ v ∈ Ig, w v ≤ ∑ v ∈ If, w v
    · exact ⟨If, hIf_ind, by rw [hsplit]; nlinarith⟩
    · exact ⟨Ig, hIg_ind, by rw [hsplit]; nlinarith⟩
  exact ((prop14_equiv G _ hfg0).1.mpr ((prop14_equiv G _ hfg0).2.2.2.mpr hcomb |> prop14_d_imp_b G _))

private lemma induced_k_colorable_bound (V : Type) [Fintype V] (G : SimpleGraph V)
    (f : V → ℚ) (k : ℕ) (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hf : HasAnalyticFColoring G f) :
    ∃ (S : Finset V) (c : S → Fin k),
      (∀ u v : S, G.Adj u.1 v.1 → c u ≠ c v) ∧
      ∑ v : V, (1 - (1 - (f v : ℝ)) ^ k) ≤ (S.card : ℝ) := by
  classical
  obtain ⟨N, hNpos, _, colors, hcard, hdisj⟩ := (prop14_equiv G f hf0).1.mp hf
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  -- Average over all tuples t : Fin k → Fin N
  let hit (t : Fin k → Fin N) : Finset V :=
    Finset.univ.filter fun v : V => ∃ j : Fin k, t j ∈ colors v
  have hsum_eq : ∑ t : Fin k → Fin N, (hit t).card =
      ∑ v : V, (N ^ k - (N - (colors v).card) ^ k) := by
    have h1 : ∀ t : Fin k → Fin N, (hit t).card = ∑ v : V, if (∃ j : Fin k, t j ∈ colors v) then 1 else 0 :=
      fun t => by dsimp only [hit]; rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin N)))
      (p := fun t : Fin k → Fin N => ∃ j : Fin k, t j ∈ colors v)
    have hcompl : (Finset.univ.filter fun t : Fin k → Fin N => ¬ ∃ j : Fin k, t j ∈ colors v).card =
        (N - (colors v).card) ^ k := by
      have heq : (Finset.univ.filter fun t : Fin k → Fin N => ¬ ∃ j : Fin k, t j ∈ colors v) =
          Fintype.piFinset fun _ : Fin k => (Finset.univ \ colors v) := by
        ext t; simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      simp [Finset.card_sdiff, Finset.card_univ]
    have htot : (Finset.univ : Finset (Fin k → Fin N)).card = N ^ k := by simp
    omega
  have hbound : (N : ℝ) ^ k * ∑ v : V, (1 - (1 - (f v : ℝ)) ^ k) ≤
      ∑ t : Fin k → Fin N, ((hit t).card : ℝ) := by
    have hc : ∑ t : Fin k → Fin N, ((hit t).card : ℝ) =
        ∑ v : V, ((N ^ k - (N - (colors v).card) ^ k : ℕ) : ℝ) := by exact_mod_cast hsum_eq
    rw [hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hle_N : (colors v).card ≤ N := by
      simpa using Finset.card_le_univ (colors v)
    have hcast_sub : ((N ^ k - (N - (colors v).card) ^ k : ℕ) : ℝ) =
        (N : ℝ) ^ k - ((N : ℝ) - ((colors v).card : ℝ)) ^ k := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le N _) k), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hle_N]
    rw [hcast_sub]
    have hf_le : (N : ℝ) * (f v : ℝ) ≤ ((colors v).card : ℝ) := by exact_mod_cast hcard v
    have hbase_nn : 0 ≤ (N : ℝ) - ((colors v).card : ℝ) := by
      have : ((colors v).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_N
      linarith
    have hbase_le : (N : ℝ) - ((colors v).card : ℝ) ≤ (N : ℝ) * (1 - (f v : ℝ)) := by linarith
    have hpow_le : ((N : ℝ) - ((colors v).card : ℝ)) ^ k ≤ ((N : ℝ) * (1 - (f v : ℝ))) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    rw [mul_pow] at hpow_le
    linarith
  haveI : Nonempty (Fin k → Fin N) := ⟨fun _ => ⟨0, hNpos⟩⟩
  have hcard_T : (Finset.univ : Finset (Fin k → Fin N)).card = N ^ k := by simp
  obtain ⟨t, _, ht⟩ : ∃ t ∈ (Finset.univ : Finset (Fin k → Fin N)),
      ∑ v : V, (1 - (1 - (f v : ℝ)) ^ k) ≤ ((hit t).card : ℝ) := by
    by_contra hno; push Not at hno
    have hlt : ∑ t : Fin k → Fin N, ((hit t).card : ℝ) <
        ∑ _t : Fin k → Fin N, ∑ v : V, (1 - (1 - (f v : ℝ)) ^ k) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t ht => hno t ht
    rw [Finset.sum_const, nsmul_eq_mul, hcard_T, Nat.cast_pow] at hlt
    linarith
  let c : hit t → Fin k := fun v => Classical.choose (Finset.mem_filter.mp v.2).2
  have hc_spec : ∀ v : hit t, t (c v) ∈ colors v.1 :=
    fun v => Classical.choose_spec (Finset.mem_filter.mp v.2).2
  refine ⟨hit t, c, ?_, ht⟩
  intro u v huv heq
  have h1 : t (c u) ∈ colors u.1 := hc_spec u
  have h2 : t (c u) ∈ colors v.1 := heq ▸ hc_spec v
  exact Finset.disjoint_left.mp (hdisj u.1 v.1 huv) h1 h2

/-! ## Section 4: Proposition 3.3, Lemma 3.4, Proposition 1.5 -/

private lemma prop33_extending_partial (V : Type) (G : SimpleGraph V) (f : V → ℚ)
    (L : V → Set ℝ) (S : Set V) (φ : S → Set ℝ)
    (hφm : ∀ u : S, MeasurableSet (φ u))
    (hφsub : ∀ u : S, φ u ⊆ L u.1)
    (hφvol : ∀ u : S, ENNReal.ofReal (f u.1 : ℝ) ≤ volume (φ u))
    (hφdisj : ∀ u v : S, G.Adj u.1 v.1 → Disjoint (φ u) (φ v))
    (hrest : HasFractionalListColoring (G.induce Sᶜ) (fun v => (f v.1 : ℝ))
      (fun v => L v.1 \ ⋃ (u : S) (_ : G.Adj u.1 v.1), φ u)) :
    HasFractionalListColoring G (fun v => (f v : ℝ)) L := by
  classical
  obtain ⟨ψ, hψm, hψsub, hψvol, hψdisj⟩ := hrest
  let Φ : V → Set ℝ := fun v => if hv : v ∈ S then φ ⟨v, hv⟩ else ψ ⟨v, hv⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only [Φ]; split_ifs with hv; exact hφm ⟨v, hv⟩; exact hψm ⟨v, hv⟩
  · intro v; dsimp only [Φ]; split_ifs with hv
    · exact hφsub ⟨v, hv⟩
    · exact (hψsub ⟨v, hv⟩).trans Set.diff_subset
  · intro v; dsimp only [Φ]; split_ifs with hv
    · exact hφvol ⟨v, hv⟩
    · exact hψvol ⟨v, hv⟩
  · intro u v huv; dsimp only [Φ]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp only [dif_pos hu, dif_pos hv]; exact hφdisj ⟨u, hu⟩ ⟨v, hv⟩ huv
      · simp only [dif_pos hu, dif_neg hv]
        refine Set.disjoint_left.mpr fun x hxu hxv => ?_
        exact (hψsub ⟨v, hv⟩ hxv).2 (Set.mem_iUnion₂.mpr ⟨⟨u, hu⟩, huv, hxu⟩)
    · by_cases hv : v ∈ S
      · simp only [dif_neg hu, dif_pos hv]
        refine Set.disjoint_left.mpr fun x hxu hxv => ?_
        exact (hψsub ⟨u, hu⟩ hxu).2 (Set.mem_iUnion₂.mpr ⟨⟨v, hv⟩, huv.symm, hxv⟩)
      · simp only [dif_neg hu, dif_neg hv]; exact hψdisj ⟨u, hu⟩ ⟨v, hv⟩ huv

private lemma lemma34_list_coloring (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (g : V → ℝ) (L : V → Set ℝ)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hLm : ∀ v, MeasurableSet (L v))
    (hgL : ∀ v, ENNReal.ofReal (g v) ≤ ENNReal.ofReal (f v : ℝ) * volume (L v))
    (hind : ∀ S : Finset V, 0 < volume (⋂ v ∈ S, L v) →
      HasAnalyticFColoring (G.induce (S : Set V)) (fun v => f v.1)) :
    HasFractionalListColoring G g L := by
  classical
  -- Truncate infinite-measure lists so every atom has finite measure
  let B : ℝ := ∑ v : V, if 0 < f v then max 0 (g v) / (f v : ℝ) else 0
  obtain ⟨L', hL'm, hL'sub, hL'fin, hL'eq, hL'inf⟩ := truncate_lists_finite L hLm B
  have hgL' : ∀ v : V, ENNReal.ofReal (g v) ≤ ENNReal.ofReal (f v : ℝ) * volume (L' v) := by
    intro v
    by_cases hfin : volume (L v) = ⊤
    · by_cases hfv : 0 < f v
      · have hB_ge : max 0 (g v) / (f v : ℝ) ≤ B :=
          Finset.single_le_sum (fun u _ => by split_ifs with hu; exact div_nonneg (le_max_left _ _) (by exact_mod_cast hu.le); exact le_refl 0)
            (Finset.mem_univ v) |>.trans_eq' (by simp [hfv])
        have hvol_ge : ENNReal.ofReal (max 0 (g v) / (f v : ℝ)) ≤ volume (L' v) :=
          le_trans (ENNReal.ofReal_le_ofReal hB_ge) (hL'inf v hfin)
        calc ENNReal.ofReal (g v)
            ≤ ENNReal.ofReal (max 0 (g v)) := ENNReal.ofReal_le_ofReal (le_max_right _ _)
          _ = ENNReal.ofReal ((f v : ℝ) * (max 0 (g v) / (f v : ℝ))) := by
              congr 1; field_simp [show (f v : ℝ) ≠ 0 by exact_mod_cast hfv.ne']
          _ = ENNReal.ofReal (f v : ℝ) * ENNReal.ofReal (max 0 (g v) / (f v : ℝ)) :=
              ENNReal.ofReal_mul (by exact_mod_cast hfv.le)
          _ ≤ ENNReal.ofReal (f v : ℝ) * volume (L' v) := mul_le_mul_right hvol_ge _
      · have hfv0 : f v = 0 := le_antisymm (le_of_not_gt hfv) (hf0 v).1
        have h := hgL v; simp [hfv0] at h; simp [h, hfv0]
    · rw [hL'eq v hfin]; exact hgL v
  -- Color each Venn atom T with positive measure via a discrete f-coloring of G[T]
  have hatom_col : ∀ T : Finset V, ∃ ψ : V → Set ℝ,
      (∀ v, MeasurableSet (ψ v)) ∧
      (∀ v, v ∈ T → ψ v ⊆ vennAtom L' T) ∧
      (∀ v, v ∉ T → ψ v = ∅) ∧
      (∀ v, v ∈ T → ENNReal.ofReal (f v : ℝ) * volume (vennAtom L' T) ≤ volume (ψ v)) ∧
      (∀ u v, G.Adj u v → Disjoint (ψ u) (ψ v)) := by
    intro T
    by_cases hTne : T.Nonempty
    · by_cases hpos : 0 < volume (vennAtom L' T)
      · have hsub_inter : vennAtom L' T ⊆ ⋂ v ∈ T, L v :=
          fun x hx => Set.mem_iInter₂.mpr fun v hv => hL'sub v (vennAtom_subset L' hv hx)
        have hpos_L : 0 < volume (⋂ v ∈ T, L v) := lt_of_lt_of_le hpos (measure_mono hsub_inter)
        have hfT : HasAnalyticFColoring (G.induce (T : Set V)) (fun v => f v.1) := hind T hpos_L
        obtain ⟨N, hNpos, _, colors, hcard, hdisj⟩ :=
          (prop14_equiv (G.induce (T : Set V)) (fun v => f v.1) (fun v => hf0 v.1)).1.mp hfT
        obtain ⟨vT, hvT⟩ := hTne
        have hAfin : volume (vennAtom L' T) ≠ ⊤ :=
          ne_top_of_le_ne_top (hL'fin vT) (measure_mono (vennAtom_subset L' hvT))
        let m : ℝ := (volume (vennAtom L' T)).toReal
        have hm_eq : ENNReal.ofReal m = volume (vennAtom L' T) := ENNReal.ofReal_toReal hAfin
        have hsum_w : ENNReal.ofReal (∑ _j : Fin N, m / (N : ℝ)) ≤ volume (vennAtom L' T) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0), hm_eq]
        obtain ⟨P, hPm, hPsub, hPdisj, hPvol⟩ :=
          exists_partition_of_measurable (vennAtom_measurable hL'm T) hAfin
            (fun _ : Fin N => m / (N : ℝ)) (fun _ => by positivity) hsum_w
        let ψ : V → Set ℝ := fun v =>
          if hv : v ∈ T then ⋃ j ∈ colors ⟨v, hv⟩, P j else ∅
        refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
        · intro v; dsimp only [ψ]; split_ifs with hv
          · exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hPm j
          · exact MeasurableSet.empty
        · intro v hv; dsimp only [ψ]; rw [dif_pos hv]
          intro x hx; obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx; exact hPsub j hxj
        · intro v hv; simp [ψ, hv]
        · intro v hv; dsimp only [ψ]; rw [dif_pos hv]
          have hvol_eq : volume (⋃ j ∈ colors ⟨v, hv⟩, P j) = ∑ j ∈ colors ⟨v, hv⟩, volume (P j) :=
            measure_biUnion_finset (fun i _ j _ hne => hPdisj i j hne) (fun j _ => hPm j)
          rw [hvol_eq]
          simp_rw [hPvol, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hm_eq]
          rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (f v : ℝ) by exact_mod_cast (hf0 v).1)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hc : (N : ℝ) * (f v : ℝ) ≤ ((colors ⟨v, hv⟩).card : ℝ) := by exact_mod_cast hcard ⟨v, hv⟩
          have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
          have : (f v : ℝ) * m ≤ ((colors ⟨v, hv⟩).card : ℝ) * (m / (N : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right hc
              (div_nonneg (ENNReal.toReal_nonneg (a := volume (vennAtom L' T))) (le_of_lt hNposR))
            have h2 : (N : ℝ) * (f v : ℝ) * (m / (N : ℝ)) = (f v : ℝ) * m := by field_simp [ne_of_gt hNposR]
            linarith
          exact this
        · intro u v huv; dsimp only [ψ]
          split_ifs with hu hv
          · refine Set.disjoint_left.mpr fun x hxu hxv => ?_
            obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxu
            obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxv
            by_cases hij : i = j
            · subst hij; exact Finset.disjoint_left.mp (hdisj ⟨u, hu⟩ ⟨v, hv⟩ huv) hi hj
            · exact Set.disjoint_left.mp (hPdisj i j hij) hxi hxj
          · simp
          · simp
          · simp
      · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ => Set.empty_subset _, fun _ _ => rfl, ?_, fun _ _ _ => by simp⟩
        intro v _; have hz : volume (vennAtom L' T) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hpos)
        simp [hz]
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ hv => absurd hv (by simp [hTe]),
        fun _ _ => rfl, fun _ hv => absurd hv (by simp [hTe]), fun _ _ _ => by simp⟩
  let ψT : Finset V → V → Set ℝ := fun T => Classical.choose (hatom_col T)
  have hψT := fun T => Classical.choose_spec (hatom_col T)
  let φ : V → Set ℝ := fun v => ⋃ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), ψT T v
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro v; exact MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ => (hψT T).1 v
  · intro v x hx
    obtain ⟨T, hTv, hxT⟩ := Set.mem_iUnion₂.mp hx
    exact hL'sub v (vennAtom_subset L' (Finset.mem_filter.mp hTv).2 ((hψT T).2.1 v (Finset.mem_filter.mp hTv).2 hxT))
  · intro v
    have hpw : (↑(Finset.univ.filter fun T : Finset V => v ∈ T) : Set (Finset V)).PairwiseDisjoint (fun T => ψT T v) := by
      intro T₁ h1 T₂ h2 hne
      exact (vennAtom_pairwiseDisjoint L' hne).mono
        ((hψT T₁).2.1 v (Finset.mem_filter.mp h1).2)
        ((hψT T₂).2.1 v (Finset.mem_filter.mp h2).2)
    have hvol_φ : volume (φ v) = ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), volume (ψT T v) :=
      measure_biUnion_finset hpw fun T _ => (hψT T).1 v
    have hvol_L' : volume (L' v) = ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), volume (vennAtom L' T) := by
      have h1 := volume_biUnion_venn hL'm {v}
      have hf : Finset.univ.filter (fun T : Finset V => (T ∩ {v}).Nonempty) =
          Finset.univ.filter (fun T : Finset V => v ∈ T) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨w, hw⟩ => by rcases Finset.mem_inter.mp hw with ⟨hwT, hwv⟩; rwa [Finset.mem_singleton.mp hwv] at hwT,
          fun hv => ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_singleton_self v⟩⟩⟩
      simpa [hf] using h1
    calc ENNReal.ofReal (g v)
        ≤ ENNReal.ofReal (f v : ℝ) * volume (L' v) := hgL' v
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T),
            ENNReal.ofReal (f v : ℝ) * volume (vennAtom L' T) := by
          rw [hvol_L', Finset.mul_sum]
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), volume (ψT T v) :=
          Finset.sum_le_sum fun T hT => (hψT T).2.2.2.1 v (Finset.mem_filter.mp hT).2
      _ = volume (φ v) := hvol_φ.symm
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hxu hxv => ?_
    obtain ⟨T₁, h1, hx1⟩ := Set.mem_iUnion₂.mp hxu
    obtain ⟨T₂, h2, hx2⟩ := Set.mem_iUnion₂.mp hxv
    by_cases heq : T₁ = T₂
    · subst heq; exact Set.disjoint_left.mp ((hψT T₁).2.2.2.2 u v huv) hx1 hx2
    · exact Set.disjoint_left.mp (vennAtom_pairwiseDisjoint L' heq)
        ((hψT T₁).2.1 u (Finset.mem_filter.mp h1).2 hx1)
        ((hψT T₂).2.1 v (Finset.mem_filter.mp h2).2 hx2)

private lemma prop15_list_implication (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ)
    (L : V → Set ℝ)
    (hf0 : ∀ v, 0 < f v ∧ f v ≤ 1)
    (hLm : ∀ v, MeasurableSet (L v))
    (hLvol : ∀ v, ENNReal.ofReal ((f v : ℝ)⁻¹) ≤ volume (L v))
    (hf : HasAnalyticFColoring G f) :
    HasFractionalListColoring G (fun _ => 1) L := by
  refine lemma34_list_coloring V G f (fun _ => 1) L (fun v => ⟨(hf0 v).1.le, (hf0 v).2⟩) hLm ?_ ?_
  · intro v
    have hfv_pos : (0 : ℝ) < (f v : ℝ) := by exact_mod_cast (hf0 v).1
    calc ENNReal.ofReal (1 : ℝ)
        = ENNReal.ofReal ((f v : ℝ) * (f v : ℝ)⁻¹) := by rw [mul_inv_cancel₀ (ne_of_gt hfv_pos)]
      _ = ENNReal.ofReal (f v : ℝ) * ENNReal.ofReal ((f v : ℝ)⁻¹) := ENNReal.ofReal_mul hfv_pos.le
      _ ≤ ENNReal.ofReal (f v : ℝ) * volume (L v) := mul_le_mul_right (hLvol v) _
  · intro S _
    obtain ⟨φ, hφm, hφsub, hφvol, hφdisj⟩ := hf
    exact ⟨fun v => φ v.1, fun v => hφm v.1, fun v => hφsub v.1, fun v => hφvol v.1,
      fun u v huv => hφdisj u.1 v.1 huv⟩

/-! ## Section 5: Lemma 3.5 (Edwards–King) and Lemma 3.6 (`K_n - M`) -/

private lemma max_zero_eq_sum_steps (ts : List ℝ) (hsort : ts.Pairwise (· < ·))
    (hpos : ∀ t ∈ ts, 0 < t) (y : ℝ) (hy : y ≤ 0 ∨ y ∈ ts) :
    max y 0 = ∑ j : Fin ts.length,
      (ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩) *
      (if ts.get j ≤ y then (1 : ℝ) else 0) := by
  rcases hy with hle | hmem
  · rw [max_eq_right hle]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    have hp : 0 < ts.get j := hpos _ (List.get_mem ts j)
    rw [if_neg (by linarith), mul_zero]
  · rw [max_eq_left (le_of_lt (hpos y hmem))]
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    have hget_mono : StrictMono ts.get := List.pairwise_iff_get.mp hsort
    have hterm : ∀ j : Fin ts.length,
        (ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩) *
          (if ts.get j ≤ y then (1 : ℝ) else 0) =
        if j.1 ≤ idx.1 then
          ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩
        else 0 := by
      intro j
      have hiff : ts.get j ≤ y ↔ j.1 ≤ idx.1 := by
        rw [← hidx]; exact hget_mono.le_iff_le
      by_cases h : j.1 ≤ idx.1
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
    simp_rw [hterm]
    -- Telescoping sum up to idx
    have htele : ∀ m : ℕ, (hm : m < ts.length) →
        ∑ j : Fin ts.length, (if j.1 ≤ m then
          ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩ else 0) =
        ts.get ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro j _ hne
          have h0 : ¬ j.1 ≤ 0 := fun h => hne (Fin.ext (Nat.eq_zero_of_le_zero h))
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ m' ih =>
        intro hm
        have hm' : m' < ts.length := Nat.lt_of_succ_lt hm
        have hsplit : ∀ j : Fin ts.length,
            (if j.1 ≤ m' + 1 then ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩ else 0) =
            (if j.1 ≤ m' then ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩ else 0) +
            (if j.1 = m' + 1 then ts.get ⟨m' + 1, hm⟩ - ts.get ⟨m', hm'⟩ else 0) := by
          intro j
          by_cases h1 : j.1 ≤ m'
          · have h2 : ¬ j.1 = m' + 1 := by omega
            have h3 : j.1 ≤ m' + 1 := by omega
            simp [h1, h2, h3]
          · by_cases h2 : j.1 = m' + 1
            · have hj : j = ⟨m' + 1, hm⟩ := Fin.ext h2
              have h3 : j.1 ≤ m' + 1 := by omega
              simp [h1, h2, h3, hj]
            · have h3 : ¬ j.1 ≤ m' + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ih hm', Finset.sum_eq_single ⟨m' + 1, hm⟩]
        · simp
        · intro j _ hne; have : j.1 ≠ m' + 1 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact ((htele idx.1 idx.isLt).trans (by simpa using hidx)).symm

private lemma lemma35_halls (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (g : V → ℝ) (L : V → Set ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hLm : ∀ v, MeasurableSet (L v))
    (hhall : ∀ S : Finset V, ENNReal.ofReal (∑ v ∈ S, g v) ≤ volume (⋃ v ∈ S, L v)) :
    HasFractionalListColoring H g L := by
  classical
  -- Truncate infinite-measure lists to budget ∑ g v
  obtain ⟨L', hL'm, hL'sub, hL'fin, hL'eq, hL'inf⟩ := truncate_lists_finite L hLm (∑ v : V, g v)
  have hhall' : ∀ S : Finset V, ∑ v ∈ S, g v ≤ (volume (⋃ v ∈ S, L' v)).toReal := by
    intro S
    have hfinS : volume (⋃ v ∈ S, L' v) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun v _ => hL'fin v) (measure_biUnion_finset_le S L')
    have hle : ENNReal.ofReal (∑ v ∈ S, g v) ≤ volume (⋃ v ∈ S, L' v) := by
      by_cases hinf : ∃ v ∈ S, volume (L v) = ⊤
      · obtain ⟨v, hvS, hvinf⟩ := hinf
        calc ENNReal.ofReal (∑ u ∈ S, g u)
            ≤ ENNReal.ofReal (∑ u : V, g u) :=
              ENNReal.ofReal_le_ofReal (Finset.sum_le_univ_sum_of_nonneg hg0)
          _ ≤ volume (L' v) := hL'inf v hvinf
          _ ≤ volume (⋃ u ∈ S, L' u) := measure_mono (Set.subset_biUnion_of_mem hvS)
      · push Not at hinf
        have heq : (⋃ v ∈ S, L' v) = ⋃ v ∈ S, L v :=
          Set.iUnion₂_congr fun v hv => hL'eq v (hinf v hv)
        rw [heq]; exact hhall S
    have := ENNReal.toReal_mono hfinS hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => hg0 v)] at this
  let m : Finset V → ℝ := fun T => (volume (vennAtom L' T)).toReal
  have hm0 : ∀ T : Finset V, 0 ≤ m T := fun _ => ENNReal.toReal_nonneg
  let m' : Finset V → ℝ := fun T => if T.Nonempty then m T else 0
  have hm'0 : ∀ T : Finset V, 0 ≤ m' T := fun T => by dsimp only [m']; split_ifs; exact hm0 T; exact le_refl 0
  have hvol_sum : ∀ S : Finset V, (volume (⋃ v ∈ S, L' v)).toReal =
      ∑ T ∈ Finset.univ.filter (fun T : Finset V => (T ∩ S).Nonempty), m' T := by
    intro S
    rw [volume_biUnion_venn hL'm S]
    have hfinT : ∀ T ∈ Finset.univ.filter (fun T : Finset V => (T ∩ S).Nonempty), volume (vennAtom L' T) ≠ ⊤ := by
      intro T hT
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hT).2
      exact ne_top_of_le_ne_top (hL'fin v) (measure_mono (vennAtom_subset L' (Finset.mem_inter.mp hv).1))
    rw [ENNReal.toReal_sum hfinT]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hT).2
    have hne : T.Nonempty := ⟨v, (Finset.mem_inter.mp hv).1⟩
    simp [m', m, hne]
  -- Hahn-Banach on the compact convex flow polytope K ⊆ (V → ℝ)
  let box : Set (V → Finset V → ℝ) :=
    {a | (∀ v T, 0 ≤ a v T) ∧ (∀ v T, v ∉ T → a v T = 0) ∧ ∀ T, ∑ v : V, a v T ≤ m' T}
  let eval : (V → Finset V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun a v => ∑ T : Finset V, a v T
      map_add' := fun a b => by ext v; simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by ext v; simp [Finset.mul_sum] }
  let K : Set (V → ℝ) := eval '' box
  have hbox_compact : IsCompact box := by
    have hcl' : IsClosed box := by
      have heq : box =
          (⋂ v : V, ⋂ T : Finset V, {a : V → Finset V → ℝ | 0 ≤ a v T}) ∩
          ((⋂ v : V, ⋂ T : Finset V, {a : V → Finset V → ℝ | v ∉ T → a v T = 0}) ∩
          (⋂ T : Finset V, {a : V → Finset V → ℝ | ∑ v : V, a v T ≤ m' T})) := by
        ext a; simp [box]
      rw [heq]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · exact isClosed_iInter fun v => isClosed_iInter fun T =>
          isClosed_le continuous_const ((continuous_apply T).comp (continuous_apply v))
      · refine isClosed_iInter fun v => isClosed_iInter fun T => ?_
        by_cases hv : v ∉ T
        · have heq2 : {a : V → Finset V → ℝ | v ∉ T → a v T = 0} = {a | a v T = 0} := by
            ext a; simp [hv]
          rw [heq2]; exact isClosed_eq ((continuous_apply T).comp (continuous_apply v)) continuous_const
        · have heq2 : {a : V → Finset V → ℝ | v ∉ T → a v T = 0} = Set.univ := by
            ext a; simp [hv]
          rw [heq2]; exact isClosed_univ
      · exact isClosed_iInter fun T =>
          isClosed_le (continuous_finset_sum _ fun v _ => (continuous_apply T).comp (continuous_apply v))
            continuous_const
    have hsub : box ⊆ Set.univ.pi fun _ : V => Set.univ.pi fun T : Finset V => Set.Icc (0 : ℝ) (m' T) := by
      intro a ⟨ha0, _, hasum⟩ v _ T _
      exact ⟨ha0 v T, le_trans (Finset.single_le_sum (fun u _ => ha0 u T) (Finset.mem_univ v)) (hasum T)⟩
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl' hsub
  have hK_compact : IsCompact K := hbox_compact.image eval.toContinuousLinearMap.continuous
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨a, ⟨ha0, haZ, haS⟩, rfl⟩ _ ⟨b, ⟨hb0, hbZ, hbS⟩, rfl⟩ r s hr hs hrs
    refine ⟨r • a + s • b, ⟨fun v T => add_nonneg (mul_nonneg hr (ha0 v T)) (mul_nonneg hs (hb0 v T)),
      fun v T hv => by simp [haZ v T hv, hbZ v T hv],
      fun T => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        calc r * ∑ v, a v T + s * ∑ v, b v T ≤ r * m' T + s * m' T :=
              add_le_add (mul_le_mul_of_nonneg_left (haS T) hr) (mul_le_mul_of_nonneg_left (hbS T) hs)
          _ = m' T := by rw [← add_mul, hrs, one_mul]⟩, by simp [map_add, map_smul]⟩
  have hg_in_K : g ∈ K := by
    by_contra hnot
    obtain ⟨ℓ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_compact.isClosed hnot
    let w : V → ℝ := fun v => ℓ (Pi.single v 1)
    have hℓ_eq : ∀ x : V → ℝ, ℓ x = ∑ v : V, w v * x v := by
      intro x
      have hx : x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
        ext v; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul, w, mul_comm]
    -- Construct maximizing flow a* assigning each nonempty atom T to a max-weight vertex in T
    let μT : Finset V → ℝ := fun T =>
      if hT : T.Nonempty then max (T.sup' hT w) 0 else 0
    have hax : ∃ a ∈ box, ℓ (eval a) = ∑ T : Finset V, m' T * μT T := by
      let a : V → Finset V → ℝ := fun v T =>
        if hT : T.Nonempty then
          let vm := Classical.choose (Finset.exists_mem_eq_sup' hT w)
          if v = vm ∧ 0 < w vm then m' T else 0
        else 0
      have ha_box : a ∈ box := by
        refine ⟨fun v T => ?_, fun v T hv => ?_, fun T => ?_⟩
        · dsimp only [a]; split_ifs; exact hm'0 T; exact le_refl 0; exact le_refl 0
        · dsimp only [a]; split_ifs with hT hc
          · exfalso; exact hv (hc.1 ▸ (Classical.choose_spec (Finset.exists_mem_eq_sup' hT w)).1)
          · rfl
          · rfl
        · dsimp only [a]; split_ifs with hT
          · let vm := Classical.choose (Finset.exists_mem_eq_sup' hT w)
            by_cases hwv : 0 < w vm
            · rw [Finset.sum_eq_single vm]
              · simp [vm, hwv]
              · intro v _ hne; simp [vm, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [vm, hwv, hm'0 T]
          · simp [hm'0 T]
      refine ⟨a, ha_box, ?_⟩
      rw [hℓ_eq]
      calc ∑ v : V, w v * ∑ T : Finset V, a v T
          = ∑ T : Finset V, ∑ v : V, w v * a v T := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ T : Finset V, m' T * μT T := by
            refine Finset.sum_congr rfl fun T _ => ?_
            dsimp only [a, μT]; split_ifs with hT
            · let vm := Classical.choose (Finset.exists_mem_eq_sup' hT w)
              have hvm_eq : T.sup' hT w = w vm := (Classical.choose_spec (Finset.exists_mem_eq_sup' hT w)).2
              rw [show max (T.sup' hT w) 0 = max (w vm) 0 by rw [hvm_eq]]
              by_cases hwv : 0 < w vm
              · rw [Finset.sum_eq_single vm]
                · simp [vm, hwv, max_eq_left hwv.le, mul_comm]
                · intro v _ hne; simp [vm, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [vm, hwv, max_eq_right (le_of_not_gt hwv)]
            · simp
    obtain ⟨a, ha_box, hℓa⟩ := hax
    -- Threshold telescoping proves ∑ T, m' T * μT T ≥ ∑ v, w v * g v
    let thresh : Finset ℝ := (Finset.univ.image w).filter (fun t => 0 < t)
    let ts : List ℝ := thresh.sort (· ≤ ·)
    have hts_sort : ts.Pairwise (· < ·) := by
      have hs : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort thresh (· ≤ ·)
      have hnd : ts.Nodup := Finset.sort_nodup thresh (· ≤ ·)
      exact List.pairwise_iff_get.mpr fun i j hij =>
        lt_of_le_of_ne (List.pairwise_iff_get.mp hs i j hij)
          (fun he => hij.ne (List.nodup_iff_injective_get.mp hnd he))
    have hts_pos : ∀ t ∈ ts, 0 < t := fun t ht =>
      (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp ht)).2
    let step : Fin ts.length → ℝ := fun j =>
      ts.get j - if h : j.1 = 0 then 0 else ts.get ⟨j.1 - 1, by omega⟩
    have hstep_nn : ∀ j : Fin ts.length, 0 ≤ step j := by
      intro j; dsimp only [step]
      split_ifs with h0
      · have : 0 ≤ ts.get j := (hts_pos _ (List.get_mem ts j)).le; linarith
      · have hmono : StrictMono ts.get := List.pairwise_iff_get.mp hts_sort
        exact sub_nonneg.mpr (le_of_lt (hmono (by show j.1 - 1 < j.1; omega)))
    have hμ_exp : ∀ T : Finset V, μT T = ∑ j : Fin ts.length,
        step j * (if (T ∩ Finset.univ.filter (fun v => ts.get j ≤ w v)).Nonempty then (1 : ℝ) else 0) := by
      intro T; dsimp only [μT]
      by_cases hT : T.Nonempty
      · rw [dif_pos hT]
        have hmem_or : T.sup' hT w ≤ 0 ∨ T.sup' hT w ∈ ts := by
          by_cases hp : 0 < T.sup' hT w
          · right
            obtain ⟨vm, _, hvm⟩ := Finset.exists_mem_eq_sup' hT w
            rw [hvm, Finset.mem_sort (· ≤ ·)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨vm, Finset.mem_univ _, rfl⟩, hvm ▸ hp⟩
          · exact Or.inl (le_of_not_gt hp)
        rw [max_zero_eq_sum_steps ts hts_sort hts_pos (T.sup' hT w) hmem_or]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : ts.get j ≤ T.sup' hT w ↔
            (T ∩ Finset.univ.filter (fun v => ts.get j ≤ w v)).Nonempty := by
          constructor
          · intro hle
            obtain ⟨vm, hvmT, hvm⟩ := Finset.exists_mem_eq_sup' hT w
            exact ⟨vm, Finset.mem_inter.mpr ⟨hvmT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm ▸ hle⟩⟩⟩
          · rintro ⟨v, hv⟩
            have hvT := (Finset.mem_inter.mp hv).1
            have hvw := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
            exact le_trans hvw (Finset.le_sup' w hvT)
        exact congrArg (step j * ·) (if_congr hiff rfl rfl)
      · rw [dif_neg hT]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        simp [Finset.not_nonempty_iff_eq_empty.mp hT]
    have hlow : ∑ v : V, w v * g v ≤ ∑ T : Finset V, m' T * μT T := by
      calc ∑ v : V, w v * g v
          ≤ ∑ v : V, max (w v) 0 * g v :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 v)
        _ = ∑ v : V, (∑ j : Fin ts.length, step j * (if ts.get j ≤ w v then (1 : ℝ) else 0)) * g v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hmem_or : w v ≤ 0 ∨ w v ∈ ts := by
              by_cases hp : 0 < w v
              · right; rw [Finset.mem_sort (· ≤ ·)]
                exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hp⟩
              · exact Or.inl (le_of_not_gt hp)
            rw [max_zero_eq_sum_steps ts hts_sort hts_pos (w v) hmem_or]
        _ = ∑ j : Fin ts.length, step j * (∑ v ∈ Finset.univ.filter (fun v => ts.get j ≤ w v), g v) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ ≤ ∑ j : Fin ts.length, step j *
              (volume (⋃ v ∈ Finset.univ.filter (fun v => ts.get j ≤ w v), L' v)).toReal :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hhall' _) (hstep_nn j)
        _ = ∑ j : Fin ts.length, step j *
              ∑ T : Finset V, m' T *
                (if (T ∩ Finset.univ.filter (fun v => ts.get j ≤ w v)).Nonempty then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hvol_sum]
            congr 1; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
        _ = ∑ T : Finset V, m' T * μT T := by
            simp_rw [hμ_exp, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun j _ => by ring
    linarith [hlt (eval a) ⟨a, ha_box, rfl⟩, hgt, hℓa, hℓ_eq g, hlow]
  obtain ⟨a, ⟨ha0, haZ, haS⟩, ha_eval⟩ := hg_in_K
  -- Partition each nonempty Venn atom T according to a · T
  have hpart : ∀ T : Finset V, ∃ P : V → Set ℝ,
      (∀ v, MeasurableSet (P v)) ∧
      (∀ v, T.Nonempty → P v ⊆ vennAtom L' T) ∧
      (∀ v, ¬ T.Nonempty → P v = ∅) ∧
      (∀ v u, v ≠ u → Disjoint (P v) (P u)) ∧
      (∀ v, volume (P v) = ENNReal.ofReal (a v T)) := by
    intro T
    by_cases hTne : T.Nonempty
    · obtain ⟨v0, hv0⟩ := hTne
      have hTne' : T.Nonempty := ⟨v0, hv0⟩
      have hTfin : volume (vennAtom L' T) ≠ ⊤ :=
        ne_top_of_le_ne_top (hL'fin v0) (measure_mono (vennAtom_subset L' hv0))
      have hsum_le : ENNReal.ofReal (∑ v : V, a v T) ≤ volume (vennAtom L' T) := by
        have h1 : ∑ v : V, a v T ≤ (volume (vennAtom L' T)).toReal := by
          have := haS T; simp [m', m, hTne'] at this; exact this
        rw [← ENNReal.ofReal_toReal hTfin]
        exact ENNReal.ofReal_le_ofReal h1
      obtain ⟨P, hPm, hPsub, hPdisj, hPvol⟩ :=
        exists_partition_of_measurable (vennAtom_measurable hL'm T) hTfin (fun v => a v T) (fun v => ha0 v T) hsum_le
      exact ⟨P, hPm, fun v _ => hPsub v, fun _ h => absurd hTne' h, hPdisj, hPvol⟩
    · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ h => absurd h hTne, fun _ _ => rfl,
        fun _ _ _ => by simp, fun v => ?_⟩
      have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      simp [haZ v T (by simp [hTe])]
  let PT : Finset V → V → Set ℝ := fun T => Classical.choose (hpart T)
  have hPT := fun T => Classical.choose_spec (hpart T)
  let φ : V → Set ℝ := fun v => ⋃ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), PT T v
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro v; exact MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ => (hPT T).1 v
  · intro v x hx
    obtain ⟨T, hTv, hxT⟩ := Set.mem_iUnion₂.mp hx
    have hvT : v ∈ T := (Finset.mem_filter.mp hTv).2
    exact hL'sub v (vennAtom_subset L' hvT ((hPT T).2.1 v ⟨v, hvT⟩ hxT))
  · intro v
    have hpw : (↑(Finset.univ.filter fun T : Finset V => v ∈ T) : Set (Finset V)).PairwiseDisjoint (fun T => PT T v) := by
      intro T₁ h1 T₂ h2 hne
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      exact (vennAtom_pairwiseDisjoint L' hne).mono ((hPT T₁).2.1 v ⟨v, hv1⟩) ((hPT T₂).2.1 v ⟨v, hv2⟩)
    rw [measure_biUnion_finset hpw fun T _ => (hPT T).1 v]
    have hvol_eq : ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), volume (PT T v) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), ENNReal.ofReal (a v T) :=
      Finset.sum_congr rfl fun T _ => (hPT T).2.2.2.2 v
    rw [hvol_eq]
    have hg_eq : g v = ∑ T ∈ Finset.univ.filter (fun T : Finset V => v ∈ T), a v T := by
      have := (congrFun ha_eval v).symm
      dsimp only [eval] at this
      rw [this]
      exact (Finset.sum_subset (Finset.subset_univ _) fun T _ hT =>
        haZ v T (fun hv => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))).symm
    rw [hg_eq, ENNReal.ofReal_sum_of_nonneg fun T _ => ha0 v T]
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hxu hxv => ?_
    obtain ⟨T₁, h1, hx1⟩ := Set.mem_iUnion₂.mp hxu
    obtain ⟨T₂, h2, hx2⟩ := Set.mem_iUnion₂.mp hxv
    by_cases heq : T₁ = T₂
    · subst heq; exact Set.disjoint_left.mp ((hPT T₁).2.2.2.1 u v huv.ne) hx1 hx2
    · exact Set.disjoint_left.mp (vennAtom_pairwiseDisjoint L' heq)
        ((hPT T₁).2.1 u ⟨u, (Finset.mem_filter.mp h1).2⟩ hx1)
        ((hPT T₂).2.1 v ⟨v, (Finset.mem_filter.mp h2).2⟩ hx2)

private lemma lemma36_kn_minus_matching (V : Type) [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (M : Finset (Sym2 V)) (g : V → ℝ) (L : V → Set ℝ)
    (hndiag : ∀ e ∈ M, ¬ e.IsDiag)
    (hpw : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))
    (hHad : ∀ u v : V, u ≠ v → (H.Adj u v ↔ s(u, v) ∉ M))
    (hg0 : ∀ v, 0 ≤ g v) (hLm : ∀ v, MeasurableSet (L v))
    (hcond1 : ∀ v : V, (∀ e ∈ M, v ∉ e) →
      ENNReal.ofReal
        ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g u) +
         (∑ e ∈ M, Sym2.lift ⟨fun x y => max (g x) (g y), fun _ _ => max_comm _ _⟩ e)) ≤
      volume (L v))
    (hcond2 : ∀ v : V, (∃ e ∈ M, v ∈ e) →
      ENNReal.ofReal
        (g v + ∑ e ∈ M.filter (fun e => v ∉ e),
          Sym2.lift ⟨fun x y => max (g x) (g y), fun _ _ => max_comm _ _⟩ e) ≤
      volume (L v))
    (hcond3 : ∀ u v : V, s(u, v) ∈ M →
      ENNReal.ofReal (∑ w : V, g w) ≤ volume (L u) + volume (L v)) :
    HasFractionalListColoring H g L := by
  classical
  -- Truncate to finite measure with budget ∑ g w
  obtain ⟨L0, hL0m, hL0sub, hL0fin, hL0eq, hL0inf⟩ := truncate_lists_finite L hLm (∑ w : V, g w)
  let edgeMax : Sym2 V → ℝ := Sym2.lift ⟨fun x y => max (g x) (g y), fun _ _ => max_comm _ _⟩
  let edgeMaxOf (g' : V → ℝ) : Sym2 V → ℝ := Sym2.lift ⟨fun x y => max (g' x) (g' y), fun _ _ => max_comm _ _⟩
  have hedge_le_sum : ∀ g' : V → ℝ, (∀ w, 0 ≤ g' w) →
      (∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u) +
      (∑ e ∈ M, edgeMaxOf g' e) ≤ ∑ w : V, g' w := by
    intro g' hg'0
    have h1 : ∑ e ∈ M, edgeMaxOf g' e ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ e ∈ M, u ∈ e), g' u := by
      have hterm : ∀ e ∈ M, edgeMaxOf g' e ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∈ e), g' u := by
        intro e he
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := fun h => hndiag s(x, y) he (by simp [h])
        have hset : Finset.univ.filter (fun u : V => u ∈ s(x, y)) = {x, y} := by
          ext u; simp
        rw [hset, Finset.sum_pair hxy]
        dsimp only [edgeMaxOf]; simp only [Sym2.lift_mk]
        exact max_le (by linarith [hg'0 y]) (by linarith [hg'0 x])
      calc ∑ e ∈ M, edgeMaxOf g' e
          ≤ ∑ e ∈ M, ∑ u ∈ Finset.univ.filter (fun u => u ∈ e), g' u := Finset.sum_le_sum hterm
        _ = ∑ u ∈ M.biUnion (fun e => Finset.univ.filter (fun u => u ∈ e)), g' u := by
            symm; exact Finset.sum_biUnion fun e₁ h1 e₂ h2 hne =>
              Finset.disjoint_left.mpr fun u hu1 hu2 =>
                hpw e₁ h1 e₂ h2 hne u ⟨(Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2⟩
        _ = ∑ u ∈ Finset.univ.filter (fun u => ∃ e ∈ M, u ∈ e), g' u := by
            congr 1; ext u; simp
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun u => ∃ e ∈ M, u ∈ e) (f := g')
    have hneg : Finset.univ.filter (fun u => ¬ ∃ e ∈ M, u ∈ e) =
        Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e) := by
      ext u; simp
    rw [hneg] at hpart
    linarith
  have hL0_c1 : ∀ v : V, (∀ e ∈ M, v ∉ e) →
      ENNReal.ofReal
        ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g u) + ∑ e ∈ M, edgeMaxOf g e) ≤
      volume (L0 v) := by
    intro v hv
    by_cases hfin : volume (L v) = ⊤
    · exact le_trans (ENNReal.ofReal_le_ofReal (hedge_le_sum g hg0)) (hL0inf v hfin)
    · rw [hL0eq v hfin]; exact hcond1 v hv
  have hL0_c2 : ∀ v : V, (∃ e ∈ M, v ∈ e) →
      ENNReal.ofReal (g v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g e) ≤ volume (L0 v) := by
    intro v hv
    by_cases hfin : volume (L v) = ⊤
    · obtain ⟨e0, he0, hve0⟩ := hv
      have hle_sum : g v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g e ≤ ∑ w : V, g w := by
        have h1 : g v ≤ edgeMaxOf g e0 := by
          induction e0 using Sym2.ind with | _ x y =>
          rcases Sym2.mem_iff.mp hve0 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h2 : edgeMaxOf g e0 + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g e ≤ ∑ e ∈ M, edgeMaxOf g e := by
          have heq : M.filter (fun e => v ∉ e) = M.erase e0 := by
            ext e; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨heM, hne⟩; exact ⟨fun h => hne (h ▸ hve0), heM⟩
            · rintro ⟨hne, heM⟩; exact ⟨heM, fun hve => hpw e heM e0 he0 hne v ⟨hve, hve0⟩⟩
          rw [heq, Finset.add_sum_erase M _ he0]
        have h3 := hedge_le_sum g hg0
        have h4 : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g u :=
          Finset.sum_nonneg fun u _ => hg0 u
        linarith
      exact le_trans (ENNReal.ofReal_le_ofReal hle_sum) (hL0inf v hfin)
    · rw [hL0eq v hfin]; exact hcond2 v hv
  have hL0_c3 : ∀ u v : V, s(u, v) ∈ M →
      ENNReal.ofReal (∑ w : V, g w) ≤ volume (L0 u) + volume (L0 v) := by
    intro u v huv
    by_cases hfu : volume (L u) = ⊤
    · exact le_trans (hL0inf u hfu) (le_self_add)
    · by_cases hfv : volume (L v) = ⊤
      · exact le_trans (hL0inf v hfv) (le_add_self)
      · rw [hL0eq u hfu, hL0eq v hfv]; exact hcond3 u v huv
  -- Measure (overlapCount, positiveDemandCount) decreases strictly!
  let interVol (L' : V → Set ℝ) : Sym2 V → ENNReal :=
    Sym2.lift ⟨fun x y => volume (L' x ∩ L' y), fun x y => by
      change volume (L' x ∩ L' y) = volume (L' y ∩ L' x); rw [Set.inter_comm]⟩
  let ovCount (L' : V → Set ℝ) : ℕ := (M.filter fun e => 0 < interVol L' e).card
  let posCount (g' : V → ℝ) : ℕ := (Finset.univ.filter fun v : V => ∃ e ∈ M, v ∈ e ∧ 0 < g' v).card
  let lex (g' : V → ℝ) (L' : V → Set ℝ) : ℕ :=
    ovCount L' * (Fintype.card V + 1) + posCount g'
  suffices hmain : ∀ k : ℕ, ∀ (g' : V → ℝ) (L' : V → Set ℝ),
      lex g' L' = k →
      (∀ v, 0 ≤ g' v) →
      (∀ v, MeasurableSet (L' v)) →
      (∀ v, volume (L' v) ≠ ⊤) →
      (∀ v : V, (∀ e ∈ M, v ∉ e) →
        ENNReal.ofReal
          ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u) + ∑ e ∈ M, edgeMaxOf g' e) ≤
        volume (L' v)) →
      (∀ v : V, (∃ e ∈ M, v ∈ e) → 0 < g' v →
        ENNReal.ofReal (g' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e) ≤ volume (L' v)) →
      (∀ u v : V, s(u, v) ∈ M → 0 < g' u → 0 < g' v →
        ENNReal.ofReal (∑ w : V, g' w) ≤ volume (L' u) + volume (L' v)) →
      HasFractionalListColoring H g' L' by
    obtain ⟨φ, hφm, hφsub, hφvol, hφdisj⟩ :=
      hmain (lex g L0) g L0 rfl hg0 hL0m hL0fin hL0_c1 (fun v hv _ => hL0_c2 v hv)
        (fun u v huv _ _ => hL0_c3 u v huv)
    exact ⟨φ, hφm, fun v => (hφsub v).trans (hL0sub v), hφvol, hφdisj⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g' L' hk hg'0 hL'm hL'fin hc1 hc2 hc3
    -- Case 1: every edge of M has zero overlap measure -> Hall's lemma applies!
    by_cases hzero : ovCount L' = 0
    · have hdisj_vol : ∀ u v : V, s(u, v) ∈ M → volume (L' u ∩ L' v) = 0 := by
        intro u v huv
        have hemp : M.filter (fun e => 0 < interVol L' e) = ∅ := Finset.card_eq_zero.mp hzero
        by_contra hne
        have : s(u, v) ∈ M.filter (fun e => 0 < interVol L' e) :=
          Finset.mem_filter.mpr ⟨huv, pos_iff_ne_zero.mpr hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      refine lemma35_halls V H g' L' hg'0 hL'm fun S0 => ?_
      let S : Finset V := S0.filter (fun w => 0 < g' w)
      have hS_sum : ∑ w ∈ S0, g' w = ∑ w ∈ S, g' w := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot =>
          le_antisymm (le_of_not_gt fun hp => hnot (Finset.mem_filter.mpr ⟨hw, hp⟩)) (hg'0 w)
      have hS_vol : volume (⋃ w ∈ S, L' w) ≤ volume (⋃ w ∈ S0, L' w) :=
        measure_mono (Set.biUnion_subset_biUnion_left fun w hw => (Finset.mem_filter.mp hw).1)
      rw [hS_sum]
      refine le_trans ?_ hS_vol
      by_cases hpair : ∃ u ∈ S, ∃ v ∈ S, s(u, v) ∈ M
      · obtain ⟨u, huS, v, hvS, huvM⟩ := hpair
        have hvol_uv : volume (L' u ∪ L' v) = volume (L' u) + volume (L' v) := by
          have := measure_union_add_inter (μ := volume) (L' u) (hL'm v)
          rw [hdisj_vol u v huvM, add_zero] at this; exact this
        calc ENNReal.ofReal (∑ w ∈ S, g' w)
            ≤ ENNReal.ofReal (∑ w : V, g' w) :=
              ENNReal.ofReal_le_ofReal (Finset.sum_le_univ_sum_of_nonneg hg'0)
          _ ≤ volume (L' u) + volume (L' v) :=
              hc3 u v huvM (Finset.mem_filter.mp huS).2 (Finset.mem_filter.mp hvS).2
          _ = volume (L' u ∪ L' v) := hvol_uv.symm
          _ ≤ volume (⋃ w ∈ S, L' w) := measure_mono (Set.union_subset
              (Set.subset_biUnion_of_mem huS) (Set.subset_biUnion_of_mem hvS))
      · push Not at hpair
        by_cases hfree : ∃ v ∈ S, ∀ e ∈ M, v ∉ e
        · obtain ⟨v, hvS, hvfree⟩ := hfree
          have hS_le : ∑ w ∈ S, g' w ≤
              (∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u) + ∑ e ∈ M, edgeMaxOf g' e := by
            have hpart := Finset.sum_filter_add_sum_filter_not (s := S)
              (p := fun w => ∀ e ∈ M, w ∉ e) (f := g')
            have h1 : ∑ w ∈ S.filter (fun w => ∀ e ∈ M, w ∉ e), g' w ≤
                ∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                fun _ _ _ => hg'0 _
            have h2 : ∑ w ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e), g' w ≤ ∑ e ∈ M, edgeMaxOf g' e := by
              have he_of : ∀ w ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e), ∃ e ∈ M, w ∈ e := by
                intro w hw; have h := (Finset.mem_filter.mp hw).2; push Not at h; exact h
              let f_e : V → Sym2 V := fun w =>
                if hw : ∃ e ∈ M, w ∈ e then Classical.choose hw else s(w, w)
              have hinj : ∀ u ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e),
                  ∀ w ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e), f_e u = f_e w → u = w := by
                intro u hu w hw heq
                have huM := Classical.choose_spec (he_of u hu)
                have hwM := Classical.choose_spec (he_of w hw)
                have hf_eq : Classical.choose (he_of u hu) = Classical.choose (he_of w hw) := by
                  simpa [f_e, he_of u hu, he_of w hw] using heq
                have hw_in : w ∈ Classical.choose (he_of u hu) := hf_eq ▸ hwM.2
                by_contra hne
                have hsm : s(u, w) = Classical.choose (he_of u hu) := by
                  generalize heq_e : Classical.choose (he_of u hu) = e at huM hw_in ⊢
                  induction e using Sym2.ind with | _ a b =>
                  rcases Sym2.mem_iff.mp huM.2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hw_in with rfl | rfl
                  · exact absurd rfl hne
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hne
                exact hpair u (Finset.mem_filter.mp hu).1 w (Finset.mem_filter.mp hw).1 (hsm ▸ huM.1)
              calc ∑ w ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e), g' w
                  ≤ ∑ w ∈ S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e), edgeMaxOf g' (f_e w) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    have hspec := Classical.choose_spec (he_of w hw)
                    simp only [f_e, dif_pos (he_of w hw)]
                    generalize heq_e : Classical.choose (he_of w hw) = e at hspec ⊢
                    induction e using Sym2.ind with | _ x y =>
                    rcases Sym2.mem_iff.mp hspec.2 with rfl | rfl
                    · exact le_max_left _ _
                    · exact le_max_right _ _
                _ = ∑ e ∈ (S.filter (fun w => ¬ ∀ e ∈ M, w ∉ e)).image f_e, edgeMaxOf g' e := by
                    rw [Finset.sum_image (fun u hu w hw heq => hinj u hu w hw heq)]
                _ ≤ ∑ e ∈ M, edgeMaxOf g' e :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun e he => by
                        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
                        simp only [f_e, dif_pos (he_of w hw)]
                        exact (Classical.choose_spec (he_of w hw)).1)
                      (fun e _ _ => by induction e using Sym2.ind with | _ x y => exact le_max_of_le_left (hg'0 x))
            linarith
          calc ENNReal.ofReal (∑ w ∈ S, g' w)
              ≤ ENNReal.ofReal ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u) + ∑ e ∈ M, edgeMaxOf g' e) :=
                ENNReal.ofReal_le_ofReal hS_le
            _ ≤ volume (L' v) := hc1 v hvfree
            _ ≤ volume (⋃ w ∈ S, L' w) := measure_mono (Set.subset_biUnion_of_mem hvS)
        · push Not at hfree
          by_cases hSpos : ∃ v ∈ S, 0 < g' v
          · obtain ⟨v, hvS, hvpos⟩ := hSpos
            have hS_le : ∑ w ∈ S, g' w ≤ g' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e := by
              rw [← Finset.add_sum_erase S g' hvS]
              refine add_le_add le_rfl ?_
              have he_of : ∀ w ∈ S.erase v, ∃ e ∈ M, w ∈ e :=
                fun w hw => hfree w (Finset.mem_of_mem_erase hw)
              let f_e : V → Sym2 V := fun w =>
                if hw : ∃ e ∈ M, w ∈ e then Classical.choose hw else s(w, w)
              have hinj : ∀ u ∈ S.erase v, ∀ w ∈ S.erase v, f_e u = f_e w → u = w := by
                intro u hu w hw heq
                have huM := Classical.choose_spec (he_of u hu)
                have hwM := Classical.choose_spec (he_of w hw)
                have hf_eq : Classical.choose (he_of u hu) = Classical.choose (he_of w hw) := by
                  simpa [f_e, he_of u hu, he_of w hw] using heq
                have hw_in : w ∈ Classical.choose (he_of u hu) := hf_eq ▸ hwM.2
                by_contra hne
                have hsm : s(u, w) = Classical.choose (he_of u hu) := by
                  generalize heq_e : Classical.choose (he_of u hu) = e at huM hw_in ⊢
                  induction e using Sym2.ind with | _ a b =>
                  rcases Sym2.mem_iff.mp huM.2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hw_in with rfl | rfl
                  · exact absurd rfl hne
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hne
                exact hpair u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) (hsm ▸ huM.1)
              have hnotv : ∀ w (hw : w ∈ S.erase v), v ∉ Classical.choose (he_of w hw) := by
                intro w hw hv_in
                have hwM := Classical.choose_spec (he_of w hw)
                have hne : w ≠ v := (Finset.mem_erase.mp hw).1
                have hsm : s(w, v) = Classical.choose (he_of w hw) := by
                  generalize heq_e : Classical.choose (he_of w hw) = e at hwM hv_in ⊢
                  induction e using Sym2.ind with | _ a b =>
                  rcases Sym2.mem_iff.mp hwM.2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hv_in with rfl | rfl
                  · exact absurd rfl hne
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hne
                exact hpair w (Finset.mem_of_mem_erase hw) v hvS (hsm ▸ hwM.1)
              calc ∑ w ∈ S.erase v, g' w
                  ≤ ∑ w ∈ S.erase v, edgeMaxOf g' (f_e w) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    have hspec := Classical.choose_spec (he_of w hw)
                    simp only [f_e, dif_pos (he_of w hw)]
                    generalize heq_e : Classical.choose (he_of w hw) = e at hspec ⊢
                    induction e using Sym2.ind with | _ x y =>
                    rcases Sym2.mem_iff.mp hspec.2 with rfl | rfl
                    · exact le_max_left _ _
                    · exact le_max_right _ _
                _ = ∑ e ∈ (S.erase v).image f_e, edgeMaxOf g' e := by
                    rw [Finset.sum_image (fun u hu w hw heq => hinj u hu w hw heq)]
                _ ≤ ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun e he => by
                        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
                        simp only [f_e, dif_pos (he_of w hw)]
                        exact Finset.mem_filter.mpr ⟨(Classical.choose_spec (he_of w hw)).1, hnotv w hw⟩)
                      (fun e _ _ => by induction e using Sym2.ind with | _ x y => exact le_max_of_le_left (hg'0 x))
            calc ENNReal.ofReal (∑ w ∈ S, g' w)
                ≤ ENNReal.ofReal (g' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e) :=
                  ENNReal.ofReal_le_ofReal hS_le
              _ ≤ volume (L' v) := hc2 v (hfree v hvS) hvpos
              _ ≤ volume (⋃ w ∈ S, L' w) := measure_mono (Set.subset_biUnion_of_mem hvS)
          · push Not at hSpos
            have hsum0 : ∑ w ∈ S, g' w = 0 :=
              Finset.sum_eq_zero fun w hw => le_antisymm (hSpos w hw) (hg'0 w)
            simp [hsum0]
    -- Case 2: some edge e = s(x, y) ∈ M has positive overlap measure
    obtain ⟨e0, he0f⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    have he0M : e0 ∈ M := (Finset.mem_filter.mp he0f).1
    have he0pos : 0 < interVol L' e0 := (Finset.mem_filter.mp he0f).2
    -- Extract ordered pair (x, y) with e0 = s(x, y) and g' x ≤ g' y
    have hex_pair : ∃ x y : V, s(x, y) = e0 ∧ x ≠ y ∧ g' x ≤ g' y := by
      induction e0 using Sym2.ind with | _ a b =>
      have hab : a ≠ b := fun h => hndiag s(a, b) he0M (by simp [h])
      rcases le_total (g' a) (g' b) with h | h
      · exact ⟨a, b, rfl, hab, h⟩
      · exact ⟨b, a, Sym2.eq_swap, hab.symm, h⟩
    obtain ⟨x, y, hxy_eq, hxy_ne, hgx_le_gy⟩ := hex_pair
    have hxyM : s(x, y) ∈ M := hxy_eq ▸ he0M
    have hpos_xy : 0 < volume (L' x ∩ L' y) := by simpa [interVol, ← hxy_eq] using he0pos
    have hfin_xy : volume (L' x ∩ L' y) ≠ ⊤ :=
      ne_top_of_le_ne_top (hL'fin x) (measure_mono Set.inter_subset_left)
    -- If g' x = 0, then we can simply remove (L' x ∩ L' y) from L' x or L' y? Wait:
    -- Even better: if g' x = 0, removing C = L' x ∩ L' y from L' y drops overlap measure to 0,
    -- preserves L' x untouched, AND reduces g' y by 0? Wait: no, that might shrink L' y!
    -- Instead, if g' x = 0, we can't remove C from L' y without losing C for y.
    -- WAIT! If g' x = 0, we can drop x from V! Or just ignore L' x by replacing L' x with ∅!!
    by_cases hgx0 : g' x = 0
    · let L'' : V → Set ℝ := fun v => if v = x then ∅ else L' v
      have hsub_ov : M.filter (fun e => 0 < interVol L'' e) ⊂ M.filter (fun e => 0 < interVol L' e) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          have heM := (Finset.mem_filter.mp he).1
          have hpe := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨heM, lt_of_lt_of_le hpe ?_⟩
          induction e using Sym2.ind with | _ a b =>
          dsimp only [interVol]; simp only [Sym2.lift_mk]
          exact measure_mono (Set.inter_subset_inter
            (by dsimp only [L'']; split_ifs with ha; exact Set.empty_subset _; exact Set.Subset.rfl)
            (by dsimp only [L'']; split_ifs with hb; exact Set.empty_subset _; exact Set.Subset.rfl))
        · intro heq
          have : s(x, y) ∈ M.filter (fun e => 0 < interVol L'' e) := by rw [heq]; exact hxy_eq ▸ he0f
          have hpos : 0 < interVol L'' s(x, y) := (Finset.mem_filter.mp this).2
          simp [interVol, L''] at hpos
      have hlex_lt : lex g' L'' < k := by
        rw [← hk]; dsimp only [lex, ovCount]
        have hlt : (M.filter (fun e => 0 < interVol L'' e)).card < (M.filter (fun e => 0 < interVol L' e)).card :=
          Finset.card_lt_card hsub_ov
        have hpos_le : posCount g' ≤ Fintype.card V := by
          simpa [posCount] using Finset.card_le_univ (Finset.univ.filter fun v : V => ∃ e ∈ M, v ∈ e ∧ 0 < g' v)
        nlinarith
      have hL''m : ∀ v, MeasurableSet (L'' v) := fun v => by
        dsimp only [L'']; split_ifs; exact MeasurableSet.empty; exact hL'm v
      have hL''fin : ∀ v, volume (L'' v) ≠ ⊤ := fun v => by
        dsimp only [L'']; split_ifs; simp; exact hL'fin v
      have hc1' : ∀ v : V, (∀ e ∈ M, v ∉ e) →
          ENNReal.ofReal
            ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u) + ∑ e ∈ M, edgeMaxOf g' e) ≤
          volume (L'' v) := fun v hv => by
        have hvx : v ≠ x := fun h => hv e0 he0M (h ▸ hxy_eq ▸ by simp)
        simpa [L'', hvx] using hc1 v hv
      have hc2' : ∀ v : V, (∃ e ∈ M, v ∈ e) → 0 < g' v →
          ENNReal.ofReal (g' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e) ≤ volume (L'' v) := fun v hv hpos => by
        have hvx : v ≠ x := fun h => by rw [h, hgx0] at hpos; exact lt_irrefl 0 hpos
        simpa [L'', hvx] using hc2 v hv hpos
      have hc3' : ∀ u v : V, s(u, v) ∈ M → 0 < g' u → 0 < g' v →
          ENNReal.ofReal (∑ w : V, g' w) ≤ volume (L'' u) + volume (L'' v) := by
        intro u v huv hgu hgv
        have hux : u ≠ x := fun h => by rw [h, hgx0] at hgu; exact lt_irrefl 0 hgu
        have hvx : v ≠ x := fun h => by rw [h, hgx0] at hgv; exact lt_irrefl 0 hgv
        simpa [L'', hux, hvx] using hc3 u v huv hgu hgv
      obtain ⟨φ', hφ'm, hφ'sub, hφ'vol, hφ'disj⟩ :=
        ih (lex g' L'') hlex_lt g' L'' rfl hg'0 hL''m hL''fin hc1' hc2' hc3'
      exact ⟨φ', hφ'm, fun v => (hφ'sub v).trans (by dsimp only [L'']; split_ifs; exact Set.empty_subset _; exact Set.Subset.rfl), hφ'vol, hφ'disj⟩
    -- Wait: let's pull out the clean `g' x > 0` step right here, and put `|V|` in the induction metric!
    have hgx_pos : 0 < g' x := lt_of_le_of_ne (hg'0 x) (Ne.symm hgx0)
    let r : ℝ := min (g' x) (volume (L' x ∩ L' y)).toReal
    have hr_pos : 0 < r := lt_min hgx_pos (ENNReal.toReal_pos (ne_of_gt hpos_xy) hfin_xy)
    have hr_le_gx : r ≤ g' x := min_le_left _ _
    have hr_le_gy : r ≤ g' y := le_trans hr_le_gx hgx_le_gy
    have hr_le_ov : ENNReal.ofReal r ≤ volume (L' x ∩ L' y) := by
      rw [← ENNReal.ofReal_toReal hfin_xy]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    obtain ⟨C, hCm, hCsub, hCvol⟩ := exists_subset_volume_eq ((hL'm x).inter (hL'm y)) hfin_xy hr_pos.le hr_le_ov
    let g'' : V → ℝ := fun v => if v = x ∨ v = y then g' v - r else g' v
    let L'' : V → Set ℝ := fun v => L' v \ C
    have hg''0 : ∀ v, 0 ≤ g'' v := fun v => by
      dsimp only [g'']; split_ifs with h
      · rcases h with rfl | rfl <;> linarith
      · exact hg'0 v
    have hL''m : ∀ v, MeasurableSet (L'' v) := fun v => (hL'm v).diff hCm
    have hL''fin : ∀ v, volume (L'' v) ≠ ⊤ := fun v => ne_top_of_le_ne_top (hL'fin v) (measure_mono Set.diff_subset)
    have hvol_drop : ∀ v : V, volume (L' v) - ENNReal.ofReal r ≤ volume (L'' v) := by
      intro v
      have h1 : L' v ⊆ L'' v ∪ C := fun z hz => by
        by_cases hzc : z ∈ C; exact Or.inr hzc; exact Or.inl ⟨hz, hzc⟩
      have h2 := le_trans (measure_mono h1) (measure_union_le (μ := volume) (L'' v) C)
      rw [hCvol] at h2
      exact tsub_le_iff_right.mpr h2
    have hvol_drop_xy : ∀ v : V, v = x ∨ v = y → volume (L'' v) = volume (L' v) - ENNReal.ofReal r := by
      intro v hv
      have hsubC : C ⊆ L' v := hCsub.trans (by rcases hv with rfl | rfl; exact Set.inter_subset_left; exact Set.inter_subset_right)
      rw [measure_diff hsubC hCm.nullMeasurableSet (by rw [hCvol]; exact ENNReal.ofReal_ne_top), hCvol]
    have hedge_e0 : edgeMaxOf g'' e0 = edgeMaxOf g' e0 - r := by
      rw [← hxy_eq]; dsimp only [edgeMaxOf]; simp only [Sym2.lift_mk, g'', or_true, true_or, ↓reduceIte]
      rw [max_eq_right (by linarith), max_eq_right hgx_le_gy]
    have hedge_other : ∀ e ∈ M, e ≠ e0 → edgeMaxOf g'' e = edgeMaxOf g' e := by
      intro e he hne
      induction e using Sym2.ind with | _ a b =>
      have ha : ¬ (a = x ∨ a = y) := by
        rintro (rfl | rfl)
        · exact hpw s(a, b) he e0 he0M hne a ⟨by simp, hxy_eq ▸ by simp⟩
        · exact hpw s(a, b) he e0 he0M hne a ⟨by simp, hxy_eq ▸ by simp⟩
      have hb : ¬ (b = x ∨ b = y) := by
        rintro (rfl | rfl)
        · exact hpw s(a, b) he e0 he0M hne b ⟨by simp, hxy_eq ▸ by simp⟩
        · exact hpw s(a, b) he e0 he0M hne b ⟨by simp, hxy_eq ▸ by simp⟩
      dsimp only [edgeMaxOf]; simp [g'', ha, hb]
    have hsum_drop : ∑ w : V, g'' w = (∑ w : V, g' w) - 2 * r := by
      have : ∀ w : V, g'' w = g' w - if w = x ∨ w = y then r else 0 := fun w => by
        dsimp only [g'']; split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib]
      congr 1
      have hset : Finset.univ.filter (fun w : V => w = x ∨ w = y) = {x, y} := by ext w; simp
      rw [← Finset.sum_filter, hset, Finset.sum_pair hxy_ne]; ring
    have hM_drop : ∑ e ∈ M, edgeMaxOf g'' e = (∑ e ∈ M, edgeMaxOf g' e) - r := by
      rw [← Finset.add_sum_erase M _ he0M, ← Finset.add_sum_erase M _ he0M, hedge_e0]
      have hrest_eq : ∑ e ∈ M.erase e0, edgeMaxOf g'' e = ∑ e ∈ M.erase e0, edgeMaxOf g' e :=
        Finset.sum_congr rfl fun e he => hedge_other e (Finset.mem_of_mem_erase he) (Finset.mem_erase.mp he).1
      rw [hrest_eq]; ring
    have hfree_eq : ∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g'' u =
        ∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g' u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hux : u ≠ x := fun h => (Finset.mem_filter.mp hu).2 e0 he0M (h ▸ hxy_eq ▸ by simp)
      have huy : u ≠ y := fun h => (Finset.mem_filter.mp hu).2 e0 he0M (h ▸ hxy_eq ▸ by simp)
      simp [g'', hux, huy]
    have hc1' : ∀ v : V, (∀ e ∈ M, v ∉ e) →
        ENNReal.ofReal
          ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g'' u) + ∑ e ∈ M, edgeMaxOf g'' e) ≤
        volume (L'' v) := by
      intro v hv; rw [hfree_eq, hM_drop]
      refine le_trans ?_ (hvol_drop v)
      refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
      rw [← ENNReal.ofReal_add (by
        have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e)) => hg'0 u
        have h2 : 0 ≤ ∑ e ∈ M, edgeMaxOf g' e - r := by
          rw [← hM_drop]; exact Finset.sum_nonneg fun e _ => by
            induction e using Sym2.ind with | _ a b => exact le_max_of_le_left (hg''0 a)
        linarith) hr_pos.le]
      convert hc1 v hv using 2; ring
    have hc2' : ∀ v : V, (∃ e ∈ M, v ∈ e) → 0 < g'' v →
        ENNReal.ofReal (g'' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g'' e) ≤ volume (L'' v) := by
      intro v hv _
      have hsum_v : g'' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g'' e =
          (g' v + ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e) - r := by
        by_cases hvxy : v = x ∨ v = y
        · have he0_not : e0 ∉ M.filter (fun e => v ∉ e) := by
            intro h; have h2 := (Finset.mem_filter.mp h).2
            rcases hvxy with rfl | rfl <;> exact h2 (hxy_eq ▸ by simp)
          have hrest : ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g'' e =
              ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e :=
            Finset.sum_congr rfl fun e he => hedge_other e (Finset.mem_filter.mp he).1 (fun h => he0_not (h ▸ he))
          simp [g'', hvxy, hrest]; ring
        · have he0_in : e0 ∈ M.filter (fun e => v ∉ e) :=
            Finset.mem_filter.mpr ⟨he0M, fun hv0 => by
              rw [← hxy_eq] at hv0; exact hvxy (Sym2.mem_iff.mp hv0)⟩
          have hM_v : ∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g'' e =
              (∑ e ∈ M.filter (fun e => v ∉ e), edgeMaxOf g' e) - r := by
            rw [← Finset.add_sum_erase _ _ he0_in, ← Finset.add_sum_erase _ _ he0_in, hedge_e0]
            have hrest : ∑ e ∈ (M.filter (fun e => v ∉ e)).erase e0, edgeMaxOf g'' e =
                ∑ e ∈ (M.filter (fun e => v ∉ e)).erase e0, edgeMaxOf g' e :=
              Finset.sum_congr rfl fun e he => hedge_other e (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).1 (Finset.mem_erase.mp he).1
            rw [hrest]; ring
          simp [g'', hvxy, hM_v]; ring
      rw [hsum_v]
      refine le_trans ?_ (hvol_drop v)
      refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
      rw [← ENNReal.ofReal_add (by
        rw [← hsum_v]
        exact add_nonneg (hg''0 v) (Finset.sum_nonneg fun e _ => by
          induction e using Sym2.ind with | _ a b => exact le_max_of_le_left (hg''0 a))) hr_pos.le]
      convert hc2 v hv (by dsimp only [g''] at *; split_ifs at *; linarith; assumption) using 2; ring
    have hc3' : ∀ u v : V, s(u, v) ∈ M → 0 < g'' u → 0 < g'' v →
        ENNReal.ofReal (∑ w : V, g'' w) ≤ volume (L'' u) + volume (L'' v) := by
      intro u v huv hgu hgv; rw [hsum_drop]
      have hgu' : 0 < g' u := by dsimp only [g''] at hgu; split_ifs at hgu <;> linarith
      have hgv' : 0 < g' v := by dsimp only [g''] at hgv; split_ifs at hgv <;> linarith
      have h1 := hvol_drop u
      have h2 := hvol_drop v
      have hsum_nn : 0 ≤ (∑ w : V, g' w) - 2 * r := by
        rw [← hsum_drop]; exact Finset.sum_nonneg fun w _ => hg''0 w
      calc ENNReal.ofReal ((∑ w : V, g' w) - 2 * r)
          ≤ volume (L' u) + volume (L' v) - ENNReal.ofReal (2 * r) := by
            refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
            rw [← ENNReal.ofReal_add hsum_nn (by positivity)]
            convert hc3 u v huv hgu' hgv' using 2; ring
        _ ≤ (volume (L' u) - ENNReal.ofReal r) + (volume (L' v) - ENNReal.ofReal r) := by
            rw [show (2 : ℝ) * r = r + r by ring, ENNReal.ofReal_add hr_pos.le hr_pos.le]
            refine tsub_le_iff_right.mpr ?_
            calc volume (L' u) + volume (L' v)
                ≤ (volume (L' u) - ENNReal.ofReal r + ENNReal.ofReal r) +
                  (volume (L' v) - ENNReal.ofReal r + ENNReal.ofReal r) :=
                  add_le_add le_tsub_add le_tsub_add
              _ = (volume (L' u) - ENNReal.ofReal r) + (volume (L' v) - ENNReal.ofReal r) +
                  (ENNReal.ofReal r + ENNReal.ofReal r) := by ac_rfl
        _ ≤ volume (L'' u) + volume (L'' v) := add_le_add h1 h2
    have hlex_lt : lex g'' L'' < k := by
      rw [← hk]; dsimp only [lex, ovCount]
      have hov_le : (M.filter fun e => 0 < interVol L'' e).card ≤
          (M.filter fun e => 0 < interVol L' e).card := by
        refine Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
          lt_of_lt_of_le (Finset.mem_filter.mp he).2 ?_⟩
        induction e using Sym2.ind with | _ a b =>
        dsimp only [interVol]; simp only [Sym2.lift_mk]
        exact measure_mono (Set.inter_subset_inter Set.diff_subset Set.diff_subset)
      by_cases hdrop : (M.filter fun e => 0 < interVol L'' e).card <
          (M.filter fun e => 0 < interVol L' e).card
      · have hpos_le : posCount g'' ≤ Fintype.card V := by
          simpa [posCount] using Finset.card_le_univ (Finset.univ.filter fun v : V => ∃ e ∈ M, v ∈ e ∧ 0 < g'' v)
        nlinarith
      · have hgx''0 : g'' x = 0 := by
          by_contra hne
          have hr_ov : r = (volume (L' x ∩ L' y)).toReal := by
            dsimp only [r, g''] at hne ⊢
            simp only [true_or, ↓reduceIte] at hne
            have hlt : (volume (L' x ∩ L' y)).toReal < g' x := by
              by_contra hge; exact hne (by simp [min_eq_left (le_of_not_gt hge)])
            exact min_eq_right hlt.le
          have hsub_ov : M.filter (fun e => 0 < interVol L'' e) ⊂ M.filter (fun e => 0 < interVol L' e) := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp he).1, lt_of_lt_of_le (Finset.mem_filter.mp he).2 (by
                induction e using Sym2.ind with | _ a b =>
                dsimp only [interVol]; simp only [Sym2.lift_mk]
                exact measure_mono (Set.inter_subset_inter Set.diff_subset Set.diff_subset))⟩, ?_⟩
            intro heq
            have : s(x, y) ∈ M.filter (fun e => 0 < interVol L'' e) := by rw [heq]; exact hxy_eq ▸ he0f
            have hpos : 0 < volume (L'' x ∩ L'' y) := by simpa [interVol] using (Finset.mem_filter.mp this).2
            have heq_inter : L'' x ∩ L'' y = (L' x ∩ L' y) \ C := by ext z; simp [L'']; tauto
            rw [heq_inter, measure_diff hCsub hCm.nullMeasurableSet (by rw [hCvol]; exact ENNReal.ofReal_ne_top),
              hCvol, hr_ov, ENNReal.ofReal_toReal hfin_xy, tsub_self] at hpos
            exact lt_irrefl 0 hpos
          exact hdrop (Finset.card_lt_card hsub_ov)
        have hpos_lt : posCount g'' < posCount g' := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro v hv
            obtain ⟨e, heM, hve, hgv⟩ := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hve, ?_⟩
            dsimp only [g''] at hgv; split_ifs at hgv <;> linarith
          · intro heq
            have hx_in : x ∈ Finset.univ.filter (fun v : V => ∃ e ∈ M, v ∈ e ∧ 0 < g' v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0, he0M, hxy_eq ▸ by simp, hgx_pos⟩
            rw [← heq] at hx_in
            obtain ⟨_, _, _, h0⟩ := (Finset.mem_filter.mp hx_in).2
            linarith
        nlinarith
    obtain ⟨φ', hφ'm, hφ'sub, hφ'vol, hφ'disj⟩ :=
      ih (lex g'' L'') hlex_lt g'' L'' rfl hg''0 hL''m hL''fin hc1' hc2' hc3'
    let φ : V → Set ℝ := fun v => if v = x ∨ v = y then φ' v ∪ C else φ' v
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only [φ]; split_ifs; exact (hφ'm v).union hCm; exact hφ'm v
    · intro v; dsimp only [φ]; split_ifs with hv
      · refine Set.union_subset ((hφ'sub v).trans Set.diff_subset) ?_
        rcases hv with rfl | rfl
        · exact hCsub.trans Set.inter_subset_left
        · exact hCsub.trans Set.inter_subset_right
      · exact (hφ'sub v).trans Set.diff_subset
    · intro v; dsimp only [φ]; split_ifs with hv
      · have hdisjC : Disjoint (φ' v) C :=
          Set.disjoint_left.mpr fun z hz hzc => (hφ'sub v hz).2 hzc
        rw [measure_union hdisjC hCm, hCvol]
        calc ENNReal.ofReal (g' v)
            = ENNReal.ofReal (g'' v) + ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_add (hg''0 v) hr_pos.le]; congr 1; simp [g'', hv]
          _ ≤ volume (φ' v) + ENNReal.ofReal r := add_le_add (hφ'vol v) le_rfl
      · simpa [g'', hv] using hφ'vol v
    · intro u v huv; dsimp only [φ]
      by_cases hu : u = x ∨ u = y
      · by_cases hv : v = x ∨ v = y
        · exfalso
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv.ne rfl
          · exact (hHad u v huv.ne).mp huv hxyM
          · exact (hHad u v huv.ne).mp huv (by rwa [Sym2.eq_swap])
          · exact huv.ne rfl
        · simp only [if_pos hu, if_neg hv]
          exact Disjoint.union_left (hφ'disj u v huv)
            (Set.disjoint_left.mpr fun z hzc hzv => (hφ'sub v hzv).2 hzc)
      · by_cases hv : v = x ∨ v = y
        · simp only [if_neg hu, if_pos hv]
          exact Disjoint.union_right (hφ'disj u v huv)
            (Set.disjoint_left.mpr fun z hzu hzc => (hφ'sub u hzu).2 hzc)
        · simp only [if_neg hu, if_neg hv]; exact hφ'disj u v huv

/-! ## Section 6: Lemma 5.4, Lemma 6.3, Lemma 6.4, and Vizing/Shannon inequalities -/

private lemma lemma54_blowup_clique (V : Type) [Fintype V] (G : SimpleGraph V) (c : ℚ) (N : ℕ)
    (sz : V → ℕ) (hc : 0 < c) (hN : 0 < N)
    (hsz : ∀ v : V, (sz v : ℚ) = (N : ℚ) / (c * (localCliqueNumber G v : ℚ))) :
    let G' : SimpleGraph (Σ v : V, Fin (sz v)) :=
      { Adj := fun p q => p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    ∀ K : Finset (Σ v : V, Fin (sz v)), G'.IsClique (K : Set (Σ v : V, Fin (sz v))) →
      (K.card : ℚ) ≤ (N : ℚ) / c := by
  classical
  intro G' K hK
  by_cases hKne : K.Nonempty
  · let X : Finset V := K.image Sigma.fst
    have hXne : X.Nonempty := hKne.image Sigma.fst
    have hXclique : G.IsClique (X : Set V) := by
      intro u hu v hv hne
      obtain ⟨p, hpK, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hqK, rfl⟩ := Finset.mem_image.mp hv
      have hpq : p ≠ q := fun h => hne (congrArg Sigma.fst h)
      rcases (hK hpK hqK hpq).2 with heq | hadj
      · exact absurd heq hne
      · exact hadj
    have hbdd : BddAbove {k : ℕ | ∃ C : Finset V, G.IsClique (C : Set V) ∧ (∀ _ : Unit, True) ∧ C.card = k} :=
      ⟨Fintype.card V, fun _ ⟨C, _, _, hk⟩ => hk ▸ Finset.card_le_univ C⟩
    have hsz_le : ∀ v ∈ X, (sz v : ℚ) ≤ (N : ℚ) / (c * (X.card : ℚ)) := by
      intro v hv
      have hω_ge : X.card ≤ localCliqueNumber G v := by
        refine le_csSup ⟨Fintype.card V, fun k ⟨C, _, _, hk⟩ => hk ▸ Finset.card_le_univ C⟩ ?_
        exact ⟨X, hXclique, hv, rfl⟩
      rw [hsz v]
      have hXpos : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr hXne.card_pos
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hω_ge) hc.le)
    have hK_le : K.card ≤ ∑ v ∈ X, sz v := by
      have hsub : K ⊆ X.biUnion fun v => Finset.univ.map ⟨fun i => (⟨v, i⟩ : Σ v : V, Fin (sz v)), fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := by
        intro ⟨v, i⟩ hp
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_image.mpr ⟨⟨v, i⟩, hp, rfl⟩,
          Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      calc K.card ≤ (X.biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ X, (Finset.univ.map _).card := Finset.card_biUnion_le
        _ = ∑ v ∈ X, sz v := by simp
    calc (K.card : ℚ)
        ≤ ∑ v ∈ X, (sz v : ℚ) := by exact_mod_cast hK_le
      _ ≤ ∑ _v ∈ X, (N : ℚ) / (c * (X.card : ℚ)) := Finset.sum_le_sum hsz_le
      _ = (X.card : ℚ) * ((N : ℚ) / (c * (X.card : ℚ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℚ) / c := by
          have hne : (X.card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hXne.card_pos)
          field_simp [hne, ne_of_gt hc]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma lemma63_subgraph_constraint (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : 1 ≤ Fintype.card V) :
    ∑ v : V, (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  suffices h : ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n →
      ∑ v : W, (H.degree v : ℝ) / ((H.degree v : ℝ) + 1) ≤ (n : ℝ) - 1 by
    exact h (Fintype.card V) hne V G rfl
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    intro W _ H _ hcard
    by_cases hm0 : m = 0
    · subst hm0
      haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hdeg0 : ∀ v : W, H.degree v = 0 := fun v => by
        rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; exact ((H.mem_neighborFinset v u).mp hu).ne (Subsingleton.elim v u)
      simp [hdeg0]
    · have hm1 : 1 ≤ m := by omega
      haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v0, _, hv0_min⟩ := Finset.univ.exists_min_image (fun v : W => H.degree v) Finset.univ_nonempty
      let W' := {w : W // w ≠ v0}
      let H' : SimpleGraph W' := H.induce {w : W | w ≠ v0}
      have hcard' : Fintype.card W' = m := by
        have := Fintype.card_subtype_compl (fun w : W => w = v0)
        rw [hcard, show Fintype.card {w : W // w = v0} = 1 from
          Fintype.card_eq_one_iff.mpr ⟨⟨v0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩] at this
        exact this
      have hIH := ih hm1 W' H' hcard'
      have hdeg_eq : ∀ w : W', H'.degree w = if H.Adj v0 w.1 then H.degree w.1 - 1 else H.degree w.1 := by
        intro w
        have hbij : H'.degree w = (H.neighborFinset w.1 |>.erase v0).card := by
          rw [← H'.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu; exact Finset.mem_erase.mpr ⟨u.2, (H.mem_neighborFinset w.1 u.1).mpr ((H'.mem_neighborFinset w u).mp hu)⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro u hu
            have ⟨hne, hadj⟩ := Finset.mem_erase.mp hu
            exact ⟨⟨u, hne⟩, (H'.mem_neighborFinset w ⟨u, hne⟩).mpr ((H.mem_neighborFinset w.1 u).mp hadj), rfl⟩
        rw [hbij]
        split_ifs with hadj
        · rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w.1 v0).mpr hadj.symm), H.card_neighborFinset_eq_degree]
        · rw [Finset.erase_eq_of_notMem (fun h => hadj ((H.mem_neighborFinset w.1 v0).mp h).symm),
            H.card_neighborFinset_eq_degree]
      have hsplit : ∑ v : W, (H.degree v : ℝ) / ((H.degree v : ℝ) + 1) =
          (H.degree v0 : ℝ) / ((H.degree v0 : ℝ) + 1) +
          ∑ w : W', (H.degree w.1 : ℝ) / ((H.degree w.1 : ℝ) + 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)]
        congr 1
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro w _; exact ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hstep : ∑ w : W', ((H.degree w.1 : ℝ) / ((H.degree w.1 : ℝ) + 1) -
          (H'.degree w : ℝ) / ((H'.degree w : ℝ) + 1)) ≤ 1 / ((H.degree v0 : ℝ) + 1) := by
        calc ∑ w : W', ((H.degree w.1 : ℝ) / ((H.degree w.1 : ℝ) + 1) -
              (H'.degree w : ℝ) / ((H'.degree w : ℝ) + 1))
            ≤ ∑ w : W', if H.Adj v0 w.1 then 1 / ((H.degree v0 : ℝ) * ((H.degree v0 : ℝ) + 1)) else 0 := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [hdeg_eq w]
              split_ifs with hadj
              · have hd_pos : 1 ≤ H.degree w.1 :=
                  Nat.pos_of_ne_zero (by
                    rw [← H.card_neighborFinset_eq_degree]
                    exact (Finset.card_pos.mpr ⟨v0, (H.mem_neighborFinset w.1 v0).mpr hadj.symm⟩).ne')
                have hd_ge : H.degree v0 ≤ H.degree w.1 := hv0_min w.1 (Finset.mem_univ _)
                have hv0_pos : 1 ≤ H.degree v0 :=
                  Nat.pos_of_ne_zero (by
                    rw [← H.card_neighborFinset_eq_degree]
                    exact (Finset.card_pos.mpr ⟨w.1, (H.mem_neighborFinset v0 w.1).mpr hadj⟩).ne')
                have hdiff_eq : (H.degree w.1 : ℝ) / ((H.degree w.1 : ℝ) + 1) -
                    ((H.degree w.1 - 1 : ℕ) : ℝ) / (((H.degree w.1 - 1 : ℕ) : ℝ) + 1) =
                    1 / ((H.degree w.1 : ℝ) * ((H.degree w.1 : ℝ) + 1)) := by
                  rw [Nat.cast_sub hd_pos, Nat.cast_one]
                  have h1 : (H.degree w.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : H.degree w.1 ≠ 0)
                  have h2 : (H.degree w.1 : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [h1, h2]; ring
                rw [hdiff_eq]
                refine one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hv0_pos (by omega)) ?_
                have hgeR : (H.degree v0 : ℝ) ≤ (H.degree w.1 : ℝ) := by exact_mod_cast hd_ge
                nlinarith
              · simp
          _ = (H.degree v0 : ℝ) * (1 / ((H.degree v0 : ℝ) * ((H.degree v0 : ℝ) + 1))) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hcard_nb : (Finset.univ.filter fun w : W' => H.Adj v0 w.1).card = H.degree v0 := by
                rw [← H.card_neighborFinset_eq_degree]
                refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
                · intro w hw; exact (H.mem_neighborFinset v0 w.1).mpr (Finset.mem_filter.mp hw).2
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro u hu
                  have hadj := (H.mem_neighborFinset v0 u).mp hu
                  exact ⟨⟨u, hadj.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
              exact_mod_cast hcard_nb
          _ ≤ 1 / ((H.degree v0 : ℝ) + 1) := by
              by_cases hd0 : H.degree v0 = 0
              · simp [hd0]
              · have hne : (H.degree v0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
                have hne1 : (H.degree v0 : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hne, hne1]; exact le_refl _
      rw [Finset.sum_sub_distrib] at hstep
      have hcomb : (H.degree v0 : ℝ) / ((H.degree v0 : ℝ) + 1) + 1 / ((H.degree v0 : ℝ) + 1) = 1 := by
        have hne1 : (H.degree v0 : ℝ) + 1 ≠ 0 := by positivity
        rw [← add_div, div_self hne1]
      rw [hsplit]
      push_cast; linarith

private lemma lemma64_multigraph_to_simple {V : Type} (s : Finset V) (m : V → ℕ) :
    let d : ℕ := ∑ u ∈ s, m u
    ∑ u ∈ s, (m u : ℝ) / ((d : ℝ) + (m u : ℝ)) ≤ (s.card : ℝ) / (1 + (s.card : ℝ)) := by
  intro d
  by_cases hd0 : d = 0
  · have hall0 : ∀ u ∈ s, m u = 0 := fun u hu =>
      Nat.eq_zero_of_le_zero (hd0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
    have hsum0 : ∑ u ∈ s, (m u : ℝ) / ((d : ℝ) + (m u : ℝ)) = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [hall0 u hu, hd0]
    rw [hsum0]; positivity
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
      by_contra h0; push Not at h0
      have hemp : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _))
      exact hd0 (by simp [d, hemp])
    -- Cauchy-Schwarz: s.card^2 ≤ (∑ (d + m u)) * (∑ 1 / (d + m u)) = (s.card + 1) * d * (∑ 1 / (d + m u))
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun u => Real.sqrt ((d : ℝ) + (m u : ℝ)))
      (fun u => 1 / Real.sqrt ((d : ℝ) + (m u : ℝ)))
    have h1 : ∑ u ∈ s, Real.sqrt ((d : ℝ) + (m u : ℝ)) * (1 / Real.sqrt ((d : ℝ) + (m u : ℝ))) = (s.card : ℝ) := by
      have : ∀ u ∈ s, Real.sqrt ((d : ℝ) + (m u : ℝ)) * (1 / Real.sqrt ((d : ℝ) + (m u : ℝ))) = 1 :=
        fun u _ => mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ u ∈ s, (Real.sqrt ((d : ℝ) + (m u : ℝ))) ^ 2 = ((s.card : ℝ) + 1) * (d : ℝ) := by
      have : ∀ u ∈ s, (Real.sqrt ((d : ℝ) + (m u : ℝ))) ^ 2 = (d : ℝ) + (m u : ℝ) :=
        fun u _ => Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hd_cast : ∑ u ∈ s, (m u : ℝ) = (d : ℝ) := by exact_mod_cast rfl
      rw [hd_cast]; ring
    have h3 : ∑ u ∈ s, (1 / Real.sqrt ((d : ℝ) + (m u : ℝ))) ^ 2 = ∑ u ∈ s, 1 / ((d : ℝ) + (m u : ℝ)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [h1, h2, h3] at hcs2
    have hrecip : (s.card : ℝ) ^ 2 / (1 + (s.card : ℝ)) ≤
        (d : ℝ) * ∑ u ∈ s, 1 / ((d : ℝ) + (m u : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrew : ∑ u ∈ s, (m u : ℝ) / ((d : ℝ) + (m u : ℝ)) =
        (s.card : ℝ) - (d : ℝ) * ∑ u ∈ s, 1 / ((d : ℝ) + (m u : ℝ)) := by
      rw [Finset.mul_sum, show (s.card : ℝ) = ∑ _u ∈ s, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hne : (d : ℝ) + (m u : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]
    have hident : (s.card : ℝ) - (s.card : ℝ) ^ 2 / (1 + (s.card : ℝ)) = (s.card : ℝ) / (1 + (s.card : ℝ)) := by
      have hne : 1 + (s.card : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith

private lemma edmonds_vizing_shannon (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mult : V → V → ℕ) (hmult : ∀ u v, mult u v = mult v u)
    (hpos : ∀ u v, G.Adj u v ↔ 0 < mult u v) :
    let degM : V → ℕ := fun v => ∑ u ∈ G.neighborFinset v, mult u v
    let fViz : V → V → ℝ := fun u v =>
      (mult u v : ℝ) / ((max (degM u) (degM v) : ℝ) + (mult u v : ℝ))
    let fShan : V → V → ℝ := fun u v =>
      2 * (mult u v : ℝ) / (3 * (max (degM u) (degM v) : ℝ))
    (∀ v : V, ∑ u ∈ G.neighborFinset v, fViz u v ≤ 1) ∧
    (∀ S : Finset V,
      ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
        Sym2.lift ⟨fViz, fun u v => by dsimp only [fViz]; rw [hmult u v, max_comm]⟩ e ≤
      (S.card / 2 : ℕ)) ∧
    (∀ v : V, ∑ u ∈ G.neighborFinset v, fShan u v ≤ 1) ∧
    (∀ S : Finset V,
      ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
        Sym2.lift ⟨fShan, fun u v => by dsimp only [fShan]; rw [hmult u v, max_comm]⟩ e ≤
      (S.card / 2 : ℕ)) := by
  intro degM fViz fShan
  have hdouble : ∀ (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) (S : Finset V),
      2 * ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S), Sym2.lift ⟨f, hf⟩ e =
      ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, f u v := by
    intro f hf S
    let E := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
    have h1 : ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, f u v =
        ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), f p.2 p.1 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [G.mem_neighborFinset, and_comm]
    rw [h1]
    have h2 : ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), f p.2 p.1 =
        ∑ e ∈ E, ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ s(p.1, p.2) = e), f p.2 p.1 := by
      have hmap : ∀ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), s(p.1, p.2) ∈ E := by
        intro ⟨u, v⟩ hp
        have ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
        have ⟨hu, hv⟩ := Finset.mem_product.mp huv
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl; exact hu; exact hv
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_assoc]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heE := (Finset.mem_filter.mp he).1
    have heS := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeFinset.mp heE
    have hfib : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, _, h | h⟩; exact Or.inl h; exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨heS u (by simp), heS v (by simp)⟩, hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨heS u (by simp), heS v (by simp)⟩, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h => hadj.ne (congrArg Prod.fst h)), hf b a]
    simp only [Sym2.lift_mk]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Vizing vertex constraint
    intro v
    calc ∑ u ∈ G.neighborFinset v, fViz u v
        ≤ ∑ u ∈ G.neighborFinset v, (mult u v : ℝ) / ((degM v : ℝ) + (mult u v : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          dsimp only [fViz]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by have := (hpos u v).mp ((G.mem_neighborFinset v u).mp hu).symm; positivity)
            (add_le_add (le_max_right _ _) le_rfl)
      _ ≤ (G.neighborFinset v).card / (1 + ((G.neighborFinset v).card : ℝ)) :=
          lemma64_multigraph_to_simple (G.neighborFinset v) (fun u => mult u v)
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  · -- Vizing subgraph constraint
    intro S
    by_cases hSne : S.Nonempty
    · have hdb := hdouble fViz (fun u v => by dsimp only [fViz]; rw [hmult u v, max_comm]) S
      let GS : SimpleGraph S := G.induce (S : Set V)
      have hsum_le : ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, fViz u v ≤ (S.card : ℝ) - 1 := by
        calc ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, fViz u v
            ≤ ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S,
                (mult u v : ℝ) / (((∑ w ∈ G.neighborFinset v ∩ S, mult w v : ℕ) : ℝ) + (mult u v : ℝ)) := by
              refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u hu => ?_
              have hdeg_ge : ∑ w ∈ G.neighborFinset v ∩ S, mult w v ≤ degM v :=
                Finset.sum_le_sum_of_subset Finset.inter_subset_left
              have hdeg_pos : 0 < mult u v := (hpos u v).mp ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu).1).symm
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (add_le_add (le_trans (by exact_mod_cast hdeg_ge) (le_max_right _ _)) le_rfl)
          _ ≤ ∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℝ) / (1 + ((G.neighborFinset v ∩ S).card : ℝ)) :=
              Finset.sum_le_sum fun v _ => lemma64_multigraph_to_simple (G.neighborFinset v ∩ S) (fun u => mult u v)
          _ = ∑ v : S, (GS.degree v : ℝ) / ((GS.degree v : ℝ) + 1) := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hcard_eq : (G.neighborFinset v.1 ∩ S).card = GS.degree v := by
                rw [← GS.card_neighborFinset_eq_degree]
                refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_inter.mp hu).2⟩) ?_ ?_ ?_
                · intro u hu; exact (GS.mem_neighborFinset v ⟨u, (Finset.mem_inter.mp hu).2⟩).mpr
                    ((G.mem_neighborFinset v.1 u).mp (Finset.mem_inter.mp hu).1)
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro u hu; exact ⟨u.1, Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset v.1 u.1).mpr ((GS.mem_neighborFinset v u).mp hu), u.2⟩, rfl⟩
              rw [hcard_eq, add_comm]
          _ ≤ (Fintype.card S : ℝ) - 1 :=
              lemma63_subgraph_constraint S GS (by rw [Fintype.card_coe]; exact hSne.card_pos)
          _ = (S.card : ℝ) - 1 := by simp [Fintype.card_coe]
      have hfloor : ((S.card : ℝ) - 1) / 2 ≤ ((S.card / 2 : ℕ) : ℝ) := by
        have h : S.card - 1 ≤ 2 * (S.card / 2) := by omega
        have hcast : ((S.card - 1 : ℕ) : ℝ) ≤ 2 * ((S.card / 2 : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub hSne.card_pos, Nat.cast_one] at hcast
        linarith
      linarith
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      rw [hS0]
      have hemp : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (∅ : Finset V)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have heS := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with | _ a b => exact Finset.notMem_empty a (heS a (by simp))
      rw [hemp]; simp
  · -- Shannon vertex constraint
    intro v
    by_cases hdv : degM v = 0
    · have hemp : G.neighborFinset v = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
        have hpos_m : 0 < mult u v := (hpos u v).mp ((G.mem_neighborFinset v u).mp hu).symm
        have hle : mult u v ≤ degM v := Finset.single_le_sum (f := fun u => mult u v) (fun _ _ => Nat.zero_le _) hu
        omega
      simp [hemp]
    · calc ∑ u ∈ G.neighborFinset v, fShan u v
          ≤ ∑ u ∈ G.neighborFinset v, 2 * (mult u v : ℝ) / (3 * (degM v : ℝ)) := by
            refine Finset.sum_le_sum fun u _ =>
              div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < 3 * degM v))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        _ = (2 * (degM v : ℝ)) / (3 * (degM v : ℝ)) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2; exact_mod_cast rfl
        _ ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < 3 * degM v))]
            linarith [Nat.cast_nonneg (α := ℝ) (degM v)]
  · -- Shannon subgraph constraint
    intro S
    by_cases hlt2 : S.card < 2
    · have hemp : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have heE := (Finset.mem_filter.mp he).1
        have heS := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := (G.mem_edgeFinset.mp heE).ne
        have hsub : ({a, b} : Finset V) ⊆ S := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact heS w (by simp)
          · exact heS w (by simp [Finset.mem_singleton.mp hw'])
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      simp [hemp]
    · have hdb := hdouble fShan (fun u v => by dsimp only [fShan]; rw [hmult u v, max_comm]) S
      have hsum_le : ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, fShan u v ≤ 2 * (S.card : ℝ) / 3 := by
        calc ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, fShan u v
            ≤ ∑ v ∈ S, ∑ u ∈ G.neighborFinset v, fShan u v :=
              Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                fun u _ _ => by dsimp only [fShan]; positivity
          _ ≤ ∑ _v ∈ S, (2 / 3 : ℝ) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hdv : degM v = 0
              · have hemp : G.neighborFinset v = ∅ := by
                  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
                  have hpos_m : 0 < mult u v := (hpos u v).mp ((G.mem_neighborFinset v u).mp hu).symm
                  have hle : mult u v ≤ degM v := Finset.single_le_sum (f := fun u => mult u v) (fun _ _ => Nat.zero_le _) hu
                  omega
                rw [hemp]; simp; norm_num
              · calc ∑ u ∈ G.neighborFinset v, fShan u v
                    ≤ ∑ u ∈ G.neighborFinset v, 2 * (mult u v : ℝ) / (3 * (degM v : ℝ)) :=
                      Finset.sum_le_sum fun u _ =>
                        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < 3 * degM v))
                          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
                  _ = (2 * (degM v : ℝ)) / (3 * (degM v : ℝ)) := by
                      rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2; exact_mod_cast rfl
                  _ = 2 / 3 := by
                      have hne : (degM v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdv
                      field_simp [hne]
          _ = 2 * (S.card : ℝ) / 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hfloor : (S.card : ℝ) / 3 ≤ ((S.card / 2 : ℕ) : ℝ) := by
        have h : S.card ≤ 3 * (S.card / 2) := by omega
        have hcast : (S.card : ℝ) ≤ 3 * ((S.card / 2 : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      linarith

end OMA.P_arxiv_1811_11806_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_11806_c2.main :=
  ⟨OMA.P_arxiv_1811_11806_c2.thm21_discrete,
   fun V _ => @OMA.P_arxiv_1811_11806_c2.prop14_equiv V _,
   OMA.P_arxiv_1811_11806_c2.convex_combination_fcoloring,
   OMA.P_arxiv_1811_11806_c2.induced_k_colorable_bound,
   OMA.P_arxiv_1811_11806_c2.prop33_extending_partial,
   ⟨OMA.P_arxiv_1811_11806_c2.lemma34_list_coloring,
    OMA.P_arxiv_1811_11806_c2.prop15_list_implication⟩,
   ⟨OMA.P_arxiv_1811_11806_c2.lemma35_halls,
    OMA.P_arxiv_1811_11806_c2.lemma36_kn_minus_matching⟩,
   OMA.P_arxiv_1811_11806_c2.lemma54_blowup_clique,
   ⟨OMA.P_arxiv_1811_11806_c2.lemma63_subgraph_constraint,
    fun V => @OMA.P_arxiv_1811_11806_c2.lemma64_multigraph_to_simple V,
    OMA.P_arxiv_1811_11806_c2.edmonds_vizing_shannon⟩⟩
