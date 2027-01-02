import OMAStatements.S_mo_382719

/-! Partition score vectors by the index of the last selected observation. Finite product measures reduce each piece to a one-dimensional integral. -/

section
open MeasureTheory ProbabilityTheory Set Finset OMA.S_mo_382719

def pivot {n : ℕ} (q : Finset (I n) × I n) : Set (I n → ℝ) :=
  {s | ∀ j, j∈q.1 ↔ key s j ≤ key s q.2}

lemma measurable_pivot {n : ℕ} (q : Finset (I n) × I n) : MeasurableSet (pivot q) := by
  simp only [pivot,key,Prod.Lex.toLex_le_toLex]
  measurability

lemma pivot_nearest {n : ℕ} {s : I n → ℝ} {B : Finset (I n)} {h : I n}
    (e : s∈pivot (B,h)) : Nearest s B.card B :=
  ⟨rfl,fun i hi j hj => ((e i).1 hi).trans_lt (not_le.1 (mt (e j).2 hj))⟩

lemma nearest_unique {n m : ℕ} {s : I n → ℝ} {B C : Finset (I n)}
    (hB : Nearest s m B) (hC : Nearest s m C) : B=C := by
  have e := hC.1.trans hB.1.symm
  refine eq_of_subset_of_card_le (fun i hi => by_contra fun hi' => ?_) e.le
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.1 fun h => hi' (eq_of_subset_of_card_le h e.ge ▸ hi)
  exact lt_asymm (hB.2 i hi j hj') (hC.2 j hj i hi')

lemma nearest_exists {n m : ℕ} (s : I n → ℝ) (hm : m ≤ n+1) : ∃! B, Nearest s m B := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => nearest_unique
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨B,hB⟩ := ih (by omega)
    obtain ⟨j,hj,hmin⟩ := Bᶜ.exists_min_image (key s) (card_pos.1 (by simp [card_compl,hB.1]; omega))
    rw [Finset.mem_compl] at hj
    refine ⟨insert j B,by simp [hj,hB.1],fun i hi k hk => ?_⟩
    rw [Finset.mem_insert,not_or] at hk
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact (hmin k (mem_compl.2 hk.2)).lt_of_ne fun he => hk.1 congr((ofLex $he.symm).2)
    · exact hB.2 i hi k hk.2

theorem OMA.solution : type_of% @OMA.S_mo_382719.main := by
  intro n d m t μ hm ht
  refine ⟨nearest_exists _ hm,fun A ⟨hA,_⟩ => ?_⟩
  have : ∀ i, IsProbabilityMeasure (radiusLaw (μ i)) := fun _ =>
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hd : bad A m t = ⋃ q ∈ cuts A m t, pivot q := by
    ext s
    simp [cuts]
    constructor
    · rintro ⟨B,hn,hD⟩
      obtain ⟨h,hh,hmax⟩ := B.exists_max_image (key s) (card_pos.1 (by
        have := hn.1; have := (Finset.card_le_card symmDiff_subset_union).trans (card_union_le A B); omega))
      exact ⟨B,h,⟨hn.1,hD,hh⟩,fun j => ⟨hmax j,fun hj => by_contra fun he => (hn.2 h hh j he).not_ge hj⟩⟩
    · rintro ⟨B,h,⟨hc,hD,_⟩,hp⟩
      exact ⟨B,hc ▸ pivot_nearest hp,hD⟩
  have hb : MeasurableSet (bad A m t) := hd ▸ (cuts A m t).measurableSet_biUnion fun q _ => measurable_pivot q
  have hg : gaussianRisk μ A m t = Measure.pi (fun i => radiusLaw (μ i)) (bad A m t) :=
    (measurePreserving_pi (fun _ => stdGaussian (V d)) _ fun i =>
      ⟨(by fun_prop : Measurable fun z => ‖μ i+z‖),rfl⟩).measure_preimage hb.nullMeasurableSet
  rw [hg]
  refine ⟨?_,fun r => ?_,fun r G H hG hH cg ch => ?_⟩
  · rw [hd]
    refine (measure_biUnion_finset ?_ fun q _ => measurable_pivot q).trans (sum_congr rfl ?_)
    · rintro ⟨B,i⟩ hb ⟨C,j⟩ hc hne
      simp [cuts] at hb hc
      refine disjoint_left.2 fun s hs hs' => hne ?_
      obtain rfl := nearest_unique (hb.1 ▸ pivot_nearest hs) (hc.1 ▸ pivot_nearest hs')
      exact Prod.ext rfl congr((ofLex $(((hs' i).1 hb.2.2).antisymm ((hs j).1 hc.2.2))).2)
    · rintro ⟨B,h⟩ hp
      simp [cuts] at hp
      rw [← ((measurePreserving_piFinSuccAbove (fun i => radiusLaw (μ i)) h).symm _).measure_preimage
          (measurable_pivot _).nullMeasurableSet,
        Measure.prod_apply ((measurable_pivot _).preimage (MeasurableEquiv.measurable _))]
      refine lintegral_congr fun r => ?_
      rw [← Measure.pi_pi]; congr 1; ext xs
      change (∀ k, k∈B ↔ key (h.insertNth r xs) k ≤ key (h.insertNth r xs) h) ↔ _
      simp only [h.forall_iff_succAbove,hp.2.2,le_refl,true_and,iff_self,mem_univ_pi]
      refine forall_congr' fun j => ?_
      simp only [side,S_mo_382719.segment,key,Prod.Lex.toLex_le_toLex,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      split_ifs <;> simp [*,← le_iff_lt_or_eq]
  · simp only [subsetBound,← Measure.pi_pi_finset]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)))
    rintro s ⟨B,hB,hD⟩
    rw [Finset.symmDiff_def] at hD
    have := card_sdiff_comm (hA.trans hB.1.symm)
    have := card_union_le (A \ B) (B \ A)
    by_cases h : ∀ i∈B, s i ≤ r
    · obtain ⟨T,hT,hk⟩ := exists_subset_card_eq (show (t+1)/2 ≤ (B \ A).card by omega)
      exact .inr (mem_iUnion₂.2 ⟨T,mem_powersetCard.2 ⟨fun j hj => mem_compl.2 (mem_sdiff.1 (hT hj)).2,hk⟩,
        fun j hj => h j (mem_sdiff.1 (hT hj)).1⟩)
    · push Not at h
      obtain ⟨i,hi,hr⟩ := h
      obtain ⟨T,hT,hk⟩ := exists_subset_card_eq (show (t+1)/2 ≤ (A \ B).card by omega)
      exact .inl (mem_iUnion₂.2 ⟨T,mem_powersetCard.2 ⟨hT.trans sdiff_subset,hk⟩,
        fun j hj => hr.trans_le (Prod.Lex.monotone_fst _ _ (hB.2 i hi j (mem_sdiff.1 (hT hj)).2).le)⟩)
  · have hd : Disjoint G H := disjoint_compl_right.mono hG hH
    let X := fun i => if i ∈ G then Ioi r else Iic r
    refine le_trans (le_of_eq ?_) (measure_mono (show (↑(G∪H) : Set (I n)).pi X ⊆ bad A m t from fun s hs => ?_))
    · rw [Measure.pi_pi_finset,prod_union hd]
      congr 1 <;> exact prod_congr rfl fun j hj => by simp [X,hj,disjoint_right.1 hd]
    · have sg : ∀ j∈G, r < s j := fun j hj => by simpa [X,hj] using hs j (mem_union_left H hj)
      have sh : ∀ j∈H, s j ≤ r := fun j hj => by simpa [X,disjoint_right.1 hd hj] using hs j (mem_union_right G hj)
      obtain ⟨B,hB,_⟩ := nearest_exists s hm
      have := card_sdiff_comm (hA.trans hB.1.symm)
      have : (t+1)/2 ≤ (A \ B).card := by
        by_cases hb : H ⊆ B
        · exact (ch.trans (card_le_card fun i hi => mem_sdiff.2 ⟨hb hi,mem_compl.1 (hH hi)⟩)).trans_eq (by omega)
        · obtain ⟨i,hi,hib⟩ := Finset.not_subset.1 hb
          exact cg.trans (card_le_card fun j hj => mem_sdiff.2 ⟨hG hj,fun hjb =>
            ((sg j hj).trans_le (Prod.Lex.monotone_fst _ _ (hB.2 j hjb i hib).le)).not_ge (sh i hi)⟩)
      refine ⟨B,hB,?_⟩
      rw [Finset.symmDiff_def,card_union_of_disjoint disjoint_sdiff_sdiff]
      omega
end
