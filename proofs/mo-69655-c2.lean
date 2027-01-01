import OMAStatements.S_mo_69655_c2

/-!
Adapted from @sobrien032's proofs/mo-69655.lean in lefttosolve2/open-math-agents.
The Gδ extension and coding arguments are reused below. Choosing a least
admissible rank for each input makes the extension operation simultaneous.
-/

section

open Set Function Topology OMA.S_mo_69655_c2

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
variable {a b : Ordinal.{0}} {s t : Set X}

private theorem borel_base (ha : ¬1 < a) : SigmaBorel a s ↔ IsOpen s := by
  rw [SigmaBorel, if_neg ha]

private theorem borel_union_form (ha : 1 < a) :
    SigmaBorel a s ↔
      ∃ f : ℕ → Set X, (∀ n, ∃ b : Ioo 0 a, SigmaBorel b.1 (f n)ᶜ) ∧ s = ⋃ n, f n := by
  rw [SigmaBorel, if_pos ha]

private theorem borel_of_lower_compl (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hs : SigmaBorel b sᶜ) : SigmaBorel a s :=
  (borel_union_form ha).2 ⟨fun _ => s, fun _ => ⟨⟨b, hb, hba⟩, hs⟩, (iUnion_const s).symm⟩

private theorem borel_compl_of_gdelta (ha : 1 < a) (hs : IsGδ s) : SigmaBorel a sᶜ := by
  obtain ⟨f, hf, rfl⟩ := hs.eq_iInter_nat
  exact (borel_union_form ha).2 ⟨_, fun n => ⟨⟨1, zero_lt_one, ha⟩,
    by simpa [borel_base (lt_irrefl 1)] using hf n⟩, compl_iInter f⟩

private theorem borel_mono [PerfectlyNormalSpace X] (hab : a ≤ b) (hs : SigmaBorel a s) :
    SigmaBorel b s := by
  by_cases ha : 1 < a
  · obtain ⟨f, hf, hsf⟩ := (borel_union_form ha).1 hs
    refine (borel_union_form (ha.trans_le hab)).2 ⟨f, fun n => ?_, hsf⟩
    obtain ⟨c, hc⟩ := hf n
    exact ⟨⟨c, c.2.1, c.2.2.trans_le hab⟩, hc⟩
  · rw [borel_base ha] at hs
    by_cases hb : 1 < b
    · simpa using borel_compl_of_gdelta hb hs.isClosed_compl.isGδ
    · rwa [borel_base hb]

private theorem borel_preimage {a : Ordinal.{0}} {s : Set X} {f : Z → X} (hf : Continuous f)
    (hs : SigmaBorel a s) :
    SigmaBorel a (f ⁻¹' s) := by
  by_cases ha : 1 < a
  · obtain ⟨g, hg, rfl⟩ := (borel_union_form ha).1 hs
    refine (borel_union_form ha).2 ⟨_, fun n => ?_, preimage_iUnion⟩
    obtain ⟨b, hb⟩ := hg n
    exact ⟨b, borel_preimage hf hb⟩
  · rw [borel_base ha] at hs ⊢
    exact hs.preimage hf
termination_by a
decreasing_by exact b.2.2

private theorem borel_lift {a : Ordinal.{0}} {f : Z → X} {s : Set Z} (hf : IsInducing f)
    (hs : SigmaBorel a s) :
    ∃ t : Set X, SigmaBorel a t ∧ f ⁻¹' t = s := by
  by_cases ha : 1 < a
  · obtain ⟨g, hg, rfl⟩ := (borel_union_form ha).1 hs
    choose b hb using hg
    choose k hk hpre using fun n => borel_lift hf (hb n)
    refine ⟨⋃ n, (k n)ᶜ, (borel_union_form ha).2 ⟨_, fun n => ⟨b n, ?_⟩, rfl⟩, ?_⟩
    · simpa using hk n
    · simp [hpre]
  · simp only [borel_base ha] at hs ⊢
    exact hf.isOpen_iff.1 hs
termination_by a
decreasing_by all_goals exact (b _).2.2

private theorem borel_iUnion {ι : Type*} [Countable ι] [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, SigmaBorel a (f i)) : SigmaBorel a (⋃ i, f i) := by
  by_cases ha : 1 < a
  · choose g hg heq using fun i => (borel_union_form ha).1 (hf i)
    obtain ⟨p, hp⟩ := exists_surjective_nat (ι × ℕ)
    refine (borel_union_form ha).2 ⟨fun n => g (p n).1 (p n).2, fun n => hg _ _, ?_⟩
    rw [hp.iUnion_comp fun q => g q.1 q.2, iUnion_prod', iUnion_congr heq]
  · simp only [borel_base ha] at hf ⊢
    exact isOpen_iUnion hf

private theorem borel_union (hs : SigmaBorel a s) (ht : SigmaBorel a t) :
    SigmaBorel a (s ∪ t) := by
  rw [union_eq_iUnion]
  exact borel_iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

private theorem borel_inter [PerfectlyNormalSpace X] (hs : SigmaBorel a s)
    (ht : SigmaBorel a t) : SigmaBorel a (s ∩ t) := by
  by_cases ha : 1 < a
  · obtain ⟨f, hf, rfl⟩ := (borel_union_form ha).1 hs
    obtain ⟨g, hg, rfl⟩ := (borel_union_form ha).1 ht
    simp only [iUnion_inter, inter_iUnion]
    refine borel_iUnion fun j => borel_iUnion fun i => ?_
    obtain ⟨c, hc⟩ := hf i
    obtain ⟨d, hd⟩ := hg j
    refine borel_of_lower_compl ha (lt_max_of_lt_left c.2.1) (max_lt c.2.2 d.2.2) ?_
    rw [compl_inter]
    exact borel_union (borel_mono (le_max_left _ _) hc) (borel_mono (le_max_right _ _) hd)
  · simp only [borel_base ha] at hs ht ⊢
    exact hs.inter ht

/-- For two additive sets covering the space, disjointify the interleaved lower-level
    pieces; the cells coming from the first set form the separating set. -/
private theorem borel_reduce_cover [PerfectlyNormalSpace X] (ha : 1 < a)
    (hs : SigmaBorel a s) (ht : SigmaBorel a t) (hst : s ∪ t = univ) :
    ∃ E : Set X, DeltaBorel a E ∧ E ⊆ s ∧ Eᶜ ⊆ t := by
  obtain ⟨f, hf, rfl⟩ := (borel_union_form ha).1 hs
  obtain ⟨g, hg, rfl⟩ := (borel_union_form ha).1 ht
  have hF : ∀ x, ∃ c : Ioo 0 a, SigmaBorel c.1 (Sum.elim f g x)ᶜ := Sum.rec hf hg
  let e := Equiv.natSumNatEquivNat
  let F n := Sum.elim f g (e.symm n)
  have cell n : SigmaBorel a (disjointed F n) := by
    obtain ⟨c, hc⟩ := hF (e.symm n)
    refine disjointedRec (fun u i hu => ?_) (borel_of_lower_compl ha c.2.1 c.2.2 hc)
    obtain ⟨d, hd⟩ := hF (e.symm i)
    exact borel_inter hu (borel_mono d.2.2.le hd)
  let D x := disjointed F (e x)
  have hE : IsCompl (⋃ n, D (.inl n)) (⋃ n, D (.inr n)) := by
    refine ⟨disjoint_iUnion_left.2 fun _ => disjoint_iUnion_right.2 fun _ =>
      disjoint_disjointed F (e.injective.ne Sum.inl_ne_inr),
      codisjoint_iff.2 (iUnion_sum.symm.trans ?_)⟩
    rw [e.surjective.iUnion_comp (disjointed F), iUnion_disjointed,
      e.symm.surjective.iUnion_comp (Sum.elim f g), iUnion_sumElim]
    exact hst
  exact ⟨⋃ n, D (.inl n), ⟨borel_iUnion fun _ => cell _,
      hE.compl_eq ▸ borel_iUnion fun _ => cell _⟩,
    iUnion_mono fun _ => (disjointed_le F _).trans (by simp [F]),
    hE.compl_eq.trans_subset (iUnion_mono fun _ => (disjointed_le F _).trans (by simp [F]))⟩

private theorem delta_lift_gdelta [PerfectlyNormalSpace X] {f : Z → X} {s : Set Z}
    (ha : 1 < a) (hf : IsInducing f) (hr : IsGδ (range f)) (hs : DeltaBorel a s) :
    ∃ E : Set X, DeltaBorel a E ∧ f ⁻¹' E = s := by
  obtain ⟨A, hA, rfl⟩ := borel_lift hf hs.1
  obtain ⟨B, hB, hpre⟩ := borel_lift hf hs.2
  have hcover : A ∪ (range f)ᶜ ∪ B = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range f
    · obtain ⟨z, rfl⟩ := hx
      by_cases hz : f z ∈ A
      · exact .inl (.inl hz)
      · exact .inr (hpre.ge hz)
    · exact .inl (.inr hx)
  obtain ⟨E, hE, hEA, hEB⟩ :=
    borel_reduce_cover ha (borel_union hA (borel_compl_of_gdelta ha hr)) hB hcover
  exact ⟨E, hE, Subset.antisymm (fun z hz => (hEA hz).resolve_right (· ⟨z, rfl⟩)) fun z hz =>
    by_contra fun hn => hpre.le (hEB hn) hz⟩

private abbrev CantorGrid := ℕ → ℕ → Bool

/-- The codes use exactly one true entry in each row. -/
private def oneHot : Set CantorGrid := {c | ∀ n : ℕ, ∃! k : ℕ, c n k = true}

private theorem grid_open (n k : ℕ) : IsOpen {c : CantorGrid | c n k = true} :=
  (isOpen_discrete {true}).preimage (by fun_prop : Continuous fun c : CantorGrid => c n k)

private theorem oneHot_gdelta : IsGδ oneHot := by
  rw [oneHot, ofPred_forall]
  refine .iInter fun n => ?_
  have h : {c : CantorGrid | ∃! k, c n k = true} = (⋃ k, {c | c n k = true}) ∩
      ⋂ (i) (j), {c : CantorGrid | c n i = true → c n j = true → i = j} := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    exact ⟨fun h => ⟨h.exists, fun _ _ => h.unique⟩,
      fun ⟨⟨k, hk⟩, h⟩ => ⟨k, hk, fun j hj => h j k hj hk⟩⟩
  rw [h]
  exact (isOpen_iUnion (grid_open n)).isGδ.inter <| IsClosed.isGδ <|
    isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_imp (grid_open n i) <| isClosed_imp (grid_open n j) isClosed_const

private noncomputable def decode (c : oneHot) (n : ℕ) : ℕ :=
  (c.property n).choose

private theorem decode_continuous : Continuous decode :=
  continuous_pi fun n => continuous_discrete_rng.2 fun k => by
    convert (grid_open n k).preimage continuous_subtype_val using 1
    exact Set.ext fun c => (c.property n).choose_eq_iff

private theorem decode_surjective : Surjective decode := fun p =>
  ⟨⟨fun n k => decide (k = p n), fun n => ⟨p n, by simp, by simp⟩⟩,
    funext fun _ => (ExistsUnique.choose_eq_iff _).2 (by simp)⟩

private theorem gdelta_image [PerfectlyNormalSpace X] {f : Z → X} {s : Set Z}
    (hf : IsClosedEmbedding f) (hs : IsGδ s) : IsGδ (f '' s) := by
  obtain ⟨g, hgo, rfl⟩ := hs.eq_iInter_nat
  choose k hko hkg using fun n => hf.isInducing.isOpen_iff.1 (hgo n)
  simp only [← hkg, ← preimage_iInter, image_preimage_eq_inter_range]
  exact (IsGδ.iInter_of_isOpen hko).inter hf.isClosed_range.isGδ

theorem OMA.solution : type_of% @OMA.S_mo_69655_c2.main := by
  intro X _ _ _ Z _ _
  classical
  rcases isEmpty_or_nonempty Z with h | h
  · refine ⟨isEmptyElim, fun _ => ∅, fun _ => isEmptyElim, fun a ha _ _ _ => ?_⟩
    have hopen (V : Set X) (hV : IsOpen V) : SigmaBorel a V :=
      borel_mono ha.le ((borel_base (lt_irrefl 1)).2 hV)
    exact ⟨hopen _ isOpen_empty, compl_empty ▸ hopen _ isOpen_univ⟩
  obtain ⟨q, hq, hqSurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  obtain ⟨j, _, hj, hjInj⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (not_countable_univ (α := X))
  have he := (hj.isClosedEmbedding hjInj).comp
    cantorSpaceHomeomorphNatToCantorSpace.symm.isClosedEmbedding
  let f : oneHot → X := (j ∘ cantorSpaceHomeomorphNatToCantorSpace.symm) ∘ Subtype.val
  have hf : IsEmbedding f := he.isEmbedding.comp .subtypeVal
  have hRange : IsGδ (range f) := by
    rw [range_comp, Subtype.range_val]
    exact gdelta_image he oneHot_gdelta
  obtain ⟨r, hr⟩ := (hqSurj.comp decode_surjective).hasRightInverse
  let d := f ∘ r
  have extend (U : Set (Z × X)) :
      ∃ S : Set X, (∀ y : Z, d y ∈ S ↔ (y, d y) ∉ U) ∧
        ∀ a : Ordinal.{0}, 1 < a → a < Ordinal.omega 1 → DeltaBorel a U → DeltaBorel a S := by
    let diagonal (c : oneHot) : Z × X := (q (decode c), f c)
    have hDiagonal : Continuous diagonal := (hq.comp decode_continuous).prodMk hf.continuous
    let D := diagonal ⁻¹' U
    have test S (heq : f ⁻¹' S = D) (y : Z) : d y ∈ Sᶜ ↔ (y, d y) ∉ U :=
      ((Set.ext_iff.1 heq (r y)).trans (iff_of_eq (congrArg (fun z => (z, d y) ∈ U) (hr y)))).not
    let levels : Set Ordinal.{0} := {a | 1 < a ∧ a < Ordinal.omega 1 ∧ DeltaBorel a U}
    by_cases hn : levels.Nonempty
    · have hb := csInf_mem hn
      obtain ⟨S, hS, heq⟩ := delta_lift_gdelta (s := D) hb.1 hf.isInducing hRange
        ⟨borel_preimage hDiagonal hb.2.2.1, borel_preimage hDiagonal hb.2.2.2⟩
      refine ⟨Sᶜ, test S heq, fun a ha ha' hU => ?_⟩
      have hba : sInf levels ≤ a := csInf_le' ⟨ha, ha', hU⟩
      exact ⟨borel_mono hba hS.2, by simpa using borel_mono hba hS.1⟩
    · exact ⟨(f '' D)ᶜ, test _ (preimage_image_eq D hf.injective),
        fun a ha ha' hU => (hn ⟨a, ha, ha', hU⟩).elim⟩
  choose F htest hlevel using extend
  exact ⟨d, F, htest, fun a ha ha' U => hlevel U a ha ha'⟩

end
