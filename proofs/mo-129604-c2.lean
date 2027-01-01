import OMAStatements.S_mo_129604_c2

open Set TopologicalSpace Topology Filter Cardinal OMA.S_mo_129604_c2

private abbrev Family := {s : Set ℝ // IsClosed s ∧ ¬ s.Countable}

private theorem family_bound : #Family ≤ 𝔠 := by
  let code : Family → Set (countableBasis ℝ) := fun s => {u | u.val ⊆ s.valᶜ}
  have recover (s : Family) (x : ℝ) :
      x ∈ s.valᶜ ↔ ∃ u ∈ code s, x ∈ u.val := by
    constructor
    · intro hx
      obtain ⟨u, hu, hxu, hus⟩ :=
        (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx s.property.1.isOpen_compl
      exact ⟨⟨u, hu⟩, hus, hxu⟩
    · rintro ⟨u, hu, hx⟩
      exact hu hx
  have inj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    apply compl_injective
    ext x
    rw [recover, recover, h]
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_set]
  exact power_le_power_left two_ne_zero mk_le_aleph0

private theorem large (s : Family) : 𝔠 ≤ #s.val := by
  obtain ⟨f, hf, _, hi⟩ := s.property.1.exists_nat_bool_injection_of_not_countable s.property.2
  let g : (ℕ → Bool) → s.val := fun x => ⟨f x, hf (mem_range_self x)⟩
  have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  have h := mk_le_of_injective hg
  rw [mk_arrow, lift_id, lift_id, mk_bool, mk_nat] at h
  exact h

private theorem selectPoints (I : Type) (S : I → Family) (bound : #I ≤ 𝔠) :
    ∃ p : I → ℝ, (∀ i, p i ∈ (S i).val) ∧ ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j := by
  obtain ⟨ordI, wfI, ho⟩ := exists_ord_eq_type_lt I
  have step (i : I) (g : ∀ j : I, j < i → ℝ) :
      ∃ x ∈ (S i).val, ∀ j (h : j < i), x ≠ g j h ∧ x ≠ -g j h := by
    let f : Iio i → ℝ := fun j => g j.val j.property
    have small : #(Iio i) < 𝔠 := (mk_Iio_lt i ho).trans_le bound
    have hs : #↥(range f ∪ range (fun j => -f j)) < 𝔠 :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum
        (mk_range_le.trans_lt small) (mk_range_le.trans_lt small))
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp
      (show ¬ (S i).val ⊆ range f ∪ range (fun j => -f j) from
        fun h => hs.not_ge ((large _).trans (mk_le_mk_of_subset h)))
    exact ⟨x, hx, fun j h => ⟨fun e => hn (.inl ⟨⟨j,h⟩, e.symm⟩),
      fun e => hn (.inr ⟨⟨j,h⟩, e.symm⟩)⟩⟩
  let F := fun i g => (step i g).choose
  let p : I → ℝ := wellFounded_lt.fix (C := fun _ : I => ℝ) F
  have spec (i : I) : p i ∈ (S i).val ∧ ∀ j, j < i → p i ≠ p j ∧ p i ≠ -p j := by
    have e : p i = F i (fun j _ => p j) := WellFounded.fix_eq _ _ _
    rw [e]
    exact (step i (fun j _ => p j)).choose_spec
  have diff (i j : I) (h : i ≠ j) : p i ≠ p j ∧ p i ≠ -p j := by
    rcases lt_or_gt_of_ne h with hij | hij
    · obtain ⟨a,b⟩ := (spec j).2 i hij
      exact ⟨a.symm, fun e => b (by rw [e, neg_neg])⟩
    exact (spec i).2 j hij
  exact ⟨p, fun i => (spec i).1, diff⟩

/- Visit every uncountable closed set twice, reserving the second point
for the complement. Never reuse a previously chosen absolute value. -/
private theorem asymmetric :
    ∃ B : Set ℝ, IsBernstein B ∧ ∀ x ∈ B, -x ∈ B → x = -x := by
  classical
  let I := Family ⊕ Family
  let S : I → Family := Sum.elim id id
  have bound : #I ≤ 𝔠 := by
    change #(Family ⊕ Family) ≤ _
    rw [mk_sum, lift_id]
    exact (add_le_add family_bound family_bound).trans continuum_add_self.le
  obtain ⟨p, hp, diff⟩ := selectPoints I S bound
  refine ⟨range (fun s : Family => p (.inl s)), ?_, ?_⟩
  · intro C hc hu
    let s : Family := ⟨C,hc,hu⟩
    refine ⟨⟨p (.inl s), hp (.inl s), s, rfl⟩,
      ⟨p (.inr s), hp (.inr s), ?_⟩⟩
    rintro ⟨t, ht⟩
    exact (diff (.inl t) (.inr s) (by intro h; cases h)).1 ht
  · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    by_cases h : t = s
    · subst t
      exact ht
    exact ((diff (.inl t) (.inl s) (fun e => h (Sum.inl.inj e))).2 ht).elim

private noncomputable def foldMap (B : Set ℝ) (x : ℝ) : ℝ × (ℝ → ℝ) := by
  classical
  exact (|x|, fun i => if x = i ∧ x ∉ B then 1 else 0)

private theorem fold_inj {B : Set ℝ} (hb : ∀ x ∈ B, -x ∈ B → x = -x) :
    Function.Injective (foldMap B) := by
  intro x y h
  by_contra ne
  have e : |x| = |y| := congrArg Prod.fst h
  have a := (abs_eq_abs.mp e).resolve_left ne
  have hx : x ∈ B := by
    by_contra hn
    have := congrFun (congrArg Prod.snd h) x
    simp [foldMap, hn, Ne.symm ne] at this
  have hy : y ∈ B := by
    by_contra hn
    have := congrFun (congrArg Prod.snd h) y
    simp [foldMap, hn, ne] at this
  exact ne ((hb x hx (by rwa [a, neg_neg])).trans (by rw [a, neg_neg]))

private theorem fold_cont {B : Set ℝ} {x : ℝ} (hx : x ∈ B) :
    ContinuousAt (foldMap B) x := by
  classical
  unfold ContinuousAt foldMap
  refine (continuous_abs.continuousAt (x := x)).tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => ?_)
  apply tendsto_const_nhds.congr'
  by_cases h : x = i
  · subst i
    exact Eventually.of_forall fun y => by by_cases e : y = x <;> simp [e, hx]
  filter_upwards [eventually_ne_nhds h] with y hy
  simp [hy, hx]

private theorem fold_neg {B : Set ℝ} {x : ℝ} (hx : x ∈ B) :
    Tendsto (fun y => foldMap B (-y)) (𝓝[≠] x) (𝓝 (foldMap B x)) := by
  classical
  have ha : Tendsto (fun y : ℝ => |-y|) (𝓝[≠] x) (𝓝 |x|) := by
    simp only [abs_neg]
    exact (continuous_abs.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
  unfold foldMap
  refine ha.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  apply tendsto_const_nhds.congr'
  have he : ∀ᶠ y in 𝓝[≠] x, y ≠ -i := by
    by_cases e : x = -i
    · rw [← e]
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with y hy
  have h : -y ≠ i := fun e => hy (by rw [← e, neg_neg])
  simp [h, hx]

/- A set avoided locally off the center at every point of B is countable.
A countable subcover accounts for the centers, and the closed remainder
is countable by the Bernstein property. -/
private theorem small_bad {B D : Set ℝ} (hb : IsBernstein B)
    (h : ∀ x ∈ B, Dᶜ ∈ 𝓝[≠] x) : D.Countable := by
  let U := fun x : ℝ => interior (Dᶜ ∪ {x})
  have hu (x : ℝ) (hx : x ∈ B) : U x ∈ 𝓝[B] x := by
    obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h x hx)
    apply mem_nhdsWithin_of_mem_nhds
    apply IsOpen.mem_nhds isOpen_interior
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset hs fun y hy => ?_
    by_cases e : y = x
    · exact Or.inr e
    exact Or.inl (hsub ⟨hy, e⟩)
  obtain ⟨t, _, ht, hc⟩ := countable_cover_nhdsWithin hu
  have hr : (⋃ x ∈ t, U x)ᶜ.Countable := by
    by_contra hn
    obtain ⟨x, hx, hxB⟩ := (hb _ (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl hn).1
    exact hx (hc hxB)
  refine (ht.union hr).mono fun y hy => ?_
  by_cases e : y ∈ ⋃ x ∈ t, U x
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp e
    rcases interior_subset hyx with hn | he
    · exact (hn hy).elim
    exact Or.inl ((show y = x from he).symm ▸ hx)
  exact Or.inr e

private theorem via_induced {X Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    {f : X → Z} {u : X → Y} (hu : @Continuous X Y (induced f inferInstance) _ u)
    {l : Filter ℝ} {x : X} (g : ℝ → X) (hg : Tendsto (f ∘ g) l (𝓝 (f x))) :
    Tendsto (u ∘ g) l (𝓝 (u x)) := by
  let : TopologicalSpace X := induced f inferInstance
  have he : IsInducing f := ⟨rfl⟩
  exact (hu.tendsto x).comp (he.tendsto_nhds_iff.mpr hg)

private theorem induced_t35 {X Z : Type} [TopologicalSpace Z] [T35Space Z]
    {f : X → Z} (hf : Function.Injective f) : @T35Space X (induced f inferInstance) := by
  let : TopologicalSpace X := induced f inferInstance
  have he : IsEmbedding f := ⟨⟨rfl⟩, hf⟩
  exact he.t35Space

private theorem obstruction {B : Set ℝ} (hb : IsBernstein B)
    {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y] (u : ℝ → Y)
    (hi : Function.Injective u)
    (hu : @Continuous ℝ Y (induced (foldMap B) inferInstance) _ u) : False := by
  let := metrizableSpaceMetric Y
  let D (n : ℕ) := {y : ℝ | 1 / ((n : ℝ) + 1) ≤ dist (u y) (u (-y))}
  have hc (n : ℕ) : (D n).Countable := by
    refine small_bad hb fun x hx => ?_
    have ha : Tendsto u (𝓝[≠] x) (𝓝 (u x)) :=
      via_induced hu (x := x) id ((fold_cont hx).tendsto.mono_left nhdsWithin_le_nhds)
    have hz : Tendsto (fun y => u (-y)) (𝓝[≠] x) (𝓝 (u x)) :=
      via_induced hu (x := x) Neg.neg (fold_neg hx)
    have hd := ha.dist hz
    rw [dist_self] at hd
    filter_upwards [hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))]
      with y hy
    exact not_le.mpr hy
  apply Set.not_countable_univ (α := ℝ)
  refine ((countable_iUnion hc).insert 0).mono fun y _ => ?_
  by_cases e : y = 0
  · exact Or.inl e
  have hn : u y ≠ u (-y) := fun h => e (by linarith [hi h])
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  exact Or.inr (mem_iUnion.mpr ⟨n, hn'.le⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129604_c2.main) := by
  intro h
  obtain ⟨B, hb, ha⟩ := asymmetric
  have hc : @Continuous ℝ _ (michaelTopology B) _ (foldMap B) := by
    apply continuous_def.mpr
    intro s hs x hx hxb
    exact (fold_cont hxb).preimage_mem_nhds (hs.mem_nhds hx)
  have hid : @Continuous ℝ ℝ (michaelTopology B) (induced (foldMap B) inferInstance) id :=
    continuous_id_iff_le.mpr (continuous_iff_le_induced.mp hc)
  obtain ⟨m, hm, hm'⟩ := h B hb ℝ (induced (foldMap B) inferInstance) (induced_t35 (fold_inj ha)) id hid Function.bijective_id
  exact @obstruction B hb ℝ m hm' id Function.injective_id (continuous_id_iff_le.mpr hm)
