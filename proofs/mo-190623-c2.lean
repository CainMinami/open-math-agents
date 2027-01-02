import OMAStatements.S_mo_190623_c2

open Set Topology Metric Filter TopologicalSpace OMA.S_mo_190623_c2

/- On the complement choose continuously among nearby values or their convex hull.
   Either choice preserves the ball estimates needed at the boundary. -/
private theorem extendNear {X E : Type} [MetricSpace X] [MetricSpace E]
    {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) (f : C(A, E))
    (select : ∀ t : (Aᶜ : Set X) → Set E,
      (∀ x, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y) →
      ∃ g : C((Aᶜ : Set X), E), ∀ x a r, t x ⊆ ball a r → g x ∈ ball a r) :
    ∃ g : C(X, E), ∀ a : A, g a = f a := by
  classical
  let t := fun x : (Aᶜ : Set X) =>
    f '' {b : A | dist x.val b.val < 2 * infDist x.val A}
  have localChoice (x : (Aᶜ : Set X)) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    have hp := (hA.notMem_iff_infDist_pos hne).mp x.property
    obtain ⟨b, hb, hd⟩ := (infDist_lt_iff (x := x.val) (r := 2 * infDist x.val A) hne).mp
      (by linarith)
    refine ⟨f ⟨b, hb⟩, ?_⟩
    have ho : IsOpen {y : (Aᶜ : Set X) | dist y.val b < 2 * infDist y.val A} :=
      isOpen_lt (continuous_subtype_val.dist continuous_const)
        (continuous_const.mul ((continuous_infDist_pt A).comp continuous_subtype_val))
    exact Filter.mem_of_superset (ho.mem_nhds hd) fun y hy => ⟨⟨b, hb⟩, hy, rfl⟩
  obtain ⟨g, hg⟩ := select t localChoice
  let G : X → E := fun x => if h : x ∈ A then f ⟨x,h⟩ else g ⟨x,h⟩
  have onA (a : A) : G a = f a := by simp [G, a.property]
  have offA (a : (Aᶜ : Set X)) : G a = g a := dif_neg a.property
  refine ⟨⟨G, continuous_iff_continuousAt.mpr ?_⟩, onA⟩
  intro x
  by_cases hx : x ∈ A
  · let a : A := ⟨x,hx⟩
    rw [Metric.continuousAt_iff, show G x = f a from onA a]
    intro ε he
    obtain ⟨δ, hd, hf⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := a)) ε he
    refine ⟨δ / 3, by positivity, ?_⟩
    intro y hy
    by_cases H : y ∈ A
    · rw [show G y = f ⟨y,H⟩ from onA ⟨y,H⟩]
      apply hf
      change dist y x < δ
      linarith
    · rw [show G y = g ⟨y,H⟩ from offA ⟨y,H⟩]
      apply hg
      rintro _ ⟨b, hb, rfl⟩
      apply hf
      change dist y b.val < 2 * infDist y A at hb
      change dist b.val x < δ
      linarith [dist_triangle b.val y x, dist_comm b.val y, infDist_le_dist_of_mem (x := y) hx]
  · have he := hA.isOpen_compl.isOpenEmbedding_subtypeVal
    apply (he.continuousAt_iff (g := G) (x := ⟨x,hx⟩)).mp
    rw [show G ∘ (Subtype.val : (Aᶜ : Set X) → X) = g from funext offA]
    exact g.continuous.continuousAt

private theorem extendNormed {X E : Type} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Extends X E := by
  intro A hA f
  rcases A.eq_empty_or_nonempty with rfl | hn
  · exact ⟨ContinuousMap.const X 0, fun a => False.elim a.property⟩
  apply extendNear hA hn f
  intro t ht
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x => convexHull ℝ (t x)) (fun x => convex_convexHull ℝ _) (by
      intro x
      obtain ⟨c, hc⟩ := ht x
      exact ⟨c, hc.mono fun y hy => subset_convexHull ℝ _ hy⟩)
  exact ⟨g, fun x a r h => convexHull_min h (convex_ball a r) (hg x)⟩

private theorem terminalClass (Y : Type) [TopologicalSpace Y] [PolishSpace Y] :
    (∀ (X : Type) [TopologicalSpace X] [PolishSpace X], Extends X Y) ↔ AbsoluteRetract Y := by
  constructor
  · intro h Z _ _ i hi
    let e := hi.isEmbedding.toHomeomorph
    obtain ⟨r, hr⟩ := h Z (range i) hi.isClosed_range ⟨e.symm, e.symm.continuous⟩
    exact ⟨r, fun y => (hr (e y)).trans (e.symm_apply_apply y)⟩
  intro h X _ _ A hA f
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  let i := kuratowskiEmbedding Y
  have hi : IsClosedEmbedding i := (kuratowskiEmbedding.isometry Y).isClosedEmbedding
  obtain ⟨g, hg⟩ := extendNormed A hA ⟨i ∘ f, hi.continuous.comp f.continuous⟩
  -- The ambient Banach space need not be separable. Only the two images matter.
  let S := closure (range i ∪ range g)
  have : SecondCountableTopology S :=
    ((isSeparable_range hi.continuous).union (isSeparable_range g.continuous)).closure.secondCountableTopology
  have : CompleteSpace S := isClosed_closure.completeSpace_coe
  let j : Y → S := fun y => ⟨i y, subset_closure (Or.inl (mem_range_self y))⟩
  have hj : IsClosedEmbedding j :=
    (isClosed_closure.isClosedEmbedding_subtypeVal.of_comp_iff).mp hi
  obtain ⟨r, hr⟩ := h S j hj
  let G : X → S := fun x => ⟨g x, subset_closure (Or.inr (mem_range_self x))⟩
  refine ⟨⟨r ∘ G, r.continuous.comp (g.continuous.subtype_mk _)⟩, fun a => ?_⟩
  exact (congrArg r (show G a = j (f a) from Subtype.ext (hg a))).trans (hr _)

private theorem clopenChoice {X E : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace E] (hz : ZeroDimensional X) (t : X → Set E)
    (ht : ∀ x, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y) :
    ∃ g : C(X, E), ∀ x, g x ∈ t x := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hem => exact ⟨⟨isEmptyElim, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  | inr hne =>
    choose c hc using ht
    have aux (x : X) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, c x ∈ t y := by
      obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hc x)
      obtain ⟨V, hv, hVx, hVU⟩ := hz x U ho hx
      exact ⟨V, hv, hVx, fun y hy => hu (hVU hy)⟩
    choose V hv hx hsub using aux
    obtain ⟨s, hs⟩ := isLindelof_univ.indexed_countable_subcover V (fun x => (hv x).isOpen)
      (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
    have ex (x : X) : ∃ n, x ∈ V (s n) := mem_iUnion.mp (hs (mem_univ x))
    let k := fun x => Nat.find (ex x)
    have hk (x : X) : x ∈ V (s (k x)) := Nat.find_spec (ex x)
    refine ⟨⟨fun x => c (s (k x)), continuous_iff_continuousAt.mpr ?_⟩,
      fun x => hsub _ x (hk x)⟩
    intro x
    let W := ⋃ n ∈ Finset.range (k x), V (s n)
    have hw : IsClopen W := isClopen_biUnion_finset fun n _ => hv _
    have hn : x ∉ W := by
      intro h
      obtain ⟨n, hn, hm⟩ := mem_iUnion₂.mp h
      exact Nat.find_min (ex x) (Finset.mem_range.mp hn) hm
    apply (continuousAt_const (y := c (s (k x)))).congr_of_eventuallyEq
    filter_upwards [((hv (s (k x))).diff hw).isOpen.mem_nhds ⟨hk x, hn⟩] with y hy
    have he : k y = k x := by
      refine le_antisymm (Nat.find_min' (ex y) hy.1) (le_of_not_gt fun h => ?_)
      exact hy.2 (mem_iUnion₂.mpr ⟨k y, Finset.mem_range.mpr h, hk y⟩)
    simp only [he]

private theorem initialClass (X : Type) [TopologicalSpace X] [PolishSpace X] :
    (∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y], Extends X Y) ↔
      ZeroDimensional X := by
  constructor
  · intro h x U ho hx
    let A : Set X := {x} ∪ Uᶜ
    let B : Set A := Subtype.val ⁻¹' U
    have hb : IsClopen B := by
      refine ⟨?_, ho.preimage continuous_subtype_val⟩
      have he : B = Subtype.val ⁻¹' ({x} : Set X) := by
        ext y
        change y.val ∈ U ↔ y.val ∈ ({x} : Set X)
        constructor
        · exact fun hy => y.property.resolve_right (fun hn => hn hy)
        · intro hy
          rw [mem_singleton_iff.mp hy]
          exact hx
      rw [he]
      exact isClosed_singleton.preimage continuous_subtype_val
    obtain ⟨g, hg⟩ := h Bool A (isClosed_singleton.union ho.isClosed_compl)
      ⟨B.boolIndicator, (continuous_boolIndicator_iff_isClopen B).mpr hb⟩
    have eq (a : A) : g a = true ↔ a.val ∈ U := by
      rw [hg a]
      exact (B.mem_iff_boolIndicator a).symm
    refine ⟨g ⁻¹' {true}, (isClopen_discrete _).preimage g.continuous,
      (eq ⟨x, Or.inl rfl⟩).mpr hx, ?_⟩
    intro y hy
    by_contra hn
    exact hn ((eq ⟨y, Or.inr hn⟩).mp hy)
  intro hz Y _ _ hy A hA f
  rcases A.eq_empty_or_nonempty with rfl | hn
  · exact ⟨ContinuousMap.const X (Classical.choice hy), fun a => False.elim a.property⟩
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  have hz' : ZeroDimensional (Aᶜ : Set X) := by
    intro x U ho hx
    obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
    obtain ⟨V, hv, hVx, hVW⟩ := hz x W hw hx
    exact ⟨_, hv.preimage continuous_subtype_val, hVx, preimage_mono hVW⟩
  apply extendNear hA hn f
  intro t ht
  obtain ⟨g, hg⟩ := clopenChoice hz' t ht
  exact ⟨g, fun x _ _ h => h (hg x)⟩

theorem OMA.solution : type_of% @OMA.S_mo_190623_c2.main := by
  refine ⟨terminalClass, initialClass, ?_⟩
  intro X _ _
  constructor
  · intro h
    obtain ⟨g, _⟩ := h Empty ∅ isClosed_empty
      ⟨fun x => False.elim x.property, continuous_iff_continuousAt.mpr fun x => False.elim x.property⟩
    exact ⟨fun x => Empty.elim (g x)⟩
  · intro hem Y _ _ A _ f
    exact ⟨⟨isEmptyElim, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩,
      fun a => isEmptyElim a.val⟩
