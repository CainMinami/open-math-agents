import OMAStatements.S_mo_330084

/-!
-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/330084
-- Credit: @Guria for the centered family and countable compactness arguments
-- Source: https://lefttosolve.com/p/mo-330084/agent.txt notes 3411608, 3411819, 3411826.
-- The ordinal recursion uses the indexing from note 3411541.

Split every closed member of a free maximal centered family relative to that member.
At countable limits we intersect earlier closed sets. We never move a closure across
an intersection. This gives a tower of pairs with a common noncompact boundary at
every stage, including limit stages.
-/

namespace OMA.R_mo_330084_R1

open OMA.S_mo_330084 Set Filter Topology Cardinal

universe u
variable {X : Type u} [TopologicalSpace X]

private lemma cc_space [T2Space X] (hc : CountablyCompact X) : CountablyCompactSpace X := by
  refine ⟨isCountablyCompact_iff_infinite_subset_has_accPt.mpr ?_⟩
  intro B _ hi
  obtain ⟨a, ha⟩ := hc B hi
  exact ⟨a, mem_univ _, ha⟩

private lemma free_centered (hn : ¬ CompactSpace X) :
    ∃ M : Set (Set X), Maximal (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M ∧ ⋂₀ M = ∅ := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds'] at hn
  push Not at hn
  obtain ⟨f, _, hf⟩ := hn
  let A := {F : Set X | IsClosed F ∧ F ∈ f}
  have ha : (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) A := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro t ht hfin
    have hm : ⋂₀ t ∈ (f : Filter X) := by
      rw [sInter_mem hfin]
      exact fun _ h => (ht h).2
    exact Filter.nonempty_of_mem hm
  have chains : ∀ c ⊆ {M : Set (Set X) | (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ M ∈ {M : Set (Set X) | (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M}, ∀ s ∈ c, s ⊆ M := by
    intro c hc hch hn'
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro F ⟨B,hB,hF⟩
      exact (hc hB).1 _ hF
    · intro t ht hfin
      obtain ⟨B,hB,hsub⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
        hn' hfin ht
      exact (hc hB).2 _ hsub hfin
  obtain ⟨M, hAM, hM⟩ := zorn_subset_nonempty _ chains A ha
  refine ⟨M, hM, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  apply hf x (mem_univ _)
  intro U hu
  obtain ⟨V,hv,ho,hxv⟩ := mem_nhds_iff.mp hu
  apply Filter.mem_of_superset _ hv
  by_contra he
  exact (mem_sInter.mp hx _ (hAM (show Vᶜ ∈ A from
    ⟨ho.isClosed_compl, Ultrafilter.compl_mem_iff_notMem.mpr he⟩))) hxv

private lemma centered_avoid {M : Set (Set X)} (hm : Maximal (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M)
    {F : Set X} (hf : IsClosed F) (hn : F ∉ M) :
    ∃ t ⊆ M, t.Finite ∧ Disjoint F (⋂₀ t) := by
  classical
  by_contra h
  have hin : (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) (insert F M) := by
    refine ⟨?_, ?_⟩
    · rintro G (rfl | hg)
      · exact hf
      · exact hm.1.1 _ hg
    intro t ht ht'
    have hsub : t \ {F} ⊆ M := by
      rintro s ⟨hs, he⟩
      exact (mem_insert_iff.mp (ht hs)).resolve_left he
    have hn' : ¬ Disjoint F (⋂₀ (t \ {F})) :=
      fun hd => h ⟨_, hsub, ht'.sdiff, hd⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp hn'
    refine ⟨x, mem_sInter.mpr ?_⟩
    intro s hs
    by_cases he : s = F
    · exact he.symm ▸ hx
    · exact mem_sInter.mp hx' _ ⟨hs,he⟩
  exact hn (hm.2 hin (subset_insert _ _) (mem_insert _ _))

private lemma large_not_compact {M : Set (Set X)} (hm : (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M) (he : ⋂₀ M = ∅)
    {K : Set X} (hk : K ∈ M) : ¬ IsCompact K := by
  intro hc
  suffices hh : (K ∩ ⋂ F : M, F.val).Nonempty by
    obtain ⟨x, _, hx⟩ := hh
    have h : x ∈ ⋂₀ M := mem_sInter.mpr fun F hF => mem_iInter.mp hx ⟨F,hF⟩
    rw [he] at h
    exact h
  apply hc.inter_iInter_nonempty _ (fun F => hm.1 _ F.property)
  intro t
  have sub : insert K (Subtype.val '' (t : Set M)) ⊆ M :=
    insert_subset hk (image_subset_iff.mpr fun F _ => F.property)
  obtain ⟨x,hx⟩ := hm.2 _ sub ((t.finite_toSet.image _).insert _)
  exact ⟨x, mem_sInter.mp hx K (mem_insert _ _), mem_iInter₂.mpr fun F hF =>
    mem_sInter.mp hx _ (Or.inr (mem_image_of_mem _ hF))⟩

private lemma large_sInter [T2Space X] (hc : CountablyCompact X)
    {M : Set (Set X)} (hm : Maximal (fun A : Set (Set X) => (∀ F ∈ A, IsClosed F) ∧
      ∀ t ⊆ A, t.Finite → (⋂₀ t).Nonempty) M)
    {R : Set (Set X)} (hr : R ⊆ M) (hct : R.Countable) : ⋂₀ R ∈ M := by
  classical
  have := cc_space hc
  by_contra h
  have hclosed : IsClosed (⋂₀ R) := isClosed_sInter fun F hF => hm.1.1 F (hr hF)
  obtain ⟨A,hA,hf,hd⟩ := centered_avoid hm hclosed h
  have hcover : ⋂₀ A ⊆ ⋃ F ∈ R, Fᶜ := by
    intro x hx
    by_contra he
    apply Set.disjoint_left.mp hd _ hx
    refine mem_sInter.mpr fun F hF => ?_
    by_contra hn
    exact he (mem_biUnion hF hn)
  have hcc : IsClosed (⋂₀ A) := isClosed_sInter fun F hF => hm.1.1 F (hA hF)
  obtain ⟨B,hB,hfin,hit⟩ := hcc.isCountablyCompact.elim_finite_subcover_image hct
    (U := fun F => Fᶜ) (fun F hF => (hm.1.1 F (hr hF)).isOpen_compl) hcover
  obtain ⟨x,hx⟩ := hm.1.2 _ (union_subset hA (hB.trans hr)) (hf.union hfin)
  obtain ⟨F,hF,he⟩ := mem_iUnion₂.mp (hit (mem_sInter.mpr fun G hG =>
    mem_sInter.mp hx G (Or.inl hG)))
  exact he (mem_sInter.mp hx F (Or.inr hF))


omit [TopologicalSpace X] in
/-- Code the subspace generated by a point and two countable-arity operations
by well-founded trees. The codes live in Type even when the space does not. -/
private lemma small_hull (x : X) (f : Bool → (ℕ → X) → X) :
    ∃ (Y : Type) (e : Y → X), Function.Injective e ∧ x ∈ range e ∧
      ∀ (b : Bool) (g : ℕ → Y), f b (e ∘ g) ∈ range e := by
  let B : Option Bool → Type := fun o => Option.rec Empty (fun _ => ℕ) o
  let ev : WType B → X := WType.rec (motive := fun _ => X) (fun a _ h =>
    match a with
    | none => x
    | some b => f b h)
  let leaf : WType B := WType.mk none (fun a => Empty.elim a)
  have : Nonempty (WType B) := ⟨leaf⟩
  let r := Function.invFun ev
  let Y := {t : WType B // r (ev t) = t}
  let e := fun y : Y => ev y.val
  have hit (t : WType B) : ev t ∈ range e := by
    have h : ev (r (ev t)) = ev t := Function.invFun_eq ⟨t, rfl⟩
    exact ⟨⟨r (ev t), congrArg r h⟩, h⟩
  have ei : Function.Injective e := by
    intro a b h
    exact Subtype.ext (a.property.symm.trans ((congrArg r h).trans b.property))
  refine ⟨Y, e, ei, ?_, ?_⟩
  · exact hit (WType.mk none (fun a => Empty.elim a))
  · intro b g
    exact hit (WType.mk (some b) (fun i => (g i).val))

/-- Test compactness on small spaces. One operation selects accumulation points.
The other witnesses the failure of every countable subcover. -/
private lemma reflect_compact [T2Space X] (hc : CountablyCompact X) (hp : Perfect X)
    (hsmall : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y],
      CountablyCompact Y → Perfect Y → CompactSpace Y) : CompactSpace X := by
  classical
  have := cc_space hc
  apply isCompact_univ_iff.mp
  rw [isCompact_iff_finite_subcover]
  intro J U ho hcov
  by_contra hn
  have nx : Nonempty X := by
    by_contra he
    exact hn ⟨∅, fun x _ => False.elim (he ⟨x⟩)⟩
  obtain ⟨x⟩ := nx
  choose j hj using fun a => mem_iUnion.mp (hcov (mem_univ a))
  have miss (s : ℕ → X) : ∃ a : X, ∀ i, a ∉ U (j (s i)) := by
    by_contra! h
    obtain ⟨t,ht⟩ := (isClosed_univ : IsClosed (univ : Set X)).isCountablyCompact.elim_finite_subcover
      (fun i => ho (j (s i))) (fun a _ => mem_iUnion.mpr (h a))
    refine hn ⟨t.image (fun i => j (s i)), fun a ha => ?_⟩
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht ha)
    exact mem_biUnion (Finset.mem_image_of_mem _ hi) hu
  choose avoid ha using miss
  have acc (s : ℕ → X) : ∃ a : X, Function.Injective s → AccPt a (𝓟 (range s)) := by
    by_cases h : Function.Injective s
    · obtain ⟨a,he⟩ := hc _ (infinite_range_of_injective h)
      exact ⟨a,fun _ => he⟩
    · exact ⟨x, fun hin => False.elim (h hin)⟩
  choose limit hl using acc
  obtain ⟨Y,e,hi,hx,hstable⟩ := small_hull x (fun b => if b then limit else avoid)
  let instY : TopologicalSpace Y := TopologicalSpace.induced e inferInstance
  have he : IsEmbedding e := IsEmbedding.induced hi
  have := he.t2Space
  have py : Perfect Y := by
    intro F hF
    obtain ⟨C,hC,rfl⟩ := he.isInducing.isClosed_iff.mp hF
    exact (hp C hC).preimage he.continuous
  have cy : CountablyCompact Y := by
    intro A hA
    let s := hA.natEmbedding A
    let g : ℕ → Y := fun i => (s i).val
    have hin : Function.Injective (e ∘ g) := hi.comp (Subtype.val_injective.comp s.injective)
    obtain ⟨y,hy⟩ := (show limit (e ∘ g) ∈ range e from hstable true g)
    have hlim := hl (e ∘ g) hin
    rw [← hy] at hlim
    refine ⟨y, accPt_iff_nhds.mpr ?_⟩
    intro V hv
    obtain ⟨W,hw,hw',hy'⟩ := mem_nhds_iff.mp hv
    obtain ⟨O,hO,rfl⟩ := he.isInducing.isOpen_iff.mp hw'
    obtain ⟨z,⟨hz,⟨i,rfl⟩⟩,hne⟩ := accPt_iff_nhds.mp hlim O (hO.mem_nhds hy')
    exact ⟨g i, ⟨hw hz,(s i).property⟩, fun h => hne (congrArg e h)⟩
  obtain ⟨t,ht⟩ := (isCompact_univ_iff.mpr (hsmall Y cy py)).elim_finite_subcover
    (fun y => e ⁻¹' U (j (e y))) (fun y => (ho _).preimage he.continuous)
    (fun y _ => mem_iUnion.mpr ⟨y,hj _⟩)
  obtain ⟨y, _⟩ := hx
  obtain ⟨g,hg⟩ := (t.finite_toSet.countable.insert y).exists_eq_range (insert_nonempty _ _)
  obtain ⟨a, ea⟩ := (show avoid (e ∘ g) ∈ range e from hstable false g)
  obtain ⟨b,hb,hu⟩ := mem_iUnion₂.mp (ht (mem_univ a))
  obtain ⟨i,rfl⟩ := (show b ∈ range g from hg ▸ mem_insert_of_mem _ hb)
  exact ha (e ∘ g) i (ea ▸ (show e a ∈ U (j (e (g i))) from hu))

universe v

private lemma small_ch (h : (ℵ₁ : Cardinal.{v}) < 𝔠) : (ℵ₁ : Cardinal.{0}) < 𝔠 := by
  rw [← aleph_one_lt_lift.{0,v}, lift_continuum]
  exact h

/-- Closure-cover property inside a closed subspace. Only points of F must be
covered, and the closures are taken after intersecting each open set with F. -/
def H1 : Prop :=
  MartinsAxiom → (ℵ₁ : Cardinal.{0}) < 𝔠 →
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], CountablyCompact Y → Perfect Y →
    ∀ F : Set Y, IsClosed F → ∀ A : Set (Set Y), (∀ V ∈ A, IsOpen V) → F ⊆ ⋃₀ A →
      ∃ B ⊆ A, B.Countable ∧ F ⊆ ⋃ V ∈ B, closure (F ∩ V)

/-- Rule out an ω₁-tower of noncompact closed sets. At each level two disjoint
opens have traces on that level whose closures both contain all later levels. -/
def H2 : Prop :=
  MartinsAxiom → (ℵ₁ : Cardinal.{0}) < 𝔠 →
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], CountablyCompact Y → Perfect Y →
    let I := (ℵ₁ : Cardinal.{0}).ord.ToType
    ¬ ∃ F U V : I → Set Y, ∀ i,
      IsClosed (F i) ∧ ¬ IsCompact (F i) ∧ IsOpen (U i) ∧ IsOpen (V i) ∧
      Disjoint (U i) (V i) ∧ ∀ j, i < j →
        F j ⊆ closure (F i ∩ U i) ∩ closure (F i ∩ V i)

theorem compact_small : H1 → H2 → MartinsAxiom → (ℵ₁ : Cardinal.{0}) < 𝔠 →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], CountablyCompact Y → Perfect Y → CompactSpace Y := by
  intro h1 h2 ma ch Y _ _ hc hp
  classical
  by_contra hn
  obtain ⟨M, hm, he⟩ := free_centered hn
  have meet {F G : Set Y} (hf : F ∈ M) (hg : G ∈ M) : F ∩ G ∈ M := by
    have e := large_sInter hc hm (show ({F,G} : Set (Set Y)) ⊆ M from pair_subset hf hg)
      ((countable_singleton G).insert F)
    simpa using e
  have meets (F : Set Y) (hf : F ∈ M) : F.Nonempty := by
    by_contra h
    exact large_not_compact hm.1 he hf ((Set.not_nonempty_iff_eq_empty.mp h).symm ▸ isCompact_empty)
  -- A point good for F can be found even if it is required to lie in G.
  have good (F G : Set Y) (hf : F ∈ M) (hg : G ∈ M) :
      ∃ x ∈ F ∩ G, ∀ V : Set Y, IsOpen V → x ∈ V → closure (F ∩ V) ∈ M := by
    let A := {V : Set Y | IsOpen V ∧ closure (F ∩ V) ∉ M}
    by_contra! h
    have cover : F ∩ G ⊆ ⋃₀ A := by
      intro x hx
      obtain ⟨V,hv,hxv,hbad⟩ := h x hx
      exact mem_sUnion.mpr ⟨V,⟨hv,hbad⟩,hxv⟩
    obtain ⟨B,hB,hct,hit⟩ := h1 ma ch Y hc hp _ (hm.1.1 _ (meet hf hg)) A
      (fun _ hv => hv.1) cover
    have avoid (V : B) : ∃ K ∈ M, Disjoint (closure (F ∩ V.val)) K := by
      obtain ⟨t,ht,htf,hd⟩ := centered_avoid hm isClosed_closure (hB V.property).2
      exact ⟨_, large_sInter hc hm ht htf.countable, hd⟩
    choose K hk hd using avoid
    have : Countable B := hct
    have hK : ⋂₀ range K ∈ M :=
      large_sInter hc hm (range_subset_iff.mpr hk) (countable_range _)
    obtain ⟨x,hx,hx'⟩ := meets _ (meet (meet hf hg) hK)
    obtain ⟨V,hv,hcl⟩ := mem_iUnion₂.mp (hit hx)
    have sub : (F ∩ G) ∩ V ⊆ F ∩ V := fun _ hz => ⟨hz.1.1, hz.2⟩
    have mem : x ∈ K ⟨V,hv⟩ := mem_sInter.mp hx' (K ⟨V,hv⟩) ⟨⟨V,hv⟩, rfl⟩
    exact Set.disjoint_left.mp (hd ⟨V,hv⟩) (closure_mono sub hcl) mem
  -- In each member of M split at two distinct good points. The closures of
  -- BOTH relative traces belong to M, so the construction can be iterated.
  have split (F : Set Y) (hf : F ∈ M) :
      ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        closure (F ∩ U) ∈ M ∧ closure (F ∩ V) ∈ M := by
    obtain ⟨x,_,hx⟩ := good F F hf hf
    have miss : ∃ G ∈ M, x ∉ G := by
      by_contra! h
      have hh : x ∈ ⋂₀ M := mem_sInter.mpr h
      rw [he] at hh
      exact hh
    obtain ⟨G,hg,hxg⟩ := miss
    obtain ⟨y,hy,hy'⟩ := good F G hf hg
    have ne : x ≠ y := fun e => hxg (e.symm ▸ hy.2)
    obtain ⟨U,V,ho,ho',hu,hv,hd⟩ := t2_separation ne
    exact ⟨U,V,ho,ho',hd,hx U ho hu,hy' V ho' hv⟩
  choose U V hU hV sep left right using fun F : M => split F.val F.property
  let D := fun F : M => closure (F.val ∩ U F) ∩ closure (F.val ∩ V F)
  have dmem (F : M) : D F ∈ M := meet (left F) (right F)
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have small (i : I) : (Iio i).Countable := by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    apply lt_of_lt_of_eq _ (show #I = ℵ₁ from mk_ord_toType _)
    apply mk_Iio_lt
    simp [I]
  let nextLevel (i : I) (f : ∀ j : I, j < i → M) : M := by
    let B : Iio i → Set Y := fun j => D (f j.val j.property)
    have : Countable (Iio i) := small i
    exact ⟨⋂₀ range B, large_sInter hc hm (range_subset_iff.mpr fun _ => dmem _)
      (countable_range B)⟩
  let F : I → M := (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix nextLevel
  apply h2 ma ch Y hc hp
  refine ⟨fun i => (F i).val, fun i => U (F i), fun i => V (F i), fun i =>
    ⟨hm.1.1 _ (F i).property, large_not_compact hm.1 he (F i).property,
     hU _, hV _, sep _, ?_⟩⟩
  intro j hij
  have eq : F j = nextLevel j (fun k _ => F k) := WellFounded.fix_eq _ _ _
  change (F j).val ⊆ D (F i)
  rw [eq]
  exact sInter_subset_of_mem (show D (F i) ∈ range
    (fun k : Iio j => D (F k.val)) from ⟨⟨i,hij⟩, rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_330084.main := by
  intro h1 h2 ma ch Y _ _ hc hp
  exact reflect_compact hc hp (compact_small h1 h2 ma (small_ch ch))

end OMA.R_mo_330084_R1
