import OMAStatements.S_mo_356675_c2

open Set TopologicalSpace OMA.S_mo_356675_c2

namespace CosmicProof

variable {X : Type} (t : TopologicalSpace X) [τ : TopologicalSpace X]

/- Outside the union, it suffices to exclude a tail by a closed set.
The remaining finitely many terms are closed individually. -/
private theorem closed_union (D : ℕ → Set X) (hd : ∀ n, IsClosed (D n))
    (tail : ∀ x ∉ ⋃ n, D n, ∃ k : ℕ, ∃ H : Set X,
      IsClosed H ∧ x ∉ H ∧ ∀ n ≥ k, D n ⊆ H) :
    IsClosed (⋃ n, D n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨k, H, hc, hxo, hs⟩ := tail x hx
  let L := ⋃ n ∈ Finset.range k, D n
  have hl : IsClosed L := isClosed_biUnion_finset fun n _ => hd n
  refine ⟨(L ∪ H)ᶜ, ?_, (hl.union hc).isOpen_compl, ?_⟩
  · apply compl_subset_compl.mpr
    apply iUnion_subset
    intro n
    rcases lt_or_ge n k with h | h
    · exact fun y hy => Or.inl (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr h, hy⟩)
    · exact (hs n h).trans subset_union_right
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact hx (mem_iUnion.mpr ⟨n, (mem_iUnion.mp hn).choose_spec⟩)
    · exact hxo h


private def Covers : Prop :=
  ∀ U : Set X, @IsOpen X t U → ∃ D : ℕ → Set X,
    (∀ n, IsClosed (D n) ∧ D n ⊆ U) ∧ U ⊆ ⋃ n, @interior X t (D n)

private theorem covers_of_network (hn : @HasCountableNetwork X t)
    (hc : ∀ x : X, ∀ U ∈ @nhds X t x, ∃ V ∈ @nhds X t x, V ⊆ U ∧ closure V ⊆ U) :
    Covers (τ := τ) t := by
  intro U hu
  obtain ⟨N, hN, hnet⟩ := hn
  obtain ⟨s, hs⟩ := (hN.insert ∅).exists_eq_range (insert_nonempty _ _)
  have aux (n : ℕ) : ∃ D : Set X, (IsClosed D ∧ D ⊆ U) ∧
      ((∃ C : Set X, IsClosed C ∧ C ⊆ U ∧ s n ⊆ @interior X t C) →
        s n ⊆ @interior X t D) := by
    by_cases h : ∃ C : Set X, IsClosed C ∧ C ⊆ U ∧ s n ⊆ @interior X t C
    · obtain ⟨C, h1, h2, h3⟩ := h
      exact ⟨C, ⟨h1, h2⟩, fun _ => h3⟩
    · exact ⟨∅, ⟨isClosed_empty, empty_subset _⟩, fun a => (h a).elim⟩
  choose D hd hD using aux
  refine ⟨D, hd, ?_⟩
  intro x hx
  obtain ⟨V, hv, _, hsub⟩ := hc x U (@IsOpen.mem_nhds X t _ _ hu hx)
  have hi : x ∈ @interior X t (closure V) :=
    (@mem_interior_iff_mem_nhds X t _ _).mpr (Filter.mem_of_superset hv subset_closure)
  obtain ⟨S, hS, hxs, hsi⟩ := hnet _ (@isOpen_interior X t _) x hi
  obtain ⟨n, rfl⟩ := show S ∈ range s from hs ▸ mem_insert_of_mem _ hS
  exact mem_iUnion.mpr ⟨n, hD n ⟨closure V, isClosed_closure, hsub, hsi⟩ hxs⟩

variable [NormalSpace X]

/- Cut the nth piece by the first n+1 closed neighbourhoods of F.
Each point outside F is missed by one cut, hence by the entire tail. -/
private theorem expand (hle : t ≤ τ) (cov : Covers (τ := τ) t)
    {F U : Set X} (hf : IsClosed F) (hu : @IsOpen X t U) (hfu : F ⊆ U) :
    ∃ G : Set X, IsClosed G ∧ G ⊆ U ∧ F ⊆ @interior X t G := by
  obtain ⟨D, hd, hD⟩ := cov U hu
  obtain ⟨E, he, hE⟩ := cov Fᶜ (hle _ hf.isOpen_compl)
  have aux (i : ℕ) : ∃ W : Set X, IsOpen W ∧ F ⊆ W ∧ closure W ⊆ (E i)ᶜ :=
    normal_exists_closure_subset hf (he i).1.isOpen_compl
      (fun _ hx hy => (he i).2 hy hx)
  choose W ho hw hcl using aux
  let P := fun n : ℕ => ⋂ i ∈ Finset.range (n+1), W i
  let G := fun n => D n ∩ closure (P n)
  have hi : F ⊆ @interior X t (⋃ n, G n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hD (hfu hx))
    have hp : IsOpen (P n) := isOpen_biInter_finset fun i _ => ho i
    have hs : P n ⊆ closure (P n) := subset_closure
    let _ : TopologicalSpace X := t
    have hsub : interior (D n) ∩ P n ⊆ ⋃ j, G j :=
      (inter_subset_inter interior_subset hs).trans (subset_iUnion G n)
    exact interior_maximal hsub (isOpen_interior.inter (hle _ hp))
      ⟨hn, mem_iInter₂.mpr fun i _ => hw i hx⟩
  refine ⟨⋃ n, G n, closed_union G (fun n => (hd n).1.inter isClosed_closure) ?_,
    iUnion_subset fun n => inter_subset_left.trans (hd n).2, hi⟩
  intro x hx
  have hxf : x ∈ Fᶜ := fun a => hx ((@interior_subset X t _) (hi a))
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hE hxf)
  refine ⟨i, closure (W i), isClosed_closure, fun a => hcl i a ((@interior_subset X t _) hxi), ?_⟩
  intro n hin
  exact inter_subset_right.trans (closure_mono (fun y hy =>
    mem_iInter₂.mp hy i (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))))

/- Disjointify a countable clopen refinement of {U, Fᶜ}. -/
omit [NormalSpace X] in
private theorem separate [SecondCountableTopology X] (hz : ZeroDimensional X)
    {F U : Set X} (hf : IsClosed F) (hu : IsOpen U) (hs : F ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ F ⊆ W ∧ W ⊆ U := by
  classical
  obtain ⟨b, hb, cb, bas⟩ := IsTopologicalBasis.exists_countable hz
  let c := {V ∈ b | V ⊆ U ∨ V ⊆ Fᶜ}
  have cc : c.Countable := cb.mono fun _ h => h.1
  obtain ⟨V, hv⟩ := (cc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have prop (n : ℕ) : IsClopen (V n) ∧ (V n ⊆ U ∨ V n ⊆ Fᶜ) := by
    have h : V n ∈ insert ∅ c := hv.symm ▸ mem_range_self n
    rcases h with h | h
    · rw [h]
      exact ⟨isClopen_empty, Or.inl (empty_subset _)⟩
    exact ⟨hb h.1, h.2⟩
  have cov (x : X) : ∃ n, x ∈ V n := by
    have he : ∃ S ∈ c, x ∈ S := by
      by_cases h : x ∈ F
      · obtain ⟨S, hs', a, d⟩ := bas.exists_subset_of_mem_open (hs h) hu
        exact ⟨S, ⟨hs', Or.inl d⟩, a⟩
      · obtain ⟨S, hs', a, d⟩ := bas.exists_subset_of_mem_open h hf.isOpen_compl
        exact ⟨S, ⟨hs', Or.inr d⟩, a⟩
    obtain ⟨S, hS, hx⟩ := he
    obtain ⟨i, rfl⟩ := show S ∈ range V from hv ▸ mem_insert_of_mem _ hS
    exact ⟨i, hx⟩
  let P := fun n => V n \ ⋃ i ∈ Finset.range n, V i
  have op (n) : IsOpen (P n) :=
    ((prop n).1.diff (isClopen_biUnion_finset fun i _ => (prop i).1)).isOpen
  have first (x : X) : x ∈ P (Nat.find (cov x)) := by
    refine ⟨Nat.find_spec (cov x), ?_⟩
    intro h
    obtain ⟨i, hi, a⟩ := mem_iUnion₂.mp h
    exact Nat.find_min (cov x) (Finset.mem_range.mp hi) a
  have uniq {x : X} {n m : ℕ} (a : x ∈ P n) (b' : x ∈ P m) : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · exact (b'.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr h, a.1⟩)).elim
    · exact h
    · exact (a.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr h, b'.1⟩)).elim
  let W := {x | ∃ n, V n ⊆ U ∧ x ∈ P n}
  have wo : IsOpen W := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨n, h, a⟩
    exact ⟨P n, fun _ hy => ⟨n, h, hy⟩, op n, a⟩
  have wc : IsOpen Wᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨_, ?_, op _, first x⟩
    rintro y hy ⟨m, hm, a⟩
    exact hx ⟨_, (uniq hy a).symm ▸ hm, first x⟩
  refine ⟨W, ⟨isOpen_compl_iff.mp wc, wo⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨_, (prop _).2.resolve_right (fun h => h (first x).1 hx), first x⟩
  · rintro x ⟨n, h, a⟩
    exact h a.1

/- The first coordinate grows in the original topology. The second
shrinks in the metric topology, excluding one more piece of Uᶜ. -/
private theorem refine_clopen (hz : ZeroDimensional X) [SecondCountableTopology X] (hle : t ≤ τ) (cov : Covers (τ := τ) t)
    {U : Set X} (hu : @IsClopen X t U) {x : X} (hx : x ∈ U) (hpt : IsClosed {x}) :
    ∃ S : Set X, @IsOpen X t S ∧ IsClosed S ∧ x ∈ S ∧ S ⊆ U := by
  have hop : @IsOpen X t U := by
    let _ : TopologicalSpace X := t
    exact hu.isOpen
  have hco : @IsOpen X t Uᶜ := by
    let _ : TopologicalSpace X := t
    exact hu.isClosed.isOpen_compl
  obtain ⟨K, hk, hK⟩ := cov Uᶜ hco
  obtain ⟨D, hd, hD⟩ := cov U hop
  let State := {p : Set X × Set X // IsClosed p.1 ∧ IsClopen p.2 ∧ p.1 ⊆ U ∩ p.2}
  let A := fun p : State => p.val.1
  let B := fun p : State => p.val.2
  have step (n : ℕ) (p : State) : ∃ q : State,
      A p ⊆ @interior X t (A q) ∧ B q ⊆ B p ∩ (K n)ᶜ ∧ D n ∩ B q ⊆ A q := by
    have hin : A p ⊆ B p ∩ (K n)ᶜ := fun _ hy =>
      ⟨(p.property.2.2 hy).2, fun a => (hk n).2 a (p.property.2.2 hy).1⟩
    obtain ⟨W, hw, haw, hwc⟩ := separate hz p.property.1
      (p.property.2.1.isOpen.inter (hk n).1.isOpen_compl) hin
    have hUw : @IsOpen X t (U ∩ W) := by
      have ho := hle _ hw.isOpen
      let _ : TopologicalSpace X := t
      exact hop.inter ho
    obtain ⟨G, hg, hgu, hag⟩ := expand t hle cov p.property.1 hUw
      (fun _ h => ⟨(p.property.2.2 h).1, haw h⟩)
    have hsub : G ∪ (D n ∩ W) ⊆ U ∩ W :=
      union_subset hgu (inter_subset_inter (hd n).2 (Subset.refl _))
    refine ⟨⟨(G ∪ (D n ∩ W), W), hg.union ((hd n).1.inter hw.isClosed), hw, hsub⟩,
      ?_, hwc, subset_union_right⟩
    let _ : TopologicalSpace X := t
    exact hag.trans (interior_mono subset_union_left)
  choose nextState ha hb hc using step
  let start : State := ⟨({x}, univ), hpt, isClopen_univ, singleton_subset_iff.mpr ⟨hx, trivial⟩⟩
  let p : ℕ → State := Nat.rec start nextState
  have grow (n : ℕ) : A (p n) ⊆ @interior X t (A (p (n+1))) := ha n (p n)
  have shrink (n : ℕ) : B (p (n+1)) ⊆ B (p n) ∩ (K n)ᶜ := hb n (p n)
  have anti : Antitone (fun n => B (p n)) :=
    antitone_nat_of_succ_le fun n => (shrink n).trans inter_subset_left
  let S := ⋃ n, A (p n)
  have sub : S ⊆ U := iUnion_subset fun n => (p n).property.2.2.trans inter_subset_left
  refine ⟨S, ?_, ?_, mem_iUnion.mpr ⟨0, show x ∈ ({x} : Set X) from rfl⟩, sub⟩
  · let _ : TopologicalSpace X := t
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact ⟨interior (A (p (n+1))), interior_subset.trans (subset_iUnion (fun j => A (p j)) (n+1)),
      isOpen_interior, grow n hn⟩
  · apply closed_union (fun n => A (p n)) (fun n => (p n).property.1)
    intro y hy
    have miss : ∃ i, y ∉ B (p (i+1)) := by
      by_cases h : y ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hD h)
        exact ⟨i, fun a => hy (mem_iUnion.mpr ⟨i+1, hc i (p i) ⟨(@interior_subset X t _) hi, a⟩⟩)⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hK h)
        exact ⟨i, fun a => (shrink i a).2 ((@interior_subset X t _) hi)⟩
    obtain ⟨i, hi⟩ := miss
    refine ⟨i+1, B (p (i+1)), (p (i+1)).property.2.1.isClosed, hi, ?_⟩
    intro n hn
    exact ((p n).property.2.2.trans inter_subset_right).trans (anti hn)

end CosmicProof

namespace CosmicProof

variable {X : Type} [τ : TopologicalSpace X]

private theorem separable_network (hn : HasCountableNetwork X) : SeparableSpace X := by
  obtain ⟨N, hN, hn⟩ := hn
  let c := {S ∈ N | S.Nonempty}
  have cc : c.Countable := hN.mono fun _ h => h.1
  let _ : Countable c := cc
  let f : c → X := fun s => s.property.2.choose
  refine ⟨range f, countable_range f, dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x, hx⟩
  obtain ⟨S, hs, a, b⟩ := hn U hu x hx
  let s : c := ⟨S, hs, x, a⟩
  exact ⟨f s, b s.property.2.choose_spec, mem_range_self s⟩

private theorem generators (hn : HasCountableNetwork X) (hz : ZeroDimensional X)
    {b : Set (Set X)} (cb : b.Countable) (ob : ∀ U ∈ b, IsOpen U) :
    ∃ g : Set (Set X), g.Countable ∧ (∀ S ∈ g, IsClopen S) ∧
      ∀ U ∈ b, ∀ x ∈ U, ∃ S ∈ g, x ∈ S ∧ S ⊆ U := by
  obtain ⟨N, cn, net⟩ := hn
  let I := ↥(N ×ˢ b)
  let _ : Countable I := cn.prod cb
  have pick (i : I) : ∃ S : Set X, IsClopen S ∧
      ((∃ V : Set X, IsClopen V ∧ i.val.1 ⊆ V ∧ V ⊆ i.val.2) →
        i.val.1 ⊆ S ∧ S ⊆ i.val.2) := by
    by_cases h : ∃ V : Set X, IsClopen V ∧ i.val.1 ⊆ V ∧ V ⊆ i.val.2
    · obtain ⟨V, hv, a⟩ := h
      exact ⟨V, hv, fun _ => a⟩
    exact ⟨∅, isClopen_empty, fun a => (h a).elim⟩
  choose f hf hs using pick
  refine ⟨range f, countable_range f, forall_mem_range.mpr hf, ?_⟩
  intro U hu x hx
  obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx (ob U hu)
  obtain ⟨S, hS, m, l⟩ := net V (show IsClopen V from hv).isOpen x a
  let i : I := ⟨(S,U), hS, hu⟩
  obtain ⟨h1, h2⟩ := hs i ⟨V,hv,l,d⟩
  exact ⟨f i, mem_range_self i, h1 m, h2⟩

private theorem regular_zero (hz : ZeroDimensional X) : RegularSpace X := by
  apply RegularSpace.of_lift'_closure_le
  intro x U hu
  obtain ⟨V, hv, a, b⟩ := (IsTopologicalBasis.mem_nhds_iff hz).mp hu
  change IsClopen V at hv
  exact (Filter.mem_lift'_sets (show Monotone (@closure X τ) from fun _ _ h =>
    closure_mono h)).mpr ⟨V, hv.isOpen.mem_nhds a, by rwa [hv.isClosed.closure_eq]⟩

private theorem generated_zero {g : Set (Set X)} (he : τ = generateFrom g)
    (hg : ∀ s ∈ g, IsClopen s) : ZeroDimensional X := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun s h => (show IsClopen s from h).isOpen)
  intro x U hx hu
  obtain ⟨V, ⟨f, ⟨hf, hs⟩, rfl⟩, a, b⟩ :=
    (isTopologicalBasis_of_subbasis he).exists_subset_of_mem_open hx hu
  exact ⟨⋂₀ f, ⟨isClosed_sInter (fun s h => (hg s (hs h)).isClosed),
    hf.isOpen_sInter (fun s h => (hg s (hs h)).isOpen)⟩, a, b⟩

private theorem weak_basis [MetrizableSpace X] (t : TopologicalSpace X)
    (hn : @HasCountableNetwork X t) (hle : t ≤ τ) :
    ∃ b : Set (Set X), b.Countable ∧ @IsTopologicalBasis X τ b := by
  have hn' : @HasCountableNetwork X τ := by
    obtain ⟨N, c, h⟩ := hn
    exact ⟨N, c, fun U hu => h U (hle _ hu)⟩
  let _ : TopologicalSpace X := τ
  have _ := separable_network hn'
  let _ := metrizableSpaceMetric X
  have _ := UniformSpace.secondCountable_of_separable X
  obtain ⟨b, c, _, h⟩ := exists_countable_basis X
  exact ⟨b, c, h⟩

private theorem intermediate (t : TopologicalSpace X) (hle : t ≤ τ)
    (hn : @HasCountableNetwork X t) (hz : @ZeroDimensional X t)
    (hm : @MetrizableSpace X τ) :
    ∃ σ : TopologicalSpace X, t ≤ σ ∧ σ ≤ τ ∧ @SecondCountableTopology X σ ∧
      @ZeroDimensional X σ ∧ @MetrizableSpace X σ := by
  obtain ⟨b, cb, hb⟩ := @weak_basis X τ hm t hn hle
  have ob : ∀ U ∈ b, @IsOpen X t U := by
    let _ : TopologicalSpace X := τ
    exact fun _ h => hle _ (hb.isOpen h)
  obtain ⟨g, cg, hg, ref⟩ := @generators X t hn hz b cb ob
  let G := g ∪ compl '' g
  let σ := generateFrom G
  have hts : t ≤ σ := by
    let _ : TopologicalSpace X := t
    apply le_generateFrom
    rintro S (h | ⟨V, hv, rfl⟩)
    · exact (hg S h).isOpen
    · exact (hg V hv).isClosed.isOpen_compl
  have hst : σ ≤ τ := by
    intro U hu
    let _ : TopologicalSpace X := σ
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V, hv, a, d⟩ := (@IsTopologicalBasis.isOpen_iff X τ U b hb).mp hu x hx
    obtain ⟨S, hs, m, l⟩ := ref V hv x a
    exact ⟨S, l.trans d, isOpen_generateFrom_of_mem (Or.inl hs : S ∈ G), m⟩
  have ht2 : @T2Space X τ := by
    let _ : TopologicalSpace X := τ
    infer_instance
  let _ : TopologicalSpace X := σ
  have _ : SecondCountableTopology X := ⟨G, cg.union (cg.image _), rfl⟩
  have hz' : ZeroDimensional X := by
    apply generated_zero (g := G) rfl
    have base (S) (h : S ∈ g) : IsClopen S :=
      ⟨isOpen_compl_iff.mp (isOpen_generateFrom_of_mem (Or.inr ⟨S, h, rfl⟩ : Sᶜ ∈ G)),
        isOpen_generateFrom_of_mem (Or.inl h : S ∈ G)⟩
    rintro S (h | ⟨V, hv, rfl⟩)
    · exact base S h
    · exact (base V hv).compl
  have _ : T2Space X := t2Space_antitone hst ht2
  have _ := regular_zero hz'
  exact ⟨σ, hts, hst, inferInstance, hz', metrizableSpace_of_t3_secondCountable X⟩

end CosmicProof

open CosmicProof

theorem OMA.solution : type_of% @OMA.S_mo_356675_c2.main := by
  intro X t hn hz hc
  obtain ⟨τ, hle, hm, hcl⟩ := hc
  obtain ⟨σ, hts, hst, hsc, hz', hm'⟩ := @intermediate X τ t hle hn hz hm
  have cov := @covers_of_network X t τ hn hcl
  have cov' : @Covers X t σ := by
    intro U hu
    obtain ⟨D, hd, hD⟩ := cov U hu
    exact ⟨D, fun n => ⟨IsClosed.mono (hd n).1 hst, (hd n).2⟩, hD⟩
  let _ : TopologicalSpace X := t
  refine ⟨σ, hts, hm', {S | IsOpen S ∧ @IsClosed X σ S}, ?_, fun _ h => h⟩
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x U hx hu
  obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx hu
  let _ : TopologicalSpace X := σ
  obtain ⟨S, ho, hc', m, l⟩ :=
    refine_clopen t hz' hts cov' (show @IsClopen X t V from hv) a isClosed_singleton
  exact ⟨S, ⟨ho, hc'⟩, m, l.trans d⟩
