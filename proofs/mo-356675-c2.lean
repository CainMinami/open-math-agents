import OMAStatements.S_mo_356675_c2

section

open Set TopologicalSpace OMA.S_mo_356675_c2

namespace CosmicProof

variable {X : Type} (t : TopologicalSpace X) [τ : TopologicalSpace X]

/- Outside the union, it suffices to exclude a tail by a closed set.
The remaining finitely many terms are closed individually. -/
theorem closed_union (D : ℕ → Set X) (hd : ∀ n, IsClosed (D n))
    (tail : ∀ x ∉ ⋃ n, D n, ∃ k : ℕ, ∃ H : Set X,
      IsClosed H ∧ x ∉ H ∧ ∀ n ≥ k, D n ⊆ H) :
    IsClosed (⋃ n, D n) := by
  refine isClosed_of_closure_subset fun x hx => by_contra fun h => ?_
  obtain ⟨k, H, hc, hxo, hs⟩ := tail x h
  have hl := (finite_lt_nat k).isClosed_biUnion fun n _ => hd n
  refine (closure_minimal (iUnion_subset fun n => ?_) (hl.union hc) hx).elim
    (fun a => h (iUnion₂_subset (fun n _ => subset_iUnion D n) a)) hxo
  exact (lt_or_ge n k).elim (fun a => subset_union_of_subset_left (subset_biUnion_of_mem (u := D) (s := {i | i < k}) a) _)
    fun a => (hs n a).trans subset_union_right

def Covers : Prop :=
  ∀ U : Set X, @IsOpen X t U → ∃ D : ℕ → Set X,
    (∀ n, IsClosed (D n) ∧ D n ⊆ U) ∧ ∀ x ∈ U, ∃ n, D n ∈ @nhds X t x

theorem covers_of_network (hn : @HasCountableNetwork X t)
    (hc : ∀ x : X, ∀ U ∈ @nhds X t x, ∃ C : Set X, IsClosed C ∧ C ∈ @nhds X t x ∧ C ⊆ U) :
    Covers t := by
  intro U hu
  obtain ⟨N, hN, hnet⟩ := hn
  obtain ⟨s, hs⟩ := (hN.insert ∅).exists_eq_range (insert_nonempty _ _)
  have aux (n : ℕ) : ∃ D : Set X, (IsClosed D ∧ D ⊆ U) ∧
      ((∃ C : Set X, (IsClosed C ∧ C ⊆ U) ∧ s n ⊆ @interior X t C) → s n ⊆ @interior X t D) := by
    by_cases h : ∃ C : Set X, (IsClosed C ∧ C ⊆ U) ∧ s n ⊆ @interior X t C
    exacts [h.imp fun _ a => ⟨a.1, fun _ => a.2⟩, ⟨∅, ⟨isClosed_empty, empty_subset _⟩, h.elim⟩]
  choose D hd hD using aux
  refine ⟨D, hd, fun x hx => ?_⟩
  obtain ⟨C, h1, h2, h3⟩ := hc x U (@IsOpen.mem_nhds X t _ _ hu hx)
  obtain ⟨S, hS, hxs, hsi⟩ := hnet _ (@isOpen_interior X t _) x
    ((@mem_interior_iff_mem_nhds X t _ _).2 h2)
  obtain ⟨n, rfl⟩ := show S ∈ range s from hs ▸ mem_insert_of_mem _ hS
  exact ⟨n, (@mem_interior_iff_mem_nhds X t _ _).1 (hD n ⟨C, ⟨h1, h3⟩, hsi⟩ hxs)⟩

/- Disjointify a countable clopen refinement of {U, Fᶜ}: the first index containing a point
is a continuous function. -/
theorem separate [SecondCountableTopology X] (hz : ZeroDimensional X)
    {F U : Set X} (hf : IsClosed F) (hu : IsOpen U) (hs : F ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ F ⊆ W ∧ W ⊆ U := by
  classical
  obtain ⟨b, hb, cb, bas⟩ := IsTopologicalBasis.exists_countable hz
  let c := {V ∈ b | V ⊆ U ∨ V ⊆ Fᶜ}
  have cc : c.Countable := cb.mono (sep_subset _ _)
  obtain ⟨V, hv⟩ := (cc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have prop n : IsClopen (V n) ∧ (V n ⊆ U ∨ V n ⊆ Fᶜ) := by
    obtain h | h : V n ∈ insert ∅ c := hv ▸ mem_range_self n
    exacts [h ▸ ⟨isClopen_empty, .inl (empty_subset _)⟩, ⟨hb h.1, h.2⟩]
  have cov x : ∃ n, x ∈ V n := by
    obtain ⟨O, hO, hx, h⟩ : ∃ O, IsOpen O ∧ x ∈ O ∧ (O ⊆ U ∨ O ⊆ Fᶜ) := by
      by_cases a : x ∈ F
      exacts [⟨U, hu, hs a, .inl subset_rfl⟩, ⟨_, hf.isOpen_compl, a, .inr subset_rfl⟩]
    obtain ⟨S, hS, a, d⟩ := bas.exists_subset_of_mem_open hx hO
    obtain ⟨n, rfl⟩ := show S ∈ range V from hv ▸ mem_insert_of_mem _ ⟨hS, h.imp d.trans d.trans⟩
    exact ⟨n, a⟩
  have lc : Continuous fun x => Nat.find (cov x) := continuous_discrete_rng.2 fun n =>
    preimage_find_eq_disjointed V cov n ▸
      (disjointedRec (fun _ i h => h.diff (prop i).1) (prop n).1).isOpen
  exact ⟨_, (isClopen_discrete {n | V n ⊆ U}).preimage lc,
    fun x hx => (prop _).2.resolve_right fun h => h (Nat.find_spec (cov x)) hx,
    fun x h => h (Nat.find_spec (cov x))⟩

variable [NormalSpace X]

/- Cut the nth piece by the first n+1 closed neighbourhoods of F.
Each point outside F is missed by one cut, hence by the entire tail. -/
theorem expand (hle : t ≤ τ) (cov : Covers t)
    {F U : Set X} (hf : IsClosed F) (hu : @IsOpen X t U) (hfu : F ⊆ U) :
    ∃ G : Set X, IsClosed G ∧ G ⊆ U ∧ ∀ x ∈ F, G ∈ @nhds X t x := by
  obtain ⟨D, hd, hD⟩ := cov U hu
  obtain ⟨E, he, hE⟩ := cov Fᶜ (hle _ hf.isOpen_compl)
  choose W ho hw hcl using fun i => normal_exists_closure_subset hf (he i).1.isOpen_compl
    (subset_compl_comm.1 (he i).2)
  let G n := D n ∩ closure (⋂ i ≤ n, W i)
  have hi : ∀ x ∈ F, (⋃ n, G n) ∈ @nhds X t x := fun x hx => by
    obtain ⟨n, hn⟩ := hD x (hfu hx)
    have hp := (finite_le_nat n).isOpen_biInter fun i _ => ho i
    exact Filter.mem_of_superset (Filter.inter_mem hn (nhds_mono hle (hp.mem_nhds
      (mem_iInter₂.2 fun i _ => hw i hx)))) fun y h => mem_iUnion.2 ⟨n, h.1, subset_closure h.2⟩
  refine ⟨_, closed_union G (fun n => (hd n).1.inter isClosed_closure) fun x hx => ?_,
    iUnion_subset fun n => inter_subset_left.trans (hd n).2, hi⟩
  obtain ⟨i, hxi⟩ := hE x fun a => hx (@mem_of_mem_nhds X t _ _ (hi x a))
  exact ⟨i, _, isClosed_closure, fun a => hcl i a (@mem_of_mem_nhds X t _ _ hxi), fun n hin =>
    inter_subset_right.trans (closure_mono (iInter₂_subset i hin))⟩

/- The first coordinate grows in the original topology. The second
shrinks in the metric topology, excluding one more piece of Uᶜ. -/
theorem refine_clopen (hz : ZeroDimensional X) [SecondCountableTopology X] (hle : t ≤ τ) (cov : Covers t)
    {U : Set X} (hu : @IsClopen X t U) {x : X} (hx : x ∈ U) (hpt : IsClosed {x}) :
    ∃ S : Set X, @IsOpen X t S ∧ IsClosed S ∧ x ∈ S ∧ S ⊆ U := by
  obtain ⟨K, hk, hK⟩ := cov Uᶜ hu.1.isOpen_compl
  obtain ⟨D, hd, hD⟩ := cov U hu.2
  let State := {p : Set X × Set X // IsClosed p.1 ∧ IsClopen p.2 ∧ p.1 ⊆ U ∩ p.2}
  have step (n : ℕ) (p : State) : ∃ q : State,
      (∀ y ∈ p.1.1, q.1.1 ∈ @nhds X t y) ∧ q.1.2 ⊆ p.1.2 ∩ (K n)ᶜ ∧ D n ∩ q.1.2 ⊆ q.1.1 := by
    obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := p
    obtain ⟨W, hw, haw, hwc⟩ := separate hz ha (hb.2.inter (hk n).1.isOpen_compl)
      fun y h => ⟨(hab h).2, fun c => (hk n).2 c (hab h).1⟩
    obtain ⟨G, hg, hgu, hag⟩ := expand t hle cov ha (@IsOpen.inter X t _ _ hu.2 (hle _ hw.2))
      (subset_inter (hab.trans inter_subset_left) haw)
    exact ⟨⟨(G ∪ D n ∩ W, W), hg.union ((hd n).1.inter hw.1), hw,
        union_subset hgu (inter_subset_inter_left _ (hd n).2)⟩,
      fun y h => Filter.mem_of_superset (hag y h) subset_union_left, hwc, subset_union_right⟩
  choose next ha hb hc using step
  let p : ℕ → State := Nat.rec ⟨({x}, univ), hpt, isClopen_univ, singleton_subset_iff.2 ⟨hx, trivial⟩⟩ next
  have anti : Antitone fun n => (p n).1.2 :=
    antitone_nat_of_succ_le fun n => (hb n (p n)).trans inter_subset_left
  refine ⟨⋃ n, (p n).1.1, (@isOpen_iff_mem_nhds X t _).2 fun y hy => ?_,
    closed_union _ (fun n => (p n).2.1) fun y hy => ?_, mem_iUnion.2 ⟨0, rfl⟩,
    iUnion_subset fun n => (p n).2.2.2.trans inter_subset_left⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact Filter.mem_of_superset (ha n (p n) y hn) (subset_iUnion (fun j => (p j).1.1) (n+1))
  · obtain ⟨i, hi⟩ : ∃ i, y ∉ (p (i+1)).1.2 := by
      by_cases h : y ∈ U
      · obtain ⟨i, hi⟩ := hD y h
        exact ⟨i, fun a => hy (mem_iUnion.2 ⟨i+1, hc i (p i) ⟨@mem_of_mem_nhds X t _ _ hi, a⟩⟩)⟩
      · obtain ⟨i, hi⟩ := hK y h
        exact ⟨i, fun a => (hb i (p i) a).2 (@mem_of_mem_nhds X t _ _ hi)⟩
    exact ⟨i+1, _, (p (i+1)).2.2.1.1, hi, fun n hn => ((p n).2.2.2.trans inter_subset_right).trans (anti hn)⟩

end CosmicProof

open CosmicProof

theorem OMA.solution : type_of% @OMA.S_mo_356675_c2.main := by
  intro X t ⟨N, cn, net⟩ hz ⟨τ, hle, hm, hcl⟩
  have : Countable {S ∈ N | S.Nonempty} := (cn.mono (sep_subset _ _)).to_subtype
  have : SeparableSpace X := ⟨range fun S : {S ∈ N | S.Nonempty} => S.2.2.some, countable_range _,
    dense_iff_inter_open.2 fun U hu ⟨x, hx⟩ => by
      obtain ⟨S, hs, a, b⟩ := net U (hle _ hu) x hx
      let i : {S ∈ N | S.Nonempty} := ⟨S, hs, x, a⟩
      exact ⟨_, b i.2.2.some_mem, i, rfl⟩⟩
  let := metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have ht : T2Space X := inferInstance
  have e := (isBasis_countableBasis X).eq_generateFrom
  have ob := fun U (hu : U ∈ countableBasis X) => hle _ ((isBasis_countableBasis X).isOpen hu)
  let I := {p ∈ N ×ˢ countableBasis X | ∃ V, @IsClopen X t V ∧ p.1 ⊆ V ∧ V ⊆ p.2}
  have : Countable I := ((cn.prod (countable_countableBasis X)).mono (sep_subset _ _)).to_subtype
  choose f hf h1 h2 using fun i : I => i.2.2
  let G := range f ∪ compl '' range f
  let := t
  have hts : t ≤ generateFrom G := le_generateFrom <| by
    rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    exacts [(hf i).2, (hf i).1.isOpen_compl]
  have hst : generateFrom G ≤ τ := (le_generateFrom fun U hu =>
      (@isOpen_iff_forall_mem_open X (generateFrom G) U).2 fun x hx => by
    obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx (ob U hu)
    obtain ⟨S, hs, m, l⟩ := net V hv.2 x a
    let i : I := ⟨(S, U), ⟨hs, hu⟩, V, hv, l, d⟩
    exact ⟨_, h2 i, isOpen_generateFrom_of_mem (.inl (mem_range_self i)), h1 i m⟩).trans_eq
      e.symm
  let σ := generateFrom G
  have := t2Space_antitone hst ht
  have : SecondCountableTopology X := ⟨G, (countable_range f).union ((countable_range f).image _), rfl⟩
  have base i : IsClopen (f i) :=
    ⟨⟨isOpen_generateFrom_of_mem (.inr (mem_image_of_mem _ (mem_range_self i)))⟩,
      isOpen_generateFrom_of_mem (.inl (mem_range_self i))⟩
  have hz' : ZeroDimensional X := by
    apply (isTopologicalBasis_of_subbasis (s := G) rfl).of_isOpen_of_subset fun _ h => IsClopen.isOpen h
    rintro _ ⟨F, ⟨hF, hs⟩, rfl⟩
    have c : ∀ s ∈ F, IsClopen s := fun s h => by
      obtain ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩ := hs h
      exacts [base i, (base i).compl]
    exact ⟨isClosed_sInter fun s h => (c s h).1, hF.isOpen_sInter fun s h => (c s h).2⟩
  have : RegularSpace X := .of_hasBasis (fun _ => hz'.nhds_hasBasis) fun _ _ h => h.1.1
  have cov := covers_of_network t ⟨N, cn, net⟩ fun x U h =>
    let ⟨V, hv, _, k⟩ := hcl x U h
    ⟨@closure X τ V, IsClosed.mono (@isClosed_closure X τ V) hst,
      Filter.mem_of_superset hv (@subset_closure X τ V), k⟩
  let := t
  refine ⟨σ, hts, inferInstance, {S | IsOpen S ∧ @IsClosed X σ S}, ?_, fun _ h => h⟩
  apply isTopologicalBasis_of_isOpen_of_nhds fun _ h => h.1
  intro x U hx hu
  obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx hu
  let := σ
  obtain ⟨S, ho, hc, m, l⟩ := refine_clopen t hz' hts cov hv a isClosed_singleton
  exact ⟨S, ⟨ho, hc⟩, m, l.trans d⟩

end
