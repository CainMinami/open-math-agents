import OMAStatements.S_mo_397320_c2

namespace OMA397320

open OMA.S_mo_397320_c2
open scoped BigOperators

section ForestCombinatorics

variable {V : Type} [Fintype V]

private lemma cc_out_eq {G : SimpleGraph V} (c : G.ConnectedComponent) :
    G.connectedComponentMk c.out = c := Quot.out_eq c

private lemma card_cc_congr {G₁ G₂ : SimpleGraph V} {i₁ : Fintype G₁.ConnectedComponent}
    {i₂ : Fintype G₂.ConnectedComponent} (h : G₁ = G₂) :
    @Fintype.card _ i₁ = @Fintype.card _ i₂ := by
  subst h; exact @Fintype.card_congr _ _ i₁ i₂ (Equiv.refl G₁.ConnectedComponent)

private lemma mem_forestPart_of_cc {W : Type} [Fintype W] (G : SimpleGraph W)
    (S : Finset (Sym2 W))
    (c : (G.deleteEdges (S : Set (Sym2 W))).ConnectedComponent)
    {inst : Fintype {v : W // v ∈ c.supp}} :
    @Fintype.card _ inst ∈ forestPart G S := by
  classical
  unfold forestPart
  refine Multiset.mem_map.mpr ⟨c, Finset.mem_univ c, ?_⟩
  exact @Fintype.card_congr _ _ (Subtype.fintype _) inst (Equiv.refl _)

private lemma forestPart_eq_map_of_equiv {W : Type} [Fintype W] (G : SimpleGraph W)
    (S : Finset (Sym2 W)) {α : Type} [Fintype α]
    (e : α ≃ (G.deleteEdges (S : Set (Sym2 W))).ConnectedComponent)
    (f : α → ℕ)
    (hf : ∀ (a : α) (i : Fintype {v : W // v ∈ (e a).supp}), @Fintype.card _ i = f a) :
    forestPart G S = Finset.univ.val.map f := by
  classical
  unfold forestPart
  have himg : Finset.univ.image e = Finset.univ := by
    ext d; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_image.mpr ⟨e.symm d, Finset.mem_univ _, e.apply_symm_apply d⟩⟩
  rw [← himg, Finset.image_val_of_injOn e.injective.injOn, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => hf a _

private lemma forestPart_sum_pos (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    IsPartitionOf (Fintype.card V) (forestPart G S) := by
  classical
  let H := G.deleteEdges (S : Set (Sym2 V))
  constructor
  · unfold forestPart
    have hsum : (Finset.univ.val.map fun c : H.ConnectedComponent =>
        Fintype.card {v : V // v ∈ c.supp}).sum =
        ∑ c : H.ConnectedComponent, Fintype.card {v : V // v ∈ c.supp} := rfl
    rw [hsum]
    refine (Fintype.card_sigma.symm).trans (Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
          have : H.connectedComponentMk v = c := hv
          subst this; rfl
        right_inv := fun _ => rfl })
  · intro m hm
    unfold forestPart at hm
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

private lemma delete_edge_splits_component (H : SimpleGraph V) (hH : H.IsAcyclic)
    {u v : V} (hadj : H.Adj u v) :
    let H' := H.deleteEdges ({s(u, v)} : Set (Sym2 V))
    Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent + 1 := by
  classical
  intro H'
  have hle : H' ≤ H := H.deleteEdges_le _
  have hnot_reach : ¬ H'.Reachable u v := by
    intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hpH : H.Walk u v := p.map (SimpleGraph.Hom.ofLE hle)
    have hne : s(u, v) ∉ (p.map (SimpleGraph.Hom.ofLE hle)).edges := by
      intro hmem
      simp only [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e, he, heq⟩ := hmem
      have : e = s(u, v) := by simpa using heq
      subst this
      have := p.edges_subset_edgeSet he
      simp [H', SimpleGraph.edgeSet_deleteEdges] at this
    have hcyc : (SimpleGraph.Walk.cons hadj ((p.mapLe hle).reverse)).IsCycle := by
      let pPath : H.Path u v := ⟨p.mapLe hle, hp.mapLe hle⟩
      refine pPath.reverse.cons_isCycle hadj ?_
      intro hmem
      have hmem' : s(u, v) ∈ (p.mapLe hle).reverse.edges := hmem
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem'
      have hmem_p : s(u, v) ∈ p.edges := by
        simpa [Sym2.eq_swap, SimpleGraph.Walk.edges_map] using hmem'
      exact hne (by
        simp only [SimpleGraph.Walk.edges_map, List.mem_map]
        exact ⟨s(u, v), hmem_p, by simp⟩)
    exact hH _ hcyc
  -- Map H'.ConnectedComponent → H.ConnectedComponent
  let π : H'.ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hπ_out : ∀ d : H'.ConnectedComponent, π d = H.connectedComponentMk d.out := fun d => by
    conv_lhs => rw [← cc_out_eq d]
    rfl
  have hπ_surj : Function.Surjective π := fun c =>
    ⟨H'.connectedComponentMk c.out, by
      change H.connectedComponentMk c.out = c; exact cc_out_eq c⟩
  -- For any walk in H from x to y, either H'.Reachable x y or one of u,v reaches x and the other reaches y in H'
  have hwalk_split : ∀ {x y : V} (p : H.Walk x y),
      H'.Reachable x y ∨
        (H'.Reachable x u ∧ H'.Reachable v y) ∨
        (H'.Reachable x v ∧ H'.Reachable u y) := by
    intro x y p
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab rest ih =>
      by_cases he : s(a, b) = s(u, v)
      · have hcases := Sym2.eq_iff.mp he
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hr⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hr⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
      · have hab' : H'.Adj a b := ⟨hab, by simp [he]⟩
        have hrab : H'.Reachable a b := hab'.reachable
        rcases ih with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hrab.trans hr)
        · exact Or.inr (Or.inl ⟨hrab.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hrab.trans h1, h2⟩)
  let cu : H'.ConnectedComponent := H'.connectedComponentMk u
  let cv : H'.ConnectedComponent := H'.connectedComponentMk v
  have hcu_ne_cv : cu ≠ cv := fun h => hnot_reach (SimpleGraph.ConnectedComponent.eq.mp h)
  have hπ_u : π cu = H.connectedComponentMk u := rfl
  have hπ_v : π cv = H.connectedComponentMk u := by
    change H.connectedComponentMk v = H.connectedComponentMk u
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
  -- Sum of fiber cardinalities: fiber over c_u has size 2, every other fiber has size 1
  have hfib_card : ∀ c : H.ConnectedComponent,
      Fintype.card {d : H'.ConnectedComponent // π d = c} =
        if c = H.connectedComponentMk u then 2 else 1 := by
    intro c
    by_cases hc : c = H.connectedComponentMk u
    · rw [if_pos hc]
      let f : Fin 2 → {d : H'.ConnectedComponent // π d = c} :=
        fun i => if i = 0 then ⟨cu, by rw [hπ_u, hc]⟩ else ⟨cv, by rw [hπ_v, hc]⟩
      have hbij : Function.Bijective f := by
        constructor
        · intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exfalso; exact hcu_ne_cv (congrArg Subtype.val hij)
          · exfalso; exact hcu_ne_cv (congrArg Subtype.val hij).symm
          · rfl
        · rintro ⟨d, hd⟩
          have hr : H.Reachable d.out u :=
            SimpleGraph.ConnectedComponent.eq.mp ((hπ_out d).symm.trans (hd.trans hc))
          obtain ⟨p⟩ := hr
          rcases hwalk_split p with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨0, Subtype.ext (by
              dsimp only [f, cu]; rw [if_pos rfl, ← cc_out_eq d]
              exact (SimpleGraph.ConnectedComponent.eq.mpr h1).symm)⟩
          · exact ⟨0, Subtype.ext (by
              dsimp only [f, cu]; rw [if_pos rfl, ← cc_out_eq d]
              exact (SimpleGraph.ConnectedComponent.eq.mpr h1).symm)⟩
          · exact ⟨1, Subtype.ext (by
              dsimp only [f, cv]; rw [if_neg (by decide : (1 : Fin 2) ≠ 0), ← cc_out_eq d]
              exact (SimpleGraph.ConnectedComponent.eq.mpr h1).symm)⟩
      exact (Fintype.card_of_bijective hbij).symm.trans (by simp)
    · rw [if_neg hc]
      obtain ⟨d₀, hd₀⟩ := hπ_surj c
      refine Fintype.card_eq_one_iff.mpr ⟨⟨d₀, hd₀⟩, ?_⟩
      rintro ⟨d, hd⟩
      apply Subtype.ext
      have hr : H.Reachable d.out d₀.out :=
        SimpleGraph.ConnectedComponent.eq.mp ((hπ_out d).symm.trans (hd.trans (hd₀.symm.trans (hπ_out d₀))))
      obtain ⟨p⟩ := hr
      rcases hwalk_split p with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · dsimp only; rw [← cc_out_eq d, ← cc_out_eq d₀]; exact SimpleGraph.ConnectedComponent.eq.mpr h1
      · exfalso; apply hc
        have h1' : H.Reachable d.out u := h1.map (SimpleGraph.Hom.ofLE hle)
        rw [← hd, hπ_out d]; exact SimpleGraph.ConnectedComponent.eq.mpr h1'
      · exfalso; apply hc
        have h1' : H.Reachable d.out v := h1.map (SimpleGraph.Hom.ofLE hle)
        rw [← hd, hπ_out d]; exact SimpleGraph.ConnectedComponent.eq.mpr (h1'.trans hadj.symm.reachable)
  have hsum : Fintype.card H'.ConnectedComponent =
      ∑ c : H.ConnectedComponent, Fintype.card {d : H'.ConnectedComponent // π d = c} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun d => ⟨π d, ⟨d, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨c, ⟨d, hd⟩⟩ => by subst hd; rfl }
  trans (∑ c : H.ConnectedComponent, Fintype.card {d : H'.ConnectedComponent // π d = c})
  · convert hsum
  simp_rw [hfib_card]
  have : ∑ c : H.ConnectedComponent, (if c = H.connectedComponentMk u then 2 else 1) =
      ∑ c : H.ConnectedComponent, (1 + if c = H.connectedComponentMk u then 1 else 0) :=
    Finset.sum_congr rfl fun c _ => by split_ifs <;> omega
  rw [this, Finset.sum_add_distrib]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.card_univ]
  exact congrArg (· + 1) (congrArg (fun inst => @Fintype.card H.ConnectedComponent inst) (Subsingleton.elim _ _))

private lemma forestPart_card_eq (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    (forestPart G S).card = S.card + 1 := by
  classical
  have hcard : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      Fintype.card (G.deleteEdges (S : Set (Sym2 V))).ConnectedComponent = S.card + 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have heq : G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
        ext x y; simp
      rw [card_cc_congr heq, Finset.card_empty, zero_add]
      haveI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hG.isConnected.nonempty.some⟩
      haveI : Subsingleton G.ConnectedComponent :=
        ⟨fun c d => by
          rw [← cc_out_eq c, ← cc_out_eq d]
          exact SimpleGraph.ConnectedComponent.eq.mpr (hG.isConnected.preconnected _ _)⟩
      exact Fintype.card_eq_one_iff.mpr
        ⟨G.connectedComponentMk hG.isConnected.nonempty.some, fun d => Subsingleton.elim _ _⟩
    | @insert e S' he ih =>
      intro hsub
      have hsub' : S' ⊆ G.edgeFinset := (Finset.subset_insert e S').trans hsub
      have heG : e ∈ G.edgeSet := by
        simpa [SimpleGraph.mem_edgeFinset] using hsub (Finset.mem_insert_self e S')
      induction e using Sym2.ind with
      | _ u v =>
        have hadjG : G.Adj u v := heG
        have hadjS' : (G.deleteEdges (S' : Set (Sym2 V))).Adj u v :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadjG, he⟩
        have hacyc : (G.deleteEdges (S' : Set (Sym2 V))).IsAcyclic :=
          hG.isAcyclic.anti (G.deleteEdges_le _)
        have hdel : G.deleteEdges ((insert s(u, v) S' : Finset (Sym2 V)) : Set (Sym2 V)) =
            (G.deleteEdges (S' : Set (Sym2 V))).deleteEdges ({s(u, v)} : Set (Sym2 V)) := by
          ext x y
          simp [SimpleGraph.deleteEdges_adj, and_comm, and_left_comm]
        have h1 : Fintype.card (G.deleteEdges ((insert s(u, v) S' : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent =
            Fintype.card ((G.deleteEdges (S' : Set (Sym2 V))).deleteEdges ({s(u, v)} : Set (Sym2 V))).ConnectedComponent :=
          card_cc_congr hdel
        have h2 := delete_edge_splits_component _ hacyc hadjS'
        have hmid : Fintype.card ((G.deleteEdges (S' : Set (Sym2 V))).deleteEdges ({s(u, v)} : Set (Sym2 V))).ConnectedComponent =
            Fintype.card (G.deleteEdges (S' : Set (Sym2 V))).ConnectedComponent + 1 := by
          convert h2
        rw [Finset.card_insert_of_notMem he]
        exact h1.trans (hmid.trans (congrArg (· + 1) (ih hsub')))
  unfold forestPart
  rw [Multiset.card_map]
  exact (Fintype.card_congr (Equiv.refl _)).trans (hcard S hS)

private lemma mem_partitionsOf_iff (n : ℕ) (μ : Multiset ℕ) :
    μ ∈ partitionsOf n ↔ IsPartitionOf n μ := by
  classical
  unfold partitionsOf IsPartitionOf
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨p.parts_sum, fun m hm => p.parts_pos hm⟩
  · rintro ⟨hsum, hpos⟩
    exact Finset.mem_image.mpr ⟨⟨μ, fun hm => hpos _ hm, hsum⟩, Finset.mem_univ _, rfl⟩

private lemma chromSym_eq_sum_powerSum (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (m : ℕ) :
    chromSym G m = ∑ μ ∈ partitionsOf (Fintype.card V), pBasisCoeff G μ • powerSum m μ := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset
  let badEdges (c : V → Fin m) : Finset (Sym2 V) :=
    E.filter fun e => Sym2.lift ⟨fun u v => c u = c v, fun _ _ => propext eq_comm⟩ e
  have hproper_iff : ∀ c : V → Fin m, (∀ u v, G.Adj u v → c u ≠ c v) ↔ badEdges c = ∅ := by
    intro c
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      obtain ⟨heE, hbad⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v => exact h u v (by simpa [E, SimpleGraph.mem_edgeFinset] using heE) hbad
    · intro h u v huv heq
      have hmem : s(u, v) ∈ badEdges c :=
        Finset.mem_filter.mpr ⟨by simpa [E, SimpleGraph.mem_edgeFinset] using huv, heq⟩
      rw [h] at hmem; simp at hmem
  have hie : ∀ A : Finset (Sym2 V),
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ T.card = if A = ∅ then 1 else 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert e A' he ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have h2 : ∑ T ∈ A'.powerset.image (insert e), (-1 : ℤ) ^ T.card =
            - ∑ T ∈ A'.powerset, (-1 : ℤ) ^ T.card := by
          rw [Finset.sum_image (fun x hx y hy hxy => by
            ext z
            by_cases hz : z = e
            · subst hz
              exact ⟨fun h => absurd h (fun h' => he (Finset.mem_of_subset (Finset.mem_powerset.mp hx) h')),
                     fun h => absurd h (fun h' => he (Finset.mem_of_subset (Finset.mem_powerset.mp hy) h'))⟩
            · have := congrArg (z ∈ ·) hxy
              simp [hz] at this; exact this)]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have heT : e ∉ T := fun h => he (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem heT, pow_succ]; ring
        rw [h2, add_neg_cancel, if_neg (Finset.insert_ne_empty e A')]
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
        exact he (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e T'))
  have hstep1 : chromSym G m =
      ∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card •
        ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => T ⊆ badEdges c),
          ∏ v : V, MvPolynomial.X (c v) := by
    unfold chromSym
    calc ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => ∀ u v, G.Adj u v → c u ≠ c v),
            ∏ v : V, MvPolynomial.X (c v)
        = ∑ c : V → Fin m, (if badEdges c = ∅ then (1 : ℤ) else 0) •
            ∏ v : V, MvPolynomial.X (c v) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases h : badEdges c = ∅
          · rw [if_pos ((hproper_iff c).mpr h), if_pos h, one_smul]
          · rw [if_neg (fun hp => h ((hproper_iff c).mp hp)), if_neg h, zero_smul]
      _ = ∑ c : V → Fin m, (∑ T ∈ (badEdges c).powerset, (-1 : ℤ) ^ T.card) •
            ∏ v : V, MvPolynomial.X (c v) := by
          refine Finset.sum_congr rfl fun c _ => by rw [hie]
      _ = ∑ c : V → Fin m, ∑ T ∈ E.powerset,
            (if T ⊆ badEdges c then (-1 : ℤ) ^ T.card else 0) •
              ∏ v : V, MvPolynomial.X (c v) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_smul]
          have heq : E.powerset.filter (fun T => T ⊆ badEdges c) = (badEdges c).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
          rw [← heq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
      _ = ∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card •
            ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => T ⊆ badEdges c),
              ∏ v : V, MvPolynomial.X (c v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.smul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  -- Reindex T ↦ S = E \ T
  have hstep2 : ∀ S ∈ E.powerset,
      ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => E \ S ⊆ badEdges c),
          ∏ v : V, MvPolynomial.X (c v) =
        powerSum m (forestPart G S) := by
    intro S hS
    have hSE : S ⊆ E := Finset.mem_powerset.mp hS
    let H := G.deleteEdges (S : Set (Sym2 V))
    have hconst_iff : ∀ c : V → Fin m,
        E \ S ⊆ badEdges c ↔ ∀ u v : V, H.Reachable u v → c u = c v := by
      intro c
      constructor
      · intro hsub u v hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => rfl
        | @cons a b d hab _ ih =>
          have ⟨habG, habS⟩ := SimpleGraph.deleteEdges_adj.mp hab
          have hmem : s(a, b) ∈ E \ S :=
            Finset.mem_sdiff.mpr ⟨by simpa [E, SimpleGraph.mem_edgeFinset] using habG, habS⟩
          have heq : c a = c b := (Finset.mem_filter.mp (hsub hmem)).2
          exact heq.trans ih
      · intro hreach e he
        obtain ⟨heE, heS⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_filter.mpr ⟨heE, ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huvG : G.Adj u v := by simpa [E, SimpleGraph.mem_edgeFinset] using heE
          have huvH : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huvG, heS⟩
          exact hreach u v huvH.reachable
    -- Bijection between valid colorings and functions H.ConnectedComponent → Fin m
    have hbij_sum : ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => E \ S ⊆ badEdges c),
          ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin m) ℤ) =
        ∑ f : H.ConnectedComponent → Fin m,
          ∏ K : H.ConnectedComponent, (MvPolynomial.X (f K)) ^ (Fintype.card {v : V // v ∈ K.supp}) := by
      refine Finset.sum_bij (fun c _ K => c K.out) (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ heq => by
          funext v
          have h1 := (hconst_iff c₁).mp (Finset.mem_filter.mp hc₁).2
          have h2 := (hconst_iff c₂).mp (Finset.mem_filter.mp hc₂).2
          let K := H.connectedComponentMk v
          have hr : H.Reachable v K.out := SimpleGraph.ConnectedComponent.eq.mp (cc_out_eq K).symm
          calc c₁ v = c₁ K.out := h1 v K.out hr
            _ = c₂ K.out := congrFun heq K
            _ = c₂ v := (h2 v K.out hr).symm)
        (fun f _ => ⟨fun v => f (H.connectedComponentMk v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hconst_iff _).mpr fun u v hr => by
            rw [SimpleGraph.ConnectedComponent.eq.mpr hr]⟩,
          by funext K; simp [cc_out_eq K]⟩)
        (fun c hc => by
          have h1 := (hconst_iff c).mp (Finset.mem_filter.mp hc).2
          have hprod : ∏ v : V, (MvPolynomial.X (c v) : MvPolynomial (Fin m) ℤ) =
              ∏ K : H.ConnectedComponent, ∏ v : {v : V // v ∈ K.supp}, (MvPolynomial.X (c v.1) : MvPolynomial (Fin m) ℤ) := by
            let eσ : (Σ K : H.ConnectedComponent, {v : V // v ∈ K.supp}) ≃ V :=
              { toFun := fun p => p.2.1
                invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
                left_inv := fun ⟨K, ⟨v, hv⟩⟩ => by subst hv; rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.prod_sigma (f := fun p : (Σ K : H.ConnectedComponent, {v : V // v ∈ K.supp}) => (MvPolynomial.X (c p.2.1) : MvPolynomial (Fin m) ℤ))]
            exact (Fintype.prod_equiv eσ
              (fun p => (MvPolynomial.X (c p.2.1) : MvPolynomial (Fin m) ℤ))
              (fun v => (MvPolynomial.X (c v) : MvPolynomial (Fin m) ℤ))
              (fun _ => rfl)).symm
          rw [hprod]
          refine Finset.prod_congr rfl fun K _ => ?_
          have hconst : ∀ v : {v : V // v ∈ K.supp},
              MvPolynomial.X (c v.1) = (MvPolynomial.X (c K.out) : MvPolynomial (Fin m) ℤ) := by
            rintro ⟨v, hv⟩
            have hr : H.Reachable v K.out :=
              SimpleGraph.ConnectedComponent.eq.mp (hv.trans (cc_out_eq K).symm)
            rw [h1 v K.out hr]
          simp_rw [hconst]
          simp)
    rw [hbij_sum, ← Fintype.prod_sum (fun (K : H.ConnectedComponent) (i : Fin m) =>
      (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ Fintype.card {v : V // v ∈ K.supp})]
    unfold powerSum forestPart
    rw [Multiset.map_map]
    rfl
  rw [hstep1]
  have hreindex : ∑ T ∈ E.powerset, (-1 : ℤ) ^ T.card •
        ∑ c ∈ Finset.univ.filter (fun c : V → Fin m => T ⊆ badEdges c),
          ∏ v : V, MvPolynomial.X (c v) =
      ∑ S ∈ E.powerset, (-1 : ℤ) ^ (Fintype.card V - (forestPart G S).card) •
        powerSum m (forestPart G S) := by
    refine Finset.sum_bij (fun T _ => E \ T)
      (fun T hT => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun T₁ hT₁ T₂ hT₂ heq => by
        have h1 : T₁ ⊆ E := Finset.mem_powerset.mp hT₁
        have h2 : T₂ ⊆ E := Finset.mem_powerset.mp hT₂
        ext e; constructor
        · intro he
          by_contra he2
          have : e ∈ E \ T₂ := Finset.mem_sdiff.mpr ⟨h1 he, he2⟩
          rw [← heq] at this
          exact (Finset.mem_sdiff.mp this).2 he
        · intro he
          by_contra he1
          have : e ∈ E \ T₁ := Finset.mem_sdiff.mpr ⟨h2 he, he1⟩
          rw [heq] at this
          exact (Finset.mem_sdiff.mp this).2 he)
      (fun S hS => ⟨E \ S, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)⟩)
      (fun T hT => by
        have hTE : T ⊆ E := Finset.mem_powerset.mp hT
        have hSE : E \ T ⊆ E := Finset.sdiff_subset
        have hcard_E : E.card + 1 = Fintype.card V := hG.card_edgeFinset
        have hcard_fp : (forestPart G (E \ T)).card = (E \ T).card + 1 :=
          forestPart_card_eq G hG (E \ T) hSE
        have hcard_sdiff : (E \ T).card + T.card = E.card := Finset.card_sdiff_add_card_eq_card hTE
        have hexp : T.card = Fintype.card V - (forestPart G (E \ T)).card := by omega
        have hres := hstep2 (E \ T) (Finset.mem_powerset.mpr hSE)
        rw [Finset.sdiff_sdiff_eq_self hTE] at hres
        rw [hexp, hres])
  rw [hreindex]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S => forestPart G S) (t := partitionsOf (Fintype.card V))
    (fun S _ => (mem_partitionsOf_iff _ _).mpr (forestPart_sum_pos G S))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  unfold pBasisCoeff
  have hsum_eq : ∑ S ∈ E.powerset.filter (fun S => forestPart G S = μ),
        (-1 : ℤ) ^ (Fintype.card V - (forestPart G S).card) • powerSum m (forestPart G S) =
      ∑ _S ∈ E.powerset.filter (fun S => forestPart G S = μ),
        (-1 : ℤ) ^ (Fintype.card V - μ.card) • powerSum m μ :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hsum_eq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]
  have hfe : E = @SimpleGraph.edgeFinset V G G.fintypeEdgeSet := by
    ext e; simp [E, SimpleGraph.mem_edgeFinset]
  rw [hfe]

private lemma coeff_powerSum_eq (m : ℕ) (μ : Multiset ℕ) (α : Fin m →₀ ℕ) :
    let l := μ.toList
    MvPolynomial.coeff α (powerSum m μ) =
      ((Finset.univ.filter fun f : Fin l.length → Fin m =>
        ∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), l.get k = α i).card : ℤ) := by
  classical
  intro l
  have hl_eq : Multiset.ofList l = μ := Multiset.coe_toList μ
  have hprod : powerSum m μ =
      ∏ k : Fin l.length, ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (l.get k) := by
    unfold powerSum
    rw [← hl_eq, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    conv_lhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.map_map]
    simp [Function.comp_def, List.get_eq_getElem]
  rw [hprod, Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ f : Fin l.length → Fin m,
      MvPolynomial.coeff α (∏ k : Fin l.length, (MvPolynomial.X (f k) : MvPolynomial (Fin m) ℤ) ^ (l.get k)) =
        if (∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), l.get k = α i) then 1 else 0 := by
    intro f
    let β : Fin m →₀ ℕ := ∑ k : Fin l.length, Finsupp.single (f k) (l.get k)
    have hmon : ∏ k : Fin l.length, (MvPolynomial.X (f k) : MvPolynomial (Fin m) ℤ) ^ (l.get k) =
        MvPolynomial.monomial β 1 := by
      have : ∀ k : Fin l.length,
          (MvPolynomial.X (f k) : MvPolynomial (Fin m) ℤ) ^ (l.get k) =
          MvPolynomial.monomial (Finsupp.single (f k) (l.get k)) 1 := by
        intro k; simp [MvPolynomial.X_pow_eq_monomial]
      simp_rw [this]
      change ∏ k ∈ (Finset.univ : Finset (Fin l.length)),
          MvPolynomial.monomial (Finsupp.single (f k) (l.get k)) (1 : ℤ) =
        MvPolynomial.monomial (∑ k ∈ (Finset.univ : Finset (Fin l.length)),
          Finsupp.single (f k) (l.get k)) (1 : ℤ)
      induction (Finset.univ : Finset (Fin l.length)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff : β = α ↔ ∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), l.get k = α i := by
      rw [Finsupp.ext_iff]
      refine forall_congr' fun i => ?_
      have hβi : β i = ∑ k ∈ Finset.univ.filter (fun k => f k = i), l.get k := by
        simp [β, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_filter]
      rw [hβi]
    by_cases h : β = α
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp_rw [hterm]
  simp

private lemma powerSum_linearIndependent (n m : ℕ) (hm : n ≤ m)
    (d : Multiset ℕ → ℤ)
    (hzero : ∑ μ ∈ partitionsOf n, d μ • powerSum m μ = 0) :
    ∀ μ ∈ partitionsOf n, d μ = 0 := by
  classical
  by_contra hne
  push_neg at hne
  let supp := (partitionsOf n).filter fun μ => d μ ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨μ, hμ, hd⟩ := hne
    exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hd⟩⟩
  obtain ⟨μ₀, hμ₀_supp, hμ₀_max⟩ := supp.exists_max_image Multiset.card hsupp_ne
  have hμ₀_mem : μ₀ ∈ partitionsOf n := (Finset.mem_filter.mp hμ₀_supp).1
  have hd₀_ne : d μ₀ ≠ 0 := (Finset.mem_filter.mp hμ₀_supp).2
  have hμ₀_part : IsPartitionOf n μ₀ := (mem_partitionsOf_iff n μ₀).mp hμ₀_mem
  let l₀ := μ₀.toList
  have hl₀_eq : Multiset.ofList l₀ = μ₀ := Multiset.coe_toList μ₀
  have hl₀_len : l₀.length = μ₀.card := by simp [l₀]
  have hcard_le_n : μ₀.card ≤ n := by
    have h1 : μ₀.card ≤ μ₀.sum := by
      have : ∀ (s : Multiset ℕ), (∀ x ∈ s, 0 < x) → s.card ≤ s.sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          intro hpos
          simp only [Multiset.card_cons, Multiset.sum_cons]
          have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a t)
          have ht := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
          omega
      exact this μ₀ hμ₀_part.2
    linarith [hμ₀_part.1]
  have hr_le_m : l₀.length ≤ m := by omega
  let α : Fin m →₀ ℕ := ∑ k : Fin l₀.length, Finsupp.single (Fin.castLE hr_le_m k) (l₀.get k)
  have hα_apply : ∀ i : Fin m, α i = if h : i.val < l₀.length then l₀.get ⟨i.val, h⟩ else 0 := by
    intro i
    simp only [α, Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hi : i.val < l₀.length
    · rw [dif_pos hi]
      have : ∀ k : Fin l₀.length,
          (if Fin.castLE hr_le_m k = i then l₀.get k else 0) =
          if k = ⟨i.val, hi⟩ then l₀.get ⟨i.val, hi⟩ else 0 := by
        intro k
        by_cases hk : k = ⟨i.val, hi⟩
        · subst hk; simp
        · have hne : Fin.castLE hr_le_m k ≠ i := fun h => hk (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
          simp [hk, hne]
      simp_rw [this]
      simp
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : Fin.castLE hr_le_m k ≠ i := fun h => hi (by have := congrArg Fin.val h; simp at this; omega)
      simp [hne]
  have hα_pos : ∀ k : Fin l₀.length, 0 < α (Fin.castLE hr_le_m k) := by
    intro k
    rw [hα_apply]
    simp only [Fin.val_castLE, dif_pos k.isLt]
    exact hμ₀_part.2 _ (by rw [← hl₀_eq]; exact List.get_mem l₀ k)
  have hcoeff0 : ∑ μ ∈ partitionsOf n, d μ * MvPolynomial.coeff α (powerSum m μ) = 0 := by
    have := congrArg (MvPolynomial.coeff α) hzero
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
    refine (Finset.sum_congr rfl fun μ _ => ?_).trans this
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
  have hvanish : ∀ μ ∈ partitionsOf n, μ ≠ μ₀ → d μ * MvPolynomial.coeff α (powerSum m μ) = 0 := by
    intro μ hμ hneμ
    by_cases hd : d μ = 0
    · simp [hd]
    · have hle_r : μ.card ≤ l₀.length := by
        rw [hl₀_len]; exact hμ₀_max μ (Finset.mem_filter.mpr ⟨hμ, hd⟩)
      have hzero_c : MvPolynomial.coeff α (powerSum m μ) = 0 := by
        rw [coeff_powerSum_eq]
        suffices h : (Finset.univ.filter fun f : Fin μ.toList.length → Fin m =>
            ∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), μ.toList.get k = α i) = ∅ by
          rw [h]; simp
        refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
        have hfeq := (Finset.mem_filter.mp hf).2
        have hlen_le : μ.toList.length ≤ l₀.length := by simpa using hle_r
        have hsurj : ∀ k₀ : Fin l₀.length, ∃ k : Fin μ.toList.length, f k = Fin.castLE hr_le_m k₀ := by
          intro k₀
          have hp := hα_pos k₀
          rw [← hfeq (Fin.castLE hr_le_m k₀)] at hp
          by_contra hnone; push_neg at hnone
          have hemp : Finset.univ.filter (fun k => f k = Fin.castLE hr_le_m k₀) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun k hk => hnone k (Finset.mem_filter.mp hk).2
          rw [hemp, Finset.sum_empty] at hp; omega
        let img : Finset (Fin m) := Finset.univ.image f
        let target : Finset (Fin m) := Finset.univ.image (Fin.castLE hr_le_m)
        have hsub : target ⊆ img := by
          intro i hi
          obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨k, hk⟩ := hsurj k₀
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
        have hcard_target : target.card = l₀.length := by
          change (Finset.univ.image (Fin.castLE hr_le_m)).card = l₀.length
          rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr_le_m), Finset.card_fin]
        have hcard_img : img.card ≤ μ.toList.length :=
          (Finset.card_image_le).trans (by simp)
        have hle_img : l₀.length ≤ img.card := by
          rw [← hcard_target]; exact Finset.card_le_card hsub
        have hlen_eq : μ.toList.length = l₀.length := le_antisymm hlen_le (hle_img.trans hcard_img)
        have himg_eq : img = target :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_target, ← hlen_eq]; exact hcard_img)).symm
        have hfinj : Function.Injective f := by
          have hcard_eq : (Finset.univ.image f).card =
              (Finset.univ : Finset (Fin μ.toList.length)).card := by
            change img.card = _
            rw [himg_eq, hcard_target, Finset.card_fin, hlen_eq]
          intro a b hab
          exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
        -- Every fiber has size 1, so α (f k) = μ.toList.get k!
        have hval : ∀ k : Fin μ.toList.length, μ.toList.get k = α (f k) := by
          intro k
          have hk := hfeq (f k)
          have hfilt : Finset.univ.filter (fun k' => f k' = f k) = {k} := by
            ext k'; simp [hfinj.eq_iff]
          rw [hfilt, Finset.sum_singleton] at hk
          exact hk
        have hμ_eq : μ = μ₀ := by
          rw [← Multiset.coe_toList μ, ← hl₀_eq]
          have hmaps : ∀ k : Fin μ.toList.length, (f k).val < l₀.length := by
            intro k
            have hmem_t : f k ∈ target := by rw [← himg_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
            obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hmem_t
            rw [← hk₀]; exact k₀.isLt
          let e : Fin μ.toList.length ≃ Fin l₀.length :=
            Equiv.ofBijective (fun k => ⟨(f k).val, hmaps k⟩)
              (by
                constructor
                · intro a b hab
                  exact hfinj (Fin.ext (congrArg (fun x : Fin l₀.length => x.val) hab))
                · intro k₀
                  obtain ⟨k, hk⟩ := hsurj k₀
                  exact ⟨k, Fin.ext (by change (f k).val = k₀.val; rw [hk]; rfl)⟩)
          calc (Multiset.ofList μ.toList)
              = Finset.univ.val.map (fun k : Fin μ.toList.length => μ.toList.get k) := by
                rw [show Finset.univ.val = Multiset.ofList (List.finRange μ.toList.length) from rfl,
                  Multiset.map_coe]
                congr 1; exact (List.ofFn_get μ.toList).symm.trans List.ofFn_eq_map
            _ = Finset.univ.val.map (fun k : Fin μ.toList.length => l₀.get (e k)) := by
                congr 1; funext k; rw [hval k, hα_apply, dif_pos (hmaps k)]; rfl
            _ = (Finset.univ.val.map e).map l₀.get := by rw [Multiset.map_map]; rfl
            _ = Finset.univ.val.map l₀.get := by
                congr 1
                have himg_e : Finset.univ.image e = Finset.univ := by
                  ext k₀
                  exact ⟨fun _ => Finset.mem_univ _,
                    fun _ => Finset.mem_image.mpr ⟨e.symm k₀, Finset.mem_univ _, e.apply_symm_apply k₀⟩⟩
                rw [show Finset.univ.val.map e = (Finset.univ.image e).val by
                  rw [Finset.image_val_of_injOn e.injective.injOn], himg_e]
            _ = Multiset.ofList l₀ := by
                rw [show Finset.univ.val = Multiset.ofList (List.finRange l₀.length) from rfl,
                  Multiset.map_coe]
                congr 1; exact List.ofFn_eq_map.symm.trans (List.ofFn_get l₀)
        exact hneμ hμ_eq
      rw [hzero_c, mul_zero]
  have hdiag_pos : 0 < MvPolynomial.coeff α (powerSum m μ₀) := by
    rw [coeff_powerSum_eq]
    have hmem_id : (Fin.castLE hr_le_m) ∈ Finset.univ.filter (fun f : Fin l₀.length → Fin m =>
        ∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), l₀.get k = α i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rw [hα_apply]
      by_cases hi : i.val < l₀.length
      · rw [dif_pos hi]
        have hfilt : Finset.univ.filter (fun k : Fin l₀.length => Fin.castLE hr_le_m k = i) = {⟨i.val, hi⟩} := by
          ext k; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
      · rw [dif_neg hi]
        have hfilt : Finset.univ.filter (fun k : Fin l₀.length => Fin.castLE hr_le_m k = i) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
            hi (by have := congrArg Fin.val (Finset.mem_filter.mp hk).2; simp at this; omega)
        rw [hfilt, Finset.sum_empty]
    have hcard_pos : 0 < (Finset.univ.filter fun f : Fin l₀.length → Fin m =>
        ∀ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => f k = i), l₀.get k = α i).card :=
      Finset.card_pos.mpr ⟨_, hmem_id⟩
    exact_mod_cast hcard_pos
  have hsingle : ∑ μ ∈ partitionsOf n, d μ * MvPolynomial.coeff α (powerSum m μ) =
      d μ₀ * MvPolynomial.coeff α (powerSum m μ₀) :=
    Finset.sum_eq_single μ₀ (fun μ hμ hne => hvanish μ hμ hne) (fun h => absurd hμ₀_mem h)
  rw [hsingle] at hcoeff0
  exact (mul_eq_zero.mp hcoeff0).elim hd₀_ne hdiag_pos.ne'

private lemma forestPart_eq_of_blocks {n k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Sym2 (Fin n))) (comp : Fin n → Fin k)
    (hcut : ∀ u v : Fin n, (G.deleteEdges (S : Set (Sym2 (Fin n)))).Adj u v → comp u = comp v)
    (hconn : ∀ u v : Fin n, comp u = comp v →
      (G.deleteEdges (S : Set (Sym2 (Fin n)))).Reachable u v)
    (hne : ∀ j : Fin k, ∃ v : Fin n, comp v = j) :
    forestPart G S = Finset.univ.val.map fun j : Fin k =>
      (Finset.univ.filter fun v : Fin n => comp v = j).card := by
  classical
  let H := G.deleteEdges (S : Set (Sym2 (Fin n)))
  have hreach_iff : ∀ u v : Fin n, H.Reachable u v ↔ comp u = comp v := by
    intro u v; constructor
    · intro hr; obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hcut _ _ hab).trans ih
    · exact hconn u v
  let e : H.ConnectedComponent ≃ Fin k :=
    { toFun := fun c => comp c.out
      invFun := fun j => H.connectedComponentMk (hne j).choose
      left_inv := fun c => by
        have h1 : comp (hne (comp c.out)).choose = comp c.out := (hne (comp c.out)).choose_spec
        change H.connectedComponentMk (hne (comp c.out)).choose = c
        conv_rhs => rw [← cc_out_eq c]
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr h1)
      right_inv := fun j => by
        have h1 : H.Reachable (H.connectedComponentMk (hne j).choose).out (hne j).choose :=
          SimpleGraph.ConnectedComponent.eq.mp (cc_out_eq (H.connectedComponentMk (hne j).choose))
        exact ((hreach_iff _ _).mp h1).trans (hne j).choose_spec }
  unfold forestPart
  have hmap : (Finset.univ : Finset H.ConnectedComponent).val.map
        (fun c => Fintype.card {v : Fin n // v ∈ c.supp}) =
      (Finset.univ.val.map e).map
        (fun j : Fin k => (Finset.univ.filter fun v : Fin n => comp v = j).card) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    change Fintype.card {v : Fin n // v ∈ c.supp} =
      (Finset.univ.filter fun v : Fin n => comp v = comp c.out).card
    have hcard : Fintype.card {v : Fin n // v ∈ c.supp} =
        Fintype.card {v : Fin n // comp v = comp c.out} :=
      Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨v, (hreach_iff v c.out).mp
            (SimpleGraph.ConnectedComponent.eq.mp (hv.trans (cc_out_eq c).symm))⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, by
            change H.connectedComponentMk v = c
            rw [← cc_out_eq c]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff v c.out).mpr hv)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard, Fintype.card_subtype]
  trans ((Finset.univ.val.map e).map
      (fun j : Fin k => (Finset.univ.filter fun v : Fin n => comp v = j).card))
  · convert hmap
  congr 1
  have himg_e : Finset.univ.image e = Finset.univ := by
    ext j
    exact ⟨fun _ => Finset.mem_univ _,
      fun _ => Finset.mem_image.mpr ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩⟩
  rw [show Finset.univ.val.map e = (Finset.univ.image e).val by
    rw [Finset.image_val_of_injOn e.injective.injOn], himg_e]

private lemma realizes_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {μ : Multiset ℕ} :
    Realizes G μ ↔ Realizes H μ := by
  classical
  have hdir : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : SimpleGraph A} {GB : SimpleGraph B}
      (f : GA ≃g GB), Realizes GA μ → Realizes GB μ := by
    intro A B _ _ GA GB f ⟨S, hS, hfp⟩
    let S' : Finset (Sym2 B) := S.image (Sym2.map f)
    have hS' : S' ⊆ GB.edgeFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      induction y using Sym2.ind with
      | _ u v =>
        have huv : GA.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using hS hy
        simpa [SimpleGraph.mem_edgeFinset] using f.map_adj_iff.mpr huv
    have hmem_S' : ∀ u v : A, s(f u, f v) ∈ S' ↔ s(u, v) ∈ S := by
      intro u v; constructor
      · intro h
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
        have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
        have : y = s(u, v) := hinj (by
          rw [← Sym2.map_pair_eq f u v] at heq; exact heq)
        rwa [← this]
      · intro h; exact Finset.mem_image.mpr ⟨s(u, v), h, Sym2.map_pair_eq f u v⟩
    let hiso_del : GA.deleteEdges (S : Set (Sym2 A)) ≃g GB.deleteEdges (S' : Set (Sym2 B)) :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro u v
          change (GB.deleteEdges (S' : Set (Sym2 B))).Adj (f u) (f v) ↔
            (GA.deleteEdges (S : Set (Sym2 A))).Adj u v
          rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_coe,
            hmem_S', f.map_adj_iff] }
    have hfp' : forestPart GB S' = forestPart GA S := by
      unfold forestPart
      let ec : (GA.deleteEdges (S : Set (Sym2 A))).ConnectedComponent ≃
          (GB.deleteEdges (S' : Set (Sym2 B))).ConnectedComponent :=
        { toFun := SimpleGraph.ConnectedComponent.map hiso_del.toHom
          invFun := SimpleGraph.ConnectedComponent.map hiso_del.symm.toHom
          left_inv := fun c => by
            conv_lhs => rw [← cc_out_eq c]
            rw [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
            have hinv : hiso_del.symm.toHom (hiso_del.toHom c.out) = c.out :=
              hiso_del.symm_apply_apply c.out
            rw [hinv]; exact cc_out_eq c
          right_inv := fun c => by
            conv_lhs => rw [← cc_out_eq c]
            rw [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
            have hinv : hiso_del.toHom (hiso_del.symm.toHom c.out) = c.out :=
              hiso_del.apply_symm_apply c.out
            rw [hinv]; exact cc_out_eq c }
      have hcard_eq : ∀ c, Fintype.card {w : B // w ∈ (ec c).supp} = Fintype.card {v : A // v ∈ c.supp} :=
        fun c => Fintype.card_congr
          { toFun := fun ⟨w, hw⟩ => ⟨f.symm w, by
              change (GA.deleteEdges (S : Set (Sym2 A))).connectedComponentMk (f.symm w) = c
              apply ec.injective
              change SimpleGraph.ConnectedComponent.map hiso_del.toHom
                ((GA.deleteEdges (S : Set (Sym2 A))).connectedComponentMk (f.symm w)) = ec c
              rw [SimpleGraph.ConnectedComponent.map_mk]
              have hinv : hiso_del.toHom (f.symm w) = w := by
                dsimp only [hiso_del]; exact f.apply_symm_apply w
              rw [hinv]; exact hw⟩
            invFun := fun ⟨v, hv⟩ => ⟨f v, by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
              have hfx : f v = hiso_del.toHom v := rfl
              rw [hfx, ← SimpleGraph.ConnectedComponent.map_mk hiso_del.toHom v]
              change ec ((GA.deleteEdges (S : Set (Sym2 A))).connectedComponentMk v) = ec c
              rw [hv]⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (f.apply_symm_apply w)
            right_inv := fun ⟨v, _⟩ => Subtype.ext (f.symm_apply_apply v) }
      have : (Finset.univ : Finset (GB.deleteEdges (S' : Set (Sym2 B))).ConnectedComponent).val =
          Finset.univ.val.map ec := by
        have himg : Finset.univ.image ec = Finset.univ := by
          ext d
          exact ⟨fun _ => Finset.mem_univ _,
            fun _ => Finset.mem_image.mpr ⟨ec.symm d, Finset.mem_univ _, ec.apply_symm_apply d⟩⟩
        rw [← himg, Finset.image_val_of_injOn ec.injective.injOn]
      rw [this, Multiset.map_map]
      congr 1; funext c; exact hcard_eq c
    exact ⟨S', hS', hfp'.trans hfp⟩
  exact ⟨hdir e, hdir e.symm⟩

private lemma realizesAll_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    RealizesAllPartitions G ↔ RealizesAllPartitions H := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor
  · intro h μ hμ; rw [← hc] at hμ; exact (realizes_of_iso e).mp (h μ hμ)
  · intro h μ hμ; rw [hc] at hμ; exact (realizes_of_iso e).mpr (h μ hμ)

/-! ### Path blocks helper -/

private def prefixSum (l : List ℕ) (r : ℕ) : ℕ := (l.take r).sum

private lemma prefixSum_succ (l : List ℕ) (r : ℕ) (hr : r < l.length) :
    prefixSum l (r + 1) = prefixSum l r + l.get ⟨r, hr⟩ := by
  unfold prefixSum
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.sum_append,
    List.sum_singleton, List.get_eq_getElem]

private lemma prefixSum_mono (l : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum l a ≤ prefixSum l b := by
  induction hab with
  | refl => rfl
  | @step m _ ih =>
    by_cases hm : m < l.length
    · rw [Nat.succ_eq_add_one, prefixSum_succ l m hm]; omega
    · have h1 : prefixSum l m.succ = l.sum := by
        unfold prefixSum; rw [List.take_of_length_le (by omega)]
      have h2 : prefixSum l m = l.sum := by
        unfold prefixSum; rw [List.take_of_length_le (by omega)]
      omega

private lemma prefixSum_eq_sum (l : List ℕ) : prefixSum l l.length = l.sum := by
  simp [prefixSum]

private lemma exists_unique_block (l : List ℕ) (hl : ∀ x ∈ l, 0 < x)
    (x : ℕ) (hx : x < l.sum) :
    ∃ r : Fin l.length, prefixSum l r.val ≤ x ∧ x < prefixSum l (r.val + 1) := by
  have hrec : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → ∀ (x : ℕ), x < l.sum →
      ∃ r : Fin l.length, prefixSum l r.val ≤ x ∧ x < prefixSum l (r.val + 1) := by
    intro l
    induction l with
    | nil => intro _ x hx; simp at hx
    | cons a t ih =>
      intro hpos x hx
      by_cases hxa : x < a
      · exact ⟨⟨0, by simp⟩, by simp [prefixSum], by simp [prefixSum, hxa]⟩
      · have hxt : x - a < t.sum := by simp at hx; omega
        obtain ⟨r, h1, h2⟩ := ih (fun b hb => hpos b (List.mem_cons_of_mem a hb)) (x - a) hxt
        refine ⟨⟨r.val + 1, by simp⟩, ?_, ?_⟩
        · have hp : prefixSum (a :: t) (r.val + 1) = a + prefixSum t r.val := by
            simp [prefixSum, List.take_succ_cons]
          rw [hp]; omega
        · have hp : prefixSum (a :: t) (r.val + 2) = a + prefixSum t (r.val + 1) := by
            simp [prefixSum, List.take_succ_cons]
          rw [hp]; omega
  exact hrec l hl x hx

private lemma block_unique (l : List ℕ) {r₁ r₂ : Fin l.length} {x : ℕ}
    (h1l : prefixSum l r₁.val ≤ x) (h1r : x < prefixSum l (r₁.val + 1))
    (h2l : prefixSum l r₂.val ≤ x) (h2r : x < prefixSum l (r₂.val + 1)) :
    r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · have hle := prefixSum_mono l (show r₁.val + 1 ≤ r₂.val by omega); omega
  · have hle := prefixSum_mono l (show r₂.val + 1 ≤ r₁.val by omega); omega

private lemma path_range_reachable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n)))
    (adj_ok : ∀ i : ℕ, (hi : i + 1 < n) →
      (G.deleteEdges (S : Set (Sym2 (Fin n)))).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ → True)
    (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b)
    (hstep : ∀ i : ℕ, a ≤ i → (hib : i < b) →
      (G.deleteEdges (S : Set (Sym2 (Fin n)))).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    (G.deleteEdges (S : Set (Sym2 (Fin n)))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have h1 := ih (by omega) (by omega) (fun i hia him => hstep i hia (by omega))
    have h2 := (hstep (a + m) (by omega) (by omega)).reachable
    exact SimpleGraph.Reachable.trans h1 h2

private lemma pathG_realizes_list (n : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    Realizes (pathG n) (Multiset.ofList l) := by
  classical
  have hex : ∀ v : Fin n, ∃ r : Fin l.length,
      prefixSum l r.val ≤ v.val ∧ v.val < prefixSum l (r.val + 1) :=
    fun v => exists_unique_block l hl v.val (by omega)
  let comp : Fin n → Fin l.length := fun v => (hex v).choose
  have hcomp_spec : ∀ v : Fin n,
      prefixSum l (comp v).val ≤ v.val ∧ v.val < prefixSum l ((comp v).val + 1) :=
    fun v => (hex v).choose_spec
  have hcomp_iff : ∀ (v : Fin n) (r : Fin l.length),
      comp v = r ↔ prefixSum l r.val ≤ v.val ∧ v.val < prefixSum l (r.val + 1) := by
    intro v r; constructor
    · intro h; rw [← h]; exact hcomp_spec v
    · rintro ⟨h1, h2⟩; exact block_unique l (hcomp_spec v).1 (hcomp_spec v).2 h1 h2
  let S : Finset (Sym2 (Fin n)) := (pathG n).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => comp u ≠ comp v, fun _ _ => propext ne_comm⟩ e
  have hS_sub : S ⊆ (pathG n).edgeFinset := Finset.filter_subset _ _
  have hcut : ∀ u v : Fin n, ((pathG n).deleteEdges (S : Set (Sym2 (Fin n)))).Adj u v →
      comp u = comp v := by
    intro u v hadj_del
    obtain ⟨hadj, hnotS⟩ := SimpleGraph.deleteEdges_adj.mp hadj_del
    by_contra hne
    apply hnotS
    exact Finset.mem_filter.mpr ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj, hne⟩
  have hconn : ∀ u v : Fin n, comp u = comp v →
      ((pathG n).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable u v := by
    intro u v huv
    have hstep_le : ∀ a b : Fin n, comp a = comp b → a.val ≤ b.val →
        ((pathG n).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable a b := by
      intro a b hab hle
      refine path_range_reachable (pathG n) S (fun _ _ _ => trivial) a.val b.val a.isLt b.isLt hle ?_
      intro i hai hib
      have hcomp_i : comp ⟨i, by omega⟩ = comp a := by
        rw [hcomp_iff]
        have ha := hcomp_spec a; have hb := hcomp_spec b; rw [← hab] at hb
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hcomp_i1 : comp ⟨i + 1, by omega⟩ = comp a := by
        rw [hcomp_iff]
        have ha := hcomp_spec a; have hb := hcomp_spec b; rw [← hab] at hb
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      refine SimpleGraph.deleteEdges_adj.mpr ⟨by simp [pathG, SimpleGraph.fromRel_adj], ?_⟩
      intro hmem
      have hne := (Finset.mem_filter.mp hmem).2
      exact hne (hcomp_i.trans hcomp_i1.symm)
    rcases le_total u.val v.val with h | h
    · exact hstep_le u v huv h
    · exact (hstep_le v u huv.symm h).symm
  have hcard : ∀ r : Fin l.length,
      (Finset.univ.filter fun v : Fin n => comp v = r).card = l.get r := by
    intro r
    have heq : prefixSum l (r.val + 1) = prefixSum l r.val + l.get r :=
      prefixSum_succ l r.val r.isLt
    have hle_n : prefixSum l (r.val + 1) ≤ n := by
      rw [← hsum, ← prefixSum_eq_sum l]; exact prefixSum_mono l r.isLt
    rw [← Fintype.card_subtype, ← Fintype.card_fin (l.get r)]
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v.val - prefixSum l r.val, by
          have := (hcomp_iff v r).mp hv; omega⟩
        invFun := fun j => ⟨⟨prefixSum l r.val + j.val, by have := j.isLt; omega⟩,
          (hcomp_iff _ r).mpr ⟨by dsimp only; omega, by have := j.isLt; dsimp only; omega⟩⟩
        left_inv := fun ⟨v, hv⟩ => by
          have := (hcomp_iff v r).mp hv; apply Subtype.ext; apply Fin.ext; dsimp; omega
        right_inv := fun j => by apply Fin.ext; dsimp; omega }
  have hne : ∀ r : Fin l.length, ∃ v : Fin n, comp v = r := by
    intro r
    have hpos : 0 < (Finset.univ.filter fun v : Fin n => comp v = r).card := by
      rw [hcard r]; exact hl _ (List.get_mem l r)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  refine ⟨S, hS_sub, (forestPart_eq_of_blocks (pathG n) S comp hcut hconn hne).trans ?_⟩
  simp_rw [hcard]
  rw [show Finset.univ.val = Multiset.ofList (List.finRange l.length) from rfl, Multiset.map_coe]
  congr 1; exact List.ofFn_eq_map.symm.trans (List.ofFn_get l)

private lemma pathG_realizesAll (n : ℕ) : RealizesAllPartitions (pathG n) := by
  intro μ ⟨hsum, hpos⟩
  have h := pathG_realizes_list n μ.toList (fun x hx => hpos x (by simpa using hx))
    (by simpa [Fintype.card_fin] using hsum)
  simpa using h

/-! ### Tripod combinatorics, `D_n`, `E_6`, and equal-parts obstruction -/

private lemma tripodG_adj_iff {a b : ℕ} {i j : Fin (2 + a + b)} :
    (tripodG a b).Adj i j ↔
      ((i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) ∨
       (0 < a ∧ i.val = 0 ∧ j.val = 2) ∨ (0 < a ∧ j.val = 0 ∧ i.val = 2) ∨
       (2 ≤ i.val ∧ i.val < a + 1 ∧ j.val = i.val + 1) ∨
       (2 ≤ j.val ∧ j.val < a + 1 ∧ i.val = j.val + 1) ∨
       (0 < b ∧ i.val = 0 ∧ j.val = a + 2) ∨ (0 < b ∧ j.val = 0 ∧ i.val = a + 2) ∨
       (a + 2 ≤ i.val ∧ i.val < a + b + 1 ∧ j.val = i.val + 1) ∨
       (a + 2 ≤ j.val ∧ j.val < a + b + 1 ∧ i.val = j.val + 1)) := by
  simp only [tripodG, SimpleGraph.fromRel_adj, Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with h1 | h2 | h3 | h4 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))
    · rcases h with h1 | h2 | h3 | h4 | h5
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))))))
  · intro h
    refine ⟨by omega, ?_⟩
    rcases h with h1 | h1 | h2 | h2 | h3 | h3 | h4 | h4 | h5 | h5
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

private lemma tripodG_realizes_center (a b c₁ c₂ : ℕ) (hc₁ : c₁ ≤ a) (hc₂ : c₂ ≤ b)
    (l₂ l₃ : List ℕ) (hl₂ : ∀ x ∈ l₂, 0 < x) (hs₂ : l₂.sum = a - c₁)
    (hl₃ : ∀ x ∈ l₃, 0 < x) (hs₃ : l₃.sum = b - c₂) :
    Realizes (tripodG a b)
      ((2 + c₁ + c₂) ::ₘ (Multiset.ofList l₂ + Multiset.ofList l₃)) := by
  classical
  let n := 2 + a + b
  let K := Option (Fin l₂.length ⊕ Fin l₃.length)
  have hblock₂ : ∀ v : Fin n, 2 + c₁ ≤ v.val → v.val < 2 + a →
      ∃ r : Fin l₂.length, prefixSum l₂ r.val ≤ v.val - (2 + c₁) ∧
        v.val - (2 + c₁) < prefixSum l₂ (r.val + 1) :=
    fun v h1 h2 => exists_unique_block l₂ hl₂ _ (by omega)
  have hblock₃ : ∀ v : Fin n, 2 + a + c₂ ≤ v.val →
      ∃ r : Fin l₃.length, prefixSum l₃ r.val ≤ v.val - (2 + a + c₂) ∧
        v.val - (2 + a + c₂) < prefixSum l₃ (r.val + 1) :=
    fun v h1 => exists_unique_block l₃ hl₃ _ (by omega)
  let comp : Fin n → K := fun v =>
    if h2l : 2 + c₁ ≤ v.val ∧ v.val < 2 + a then
      some (Sum.inl (hblock₂ v h2l.1 h2l.2).choose)
    else if h3l : 2 + a + c₂ ≤ v.val then
      some (Sum.inr (hblock₃ v h3l).choose)
    else none
  let kEquiv : Fin (1 + l₂.length + l₃.length) ≃ K :=
    { toFun := fun j =>
        if h0 : j.val = 0 then none
        else if h1 : j.val ≤ l₂.length then some (Sum.inl ⟨j.val - 1, by omega⟩)
        else some (Sum.inr ⟨j.val - 1 - l₂.length, by omega⟩)
      invFun := fun
        | none => ⟨0, by omega⟩
        | some (Sum.inl r) => ⟨r.val + 1, by omega⟩
        | some (Sum.inr r) => ⟨r.val + 1 + l₂.length, by omega⟩
      left_inv := fun j => by
        by_cases h0 : j.val = 0
        · simp [h0]; exact Fin.ext h0.symm
        · by_cases h1 : j.val ≤ l₂.length
          · simp only [h0, h1, dite_false, dite_true]; exact Fin.ext (by dsimp only; omega)
          · simp only [h0, h1, dite_false]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun
        | none => by simp
        | some (Sum.inl r) => by simp [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≤ l₂.length by omega]
        | some (Sum.inr r) => by
          simp [show r.val + 1 + l₂.length ≠ 0 by omega, show ¬(r.val + 1 + l₂.length ≤ l₂.length) by omega] }
  let compF : Fin n → Fin (1 + l₂.length + l₃.length) := fun v => kEquiv.symm (comp v)
  let S : Finset (Sym2 (Fin n)) := (tripodG a b).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => compF u ≠ compF v, fun _ _ => propext ne_comm⟩ e
  have hS_sub : S ⊆ (tripodG a b).edgeFinset := Finset.filter_subset _ _
  have hcut : ∀ u v : Fin n, ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Adj u v →
      compF u = compF v := by
    intro u v hadj_del
    obtain ⟨hadj, hnotS⟩ := SimpleGraph.deleteEdges_adj.mp hadj_del
    by_contra hne
    exact hnotS (Finset.mem_filter.mpr ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj, hne⟩)
  have hcomp_eq : ∀ u v : Fin n, compF u = compF v ↔ comp u = comp v := fun u v =>
    kEquiv.symm.injective.eq_iff
  have hdel_adj : ∀ u v : Fin n, (tripodG a b).Adj u v → comp u = comp v →
      ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Adj u v := by
    intro u v hadj hc
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨hadj, fun hmem => (Finset.mem_filter.mp hmem).2 ((hcomp_eq u v).mpr hc)⟩
  have hcomp_none_0 : comp ⟨0, by omega⟩ = none := by
    dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hcomp_none_1 : comp ⟨1, by omega⟩ = none := by
    dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hcomp_none_l2 : ∀ j : ℕ, (hj : j < c₁) → comp ⟨2 + j, by omega⟩ = none := by
    intro j hj; dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hcomp_none_l3 : ∀ j : ℕ, (hj : j < c₂) → comp ⟨2 + a + j, by omega⟩ = none := by
    intro j hj; dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hleg2_reach : ∀ u v : Fin n, 2 ≤ u.val → u.val ≤ v.val → v.val < 2 + a →
      (∀ t : ℕ, (h1 : u.val ≤ t) → (h2 : t ≤ v.val) → comp ⟨t, by omega⟩ = comp u) →
      ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable u v := by
    intro u v hu huv hv hall
    refine path_range_reachable (tripodG a b) S (fun _ _ _ => trivial) u.val v.val u.isLt v.isLt huv ?_
    intro i hai hib
    refine hdel_adj _ _ ?_ ((hall i hai (by omega)).trans (hall (i + 1) (by omega) (by omega)).symm)
    rw [tripodG_adj_iff]; dsimp only; omega
  have hleg3_reach : ∀ u v : Fin n, 2 + a ≤ u.val → u.val ≤ v.val → v.val < n →
      (∀ t : ℕ, (h1 : u.val ≤ t) → (h2 : t ≤ v.val) → comp ⟨t, by omega⟩ = comp u) →
      ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable u v := by
    intro u v hu huv hv hall
    refine path_range_reachable (tripodG a b) S (fun _ _ _ => trivial) u.val v.val u.isLt v.isLt huv ?_
    intro i hai hib
    refine hdel_adj _ _ ?_ ((hall i hai (by omega)).trans (hall (i + 1) (by omega) (by omega)).symm)
    rw [tripodG_adj_iff]; dsimp only; omega
  have hreach_0 : ∀ u : Fin n, comp u = none →
      ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable ⟨0, by omega⟩ u := by
    intro u hu
    by_cases h0 : u.val = 0
    · rw [show u = ⟨0, by omega⟩ from Fin.ext h0]
    · by_cases h1 : u.val = 1
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h1]
        exact (hdel_adj ⟨0, by omega⟩ ⟨1, by omega⟩
          (by rw [tripodG_adj_iff]; dsimp only; omega) (hcomp_none_0.trans hcomp_none_1.symm)).reachable
      · by_cases h2 : u.val < 2 + a
        · have hlt : u.val < 2 + c₁ := by
            by_contra hge
            have h2l : 2 + c₁ ≤ u.val ∧ u.val < 2 + a := ⟨by omega, h2⟩
            dsimp only [comp] at hu; rw [dif_pos h2l] at hu
            cases hu
          have ha_pos : 0 < a := by omega
          have hc1_pos : 0 < c₁ := by omega
          have he02 : ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Adj
              ⟨0, by omega⟩ ⟨2, by omega⟩ :=
            hdel_adj _ _ (by rw [tripodG_adj_iff]; dsimp only; omega)
              (hcomp_none_0.trans (hcomp_none_l2 0 hc1_pos).symm)
          refine he02.reachable.trans (hleg2_reach ⟨2, by omega⟩ u le_rfl (by dsimp only; omega) h2 ?_)
          intro t h2t htu
          dsimp only at h2t
          have ht_le : t < 2 + c₁ := by omega
          have hcomp_t : comp ⟨t, by omega⟩ = none := by
            have := hcomp_none_l2 (t - 2) (by omega)
            rwa [show (⟨2 + (t - 2), by omega⟩ : Fin n) = ⟨t, by omega⟩ from Fin.ext (by dsimp only; omega)] at this
          exact hcomp_t.trans (hcomp_none_l2 0 hc1_pos).symm
        · have hlt : u.val < 2 + a + c₂ := by
            by_contra hge
            have hnot2 : ¬(2 + c₁ ≤ u.val ∧ u.val < 2 + a) := by omega
            have h3l : 2 + a + c₂ ≤ u.val := by omega
            dsimp only [comp] at hu; rw [dif_neg hnot2, dif_pos h3l] at hu
            cases hu
          have hb_pos : 0 < b := by omega
          have hc2_pos : 0 < c₂ := by omega
          have he03 : ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Adj
              ⟨0, by omega⟩ ⟨2 + a, by omega⟩ :=
            hdel_adj _ _ (by rw [tripodG_adj_iff]; dsimp only; omega)
              (hcomp_none_0.trans (hcomp_none_l3 0 hc2_pos).symm)
          refine he03.reachable.trans (hleg3_reach ⟨2 + a, by omega⟩ u le_rfl (by dsimp only; omega) u.isLt ?_)
          intro t h3t htu
          dsimp only at h3t
          have ht_le : t < 2 + a + c₂ := by omega
          have hcomp_t : comp ⟨t, by omega⟩ = none := by
            have := hcomp_none_l3 (t - (2 + a)) (by omega)
            rwa [show (⟨2 + a + (t - (2 + a)), by omega⟩ : Fin n) = ⟨t, by omega⟩ from Fin.ext (by dsimp only; omega)] at this
          exact hcomp_t.trans (hcomp_none_l3 0 hc2_pos).symm
  have hcomp_inl_iff : ∀ (u : Fin n) (r : Fin l₂.length),
      comp u = some (Sum.inl r) ↔
        2 + c₁ ≤ u.val ∧ u.val < 2 + a ∧
        prefixSum l₂ r.val ≤ u.val - (2 + c₁) ∧ u.val - (2 + c₁) < prefixSum l₂ (r.val + 1) := by
    intro u r; constructor
    · intro h
      by_cases h2l : 2 + c₁ ≤ u.val ∧ u.val < 2 + a
      · dsimp only [comp] at h; rw [dif_pos h2l] at h
        have hr : (hblock₂ u h2l.1 h2l.2).choose = r := Sum.inl.inj (Option.some.inj h)
        refine ⟨h2l.1, h2l.2, ?_⟩
        rw [← hr]; exact (hblock₂ u h2l.1 h2l.2).choose_spec
      · dsimp only [comp] at h; rw [dif_neg h2l] at h
        by_cases h3l : 2 + a + c₂ ≤ u.val
        · rw [dif_pos h3l] at h; cases h
        · rw [dif_neg h3l] at h; cases h
    · rintro ⟨h1, h2, h3, h4⟩
      have h2l : 2 + c₁ ≤ u.val ∧ u.val < 2 + a := ⟨h1, h2⟩
      dsimp only [comp]; rw [dif_pos h2l]
      exact congrArg (fun x => some (Sum.inl x))
        (block_unique l₂ (hblock₂ u h1 h2).choose_spec.1 (hblock₂ u h1 h2).choose_spec.2 h3 h4)
  have hcomp_inr_iff : ∀ (u : Fin n) (r : Fin l₃.length),
      comp u = some (Sum.inr r) ↔
        2 + a + c₂ ≤ u.val ∧
        prefixSum l₃ r.val ≤ u.val - (2 + a + c₂) ∧ u.val - (2 + a + c₂) < prefixSum l₃ (r.val + 1) := by
    intro u r; constructor
    · intro h
      by_cases h2l : 2 + c₁ ≤ u.val ∧ u.val < 2 + a
      · dsimp only [comp] at h; rw [dif_pos h2l] at h; cases h
      · dsimp only [comp] at h; rw [dif_neg h2l] at h
        by_cases h3l : 2 + a + c₂ ≤ u.val
        · rw [dif_pos h3l] at h
          have hr : (hblock₃ u h3l).choose = r := Sum.inr.inj (Option.some.inj h)
          refine ⟨h3l, ?_⟩
          rw [← hr]; exact (hblock₃ u h3l).choose_spec
        · rw [dif_neg h3l] at h; cases h
    · rintro ⟨h1, h2, h3⟩
      have hnot2 : ¬(2 + c₁ ≤ u.val ∧ u.val < 2 + a) := by omega
      dsimp only [comp]; rw [dif_neg hnot2, dif_pos h1]
      exact congrArg (fun x => some (Sum.inr x))
        (block_unique l₃ (hblock₃ u h1).choose_spec.1 (hblock₃ u h1).choose_spec.2 h2 h3)
  have hconn : ∀ u v : Fin n, compF u = compF v →
      ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable u v := by
    intro u v huv
    have hc : comp u = comp v := (hcomp_eq u v).mp huv
    cases hcu : comp u with
    | none => exact (hreach_0 u hcu).symm.trans (hreach_0 v (hc.symm.trans hcu))
    | some s =>
      cases s with
      | inl r =>
        have hu := (hcomp_inl_iff u r).mp hcu
        have hv := (hcomp_inl_iff v r).mp (hc.symm.trans hcu)
        have hstep : ∀ x y : Fin n,
            (2 + c₁ ≤ x.val ∧ x.val < 2 + a ∧ prefixSum l₂ r.val ≤ x.val - (2 + c₁) ∧ x.val - (2 + c₁) < prefixSum l₂ (r.val + 1)) →
            (2 + c₁ ≤ y.val ∧ y.val < 2 + a ∧ prefixSum l₂ r.val ≤ y.val - (2 + c₁) ∧ y.val - (2 + c₁) < prefixSum l₂ (r.val + 1)) →
            x.val ≤ y.val →
            ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable x y := by
          intro x y hx hy hxy
          refine hleg2_reach x y (by omega) hxy hy.2.1 ?_
          intro t hxt hty
          rw [(hcomp_inl_iff ⟨t, by omega⟩ r).mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
            (hcomp_inl_iff x r).mpr hx]
        rcases le_total u.val v.val with h | h
        · exact hstep u v hu hv h
        · exact (hstep v u hv hu h).symm
      | inr r =>
        have hu := (hcomp_inr_iff u r).mp hcu
        have hv := (hcomp_inr_iff v r).mp (hc.symm.trans hcu)
        have hstep : ∀ x y : Fin n,
            (2 + a + c₂ ≤ x.val ∧ prefixSum l₃ r.val ≤ x.val - (2 + a + c₂) ∧ x.val - (2 + a + c₂) < prefixSum l₃ (r.val + 1)) →
            (2 + a + c₂ ≤ y.val ∧ prefixSum l₃ r.val ≤ y.val - (2 + a + c₂) ∧ y.val - (2 + a + c₂) < prefixSum l₃ (r.val + 1)) →
            x.val ≤ y.val →
            ((tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))).Reachable x y := by
          intro x y hx hy hxy
          refine hleg3_reach x y (by omega) hxy y.isLt ?_
          intro t hxt hty
          rw [(hcomp_inr_iff ⟨t, by omega⟩ r).mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
            (hcomp_inr_iff x r).mpr hx]
        rcases le_total u.val v.val with h | h
        · exact hstep u v hu hv h
        · exact (hstep v u hv hu h).symm
  have hcard_none : (Finset.univ.filter fun v : Fin n => comp v = none).card = 2 + c₁ + c₂ := by
    rw [← Fintype.card_subtype, ← Fintype.card_fin (2 + c₁ + c₂)]
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ =>
          if h2 : v.val < 2 + c₁ then ⟨v.val, by omega⟩
          else ⟨v.val - (a - c₁), by
            have h3 : v.val < 2 + a + c₂ := by
              by_contra hge
              have hnot2 : ¬(2 + c₁ ≤ v.val ∧ v.val < 2 + a) := by omega
              simp [comp, hnot2, show 2 + a + c₂ ≤ v.val by omega] at hv
            have hge2a : 2 + a ≤ v.val := by
              by_contra hlt
              simp [comp, show 2 + c₁ ≤ v.val ∧ v.val < 2 + a from ⟨by omega, by omega⟩] at hv
            omega⟩
        invFun := fun j =>
          if h2 : j.val < 2 + c₁ then ⟨⟨j.val, by omega⟩, by dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]⟩
          else ⟨⟨j.val + (a - c₁), by omega⟩, by dsimp only [comp]; rw [dif_neg (by omega), dif_neg (by omega)]⟩
        left_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext; apply Fin.ext
          by_cases h2 : v.val < 2 + c₁
          · simp [h2]
          · have hge2a : 2 + a ≤ v.val := by
              by_contra hlt
              simp [comp, show 2 + c₁ ≤ v.val ∧ v.val < 2 + a from ⟨by omega, by omega⟩] at hv
            simp [h2, show ¬(v.val - (a - c₁) < 2 + c₁) by omega]; omega
        right_inv := fun j => by
          apply Fin.ext
          by_cases h2 : j.val < 2 + c₁
          · simp [h2]
          · simp [h2, show ¬(j.val + (a - c₁) < 2 + c₁) by omega] }
  have hcard_inl : ∀ r : Fin l₂.length,
      (Finset.univ.filter fun v : Fin n => comp v = some (Sum.inl r)).card = l₂.get r := by
    intro r
    have hsucc : prefixSum l₂ (r.val + 1) = prefixSum l₂ r.val + l₂.get r := by
      simpa [Fin.eta] using prefixSum_succ l₂ r.val r.isLt
    have hle : prefixSum l₂ (r.val + 1) ≤ a - c₁ := by
      rw [← hs₂, ← prefixSum_eq_sum l₂]; exact prefixSum_mono l₂ r.isLt
    rw [← Fintype.card_subtype, ← Fintype.card_fin (l₂.get r)]
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v.val - (2 + c₁) - prefixSum l₂ r.val, by
          obtain ⟨hv1, hv2, hv3, hv4⟩ := (hcomp_inl_iff v r).mp hv
          omega⟩
        invFun := fun j => ⟨⟨2 + c₁ + prefixSum l₂ r.val + j.val, by have := j.isLt; omega⟩,
          (hcomp_inl_iff _ r).mpr ⟨by dsimp only; omega, by have := j.isLt; dsimp only; omega, by dsimp only; omega, by have := j.isLt; dsimp only; omega⟩⟩
        left_inv := fun ⟨v, hv⟩ => by
          have := (hcomp_inl_iff v r).mp hv; apply Subtype.ext; apply Fin.ext; dsimp; omega
        right_inv := fun j => by apply Fin.ext; dsimp; omega }
  have hcard_inr : ∀ r : Fin l₃.length,
      (Finset.univ.filter fun v : Fin n => comp v = some (Sum.inr r)).card = l₃.get r := by
    intro r
    have hsucc : prefixSum l₃ (r.val + 1) = prefixSum l₃ r.val + l₃.get r := by
      simpa [Fin.eta] using prefixSum_succ l₃ r.val r.isLt
    have hle : prefixSum l₃ (r.val + 1) ≤ b - c₂ := by
      rw [← hs₃, ← prefixSum_eq_sum l₃]; exact prefixSum_mono l₃ r.isLt
    rw [← Fintype.card_subtype, ← Fintype.card_fin (l₃.get r)]
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v.val - (2 + a + c₂) - prefixSum l₃ r.val, by
          obtain ⟨hv1, hv2, hv3⟩ := (hcomp_inr_iff v r).mp hv
          omega⟩
        invFun := fun j => ⟨⟨2 + a + c₂ + prefixSum l₃ r.val + j.val, by have := j.isLt; omega⟩,
          (hcomp_inr_iff _ r).mpr ⟨by dsimp only; omega, by dsimp only; omega, by have := j.isLt; dsimp only; omega⟩⟩
        left_inv := fun ⟨v, hv⟩ => by
          have := (hcomp_inr_iff v r).mp hv; apply Subtype.ext; apply Fin.ext; dsimp; omega
        right_inv := fun j => by apply Fin.ext; dsimp; omega }
  have hne : ∀ j : Fin (1 + l₂.length + l₃.length), ∃ v : Fin n, compF v = j := by
    intro j
    have hpos : 0 < (Finset.univ.filter fun v : Fin n => comp v = kEquiv j).card := by
      cases hk : kEquiv j with
      | none => rw [hcard_none]; omega
      | some s =>
        cases s with
        | inl r => rw [hcard_inl r]; exact hl₂ _ (List.get_mem l₂ r)
        | inr r => rw [hcard_inr r]; exact hl₃ _ (List.get_mem l₃ r)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    refine ⟨v, ?_⟩
    show kEquiv.symm (comp v) = j
    rw [(Finset.mem_filter.mp hv).2, kEquiv.symm_apply_apply]
  refine ⟨S, hS_sub, (forestPart_eq_of_blocks (tripodG a b) S compF hcut hconn hne).trans ?_⟩
  have hfilt : ∀ j : Fin (1 + l₂.length + l₃.length),
      (Finset.univ.filter fun v : Fin n => compF v = j).card =
      (Finset.univ.filter fun v : Fin n => comp v = kEquiv j).card := fun j => by
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, compF]
    exact ⟨fun h => by rw [← h, kEquiv.apply_symm_apply], fun h => by rw [h, kEquiv.symm_apply_apply]⟩
  have hmap_filt : Finset.univ.val.map (fun j => (Finset.univ.filter fun v : Fin n => compF v = j).card) =
      Finset.univ.val.map (fun j => (Finset.univ.filter fun v : Fin n => comp v = kEquiv j).card) :=
    Multiset.map_congr rfl fun j _ => hfilt j
  rw [hmap_filt]
  have heq_univ : (Finset.univ.val.map kEquiv) = (Finset.univ : Finset K).val := by
    have himg : Finset.univ.image kEquiv = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨kEquiv.symm x, kEquiv.apply_symm_apply x⟩
    rw [← himg, Finset.image_val_of_injOn kEquiv.injective.injOn]
  let sz : K → ℕ := fun x => (Finset.univ.filter fun v : Fin n => comp v = x).card
  change (Finset.univ.val.map (fun j => sz (kEquiv j))) = _
  rw [show (Finset.univ.val.map fun j => sz (kEquiv j)) = (Finset.univ.val.map kEquiv).map sz by
    rw [Multiset.map_map]; rfl, heq_univ]
  have hK_univ : (Finset.univ : Finset K).val =
      none ::ₘ (Finset.univ.val.map (fun r : Fin l₂.length => some (Sum.inl r)) +
        Finset.univ.val.map (fun r : Fin l₃.length => some (Sum.inr r))) := by
    have hnd_r : (none ::ₘ (Finset.univ.val.map (fun r : Fin l₂.length => (some (Sum.inl r) : K)) +
        Finset.univ.val.map (fun r : Fin l₃.length => (some (Sum.inr r) : K)))).Nodup := by
      refine Multiset.nodup_cons.mpr ⟨by simp, Multiset.nodup_add.mpr ⟨?_, ?_, ?_⟩⟩
      · exact (Finset.nodup _).map fun _ _ h => by simpa using h
      · exact (Finset.nodup _).map fun _ _ h => by simpa using h
      · rw [Multiset.disjoint_left]
        intro x h1 h2
        obtain ⟨r1, _, rfl⟩ := Multiset.mem_map.mp h1
        obtain ⟨r2, _, h2'⟩ := Multiset.mem_map.mp h2
        cases h2'
    refine (Multiset.Nodup.ext (Finset.nodup _) hnd_r).mpr fun x => ?_
    cases x with
    | none => simp
    | some s => cases s <;> simp
  rw [hK_univ, Multiset.map_cons, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  change sz none ::ₘ _ = _
  rw [show sz none = 2 + c₁ + c₂ from hcard_none]
  congr 1
  congr 1
  · change Finset.univ.val.map (fun r : Fin l₂.length => sz (some (Sum.inl r))) = _
    simp_rw [show ∀ r : Fin l₂.length, sz (some (Sum.inl r)) = l₂.get r from hcard_inl]
    rw [show Finset.univ.val = Multiset.ofList (List.finRange l₂.length) from rfl, Multiset.map_coe]
    congr 1; exact List.ofFn_eq_map.symm.trans (List.ofFn_get l₂)
  · change Finset.univ.val.map (fun r : Fin l₃.length => sz (some (Sum.inr r))) = _
    simp_rw [show ∀ r : Fin l₃.length, sz (some (Sum.inr r)) = l₃.get r from hcard_inr]
    rw [show Finset.univ.val = Multiset.ofList (List.finRange l₃.length) from rfl, Multiset.map_coe]
    congr 1; exact List.ofFn_eq_map.symm.trans (List.ofFn_get l₃)

private lemma tripodG_equal_parts_iff (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 2 ≤ d) (hdvd : d ∣ (2 + a + b)) :
    Realizes (tripodG a b) (Multiset.replicate ((2 + a + b) / d) d) ↔
      a % d + b % d = d - 2 := by
  classical
  let n := 2 + a + b
  constructor
  · rintro ⟨S, hS, hfp⟩
    let H := (tripodG a b).deleteEdges (S : Set (Sym2 (Fin n)))
    have hcard_all : ∀ c : H.ConnectedComponent, Fintype.card {v : Fin n // v ∈ c.supp} = d := by
      intro c
      have hmem : Fintype.card {v : Fin n // v ∈ c.supp} ∈ forestPart (tripodG a b) S :=
        mem_forestPart_of_cc (tripodG a b) S c
      rw [hfp] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    let C0 : H.ConnectedComponent := H.connectedComponentMk ⟨0, by omega⟩
    have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ C0.supp := rfl
    have h1_mem : (⟨1, by omega⟩ : Fin n) ∈ C0.supp := by
      by_contra hnot
      let C1 : H.ConnectedComponent := H.connectedComponentMk ⟨1, by omega⟩
      have hsub : ∀ v : Fin n, v ∈ C1.supp → v = ⟨1, by omega⟩ := by
        intro v hv
        have hr : H.Reachable ⟨1, by omega⟩ v := SimpleGraph.ConnectedComponent.eq.mp hv.symm
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | @cons _ w _ h1w _ =>
          have h1wG : (tripodG a b).Adj ⟨1, by omega⟩ w := (SimpleGraph.deleteEdges_adj.mp h1w).1
          have hw0 : w = ⟨0, by omega⟩ := by
            rw [tripodG_adj_iff] at h1wG; exact Fin.ext (by dsimp only at h1wG ⊢; omega)
          rw [hw0] at h1w
          exfalso; apply hnot
          exact SimpleGraph.ConnectedComponent.eq.mpr h1w.reachable
      have hle1 : Fintype.card {v : Fin n // v ∈ C1.supp} ≤ 1 := by
        haveI : Subsingleton {v : Fin n // v ∈ C1.supp} :=
          ⟨fun x y => Subtype.ext ((hsub x.1 x.2).trans (hsub y.1 y.2).symm)⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      linarith [hcard_all C1]
    -- Leg-2 prefix property: if 2 + j ∈ C0.supp and j > 0 then 2 + j - 1 ∈ C0.supp
    have hleg2_down : ∀ j : ℕ, (hj : j + 1 < a) →
        (⟨2 + j + 1, by omega⟩ : Fin n) ∈ C0.supp → (⟨2 + j, by omega⟩ : Fin n) ∈ C0.supp := by
      intro j hj hmem
      have hr : H.Reachable ⟨0, by omega⟩ ⟨2 + j + 1, by omega⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp hmem.symm
      obtain ⟨p⟩ := hr
      have hpass : ∀ {x y : Fin n} (q : H.Walk x y),
          ¬(2 + j + 1 ≤ x.val ∧ x.val < 2 + a) → 2 + j + 1 ≤ y.val → y.val < 2 + a →
          H.Reachable x ⟨2 + j, by omega⟩ := by
        intro x y q
        induction q with
        | nil => intro h1 h2 h3; exact absurd ⟨h2, h3⟩ h1
        | @cons u w z huw rest ih =>
          intro hu hy hya
          by_cases hw_in : 2 + j + 1 ≤ w.val ∧ w.val < 2 + a
          · have huwG : (tripodG a b).Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
            have hu_eq : u = ⟨2 + j, by omega⟩ := by
              rw [tripodG_adj_iff] at huwG; exact Fin.ext (by dsimp only; omega)
            rw [hu_eq]
          · exact huw.reachable.trans (ih hw_in hy hya)
      exact SimpleGraph.ConnectedComponent.eq.mpr (hpass p (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).symm
    have hleg3_down : ∀ j : ℕ, (hj : j + 1 < b) →
        (⟨2 + a + j + 1, by omega⟩ : Fin n) ∈ C0.supp → (⟨2 + a + j, by omega⟩ : Fin n) ∈ C0.supp := by
      intro j hj hmem
      have hr : H.Reachable ⟨0, by omega⟩ ⟨2 + a + j + 1, by omega⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp hmem.symm
      obtain ⟨p⟩ := hr
      have hpass : ∀ {x y : Fin n} (q : H.Walk x y),
          x.val < 2 + a + j + 1 → 2 + a + j + 1 ≤ y.val →
          H.Reachable x ⟨2 + a + j, by omega⟩ := by
        intro x y q
        induction q with
        | nil => intro h1 h2; omega
        | @cons u w z huw rest ih =>
          intro hu hy
          have huwG : (tripodG a b).Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
          have hw_le : w.val ≤ 2 + a + j + 1 := by
            rw [tripodG_adj_iff] at huwG; omega
          by_cases hw_lt : w.val < 2 + a + j + 1
          · exact huw.reachable.trans (ih hw_lt hy)
          · have hw_eq : w.val = 2 + a + j + 1 := by omega
            have hu_eq : u = ⟨2 + a + j, by omega⟩ := by
              rw [tripodG_adj_iff] at huwG; exact Fin.ext (by dsimp only; omega)
            rw [hu_eq]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hpass p (by dsimp only; omega) (by dsimp only; omega)).symm
    let S2 : Finset (Fin a) := Finset.univ.filter fun j => (⟨2 + j.val, by omega⟩ : Fin n) ∈ C0.supp
    let S3 : Finset (Fin b) := Finset.univ.filter fun j => (⟨2 + a + j.val, by omega⟩ : Fin n) ∈ C0.supp
    let c₁ := S2.card
    let c₂ := S3.card
    have hc₁_le : c₁ ≤ a := S2.card_le_univ.trans (by simp)
    have hc₂_le : c₂ ≤ b := S3.card_le_univ.trans (by simp)
    have hS2_prefix : ∀ j : Fin a, j ∈ S2 ↔ j.val < c₁ := by
      have hdown : ∀ x y : Fin a, x ≤ y → y ∈ S2 → x ∈ S2 := by
        intro x y hxy hy
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show x.val ≤ y.val from hxy)
        induction t generalizing y with
        | zero =>
          have : x = y := Fin.ext (by omega)
          rwa [this]
        | succ m ih =>
          have hy' : (⟨2 + (x.val + m), by omega⟩ : Fin n) ∈ C0.supp :=
            hleg2_down (x.val + m) (by omega) (by
              have hy2 := (Finset.mem_filter.mp hy).2
              rwa [show (⟨2 + (x.val + m) + 1, by omega⟩ : Fin n) = ⟨2 + y.val, by omega⟩ from Fin.ext (by dsimp only; omega)])
          exact ih ⟨x.val + m, by omega⟩ (Fin.le_def.mpr (by dsimp only; omega)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩) rfl
      intro j; constructor
      · intro hj
        have hsub : Finset.univ.filter (fun x : Fin a => x.val ≤ j.val) ⊆ S2 :=
          fun x hx => hdown x j (by exact (Finset.mem_filter.mp hx).2) hj
        have hc := Finset.card_le_card hsub
        have hl : (Finset.univ.filter (fun x : Fin a => x.val ≤ j.val)).card = j.val + 1 := by
          rw [← Fintype.card_subtype, ← Fintype.card_fin (j.val + 1)]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x.val, by omega⟩
              invFun := fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by change k.val ≤ j.val; have := k.isLt; omega⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
      · intro hlt
        by_contra hnot
        have hsub : S2 ⊆ Finset.univ.filter (fun x : Fin a => x.val < j.val) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          exact hnot (hdown j x (by omega) hx)
        have hc := Finset.card_le_card hsub
        have hl : (Finset.univ.filter (fun x : Fin a => x.val < j.val)).card = j.val := by
          rw [← Fintype.card_subtype, ← Fintype.card_fin j.val]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x.val, by rwa [Fintype.card_fin] at hx⟩
              invFun := fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by rw [Fintype.card_fin]; exact k.isLt⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
    have hS3_prefix : ∀ j : Fin b, j ∈ S3 ↔ j.val < c₂ := by
      have hdown : ∀ x y : Fin b, x ≤ y → y ∈ S3 → x ∈ S3 := by
        intro x y hxy hy
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show x.val ≤ y.val from hxy)
        induction t generalizing y with
        | zero =>
          have : x = y := Fin.ext (by omega)
          rwa [this]
        | succ m ih =>
          have hy' : (⟨2 + a + (x.val + m), by omega⟩ : Fin n) ∈ C0.supp :=
            hleg3_down (x.val + m) (by omega) (by
              have hy2 := (Finset.mem_filter.mp hy).2
              rwa [show (⟨2 + a + (x.val + m) + 1, by omega⟩ : Fin n) = ⟨2 + a + y.val, by omega⟩ from Fin.ext (by dsimp only; omega)])
          exact ih ⟨x.val + m, by omega⟩ (Fin.le_def.mpr (by dsimp only; omega)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩) rfl
      intro j; constructor
      · intro hj
        have hsub : Finset.univ.filter (fun x : Fin b => x.val ≤ j.val) ⊆ S3 :=
          fun x hx => hdown x j (by exact (Finset.mem_filter.mp hx).2) hj
        have hc := Finset.card_le_card hsub
        have hl : (Finset.univ.filter (fun x : Fin b => x.val ≤ j.val)).card = j.val + 1 := by
          rw [← Fintype.card_subtype, ← Fintype.card_fin (j.val + 1)]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x.val, by omega⟩
              invFun := fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by change k.val ≤ j.val; have := k.isLt; omega⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
      · intro hlt
        by_contra hnot
        have hsub : S3 ⊆ Finset.univ.filter (fun x : Fin b => x.val < j.val) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          exact hnot (hdown j x (by omega) hx)
        have hc := Finset.card_le_card hsub
        have hl : (Finset.univ.filter (fun x : Fin b => x.val < j.val)).card = j.val := by
          rw [← Fintype.card_subtype, ← Fintype.card_fin j.val]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x.val, by rwa [Fintype.card_fin] at hx⟩
              invFun := fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by rw [Fintype.card_fin]; exact k.isLt⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
    -- Compute |C0.supp| = 2 + c1 + c2 = d
    have hc0_eq : 2 + c₁ + c₂ = d := by
      have hcard0 := hcard_all C0
      have heq_card : Fintype.card {v : Fin n // v ∈ C0.supp} = 2 + c₁ + c₂ := by
        let T : Finset (Fin n) := Finset.univ.filter fun v => v ∈ C0.supp
        have hT_eq : T.card = Fintype.card {v : Fin n // v ∈ C0.supp} := (Fintype.card_subtype _).symm
        rw [← hT_eq]
        have hdisj1 : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))
            (S2.image fun j : Fin a => (⟨2 + j.val, by omega⟩ : Fin n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
          simp [Fin.ext_iff] at hx1; omega
        have hdisj2 : Disjoint (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ∪
            (S2.image fun j : Fin a => (⟨2 + j.val, by omega⟩ : Fin n)))
            (S3.image fun j : Fin b => (⟨2 + a + j.val, by omega⟩ : Fin n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1
          rcases hx1 with (h | h) | ⟨k, _, hk⟩
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val hk; dsimp at this; omega
        have hT_decomp : T = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ∪
            (S2.image fun j : Fin a => (⟨2 + j.val, by omega⟩ : Fin n)) ∪
            (S3.image fun j : Fin b => (⟨2 + a + j.val, by omega⟩ : Fin n)) := by
          ext v; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
          constructor
          · intro hv
            by_cases h0 : v.val = 0
            · exact Or.inl (Or.inl (Or.inl (Fin.ext h0)))
            · by_cases h1 : v.val = 1
              · exact Or.inl (Or.inl (Or.inr (Fin.ext h1)))
              · by_cases h2 : v.val < 2 + a
                · left; right
                  refine ⟨⟨v.val - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                    Fin.ext (by dsimp only; omega)⟩
                  rwa [show (⟨2 + (v.val - 2), by omega⟩ : Fin n) = v from Fin.ext (by dsimp only; omega)]
                · right
                  refine ⟨⟨v.val - (2 + a), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                    Fin.ext (by dsimp only; omega)⟩
                  rwa [show (⟨2 + a + (v.val - (2 + a)), by omega⟩ : Fin n) = v from Fin.ext (by dsimp only; omega)]
          · rintro (((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
            · exact h0_mem
            · exact h1_mem
            · exact (Finset.mem_filter.mp hj).2
            · exact (Finset.mem_filter.mp hj).2
        rw [hT_decomp, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      omega
    -- Leg-2 tail vertices cannot reach leg-3 tail vertices without passing through 0 ∈ C0
    have hsep : ∀ u v : Fin n, 2 + c₁ ≤ u.val → u.val < 2 + a → 2 + a + c₂ ≤ v.val →
        ¬ H.Reachable u v := by
      intro u v hu1 hu2 hv hr
      obtain ⟨p⟩ := hr
      have hpass0 : ∀ {x y : Fin n} (q : H.Walk x y), x.val < 2 + a → 2 + a ≤ y.val →
          H.Reachable x ⟨0, by omega⟩ := by
        intro x y q
        induction q with
        | nil => intro h1 h2; omega
        | @cons s t z hst _ ih =>
          intro hs hz
          have hstG : (tripodG a b).Adj s t := (SimpleGraph.deleteEdges_adj.mp hst).1
          by_cases ht : t.val < 2 + a
          · exact hst.reachable.trans (ih ht hz)
          · have hs0 : s = ⟨0, by omega⟩ := by
              rw [tripodG_adj_iff] at hstG; exact Fin.ext (by dsimp only; omega)
            rw [hs0]
      have hr0 := hpass0 p hu2 (by omega)
      have hu_in : u ∈ C0.supp := SimpleGraph.ConnectedComponent.eq.mpr hr0
      have hmem2 : (⟨u.val - 2, by omega⟩ : Fin a) ∈ S2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [show (⟨2 + (u.val - 2), by omega⟩ : Fin n) = u from Fin.ext (by dsimp only; omega)]⟩
      have hlt2 := (hS2_prefix _).mp hmem2
      dsimp only at hlt2; omega
    -- Count leg-2 tail = sum of sizes of components meeting leg-2 tail, hence d ∣ (a - c₁)
    let tail2 : Finset (Fin n) := Finset.univ.filter fun v => 2 + c₁ ≤ v.val ∧ v.val < 2 + a
    let comp2 : Finset H.ConnectedComponent := tail2.image H.connectedComponentMk
    have htail2_eq : tail2 = comp2.biUnion fun c => Finset.univ.filter fun v => v ∈ c.supp := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, comp2,
        Finset.mem_image]
      constructor
      · intro hv; exact ⟨H.connectedComponentMk v, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        have hr : H.Reachable u v := SimpleGraph.ConnectedComponent.eq.mp hv.symm
        have hu_range := (Finset.mem_filter.mp hu).2
        have hv_not0 : v ∉ C0.supp := by
          intro hv0
          have hu0 : u ∈ C0.supp := SimpleGraph.ConnectedComponent.eq.mpr (hr.trans (SimpleGraph.ConnectedComponent.eq.mp hv0))
          have hmem2 : (⟨u.val - 2, by omega⟩ : Fin a) ∈ S2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rwa [show (⟨2 + (u.val - 2), by omega⟩ : Fin n) = u from Fin.ext (by dsimp only; omega)]⟩
          have hlt2 := (hS2_prefix _).mp hmem2; dsimp only at hlt2; omega
        have hv_not1 : v.val ≠ 1 := by
          intro h1; exact hv_not0 (by rw [show v = ⟨1, by omega⟩ from Fin.ext h1]; exact h1_mem)
        have hv_not0' : v.val ≠ 0 := by
          intro h0; exact hv_not0 (by rw [show v = ⟨0, by omega⟩ from Fin.ext h0]; exact h0_mem)
        have hv_not3 : ¬(2 + a + c₂ ≤ v.val) := fun h3 => hsep u v hu_range.1 hu_range.2 h3 hr
        have hv_not3_low : ¬(2 + a ≤ v.val ∧ v.val < 2 + a + c₂) := by
          rintro ⟨h1, h2⟩
          have hm3 : (⟨v.val - (2 + a), by omega⟩ : Fin b) ∈ S3 := (hS3_prefix _).mpr (by dsimp only; omega)
          have h3in := (Finset.mem_filter.mp hm3).2
          rw [show (⟨2 + a + (v.val - (2 + a)), by omega⟩ : Fin n) = v from Fin.ext (by dsimp only; omega)] at h3in
          exact hv_not0 h3in
        have hv_not2_low : ¬(2 ≤ v.val ∧ v.val < 2 + c₁) := by
          rintro ⟨h1, h2⟩
          have hm2 : (⟨v.val - 2, by omega⟩ : Fin a) ∈ S2 := (hS2_prefix _).mpr (by dsimp only; omega)
          have h2in := (Finset.mem_filter.mp hm2).2
          rw [show (⟨2 + (v.val - 2), by omega⟩ : Fin n) = v from Fin.ext (by dsimp only; omega)] at h2in
          exact hv_not0 h2in
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hdisj_c : ∀ c₁ ∈ comp2, ∀ c₂ ∈ comp2, c₁ ≠ c₂ →
        Disjoint (Finset.univ.filter fun v : Fin n => v ∈ c₁.supp)
          (Finset.univ.filter fun v : Fin n => v ∈ c₂.supp) := by
      intro c₁ _ c₂ _ hne
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have ht2_card : tail2.card = a - c₁ := by
      rw [← Fintype.card_subtype, ← Fintype.card_fin (a - c₁)]
      exact Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨v.val - (2 + c₁), by omega⟩
          invFun := fun j => ⟨⟨2 + c₁ + j.val, by have := j.isLt; omega⟩, ⟨by dsimp only; omega, by have := j.isLt; dsimp only; omega⟩⟩
          left_inv := fun ⟨v, hv⟩ => by apply Subtype.ext; apply Fin.ext; dsimp only; omega
          right_inv := fun j => by apply Fin.ext; dsimp only; omega }
    have hdvd_a : d ∣ (a - c₁) := by
      rw [← ht2_card, htail2_eq, Finset.card_biUnion hdisj_c]
      have : ∀ c ∈ comp2, (Finset.univ.filter fun v : Fin n => v ∈ c.supp).card = d :=
        fun c _ => by rw [← Fintype.card_subtype]; exact hcard_all c
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      exact ⟨comp2.card, mul_comm _ _⟩
    have hmod_a : c₁ = a % d := by
      obtain ⟨q, hq⟩ := hdvd_a
      have ha_eq : a = d * q + c₁ := by omega
      rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod_b : c₂ = b % d := by
      have htot : d ∣ (a - c₁) + (b - c₂) := by
        have heq : (a - c₁) + (b - c₂) = n - d := by omega
        rw [heq]; exact Nat.dvd_sub hdvd (dvd_refl d)
      have hdvd_b : d ∣ (b - c₂) := (Nat.dvd_add_right hdvd_a).mp htot
      obtain ⟨q, hq⟩ := hdvd_b
      have hb_eq : b = d * q + c₂ := by omega
      rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hmod
    have hc₁ : a % d ≤ a := Nat.mod_le a d
    have hc₂ : b % d ≤ b := Nat.mod_le b d
    have hda : d ∣ a - a % d := ⟨a / d, by have := Nat.div_add_mod a d; omega⟩
    have hdb : d ∣ b - b % d := ⟨b / d, by have := Nat.div_add_mod b d; omega⟩
    let l₂ := List.replicate (a / d) d
    let l₃ := List.replicate (b / d) d
    have hres := tripodG_realizes_center a b (a % d) (b % d) hc₁ hc₂ l₂ l₃
      (fun x hx => by simp [l₂] at hx; omega)
      (by simp only [l₂, List.sum_replicate, smul_eq_mul]; have h := Nat.div_add_mod a d; rw [mul_comm] at h; omega)
      (fun x hx => by simp [l₃] at hx; omega)
      (by simp only [l₃, List.sum_replicate, smul_eq_mul]; have h := Nat.div_add_mod b d; rw [mul_comm] at h; omega)
    have hhead : 2 + a % d + b % d = d := by omega
    have hlen : 1 + a / d + b / d = n / d := by
      have ha' := Nat.div_add_mod a d
      have hb' := Nat.div_add_mod b d
      have hsum : d * (1 + a / d + b / d) = n := by
        rw [show d * (1 + a / d + b / d) = d + d * (a / d) + d * (b / d) by ring]; omega
      rw [← hsum, Nat.mul_div_right _ (by omega)]
    rw [hhead] at hres
    have hms : d ::ₘ (Multiset.ofList l₂ + Multiset.ofList l₃) = Multiset.replicate (n / d) d := by
      rw [show Multiset.ofList l₂ = Multiset.replicate (a / d) d from Multiset.coe_replicate _ _,
        show Multiset.ofList l₃ = Multiset.replicate (b / d) d from Multiset.coe_replicate _ _,
        ← Multiset.replicate_add, ← Multiset.replicate_succ]
      congr 1; omega
    rwa [hms] at hres

private lemma dTree_odd_realizesAll (n : ℕ) (hn : 4 ≤ n) (hodd : Odd n) :
    RealizesAllPartitions (tripodG 1 (n - 3)) := by
  intro μ ⟨hsum, hpos⟩
  have hcard : Fintype.card (Fin (2 + 1 + (n - 3))) = n := by simp; omega
  rw [hcard] at hsum
  -- Every partition of an odd number has an odd part r
  have hex_odd : ∃ r ∈ μ, Odd r := by
    by_contra hall
    push_neg at hall
    have hev : Even μ.sum := by
      clear hsum hpos
      induction μ using Multiset.induction_on with
      | empty => exact ⟨0, rfl⟩
      | cons a t ih =>
        rw [Multiset.sum_cons]
        have ha : Even a := Nat.not_odd_iff_even.mp (hall a (Multiset.mem_cons_self a t))
        exact ha.add (ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx)))
    rw [hsum] at hev
    exact Nat.not_even_iff_odd.mpr hodd hev
  obtain ⟨r, hr_mem, hr_odd⟩ := hex_odd
  have hr_pos : 0 < r := hpos r hr_mem
  have hr_le : r ≤ n := by
    have := Multiset.le_sum_of_mem hr_mem; omega
  by_cases hr1 : r = 1
  · -- Isolate leaf 1; remaining vertices {2, 0, 3, ..., n-1} form a path of length n - 1
    subst hr1
    let μ' := μ.erase 1
    have hsum' : μ'.sum = n - 1 := by
      have he : 1 + μ'.sum = μ.sum := Multiset.sum_erase hr_mem
      omega
    let l := μ'.toList
    have hres := pathG_realizes_list (n - 1) l (fun x hx => hpos x (Multiset.mem_of_mem_erase (by simpa [l] using hx)))
      (by simpa [l] using hsum')
    classical
    obtain ⟨S0, hS0, hfp0⟩ := hres
    -- Embed pathG (n - 1) into tripodG 1 (n - 3) sending 0 ↦ 2, 1 ↦ 0, k+2 ↦ k+3
    let φ : Fin (n - 1) → Fin (2 + 1 + (n - 3)) := fun i =>
      if i.val = 0 then ⟨2, by omega⟩
      else if i.val = 1 then ⟨0, by omega⟩
      else ⟨i.val + 1, by omega⟩
    have hφ_inj : Function.Injective φ := by
      intro i j h
      have hv := congrArg Fin.val h
      simp only [φ] at hv
      split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
    have hφ_adj : ∀ i j : Fin (n - 1), (pathG (n - 1)).Adj i j → (tripodG 1 (n - 3)).Adj (φ i) (φ j) := by
      intro i j hij
      simp only [pathG, SimpleGraph.fromRel_adj] at hij
      simp only [tripodG, SimpleGraph.fromRel_adj, φ]
      refine ⟨fun h => hij.1 (hφ_inj (by simpa [φ] using h)), ?_⟩
      rcases hij.2 with h | h <;> split_ifs <;> dsimp only <;> omega
    let S : Finset (Sym2 (Fin (2 + 1 + (n - 3)))) :=
      insert s(⟨0, by omega⟩, ⟨1, by omega⟩) (S0.image (Sym2.map φ))
    have hS_sub : S ⊆ (tripodG 1 (n - 3)).edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp [SimpleGraph.mem_edgeFinset, tripodG_adj_iff]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he'
        induction y using Sym2.ind with
        | _ u v =>
          have huv : (pathG (n - 1)).Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using hS0 hy
          simpa [SimpleGraph.mem_edgeFinset] using hφ_adj u v huv
    let H0 := (pathG (n - 1)).deleteEdges (S0 : Set (Sym2 (Fin (n - 1))))
    let H := (tripodG 1 (n - 3)).deleteEdges (S : Set (Sym2 (Fin (2 + 1 + (n - 3)))))
    have hmem_S : ∀ u v : Fin (n - 1), s(φ u, φ v) ∈ S ↔ s(u, v) ∈ S0 := by
      intro u v; constructor
      · intro h
        rcases Finset.mem_insert.mp h with heq | h'
        · exfalso
          have h1 : φ u = ⟨1, by omega⟩ ∨ φ v = ⟨1, by omega⟩ := by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr h2
            · exact Or.inl h1
          rcases h1 with h1 | h1 <;> (have hv := congrArg Fin.val h1; simp only [φ] at hv; split_ifs at hv <;> dsimp only at hv <;> omega)
        · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h'
          have : y = s(u, v) := Sym2.map.injective hφ_inj (by simpa [Sym2.map_pair_eq] using heq)
          rwa [← this]
      · intro h; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s(u, v), h, by simp [Sym2.map_pair_eq]⟩)
    have h1_iso : ∀ w : Fin (2 + 1 + (n - 3)), ¬ H.Adj ⟨1, by omega⟩ w := by
      intro w hadj_del
      obtain ⟨hadj, hnotS⟩ := SimpleGraph.deleteEdges_adj.mp hadj_del
      simp only [tripodG, SimpleGraph.fromRel_adj] at hadj
      have hw0 : w = ⟨0, by omega⟩ := by apply Fin.ext; dsimp only at hadj ⊢; rcases hadj.2 with h | h <;> omega
      subst hw0
      exact hnotS (Finset.mem_insert.mpr (Or.inl (by simp [Sym2.eq_swap])))
    have hreach_φ : ∀ u v : Fin (n - 1), H.Reachable (φ u) (φ v) ↔ H0.Reachable u v := by
      intro u v; constructor
      · intro hr; obtain ⟨p⟩ := hr
        have hl : ∀ {x y : Fin (2 + 1 + (n - 3))} (q : H.Walk x y) (ux uy : Fin (n - 1)),
            x = φ ux → y = φ uy → H0.Reachable ux uy := by
          intro x y q
          induction q with
          | nil => intro ux uy hx hy; have := hφ_inj (hx.symm.trans hy); subst this; exact SimpleGraph.Reachable.refl _
          | @cons x w y hxw _ ih =>
            intro ux uy hx hy
            have hw_ne1 : w.val ≠ 1 := by
              intro hw1
              have hw_eq : w = ⟨1, by omega⟩ := Fin.ext hw1
              rw [hw_eq] at hxw; exact h1_iso x hxw.symm
            have ⟨uw, huw⟩ : ∃ uw : Fin (n - 1), w = φ uw := by
              by_cases hw0 : w.val = 0
              · exact ⟨⟨1, by omega⟩, by apply Fin.ext; simp [φ, hw0]⟩
              · by_cases hw2 : w.val = 2
                · exact ⟨⟨0, by omega⟩, by apply Fin.ext; simp [φ, hw2]⟩
                · exact ⟨⟨w.val - 1, by omega⟩, by
                    apply Fin.ext; simp only [φ]
                    split_ifs <;> dsimp only <;> omega⟩
            have hstep : H0.Adj ux uw := by
              subst hx; subst huw
              obtain ⟨hadj, hnotS⟩ := SimpleGraph.deleteEdges_adj.mp hxw
              refine SimpleGraph.deleteEdges_adj.mpr ⟨?_, fun hmem => hnotS ((hmem_S ux uw).mpr hmem)⟩
              rw [tripodG_adj_iff] at hadj
              simp only [pathG, SimpleGraph.fromRel_adj]
              have hφv : ∀ i : Fin (n - 1), (φ i).val = if i.val = 0 then 2 else if i.val = 1 then 0 else i.val + 1 := by
                intro i; dsimp only [φ]; split_ifs <;> rfl
              rw [hφv ux, hφv uw] at hadj
              refine ⟨fun h => by rw [h] at hadj; omega, ?_⟩
              cases hxv : ux.val with
              | zero =>
                cases hwv : uw.val with
                | zero => simp [hxv, hwv] at hadj
                | succ m =>
                  cases m with
                  | zero => left; omega
                  | succ k => simp [hxv, hwv] at hadj
              | succ mx =>
                cases mx with
                | zero =>
                  cases hwv : uw.val with
                  | zero => right; omega
                  | succ m =>
                    cases m with
                    | zero => simp [hxv, hwv] at hadj
                    | succ k => simp [hxv, hwv] at hadj; left; omega
                | succ kx =>
                  cases hwv : uw.val with
                  | zero => simp [hxv, hwv] at hadj
                  | succ m =>
                    cases m with
                    | zero => simp [hxv, hwv] at hadj; right; omega
                    | succ kw => simp [hxv, hwv] at hadj; omega
            exact hstep.reachable.trans (ih uw uy huw hy)
        exact hl p u v rfl rfl
      · intro hr; obtain ⟨p⟩ := hr
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b _ hab _ ih =>
          obtain ⟨hab1, hab2⟩ := SimpleGraph.deleteEdges_adj.mp hab
          have hstep : H.Adj (φ a) (φ b) :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hφ_adj a b hab1, fun hmem => hab2 ((hmem_S a b).mp hmem)⟩
          exact hstep.reachable.trans ih
    let eC : Option H0.ConnectedComponent ≃ H.ConnectedComponent :=
      { toFun := fun
          | none => H.connectedComponentMk ⟨1, by omega⟩
          | some c => H.connectedComponentMk (φ c.out)
        invFun := fun d =>
          if h : d = H.connectedComponentMk ⟨1, by omega⟩ then none
          else some (H0.connectedComponentMk (by
            have hw : d.out.val ≠ 1 := fun hw1 => h (by
              rw [← cc_out_eq d, show d.out = ⟨1, by omega⟩ from Fin.ext hw1])
            exact if d.out.val = 0 then ⟨1, by omega⟩
              else if d.out.val = 2 then ⟨0, by omega⟩
              else ⟨d.out.val - 1, by omega⟩))
        left_inv := fun
          | none => by simp
          | some c => by
            have hne : H.connectedComponentMk (φ c.out) ≠ H.connectedComponentMk ⟨1, by omega⟩ := by
              intro h
              have hnot : ∀ u v : Fin (2 + 1 + (n - 3)), H.Reachable u v → u = ⟨1, by omega⟩ → v = ⟨1, by omega⟩ := by
                intro u v hr hu
                obtain ⟨p⟩ := hr
                cases p with
                | nil => exact hu
                | cons hab _ => rw [hu] at hab; exact absurd hab (h1_iso _)
              have heq1 : φ c.out = ⟨1, by omega⟩ :=
                hnot _ _ (SimpleGraph.ConnectedComponent.eq.mp h.symm) rfl
              have hx1 : (φ c.out).val ≠ 1 := by
                simp only [φ]; split_ifs <;> dsimp only <;> omega
              exact hx1 (congrArg Fin.val heq1)
            simp only [hne, dite_false, Option.some.injEq]
            have hrec : ∃ u : Fin (n - 1),
                (H.connectedComponentMk (φ c.out)).out = φ u ∧ H0.connectedComponentMk u = c := by
              have hr : H.Reachable (H.connectedComponentMk (φ c.out)).out (φ c.out) :=
                SimpleGraph.ConnectedComponent.eq.mp (cc_out_eq (H.connectedComponentMk (φ c.out)))
              have hw : (H.connectedComponentMk (φ c.out)).out.val ≠ 1 := fun hw1 => hne (by
                rw [← cc_out_eq (H.connectedComponentMk (φ c.out)),
                  show (H.connectedComponentMk (φ c.out)).out = ⟨1, by omega⟩ from Fin.ext hw1])
              have hinv_ex : ∀ w : Fin (2 + 1 + (n - 3)), w.val ≠ 1 →
                  ∃ u : Fin (n - 1), w = φ u := fun w hw1 => by
                by_cases h0 : w.val = 0
                · exact ⟨⟨1, by omega⟩, Fin.ext (by simp [φ, h0])⟩
                · by_cases h2 : w.val = 2
                  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [φ, h2])⟩
                  · exact ⟨⟨w.val - 1, by omega⟩, Fin.ext (by simp only [φ]; split_ifs <;> dsimp only <;> omega)⟩
              obtain ⟨u, hu_eq⟩ := hinv_ex _ hw
              refine ⟨u, hu_eq, ?_⟩
              rw [← cc_out_eq c]
              exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_φ u c.out).mp (hu_eq ▸ hr))
            obtain ⟨u, hu_eq, huc⟩ := hrec
            have hval_gen : ∀ w : Fin (2 + 1 + (n - 3)), w = φ u →
                (if w.val = 0 then (⟨1, by omega⟩ : Fin (n - 1))
                 else if w.val = 2 then ⟨0, by omega⟩
                 else ⟨w.val - 1, by omega⟩) = u := by
              intro w hw_eq
              apply Fin.ext
              have hwv : w.val = if u.val = 0 then 2 else if u.val = 1 then 0 else u.val + 1 := by
                rw [hw_eq]; dsimp only [φ]; split_ifs <;> rfl
              by_cases h0 : u.val = 0
              · simp [hwv, h0]
              · by_cases h1 : u.val = 1
                · simp [hwv, h0, h1]
                · have hne0 : w.val ≠ 0 := by simp [hwv, h0, h1]
                  have hne2 : w.val ≠ 2 := by simp [hwv, h0, h1]
                  simp only [hne0, hne2, if_false]
                  change w.val - 1 = u.val
                  simp only [hwv, h0, h1, if_false]; omega
            have hval := hval_gen _ hu_eq
            rw [hval, huc]
        right_inv := fun d => by
          by_cases h : d = H.connectedComponentMk ⟨1, by omega⟩
          · simp [h]
          · simp only [h, dite_false]
            have hw : d.out.val ≠ 1 := fun hw1 => h (by
              rw [← cc_out_eq d, show d.out = ⟨1, by omega⟩ from Fin.ext hw1])
            let u : Fin (n - 1) :=
              if d.out.val = 0 then ⟨1, by omega⟩
              else if d.out.val = 2 then ⟨0, by omega⟩
              else ⟨d.out.val - 1, by omega⟩
            have hinv_eq : ∀ w : Fin (2 + 1 + (n - 3)), w.val ≠ 1 →
                φ (if w.val = 0 then ⟨1, by omega⟩ else if w.val = 2 then ⟨0, by omega⟩ else ⟨w.val - 1, by omega⟩) = w := by
              intro w hw1; apply Fin.ext
              by_cases h0 : w.val = 0
              · simp [φ, h0]
              · by_cases h2 : w.val = 2
                · simp [φ, h2]
                · simp only [h0, h2, if_false, φ]
                  rw [if_neg (by change w.val - 1 ≠ 0; omega), if_neg (by change w.val - 1 ≠ 1; omega)]
                  change w.val - 1 + 1 = w.val; omega
            have hu_eq : φ u = d.out := hinv_eq d.out hw
            have hrc := (hreach_φ _ u).mpr (SimpleGraph.ConnectedComponent.eq.mp (cc_out_eq (H0.connectedComponentMk u)))
            change H.connectedComponentMk (φ (H0.connectedComponentMk u).out) = d
            rw [← cc_out_eq d, ← hu_eq]
            exact SimpleGraph.ConnectedComponent.eq.mpr hrc }
    have hfp : forestPart (tripodG 1 (n - 3)) S = 1 ::ₘ forestPart (pathG (n - 1)) S0 := by
      let fOpt : Option H0.ConnectedComponent → ℕ := fun
        | none => 1
        | some c => Fintype.card {v : Fin (n - 1) // v ∈ c.supp}
      have hfOpt : ∀ (a : Option H0.ConnectedComponent)
          (i : Fintype {v : Fin (2 + 1 + (n - 3)) // v ∈ (eC a).supp}),
          @Fintype.card _ i = fOpt a := by
        intro a i
        cases a with
        | none =>
          dsimp only [fOpt]
          refine @Fintype.card_eq_one_iff _ i |>.mpr ⟨⟨⟨1, by omega⟩, rfl⟩, ?_⟩
          rintro ⟨v, hv⟩; apply Subtype.ext
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hv.symm
          cases p with
          | nil => rfl
          | cons hab _ => exact absurd hab (h1_iso _)
        | some c =>
          dsimp only [fOpt]
          refine @Fintype.card_congr _ _ i _
            { toFun := fun ⟨v, hv⟩ =>
                ⟨if v.val = 0 then ⟨1, by omega⟩
                 else if v.val = 2 then ⟨0, by omega⟩
                 else ⟨v.val - 1, by omega⟩, by
                  have hv_ne1 : v.val ≠ 1 := fun hv1 => by
                    have hr : H.Reachable (φ c.out) ⟨1, by omega⟩ :=
                      SimpleGraph.ConnectedComponent.eq.mp (by
                        have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
                        rw [← hv_eq]; exact hv.symm)
                    have hnot1 : ∀ x y : Fin (2 + 1 + (n - 3)), H.Walk x y → x = ⟨1, by omega⟩ → y = ⟨1, by omega⟩ := by
                      intro x y q hx; cases q with
                      | nil => exact hx
                      | cons hab _ => rw [hx] at hab; exact absurd hab (h1_iso _)
                    obtain ⟨p⟩ := hr.symm
                    have heq1 : φ c.out = ⟨1, by omega⟩ := hnot1 _ _ p rfl
                    have hx1 : (φ c.out).val ≠ 1 := by simp only [φ]; split_ifs <;> dsimp only <;> omega
                    exact hx1 (congrArg Fin.val heq1)
                  let u : Fin (n - 1) :=
                    if v.val = 0 then ⟨1, by omega⟩
                    else if v.val = 2 then ⟨0, by omega⟩
                    else ⟨v.val - 1, by omega⟩
                  have hu_eq : φ u = v := by
                    apply Fin.ext
                    by_cases h0 : v.val = 0
                    · simp [φ, u, h0]
                    · by_cases h2 : v.val = 2
                      · simp [φ, u, h2]
                      · simp only [u, h0, h2, if_false, φ]
                        rw [if_neg (by change v.val - 1 ≠ 0; omega), if_neg (by change v.val - 1 ≠ 1; omega)]
                        change v.val - 1 + 1 = v.val; omega
                  change H0.connectedComponentMk u = c
                  rw [← cc_out_eq c]
                  exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_φ u c.out).mp
                    (hu_eq.symm ▸ SimpleGraph.ConnectedComponent.eq.mp hv))⟩
              invFun := fun ⟨u, hu⟩ => ⟨φ u, by
                change H.connectedComponentMk (φ u) = H.connectedComponentMk (φ c.out)
                exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_φ u c.out).mpr
                  (SimpleGraph.ConnectedComponent.eq.mp (hu.trans (cc_out_eq c).symm)))⟩
              left_inv := fun ⟨v, hv⟩ => by
                have hv_ne1 : v.val ≠ 1 := fun hv1 => by
                  have hr : H.Reachable (φ c.out) ⟨1, by omega⟩ :=
                    SimpleGraph.ConnectedComponent.eq.mp (by
                      have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
                      rw [← hv_eq]; exact hv.symm)
                  have hnot1 : ∀ x y : Fin (2 + 1 + (n - 3)), H.Walk x y → x = ⟨1, by omega⟩ → y = ⟨1, by omega⟩ := by
                    intro x y q hx; cases q with
                    | nil => exact hx
                    | cons hab _ => rw [hx] at hab; exact absurd hab (h1_iso _)
                  obtain ⟨p⟩ := hr.symm
                  have heq1 : φ c.out = ⟨1, by omega⟩ := hnot1 _ _ p rfl
                  have hx1 : (φ c.out).val ≠ 1 := by simp only [φ]; split_ifs <;> dsimp only <;> omega
                  exact hx1 (congrArg Fin.val heq1)
                apply Subtype.ext; apply Fin.ext
                by_cases h0 : v.val = 0
                · simp [φ, h0]
                · by_cases h2 : v.val = 2
                  · simp [φ, h2]
                  · simp only [h0, h2, if_false, φ]
                    rw [if_neg (by change v.val - 1 ≠ 0; omega), if_neg (by change v.val - 1 ≠ 1; omega)]
                    change v.val - 1 + 1 = v.val; omega
              right_inv := fun ⟨u, _⟩ => by
                apply Subtype.ext; apply Fin.ext
                by_cases h0 : u.val = 0
                · simp [φ, h0]
                · by_cases h1 : u.val = 1
                  · simp [φ, h1]
                  · simp only [h0, h1, if_false, φ]
                    rw [if_neg (by change u.val + 1 ≠ 0; omega), if_neg (by change u.val + 1 ≠ 2; omega)]
                    change u.val + 1 - 1 = u.val; omega }
      rw [forestPart_eq_map_of_equiv (tripodG 1 (n - 3)) S eC fOpt hfOpt]
      have hopt : (Finset.univ : Finset (Option H0.ConnectedComponent)).val =
          none ::ₘ (Finset.univ : Finset H0.ConnectedComponent).val.map some := by
        have hnd : (none ::ₘ (Finset.univ : Finset H0.ConnectedComponent).val.map some).Nodup :=
          Multiset.nodup_cons.mpr ⟨by simp, (Finset.nodup _).map fun _ _ h => Option.some.inj h⟩
        refine (Multiset.Nodup.ext (Finset.nodup _) hnd).mpr fun x => ?_
        cases x <;> simp
      rw [hopt, Multiset.map_cons, Multiset.map_map]
      congr 1
      exact (forestPart_eq_map_of_equiv (pathG (n - 1)) S0 (Equiv.refl _)
        (fun c => Fintype.card {v : Fin (n - 1) // v ∈ c.supp})
        (fun c i => @Fintype.card_congr _ _ i _ (Equiv.refl _))).symm
    refine ⟨S, hS_sub, hfp.trans ?_⟩
    rw [hfp0, show Multiset.ofList l = μ' from Multiset.coe_toList μ']
    exact Multiset.cons_erase hr_mem
  · -- r ≥ 3: center block = {0, 1, 2} ∪ first (r - 3) vertices of leg 3
    have hr3 : 3 ≤ r := by
      obtain ⟨t, ht⟩ := hr_odd; omega
    let μ' := μ.erase r
    have hsum' : μ'.sum = (n - 3) - (r - 3) := by
      have he : r + μ'.sum = μ.sum := Multiset.sum_erase hr_mem; omega
    let l₃ := μ'.toList
    have hres := tripodG_realizes_center 1 (n - 3) 1 (r - 3) le_rfl (by omega) [] l₃
      (by simp) (by simp)
      (fun x hx => hpos x (Multiset.mem_of_mem_erase (by simpa [l₃] using hx)))
      (by simpa [l₃] using hsum')
    have hms : (2 + 1 + (r - 3)) ::ₘ (Multiset.ofList [] + Multiset.ofList l₃) = μ := by
      rw [show 2 + 1 + (r - 3) = r by omega, show Multiset.ofList ([] : List ℕ) = 0 from rfl,
        zero_add, show Multiset.ofList l₃ = μ' from Multiset.coe_toList μ']
      exact Multiset.cons_erase hr_mem
    rwa [hms] at hres

/-! ### Decidable component-coloring checker for `E_7`, `E_8`, and `gammaG` -/

private def bfsStep (n : ℕ) (es : List (Fin n × Fin n)) (comp : List ℕ) (vis : List Bool) :
    List Bool :=
  List.ofFn fun i : Fin n =>
    vis.getD i.val false ||
      es.any fun p =>
        (p.1 == i && vis.getD p.2.val false && comp.getD p.1.val 0 == comp.getD p.2.val 0) ||
        (p.2 == i && vis.getD p.1.val false && comp.getD p.1.val 0 == comp.getD p.2.val 0)

private def bfsIter (n : ℕ) (es : List (Fin n × Fin n)) (comp : List ℕ) (s : Fin n) :
    ℕ → List Bool
  | 0 => List.ofFn fun i : Fin n => i == s
  | t + 1 => bfsStep n es comp (bfsIter n es comp s t)

private def bfsReach (n : ℕ) (es : List (Fin n × Fin n)) (comp : List ℕ) (s : Fin n) : List Bool :=
  bfsIter n es comp s n

private def checkComp (n : ℕ) (es : List (Fin n × Fin n)) (comp : List ℕ) (part : List ℕ) : Bool :=
  comp.length == n &&
  ((List.range part.length).all fun j =>
    let mems := (List.finRange n).filter fun i => comp.getD i.val 0 == j
    match mems with
    | [] => false
    | s :: _ =>
      let vis := bfsReach n es comp s
      mems.length == part.getD j 0 &&
      mems.all fun i => vis.getD i.val false) &&
  ((List.finRange n).all fun i => comp.getD i.val 0 < part.length)

private lemma checkComp_sound {n : ℕ} {es : List (Fin n × Fin n)} {G : SimpleGraph (Fin n)}
    (hG : ∀ p ∈ es, G.Adj p.1 p.2) (comp part : List ℕ)
    (hok : checkComp n es comp part = true) :
    Realizes G (Multiset.ofList part) := by
  classical
  simp only [checkComp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlen, hblocks⟩, hbound⟩ := hok
  have hlt_p : ∀ i : Fin n, comp.getD i.val 0 < part.length := fun i =>
    hbound i (List.mem_finRange i)
  let cf : Fin n → Fin part.length := fun i => ⟨comp.getD i.val 0, hlt_p i⟩
  let S : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => cf u ≠ cf v, fun _ _ => propext ne_comm⟩ e
  have hS_sub : S ⊆ G.edgeFinset := Finset.filter_subset _ _
  let H := G.deleteEdges (S : Set (Sym2 (Fin n)))
  have hcut : ∀ u v : Fin n, H.Adj u v → cf u = cf v := by
    intro u v hadj_del
    obtain ⟨hadj, hnotS⟩ := SimpleGraph.deleteEdges_adj.mp hadj_del
    by_contra hne
    exact hnotS (Finset.mem_filter.mpr ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj, hne⟩)
  have hbfs_reach : ∀ (t : ℕ) (s i : Fin n),
      (bfsIter n es comp s t).getD i.val false = true →
      H.Reachable s i := by
    intro t
    induction t with
    | zero =>
      intro s i h
      have : (List.ofFn fun x : Fin n => x == s).getD i.val false = (i == s) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]
      change (List.ofFn fun x : Fin n => x == s).getD i.val false = true at h
      rw [this, beq_iff_eq] at h
      subst h; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro s i h
      let vis := bfsIter n es comp s m
      change (bfsStep n es comp vis).getD i.val false = true at h
      have : (bfsStep n es comp vis).getD i.val false =
          (vis.getD i.val false || es.any fun p =>
            (p.1 == i && vis.getD p.2.val false && comp.getD p.1.val 0 == comp.getD p.2.val 0) ||
            (p.2 == i && vis.getD p.1.val false && comp.getD p.1.val 0 == comp.getD p.2.val 0)) := by
        simp [bfsStep, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]
      rw [this, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact ih s i h1
      · obtain ⟨p, hp_mem, hp⟩ := List.any_eq_true.mp h2
        have hadjG : G.Adj p.1 p.2 := hG p hp_mem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨⟨hp1, hvis⟩, hce⟩ | ⟨⟨hp2, hvis⟩, hce⟩
        · subst hp1
          have hcf : cf p.1 = cf p.2 := Fin.ext hce
          have hadjH : H.Adj p.2 p.1 := SimpleGraph.deleteEdges_adj.mpr
            ⟨hadjG.symm, fun hm => (Finset.mem_filter.mp hm).2 hcf.symm⟩
          exact (ih s p.2 hvis).trans hadjH.reachable
        · subst hp2
          have hcf : cf p.1 = cf p.2 := Fin.ext hce
          have hadjH : H.Adj p.1 p.2 := SimpleGraph.deleteEdges_adj.mpr
            ⟨hadjG, fun hm => (Finset.mem_filter.mp hm).2 hcf⟩
          exact (ih s p.1 hvis).trans hadjH.reachable
  have hblk_info : ∀ j : Fin part.length,
      (Finset.univ.filter fun i : Fin n => cf i = j).card = part.get j ∧
      ∃ s : Fin n, cf s = j ∧ ∀ i : Fin n, cf i = j → H.Reachable s i := by
    intro j
    have hj := hblocks j.val (List.mem_range.mpr j.isLt)
    set mems := (List.finRange n).filter fun i : Fin n => comp.getD i.val 0 == j.val
    cases hm : mems with
    | nil => simp [hm] at hj
    | cons s rest =>
      rw [hm] at hj
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hj
      obtain ⟨hcard_m, hall_v⟩ := hj
      have hmem_iff : ∀ i : Fin n, i ∈ s :: rest ↔ cf i = j := by
        intro i; rw [← hm]
        simp [mems, List.mem_finRange, cf, Fin.ext_iff]
      have hnd : (s :: rest).Nodup := by
        rw [← hm]; exact (List.nodup_finRange n).filter _
      have hfilt_eq : (Finset.univ.filter fun i : Fin n => cf i = j) = (s :: rest).toFinset := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hmem_iff i]
      refine ⟨?_, s, (hmem_iff s).mp List.mem_cons_self, fun i hi => ?_⟩
      · rw [hfilt_eq, List.toFinset_card_of_nodup hnd, hcard_m]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, List.get_eq_getElem]
      · exact hbfs_reach n s i (hall_v i ((hmem_iff i).mpr hi))
  have hconn : ∀ u v : Fin n, cf u = cf v → H.Reachable u v := by
    intro u v huv
    obtain ⟨_, s, _, hr⟩ := hblk_info (cf u)
    exact (hr u rfl).symm.trans (hr v huv.symm)
  have hne : ∀ j : Fin part.length, ∃ v : Fin n, cf v = j := by
    intro j; obtain ⟨_, s, hs, _⟩ := hblk_info j; exact ⟨s, hs⟩
  refine ⟨S, hS_sub, (forestPart_eq_of_blocks G S cf hcut hconn hne).trans ?_⟩
  simp_rw [fun j => (hblk_info j).1]
  rw [show Finset.univ.val = Multiset.ofList (List.finRange part.length) from rfl, Multiset.map_coe]
  congr 1; exact List.ofFn_eq_map.symm.trans (List.ofFn_get part)

private def partFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m == 0 then [[]] else []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, m + 1, k + 1 =>
    (if k + 1 ≤ m + 1 then (partFuel f (m - k) (k + 1)).map (fun rest => (k + 1) :: rest) else []) ++
    partFuel f (m + 1) k

private def allPartitionsList (n : ℕ) : List (List ℕ) :=
  partFuel (2 * n) n n

private lemma mem_partFuel (f m k : ℕ) (hf : m + k ≤ f) (l : List ℕ)
    (hsum : l.sum = m) (hpos : ∀ x ∈ l, 0 < x) (hle : ∀ x ∈ l, x ≤ k) (hsort : l.Pairwise (· ≥ ·)) :
    l ∈ partFuel f m k := by
  induction f generalizing m k l with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    cases l with
    | nil => simp [partFuel]
    | cons a t =>
      have := hpos a List.mem_cons_self; simp at hsum; omega
  | succ f' ih =>
    cases m with
    | zero =>
      cases l with
      | nil => simp [partFuel]
      | cons a t =>
        have := hpos a List.mem_cons_self; simp at hsum; omega
    | succ m' =>
      cases l with
      | nil => simp at hsum
      | cons a t =>
        have ha_pos : 0 < a := hpos a List.mem_cons_self
        have ha_le_k : a ≤ k := hle a List.mem_cons_self
        have ha_le_m : a ≤ m' + 1 := by simp at hsum; omega
        cases k with
        | zero => omega
        | succ k' =>
          simp only [partFuel, List.mem_append]
          by_cases hak : a = k' + 1
          · left
            rw [if_pos (by omega)]
            refine List.mem_map.mpr ⟨t, ?_, by rw [hak]⟩
            exact ih (m' - k') (k' + 1) (by omega) t (by simp at hsum; omega)
              (fun x hx => hpos x (List.mem_cons_of_mem a hx))
              (fun x hx => by have := (List.pairwise_cons.mp hsort).1 x hx; omega)
              (List.pairwise_cons.mp hsort).2
          · right
            refine ih (m' + 1) k' (by omega) (a :: t) hsum hpos ?_ hsort
            intro x hx
            rcases List.mem_cons.mp hx with rfl | ht
            · omega
            · have := (List.pairwise_cons.mp hsort).1 x ht; omega

private lemma realizesAll_of_table {n : ℕ} (es : List (Fin n × Fin n)) (G : SimpleGraph (Fin n))
    (hG : ∀ p ∈ es, G.Adj p.1 p.2) (tbl : List (List ℕ × List ℕ))
    (hok : tbl.all (fun row => checkComp n es row.2 row.1) = true)
    (hcov : (allPartitionsList n).all (fun p => tbl.any (fun row => row.1 == p)) = true) :
    RealizesAllPartitions G := by
  intro μ ⟨hsum, hpos⟩
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hcard] at hsum
  let l := μ.sort (· ≥ ·)
  have hl_coe : Multiset.ofList l = μ := Multiset.sort_eq μ (· ≥ ·)
  have hl_sum : l.sum = n := by
    have : (Multiset.ofList l).sum = l.sum := rfl
    rw [← this, hl_coe, hsum]
  have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => hpos x (by rw [← hl_coe]; exact hx)
  have hl_le : ∀ x ∈ l, x ≤ n := fun x hx => by
    have := List.le_sum_of_mem hx; omega
  have hl_sort : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort μ (· ≥ ·)
  have hl_in : l ∈ allPartitionsList n :=
    mem_partFuel (2 * n) n n (by omega) l hl_sum hl_pos hl_le hl_sort
  have hrow_ex := List.any_eq_true.mp (List.all_eq_true.mp hcov l hl_in)
  obtain ⟨row, hrow_mem, hrow_eq⟩ := hrow_ex
  have hpart_eq : row.1 = l := beq_iff_eq.mp hrow_eq
  have hchk := List.all_eq_true.mp hok row hrow_mem
  have hreal := checkComp_sound hG row.2 row.1 hchk
  rwa [hpart_eq, hl_coe] at hreal

private def e7Edges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6)]

private def e7Table : List (List ℕ × List ℕ) :=
  [ ([7], [0, 0, 0, 0, 0, 0, 0]),
    ([6, 1], [0, 1, 0, 0, 0, 0, 0]),
    ([5, 2], [0, 0, 1, 1, 0, 0, 0]),
    ([5, 1, 1], [0, 1, 0, 2, 0, 0, 0]),
    ([4, 3], [0, 0, 0, 0, 1, 1, 1]),
    ([4, 2, 1], [0, 2, 1, 1, 0, 0, 0]),
    ([4, 1, 1, 1], [0, 1, 2, 3, 0, 0, 0]),
    ([3, 3, 1], [0, 2, 0, 0, 1, 1, 1]),
    ([3, 2, 2], [1, 1, 2, 2, 0, 0, 0]),
    ([3, 2, 1, 1], [2, 3, 1, 1, 0, 0, 0]),
    ([3, 1, 1, 1, 1], [1, 2, 3, 4, 0, 0, 0]),
    ([2, 2, 2, 1], [0, 3, 1, 1, 0, 2, 2]),
    ([2, 2, 1, 1, 1], [0, 2, 3, 4, 0, 1, 1]),
    ([2, 1, 1, 1, 1, 1], [1, 2, 3, 4, 5, 0, 0]),
    ([1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6]) ]

private def e8Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7)]

private def e8Table : List (List ℕ × List ℕ) :=
  [ ([8], [0, 0, 0, 0, 0, 0, 0, 0]),
    ([7, 1], [0, 1, 0, 0, 0, 0, 0, 0]),
    ([6, 2], [0, 0, 1, 1, 0, 0, 0, 0]),
    ([6, 1, 1], [0, 1, 0, 2, 0, 0, 0, 0]),
    ([5, 3], [0, 0, 0, 0, 0, 1, 1, 1]),
    ([5, 2, 1], [0, 2, 1, 1, 0, 0, 0, 0]),
    ([5, 1, 1, 1], [0, 1, 2, 3, 0, 0, 0, 0]),
    ([4, 4], [0, 0, 0, 0, 1, 1, 1, 1]),
    ([4, 3, 1], [1, 2, 1, 1, 0, 0, 0, 0]),
    ([4, 2, 2], [1, 1, 2, 2, 0, 0, 0, 0]),
    ([4, 2, 1, 1], [2, 3, 1, 1, 0, 0, 0, 0]),
    ([4, 1, 1, 1, 1], [1, 2, 3, 4, 0, 0, 0, 0]),
    ([3, 3, 2], [0, 0, 2, 2, 0, 1, 1, 1]),
    ([3, 3, 1, 1], [0, 2, 0, 3, 0, 1, 1, 1]),
    ([3, 2, 2, 1], [1, 3, 2, 2, 1, 0, 0, 0]),
    ([3, 2, 1, 1, 1], [1, 2, 3, 4, 1, 0, 0, 0]),
    ([3, 1, 1, 1, 1, 1], [1, 2, 3, 4, 5, 0, 0, 0]),
    ([2, 2, 2, 2], [0, 0, 1, 1, 2, 2, 3, 3]),
    ([2, 2, 2, 1, 1], [3, 4, 0, 0, 1, 1, 2, 2]),
    ([2, 2, 1, 1, 1, 1], [2, 3, 4, 5, 0, 0, 1, 1]),
    ([2, 1, 1, 1, 1, 1, 1], [1, 2, 3, 4, 5, 6, 0, 0]),
    ([1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6, 7]) ]

private def gammaEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 6), (1, 2), (2, 3), (2, 4), (4, 5)]

private def gammaTable : List (List ℕ × List ℕ) :=
  [ ([7], [0, 0, 0, 0, 0, 0, 0]),
    ([6, 1], [1, 0, 0, 0, 0, 0, 0]),
    ([5, 2], [0, 0, 0, 0, 1, 1, 0]),
    ([5, 1, 1], [1, 0, 0, 0, 0, 0, 2]),
    ([4, 3], [1, 1, 0, 0, 0, 0, 1]),
    ([4, 2, 1], [2, 1, 0, 0, 0, 0, 1]),
    ([4, 1, 1, 1], [1, 2, 0, 0, 0, 0, 3]),
    ([3, 3, 1], [0, 0, 1, 2, 1, 1, 0]),
    ([3, 2, 2], [0, 0, 1, 1, 2, 2, 0]),
    ([3, 2, 1, 1], [2, 1, 0, 3, 0, 0, 1]),
    ([3, 1, 1, 1, 1], [1, 2, 0, 3, 0, 0, 4]),
    ([2, 2, 2, 1], [3, 0, 1, 1, 2, 2, 0]),
    ([2, 2, 1, 1, 1], [2, 3, 0, 0, 1, 1, 4]),
    ([2, 1, 1, 1, 1, 1], [1, 2, 3, 4, 0, 0, 5]),
    ([1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6]) ]

private lemma e7_edges_ok : ∀ p ∈ e7Edges, (tripodG 2 3).Adj p.1 p.2 := by
  intro p hp
  simp only [e7Edges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tripodG, SimpleGraph.fromRel_adj]

private lemma e8_edges_ok : ∀ p ∈ e8Edges, (tripodG 2 4).Adj p.1 p.2 := by
  intro p hp
  simp only [e8Edges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tripodG, SimpleGraph.fromRel_adj]

private lemma gamma_edges_ok : ∀ p ∈ gammaEdges, gammaG.Adj p.1 p.2 := by
  intro p hp
  simp only [gammaEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]

private lemma e7_realizesAll : RealizesAllPartitions (tripodG 2 3) :=
  realizesAll_of_table e7Edges (tripodG 2 3) e7_edges_ok e7Table (by decide) (by decide)

private lemma e8_realizesAll : RealizesAllPartitions (tripodG 2 4) :=
  realizesAll_of_table e8Edges (tripodG 2 4) e8_edges_ok e8Table (by decide) (by decide)

private lemma gamma_realizesAll : RealizesAllPartitions gammaG :=
  realizesAll_of_table gammaEdges gammaG gamma_edges_ok gammaTable (by decide) (by decide)

private lemma gammaG_adj_iff {i j : Fin 7} :
    gammaG.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
  simp only [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj, List.mem_toFinset, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, Prod.exists]
  fin_cases i <;> fin_cases j <;> simp

private lemma dstar_no_222 :
    ¬ Realizes (deleteVertex gammaG 5) (Multiset.replicate 3 2) := by
  classical
  rintro ⟨S, _, hfp⟩
  let H := (deleteVertex gammaG 5).deleteEdges (S : Set (Sym2 {x : Fin 7 // x ≠ 5}))
  have hcard_all : ∀ c : H.ConnectedComponent,
      Fintype.card {v : {x : Fin 7 // x ≠ 5} // v ∈ c.supp} = 2 := by
    intro c
    have hmem : Fintype.card {v : {x : Fin 7 // x ≠ 5} // v ∈ c.supp} ∈
        forestPart (deleteVertex gammaG 5) S :=
      mem_forestPart_of_cc (deleteVertex gammaG 5) S c
    rw [hfp] at hmem; exact Multiset.eq_of_mem_replicate hmem
  let v0 : {x : Fin 7 // x ≠ 5} := ⟨0, by decide⟩
  let v1 : {x : Fin 7 // x ≠ 5} := ⟨1, by decide⟩
  let v6 : {x : Fin 7 // x ≠ 5} := ⟨6, by decide⟩
  have hleaf : ∀ (l : {x : Fin 7 // x ≠ 5}), (l = v0 ∨ l = v6) →
      ∀ w : {x : Fin 7 // x ≠ 5}, H.Adj l w → w = v1 := by
    intro l hl w ⟨hadj, _⟩
    rcases hl with rfl | rfl
    · have hw : w.1 = 1 := by
        obtain ⟨wv, _⟩ := w
        have h0 : gammaG.Adj 0 wv := hadj
        rw [gammaG_adj_iff] at h0
        fin_cases wv <;> simp at h0 ⊢
      exact Subtype.ext hw
    · have hw : w.1 = 1 := by
        obtain ⟨wv, _⟩ := w
        have h6 : gammaG.Adj 6 wv := hadj
        rw [gammaG_adj_iff] at h6
        fin_cases wv <;> simp at h6 ⊢
      exact Subtype.ext hw
  have hleaf_in_1 : ∀ (l : {x : Fin 7 // x ≠ 5}), (l = v0 ∨ l = v6) →
      H.connectedComponentMk l = H.connectedComponentMk v1 := by
    intro l hl
    by_contra hne
    have hsub : ∀ w : {x : Fin 7 // x ≠ 5}, w ∈ (H.connectedComponentMk l).supp → w = l := by
      intro w hw
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hw.symm
      cases p with
      | nil => rfl
      | cons hlw _ =>
        have hw1 := hleaf l hl _ hlw
        subst hw1; exact absurd hlw.reachable.symm (fun h => hne (SimpleGraph.ConnectedComponent.eq.mpr h.symm))
    haveI : Subsingleton {w : {x : Fin 7 // x ≠ 5} // w ∈ (H.connectedComponentMk l).supp} :=
      ⟨fun a b => Subtype.ext ((hsub a.1 a.2).trans (hsub b.1 b.2).symm)⟩
    have := (@Fintype.card_le_one_iff_subsingleton {w : {x : Fin 7 // x ≠ 5} // w ∈ (H.connectedComponentMk l).supp} _).mpr inferInstance
    linarith [hcard_all (H.connectedComponentMk l)]
  have h01 := hleaf_in_1 v0 (Or.inl rfl)
  have h61 := hleaf_in_1 v6 (Or.inr rfl)
  let c1 := H.connectedComponentMk v1
  have h3_le : 3 ≤ Fintype.card {w : {x : Fin 7 // x ≠ 5} // w ∈ c1.supp} := by
    let T : Finset {w : {x : Fin 7 // x ≠ 5} // w ∈ c1.supp} :=
      {⟨v0, h01⟩, ⟨v1, rfl⟩, ⟨v6, h61⟩}
    have hT : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have hv := congrArg (fun x => x.1.1) h; simp [v1, v6] at hv
      · simp [Subtype.ext_iff, v0, v1, v6]
    linarith [Finset.card_le_univ T]
  linarith [hcard_all c1]

private lemma gamma_leaf_fails (v : Fin 7) (hleaf : ∃! w : Fin 7, gammaG.Adj v w) :
    ¬ RealizesAllPartitions (deleteVertex gammaG v) := by
  have hcases : v = 0 ∨ v = 6 ∨ v = 3 ∨ v = 5 := by
    obtain ⟨w, hw, huniq⟩ := hleaf
    fin_cases v
    · exact Or.inl rfl
    · exfalso; have h0 := huniq 0 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); have h2 := huniq 2 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); omega
    · exfalso; have h1 := huniq 1 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); have h3 := huniq 3 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; have h2 := huniq 2 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); have h5 := huniq 5 (by simp [gammaG, graphOfList, SimpleGraph.fromEdgeSet_adj]); omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  have he6_fails : ¬ RealizesAllPartitions (tripodG 2 2) := fun h => by
    have h2 : ¬ Realizes (tripodG 2 2) (Multiset.replicate 2 3) := by
      have hiff := tripodG_equal_parts_iff 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [show (2 + 2 + 2) / 3 = 2 by norm_num] at hiff
      rw [hiff]
      norm_num
    exact h2 (h (Multiset.replicate 2 3) ⟨by simp, by simp⟩)
  have hd6_fails : ¬ RealizesAllPartitions (tripodG 1 3) := fun h => by
    have h2 : ¬ Realizes (tripodG 1 3) (Multiset.replicate 3 2) := by
      have hiff := tripodG_equal_parts_iff 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [show (2 + 1 + 3) / 2 = 3 by norm_num] at hiff
      rw [hiff]
      norm_num
    exact h2 (h (Multiset.replicate 3 2) ⟨by simp, by simp⟩)
  rcases hcases with rfl | rfl | rfl | rfl
  · let f : Fin 6 → {x : Fin 7 // x ≠ 0} := fun
      | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩
      | 3 => ⟨6, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩
    let g : {x : Fin 7 // x ≠ 0} → Fin 6 := fun ⟨x, hx⟩ => match x with
      | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 3
      | 0 => absurd rfl hx
    let iso : tripodG 2 2 ≃g deleteVertex gammaG 0 :=
      { toFun := f, invFun := g
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x <;> first | exact absurd rfl hx | rfl
        map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> simp [tripodG_adj_iff, gammaG_adj_iff, deleteVertex, f] }
    rw [← realizesAll_of_iso iso]; exact he6_fails
  · let f : Fin 6 → {x : Fin 7 // x ≠ 6} := fun
      | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩
      | 3 => ⟨0, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩
    let g : {x : Fin 7 // x ≠ 6} → Fin 6 := fun ⟨x, hx⟩ => match x with
      | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5
      | 6 => absurd rfl hx
    let iso : tripodG 2 2 ≃g deleteVertex gammaG 6 :=
      { toFun := f, invFun := g
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x <;> first | exact absurd rfl hx | rfl
        map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> simp [tripodG_adj_iff, gammaG_adj_iff, deleteVertex, f] }
    rw [← realizesAll_of_iso iso]; exact he6_fails
  · let f : Fin 6 → {x : Fin 7 // x ≠ 3} := fun
      | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨6, by decide⟩
      | 3 => ⟨2, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩
    let g : {x : Fin 7 // x ≠ 3} → Fin 6 := fun ⟨x, hx⟩ => match x with
      | 0 => 1 | 1 => 0 | 2 => 3 | 4 => 4 | 5 => 5 | 6 => 2
      | 3 => absurd rfl hx
    let iso : tripodG 1 3 ≃g deleteVertex gammaG 3 :=
      { toFun := f, invFun := g
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ => by fin_cases x <;> first | exact absurd rfl hx | rfl
        map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> simp [tripodG_adj_iff, gammaG_adj_iff, deleteVertex, f] }
    rw [← realizesAll_of_iso iso]; exact hd6_fails
  · intro hall
    have hcard : Fintype.card {x : Fin 7 // x ≠ 5} = 6 := by decide
    exact dstar_no_222 (hall (Multiset.replicate 3 2) ⟨by rw [hcard]; simp, by simp⟩)

end ForestCombinatorics

end OMA397320

theorem OMA.solution : type_of% @OMA.S_mo_397320_c2.main := by
  open OMA.S_mo_397320_c2 OMA397320 in
  refine ⟨fun V _ G _ hG => hG.card_edgeFinset, ?_,
    fun n _ => pathG_realizesAll n, ?_, ?_,
    e7_realizesAll, e8_realizesAll,
    ⟨gamma_realizesAll, gamma_leaf_fails⟩,
    tripodG_equal_parts_iff⟩
  · -- Part 2: forest combinatorics + Stanley Theorem 2.5 + exact p-basis support equivalence
    classical
    intro V _ G _ hG
    refine ⟨fun S hS => ⟨forestPart_card_eq G hG S hS, forestPart_sum_pos G S⟩,
      fun m => chromSym_eq_sum_powerSum G hG m, ?_, ?_⟩
    · intro m hm c hc μ hμ
      have hzero : ∑ ν ∈ partitionsOf (Fintype.card V), (c ν - pBasisCoeff G ν) • powerSum m ν = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc, ← chromSym_eq_sum_powerSum G hG m, sub_self]
      exact sub_eq_zero.mp (powerSum_linearIndependent (Fintype.card V) m hm _ hzero μ hμ)
    · constructor
      · rintro hall μ hμ
        obtain ⟨S, hS, hfp⟩ := hall μ hμ
        unfold pBasisCoeff
        have hfe : @SimpleGraph.edgeFinset V G G.fintypeEdgeSet = G.edgeFinset := by
          ext e; simp [SimpleGraph.mem_edgeFinset]
        have hpos : 0 < (@SimpleGraph.edgeFinset V G G.fintypeEdgeSet |>.powerset.filter fun T => forestPart G T = μ).card := by
          rw [hfe]
          exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [← hfe]; exact hS), hfp⟩⟩
        have hne1 : ((-1 : ℤ) ^ (Fintype.card V - μ.card)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact mul_ne_zero hne1 (by exact_mod_cast hpos.ne')
      · intro hne μ hμ
        have h0 := hne μ hμ
        unfold pBasisCoeff at h0
        have hfe : @SimpleGraph.edgeFinset V G G.fintypeEdgeSet = G.edgeFinset := by
          ext e; simp [SimpleGraph.mem_edgeFinset]
        have hcard_ne : ((G.edgeFinset.powerset.filter fun T => forestPart G T = μ).card : ℤ) ≠ 0 := by
          rw [← hfe]; exact (mul_ne_zero_iff.mp h0).2
        have hpos : 0 < (G.edgeFinset.powerset.filter fun T => forestPart G T = μ).card := by
          have : (G.edgeFinset.powerset.filter fun T => forestPart G T = μ).card ≠ 0 := by
            exact_mod_cast hcard_ne
          exact Nat.pos_of_ne_zero this
        obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
        exact ⟨S, by rw [hfe]; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
  · -- Part 4: D_n (tripodG 1 (n - 3), n ≥ 4)
    intro n hn
    have hno_even : Even n → ¬ Realizes (tripodG 1 (n - 3)) (Multiset.replicate (n / 2) 2) := by
      intro hev
      have hdvd : 2 ∣ (2 + 1 + (n - 3)) := by rw [show 2 + 1 + (n - 3) = n by omega]; exact even_iff_two_dvd.mp hev
      have hiff := tripodG_equal_parts_iff 1 (n - 3) 2 le_rfl (by omega) le_rfl hdvd
      rw [show (2 + 1 + (n - 3)) / 2 = n / 2 by congr 1; omega] at hiff
      rw [hiff]
      obtain ⟨k, hk⟩ := hev
      omega
    refine ⟨⟨?_, fun hodd => dTree_odd_realizesAll n hn hodd⟩, hno_even⟩
    intro hall
    by_contra hnotodd
    have hev : Even n := Nat.not_odd_iff_even.mp hnotodd
    have hcard : Fintype.card (Fin (2 + 1 + (n - 3))) = n := by simp; omega
    have hpart : IsPartitionOf (Fintype.card (Fin (2 + 1 + (n - 3)))) (Multiset.replicate (n / 2) 2) := by
      rw [hcard]; refine ⟨?_, fun m hm => by rw [Multiset.eq_of_mem_replicate hm]; norm_num⟩
      obtain ⟨k, hk⟩ := hev
      rw [Multiset.sum_replicate, smul_eq_mul, show n / 2 = k by omega]; omega
    exact hno_even hev (hall _ hpart)
  · -- Part 5: E_6 (tripodG 2 2) omits {3, 3}
    have hno : ¬ Realizes (tripodG 2 2) ({3, 3} : Multiset ℕ) := by
      have hiff := tripodG_equal_parts_iff 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [show Multiset.replicate ((2 + 2 + 2) / 3) 3 = ({3, 3} : Multiset ℕ) by decide] at hiff
      rw [hiff]; norm_num
    exact ⟨hno, fun hall => hno (hall ({3, 3} : Multiset ℕ) ⟨by decide, by decide⟩)⟩

