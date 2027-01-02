import OMAStatements.S_arxiv_2402_15621_c2

/-!
Proof of `arxiv-2402.15621-c2`:
1. Proposition 2.1 verbatim over any commutative ring `K`.
2. Exact tree Steiner distance equals the number of edges separating `range s`.
3. Explicit complex Steiner nullvector in `ℚ(ζ_5)` for `k = 6` and every
   `351`-vertex tree `T`, refuting Theorem 2.5 over `ℂ`.
4. Vanishing of all real Steiner nullvectors for every finite tree on at least
   `2` vertices and every even `k ≥ 2`, and of all complex Steiner nullvectors
   for `k = 4`.
-/

open scoped BigOperators
open OMA.S_arxiv_2402_15621_c2

namespace LP5_2402
open scoped Classical

private noncomputable def sideSum {V K : Type} [Fintype V] [CommRing K]
    (T : SimpleGraph V) (e : Sym2 V) (u : V) (x : V → K) : K :=
  ∑ v : V, if (T.deleteEdges {e}).Reachable u v then x v else 0

/-! ### Part 1: Proposition 2.1 -/

private lemma sum_prod_indicator {V K : Type} [Fintype V] [CommRing K]
    (k : ℕ) (P : V → Prop) [DecidablePred P] (x : V → K) :
    (∑ z : Fin k → V,
      (if ∀ i : Fin k, P (z i) then (1 : K) else 0) * ∏ i : Fin k, x (z i)) =
      (∑ a : V, if P a then x a else 0) ^ k := by
  have h1 : ∀ z : Fin k → V,
      (if ∀ i : Fin k, P (z i) then (1 : K) else 0) * ∏ i : Fin k, x (z i) =
        ∏ i : Fin k, (if P (z i) then x (z i) else 0) := by
    intro z
    by_cases h : ∀ i : Fin k, P (z i)
    · rw [if_pos h, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [if_pos (h i)]
    · rw [if_neg h, zero_mul]
      push Not at h
      rcases h with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg hi]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : V) => if P a then x a else 0)]
  simp [Finset.prod_const]

private theorem part1_prop21 :
    ∀ (E V K : Type) [Fintype E] [Fintype V] [CommRing K],
      ∀ (k : ℕ) (c : E → V → Bool) (x : V → K) (e : E) (u w : V),
        c e u ≠ c e w → (∀ f : E, f ≠ e → c f u = c f w) →
        ∀ v : V, contracted k c x u v - contracted k c x w v =
          (if c e u = c e v then -1 else 1) *
            (∑ a : V, if c e a = c e v then x a else 0) ^ k := by
  intro E V K _ _ _ k c x e u w hne hagree v
  have hdiff : contracted k c x u v - contracted k c x w v =
      ∑ z : Fin k → V,
        (cutDistance c u v z - cutDistance c w v z) * ∏ i, x (z i) := by
    simp only [contracted, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  have hcut : ∀ z : Fin k → V,
      cutDistance c u v z - cutDistance c w v z =
        (if c e u = c e v then (-1 : K) else 1) *
          (if ∀ i : Fin k, c e (z i) = c e v then (1 : K) else 0) := by
    intro z
    simp only [cutDistance, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · by_cases hall : ∀ i : Fin k, c e (z i) = c e v
      · rw [if_pos hall, mul_one]
        cases hcu : c e u <;> cases hcw : c e w <;> cases hcv : c e v
        all_goals try exact absurd (hcu.trans hcw.symm) hne
        all_goals simp [hcv, hall] at hall ⊢
      · rw [if_neg hall, mul_zero]
        have h1 : ¬ (c e u = c e v ∧ ∀ i : Fin k, c e (z i) = c e v) := fun h => hall h.2
        have h2 : ¬ (c e w = c e v ∧ ∀ i : Fin k, c e (z i) = c e v) := fun h => hall h.2
        rw [if_neg h1, if_neg h2, sub_self]
    · intro f _ hf
      rw [hagree f hf, sub_self]
    · intro he
      exact absurd (Finset.mem_univ e) he
  simp_rw [hcut, mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (sum_prod_indicator k (fun a => c e a = c e v) x)

/-! ### Part 2: Tree cut theory and exact Steiner distance -/

private noncomputable def treePath {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) : T.Walk a b :=
  (hT.existsUnique_path a b).choose

private lemma treePath_isPath {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (a b : V) :
    (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

private lemma treePath_unique {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (p : T.Walk a b) (hp : p.IsPath) :
    p = treePath hT a b :=
  (hT.existsUnique_path a b).choose_spec.2 p hp

private lemma treePath_self {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (a : V) :
    treePath hT a a = SimpleGraph.Walk.nil :=
  (treePath_unique hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

private lemma treePath_reverse {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (a b : V) :
    (treePath hT a b).reverse = treePath hT b a :=
  treePath_unique hT _ (treePath_isPath hT a b).reverse

private lemma treePath_length_eq_dist {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) :
    (treePath hT a b).length = T.dist a b := by
  obtain ⟨p, hp⟩ := (hT.connected a b).exists_walk_length_eq_dist
  rw [← treePath_unique hT p (p.isPath_of_length_eq_dist hp), hp]

private lemma isTree_not_reachable_deleteEdge_iff {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (e : Sym2 V) (a b : V) :
    ¬ (T.deleteEdges {e}).Reachable a b ↔ e ∈ (treePath hT a b).edges := by
  constructor
  · intro hnr
    by_contra hne
    apply hnr
    have htr : ∀ x y, ∀ (p : T.Walk x y), e ∉ p.edges → (T.deleteEdges {e}).Reachable x y := by
      intro x y p
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q ih =>
        intro hn
        have h1 : e ≠ s(u, v) := fun heq => hn (by simp [heq])
        have h2 : e ∉ q.edges := fun hm => hn (by simp [hm])
        have hadj : (T.deleteEdges {e}).Adj u v := by
          refine ⟨huv, ?_⟩
          simp [h1.symm]
        exact hadj.reachable.trans (ih h2)
    exact htr a b (treePath hT a b) hne
  · intro he ⟨q⟩
    have hq_map : ∀ x y, ∀ (r : (T.deleteEdges {e}).Walk x y),
        ∃ p : T.Walk x y, e ∉ p.edges := by
      intro x y r
      induction r with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons u v w huv q' ih =>
        obtain ⟨p', hp'⟩ := ih
        refine ⟨SimpleGraph.Walk.cons huv.1 p', ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, hp'⟩
        intro hEq
        exact huv.2 ⟨Set.mem_singleton_iff.mpr hEq.symm, huv.1.ne⟩
    obtain ⟨p, hp⟩ := hq_map a b q
    have hpath : p.toPath.val = treePath hT a b :=
      treePath_unique hT p.toPath.val p.toPath.property
    have hmem : e ∈ p.edges := by
      rw [← hpath] at he
      exact p.edges_toPath_subset_edges he
    exact hp hmem

private lemma isTree_deleteEdge_two_comps {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) (u v₁ v₂ : V) :
    ¬ (T.deleteEdges {e}).Reachable u v₁ →
    ¬ (T.deleteEdges {e}).Reachable u v₂ →
    (T.deleteEdges {e}).Reachable v₁ v₂ := by
  intro h1 h2
  have h1' : e ∈ (treePath hT u v₁).edges :=
    (isTree_not_reachable_deleteEdge_iff hT e u v₁).mp h1
  have h2' : e ∈ (treePath hT u v₂).edges :=
    (isTree_not_reachable_deleteEdge_iff hT e u v₂).mp h2
  revert he h1' h2'
  refine Sym2.ind (fun a b => ?_) e
  intro hab ha1 ha2
  have hne : ∀ x y, ∀ (p : T.Walk x y), p.IsPath → s(a, b) ∈ p.edges →
      (T.deleteEdges {s(a, b)}).Reachable x a ∧ (T.deleteEdges {s(a, b)}).Reachable b y ∨
      (T.deleteEdges {s(a, b)}).Reachable x b ∧ (T.deleteEdges {s(a, b)}).Reachable a y := by
    intro x y p
    induction p with
    | nil => intro _ hm; simp at hm
    | @cons w z y hwz q ih =>
      intro hp hm
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hq_path : q.IsPath := hp.of_cons
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
      rcases hm with hEq | hmem
      · have hw_ne : s(a, b) ∉ q.edges := by
          intro hmq
          have hwm : w ∈ q.support := by
            have := SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmq
            have hw_in : w ∈ s(a, b) := by
              rw [hEq]; exact Sym2.mem_mk_left w z
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmq
            · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmq
          exact hnd.1 hwm
        have hq_reach : (T.deleteEdges {s(a, b)}).Reachable z y := by
          by_contra hnr
          have hEqP := treePath_unique hT q hq_path
          rw [isTree_not_reachable_deleteEdge_iff hT, ← hEqP] at hnr
          exact hw_ne hnr
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hq_reach⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hq_reach⟩
      · have hne_e : s(w, z) ≠ s(a, b) := by
          intro hEq
          have hw_in : w ∈ q.support := by
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem
            · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
          exact hnd.1 hw_in
        have hwz_del : (T.deleteEdges {s(a, b)}).Adj w z := ⟨hwz, by simp [hne_e]⟩
        rcases ih hq_path hmem with ⟨hra, hrb⟩ | ⟨hrb, hra⟩
        · exact Or.inl ⟨hwz_del.reachable.trans hra, hrb⟩
        · exact Or.inr ⟨hwz_del.reachable.trans hrb, hra⟩
  have hdisj : ¬ (T.deleteEdges {s(a, b)}).Reachable a b := by
    intro hreach
    have hab' : T.Adj a b := hab
    let p0 : T.Walk a b := SimpleGraph.Walk.cons hab' SimpleGraph.Walk.nil
    have hp : p0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change [a, b].Nodup
      simp [hab'.ne]
    have hEq : treePath hT a b = p0 := (treePath_unique hT p0 hp).symm
    have hmem : s(a, b) ∈ (treePath hT a b).edges := by
      rw [hEq]; exact List.mem_cons_self
    exact (isTree_not_reachable_deleteEdge_iff hT s(a, b) a b).mpr hmem hreach
  rcases hne u v₁ (treePath hT u v₁) (treePath_isPath hT u v₁) ha1 with ⟨hua, hbv1⟩ | ⟨hub, hav1⟩
  · rcases hne u v₂ (treePath hT u v₂) (treePath_isPath hT u v₂) ha2 with ⟨_, hbv2⟩ | ⟨hub, _⟩
    · exact hbv1.symm.trans hbv2
    · exact absurd (hua.symm.trans hub) hdisj
  · rcases hne u v₂ (treePath hT u v₂) (treePath_isPath hT u v₂) ha2 with ⟨hua, _⟩ | ⟨_, hav2⟩
    · exact absurd (hua.symm.trans hub) hdisj
    · exact hav1.symm.trans hav2

private lemma isTree_deleteEdge_not_reachable_of_adj {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hab : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable a b := by
  have hp : (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hab.ne]
  have hEq := treePath_unique hT _ hp
  exact (isTree_not_reachable_deleteEdge_iff hT s(a, b) a b).mpr (by rw [← hEq]; simp)

private lemma isTree_reachable_deleteEdge_iff_same_side {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hab : T.Adj a b) (v : V) :
    (T.deleteEdges {s(a, b)}).Reachable b v ↔ ¬ (T.deleteEdges {s(a, b)}).Reachable a v := by
  constructor
  · intro hbv hav
    exact isTree_deleteEdge_not_reachable_of_adj hT hab (hav.trans hbv.symm)
  · intro hnav
    exact isTree_deleteEdge_two_comps hT hab a b v
      (isTree_deleteEdge_not_reachable_of_adj hT hab) hnav

private lemma isTree_adj_reachable_other_edge {V : Type} {T : SimpleGraph V}
    {a b : V} (hab : T.Adj a b) {e : Sym2 V} (he : e ≠ s(a, b)) (v : V) :
    (T.deleteEdges {e}).Reachable a v ↔ (T.deleteEdges {e}).Reachable b v := by
  have hdel : (T.deleteEdges {e}).Adj a b := ⟨hab, by simp [he.symm]⟩
  exact ⟨fun h => hdel.symm.reachable.trans h, fun h => hdel.reachable.trans h⟩

private lemma subgraph_walk_map_edges {V : Type} {T : SimpleGraph V} {H : T.Subgraph}
    {x y : H.verts} (p : H.coe.Walk x y) :
    ∀ e ∈ (p.map H.hom).edges, e ∈ H.edgeSet := by
  induction p with
  | nil => intro e he; simp at he
  | @cons u v w huv q ih =>
    intro e he
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact huv
    · exact ih e hmem

private theorem part2_steinerDist_eq_cut_ncard :
    ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → ∀ (k : ℕ), 1 ≤ k → ∀ (s : Fin k → V),
        steinerDist T s =
          {e ∈ T.edgeSet | ∃ i j : Fin k, ¬ (T.deleteEdges {e}).Reachable (s i) (s j)}.ncard := by
  intro V _ T hT k hk s
  let S : Set (Sym2 V) :=
    {e ∈ T.edgeSet | ∃ i j : Fin k, ¬ (T.deleteEdges {e}).Reachable (s i) (s j)}
  let i0 : Fin k := ⟨0, hk⟩
  -- Build the union-of-paths subgraph H
  let H : T.Subgraph := {
    verts := {v | ∃ i : Fin k, v ∈ (treePath hT (s i0) (s i)).support}
    Adj := fun u v => ∃ i : Fin k, s(u, v) ∈ (treePath hT (s i0) (s i)).edges
    adj_sub := by
      rintro u v ⟨i, hi⟩
      exact SimpleGraph.Walk.adj_of_mem_edges (treePath hT (s i0) (s i)) hi
    edge_vert := by
      rintro u v ⟨i, hi⟩
      exact ⟨i, SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hi⟩
    symm := ⟨fun u v ⟨i, hi⟩ => ⟨i, by rw [Sym2.eq_swap]; exact hi⟩⟩
  }
  have hH_mem : ∀ i : Fin k, s i ∈ H.verts := fun i =>
    ⟨i, SimpleGraph.Walk.end_mem_support _⟩
  have hH_conn : H.Connected := by
    refine { coe := { nonempty := ⟨⟨s i0, hH_mem i0⟩⟩, preconnected := ?_ } }
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hto0 : ∀ (w : V) (hw : w ∈ H.verts), H.coe.Reachable ⟨s i0, hH_mem i0⟩ ⟨w, hw⟩ := by
      intro w ⟨i, hi⟩
      let p := (treePath hT (s i0) (s i)).takeUntil w hi
      have hwalk : ∀ {a b : V} (q : T.Walk a b) (ha : a ∈ H.verts) (hb : b ∈ H.verts),
          (∀ e ∈ q.edges, e ∈ H.edgeSet) → H.coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy r ih =>
          intro ha hb hsub
          have hexy : s(x, y) ∈ H.edgeSet := hsub s(x, y) (by simp)
          have hy : y ∈ H.verts := H.edge_vert (H.symm.symm _ _ hexy)
          have hadj : H.coe.Adj ⟨x, ha⟩ ⟨y, hy⟩ := hexy
          exact hadj.reachable.trans (ih hy hb (fun e he => hsub e (by simp [he])))
      refine hwalk p (hH_mem i0) ⟨i, hi⟩ fun e he => ?_
      have he' : e ∈ (treePath hT (s i0) (s i)).edges :=
        SimpleGraph.Walk.edges_takeUntil_subset_edges _ hi he
      revert he'
      refine Sym2.ind (fun a b => ?_) e
      intro hab
      exact ⟨i, hab⟩
    exact (hto0 u hu).symm.trans (hto0 v hv)
  have hH_sub_S : H.edgeSet ⊆ S := by
    intro e he
    revert he
    refine Sym2.ind (fun a b => ?_) e
    intro ⟨i, hi⟩
    refine ⟨SimpleGraph.Walk.adj_of_mem_edges _ hi, i0, i, ?_⟩
    exact (isTree_not_reachable_deleteEdge_iff hT s(a, b) (s i0) (s i)).mpr hi
  have hne_set : {m : ℕ | ∃ G : T.Subgraph, G.Connected ∧ (∀ i, s i ∈ G.verts) ∧ G.edgeSet.ncard = m}.Nonempty :=
    ⟨H.edgeSet.ncard, H, hH_conn, hH_mem, rfl⟩
  refine le_antisymm ?_ ?_
  · calc steinerDist T s
        ≤ H.edgeSet.ncard := Nat.sInf_le ⟨H, hH_conn, hH_mem, rfl⟩
      _ ≤ S.ncard := Set.ncard_le_ncard hH_sub_S (Set.toFinite S)
  · rcases Nat.sInf_mem hne_set with ⟨G, hG_conn, hG_mem, hG_card⟩
    unfold steinerDist
    rw [← hG_card]
    refine Set.ncard_le_ncard ?_ (Set.toFinite G.edgeSet)
    intro e ⟨_, i, j, hnr⟩
    by_contra hne
    obtain ⟨p⟩ := hG_conn ⟨s i, hG_mem i⟩ ⟨s j, hG_mem j⟩
    have hp_no_e : e ∉ (p.map G.hom).edges := fun hm =>
      hne (subgraph_walk_map_edges p e hm)
    have hEq : treePath hT (s i) (s j) = (p.map G.hom).toPath.val :=
      (treePath_unique hT (p.map G.hom).toPath.val (p.map G.hom).toPath.property).symm
    rw [isTree_not_reachable_deleteEdge_iff hT, hEq] at hnr
    exact hp_no_e ((p.map G.hom).edges_toPath_subset_edges hnr)

private lemma steinerDist_eq_of_range_eq {V : Type} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (s₁ : Fin k₁ → V) (s₂ : Fin k₂ → V) (hr : Set.range s₁ = Set.range s₂) :
    steinerDist T s₁ = steinerDist T s₂ := by
  rw [part2_steinerDist_eq_cut_ncard V T hT k₁ hk₁ s₁,
      part2_steinerDist_eq_cut_ncard V T hT k₂ hk₂ s₂]
  congr 1
  ext e
  constructor
  · rintro ⟨he, i, j, hnr⟩
    have hi : s₁ i ∈ Set.range s₂ := hr ▸ Set.mem_range_self i
    have hj : s₁ j ∈ Set.range s₂ := hr ▸ Set.mem_range_self j
    rcases hi with ⟨i', hi'⟩
    rcases hj with ⟨j', hj'⟩
    exact ⟨he, i', j', by rwa [hi', hj']⟩
  · rintro ⟨he, i, j, hnr⟩
    have hi : s₂ i ∈ Set.range s₁ := hr.symm ▸ Set.mem_range_self i
    have hj : s₂ j ∈ Set.range s₁ := hr.symm ▸ Set.mem_range_self j
    rcases hi with ⟨i', hi'⟩
    rcases hj with ⟨j', hj'⟩
    exact ⟨he, i', j', by rwa [hi', hj']⟩

/-! ### Part 2.5: Gradient formula and edge cut sum formula -/

private lemma pderiv_prod_X {V K : Type} [DecidableEq V] [CommRing K]
    {ι : Type} [DecidableEq ι] (t : Finset ι) (f : ι → V) (u : V) :
    MvPolynomial.pderiv u (∏ i ∈ t, (MvPolynomial.X (f i) : MvPolynomial V K)) =
      ∑ j ∈ t, if f j = u then ∏ i ∈ t.erase j, MvPolynomial.X (f i) else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih,
        Finset.sum_insert ha, Finset.mul_sum, Finset.erase_insert ha]
    congr 1
    · by_cases hfa : f a = u
      · subst hfa
        simp
      · simp [MvPolynomial.pderiv_X_of_ne hfa, hfa]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja.symm]
      by_cases hfj : f j = u
      · simp only [hfj, ↓reduceIte]
        rw [Finset.prod_insert (by simp [ha])]
      · simp [hfj]

private lemma eval_pderiv_steinerPoly {V K : Type} [Fintype V] [DecidableEq V]
    [CommRing K] {T : SimpleGraph V} (hT : T.IsTree) (m : ℕ) (x : V → K) (u : V) :
    MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly K T (m + 1))) =
      ((m + 1 : ℕ) : K) *
        ∑ w : Fin m → V, (steinerDist T (Fin.cons u w) : K) * ∏ i : Fin m, x (w i) := by
  simp only [steinerPoly, map_sum, MvPolynomial.pderiv_C_mul, pderiv_prod_X,
    map_mul, MvPolynomial.eval_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (m + 1),
      (∑ s : Fin (m + 1) → V,
        (steinerDist T s : K) *
          MvPolynomial.eval x
            (if s j = u then ∏ i ∈ Finset.univ.erase j, MvPolynomial.X (s i) else 0)) =
      ∑ w : Fin m → V, (steinerDist T (Fin.cons u w) : K) * ∏ i : Fin m, x (w i) := by
    intro j
    let eqv : (V × (Fin m → V)) ≃ (Fin (m + 1) → V) := {
      toFun := fun p => @Fin.insertNth m (fun _ => V) j p.1 p.2
      invFun := fun s => (s j, @Fin.removeNth m (fun _ => V) j s)
      left_inv := fun ⟨v, w⟩ => by
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => V) j v w) ?_
        exact @Fin.removeNth_insertNth m (fun _ => V) j v w
      right_inv := fun s => @Fin.insertNth_self_removeNth m (fun _ => V) j s
    }
    rw [← Equiv.sum_comp eqv]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hself : eqv (u, w) j = u := by
        change @Fin.insertNth m (fun _ => V) j u w j = u
        exact @Fin.insertNth_apply_same m (fun _ => V) j u w
      rw [if_pos hself]
      have hdist : steinerDist T (eqv (u, w)) = steinerDist T (Fin.cons u w) := by
        refine steinerDist_eq_of_range_eq hT (Nat.succ_pos m) (Nat.succ_pos m) _ _ ?_
        ext y
        simp only [Set.mem_range, eqv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hij : i = j
          · subst hij
            rw [Fin.insertNth_apply_same] at hi
            exact ⟨0, by simpa using hi⟩
          · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
            rw [← hr, Fin.insertNth_apply_succAbove] at hi
            exact ⟨r.succ, by simpa using hi⟩
        · rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact ⟨j, by rw [Fin.insertNth_apply_same]; simpa using hi⟩
          | succ r => exact ⟨j.succAbove r, by rw [Fin.insertNth_apply_succAbove]; simpa using hi⟩
      rw [hdist]
      congr 1
      rw [map_prod]
      have herase : (Finset.univ.erase j) = Finset.univ.map j.succAboveEmb := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Fin.succAboveEmb_apply, true_and]
        exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨r, hr⟩ => hr ▸ Fin.succAbove_ne j r⟩
      rw [herase, Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [eqv, Fin.insertNth_apply_succAbove]
    · intro v _ hvu
      refine Finset.sum_eq_zero fun w _ => ?_
      have hne : eqv (v, w) j ≠ u := by simpa [eqv, Fin.insertNth_apply_same] using hvu
      rw [if_neg hne, map_zero, mul_zero]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

private lemma edge_cut_sum_formula {V K : Type} [Fintype V] [CommRing K]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] (m : ℕ) (x : V → K) (u : V) :
    (∑ w : Fin m → V, (steinerDist T (Fin.cons u w) : K) * ∏ i : Fin m, x (w i)) =
      ∑ e ∈ T.edgeFinset,
        ((∑ v : V, x v) ^ m - (sideSum T e u x) ^ m) := by
  have hdist : ∀ w : Fin m → V,
      (steinerDist T (Fin.cons u w) : K) =
        ∑ e ∈ T.edgeFinset,
          (1 - if ∀ i : Fin m, (T.deleteEdges {e}).Reachable u (w i) then (1 : K) else 0) := by
    intro w
    let sw : Fin (m + 1) → V := Fin.cons u w
    rw [part2_steinerDist_eq_cut_ncard V T hT (m + 1) (Nat.succ_pos m) sw]
    let F := T.edgeFinset.filter (fun e =>
      ∃ i j : Fin (m + 1), ¬ (T.deleteEdges {e}).Reachable (sw i) (sw j))
    have hcard : ({e ∈ T.edgeSet |
        ∃ i j : Fin (m + 1), ¬ (T.deleteEdges {e}).Reachable (sw i) (sw j)}).ncard =
        F.card := by
      rw [← Set.ncard_coe_finset F]
      congr 1
      ext e
      simp [F, SimpleGraph.mem_edgeFinset]
    rw [hcard]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, F]
    refine Finset.sum_congr rfl fun e he => ?_
    have hiff : (∃ i j : Fin (m + 1),
        ¬ (T.deleteEdges {e}).Reachable (sw i) (sw j)) ↔
        ¬ (∀ i : Fin m, (T.deleteEdges {e}).Reachable u (w i)) := by
      constructor
      · rintro ⟨i, j, hnr⟩ hall
        have hi : (T.deleteEdges {e}).Reachable u (sw i) := by
          cases i using Fin.cases with
          | zero => exact SimpleGraph.Reachable.refl _
          | succ r => exact hall r
        have hj : (T.deleteEdges {e}).Reachable u (sw j) := by
          cases j using Fin.cases with
          | zero => exact SimpleGraph.Reachable.refl _
          | succ r => exact hall r
        exact hnr (hi.symm.trans hj)
      · intro hna
        push Not at hna
        rcases hna with ⟨r, hr⟩
        exact ⟨0, r.succ, by change ¬ (T.deleteEdges {e}).Reachable u (w r); exact hr⟩
    by_cases hall : ∀ i : Fin m, (T.deleteEdges {e}).Reachable u (w i)
    · rw [if_neg (mt hiff.mp (not_not.mpr hall)), if_pos hall, sub_self, Nat.cast_zero]
    · rw [if_pos (hiff.mpr hall), if_neg hall, sub_zero, Nat.cast_one]
  simp_rw [hdist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [← Fintype.prod_sum (fun (_ : Fin m) (v : V) => x v)]
    simp [Finset.prod_const]
  · exact sum_prod_indicator m (fun v => (T.deleteEdges {e}).Reachable u v) x

private lemma edge_diff_formula {V K : Type} [Fintype V] [CommRing K]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] (m : ℕ) (x : V → K)
    {a b : V} (hab : T.Adj a b) :
    (∑ w : Fin m → V, (steinerDist T (Fin.cons a w) : K) * ∏ i : Fin m, x (w i)) -
    (∑ w : Fin m → V, (steinerDist T (Fin.cons b w) : K) * ∏ i : Fin m, x (w i)) =
      (sideSum T s(a, b) b x) ^ m - (sideSum T s(a, b) a x) ^ m := by
  rw [edge_cut_sum_formula hT m x a, edge_cut_sum_formula hT m x b, ← Finset.sum_sub_distrib]
  have he : s(a, b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
  rw [Finset.sum_eq_single s(a, b)]
  · ring
  · intro f _ hne
    have hEq : sideSum T f a x = sideSum T f b x := by
      unfold sideSum
      refine Finset.sum_congr rfl fun v _ => ?_
      have := isTree_adj_reachable_other_edge hab hne v
      by_cases ha : (T.deleteEdges {f}).Reachable a v
      · rw [if_pos ha, if_pos (this.mp ha)]
      · rw [if_neg ha, if_neg (mt this.mpr ha)]
    rw [hEq, sub_self]
  · intro h; exact absurd he h

/-! ### Part 3: Complex counterexample for `k = 6` and every 351-vertex tree -/

private lemma dist_parent_step {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) (hv : v ≠ r) :
    ∃ p : V, T.Adj v p ∧ T.dist r p + 1 = T.dist r v ∧
      p = (treePath hT v r).snd := by
  let q := treePath hT v r
  have hlen : 0 < q.length := by
    rw [treePath_length_eq_dist hT v r]
    exact Nat.pos_of_ne_zero fun h => hv (by
      have := (hT.connected v r).dist_eq_zero_iff.mp h
      exact this)
  have hnd : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hv
  let p := q.snd
  have hvp : T.Adj v p := q.adj_snd hnd
  have htail_eq : q.tail = treePath hT p r :=
    treePath_unique hT q.tail ((treePath_isPath hT v r).tail)
  have hd : T.dist r p + 1 = T.dist r v := by
    rw [T.dist_comm (u := r) (v := p), T.dist_comm (u := r) (v := v),
        ← treePath_length_eq_dist hT p r, ← treePath_length_eq_dist hT v r, ← htail_eq]
    exact SimpleGraph.Walk.length_tail_add_one hnd
  exact ⟨p, hvp, hd, rfl⟩

private lemma treePath_take_prefix {V : Type} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {r v w : V} (hv : v ∈ (treePath hT r w).support) :
    (treePath hT r w).takeUntil v hv = treePath hT r v :=
  treePath_unique hT _ ((treePath_isPath hT r w).takeUntil hv)

private lemma treePath_cons_eq {V : Type} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (hab : T.Adj a b) (hd : T.dist r b = T.dist r a + 1) :
    treePath hT r b = (treePath hT r a).concat hab := by
  refine (treePath_unique hT ((treePath hT r a).concat hab) ?_).symm
  refine SimpleGraph.Walk.IsPath.concat (treePath_isPath hT r a) ?_ hab
  intro hb
  have hpre : (treePath hT r a).takeUntil b hb = treePath hT r b := treePath_take_prefix hT hb
  have hle : T.dist r b ≤ T.dist r a := by
    rw [← treePath_length_eq_dist hT r b, ← treePath_length_eq_dist hT r a, ← hpre]
    exact SimpleGraph.Walk.length_takeUntil_le_length _ hb
  omega

private theorem part3_complex_ce :
    ∀ (T : SimpleGraph (Fin 351)),
      T.IsTree →
        ∃ x : Fin 351 → ℂ,
          x ≠ 0 ∧
          (∑ u : Fin 351, x u) = 1 ∧
          (∀ u : Fin 351,
            MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℂ T 6)) = 0) ∧
          (∀ u : Fin 351,
            (∑ w : Fin 5 → Fin 351,
              (steinerDist T (Fin.cons u w) : ℂ) * ∏ i : Fin 5, x (w i)) = 0) := by
  intro T hT
  let r : Fin 351 := 0
  let parent : Fin 351 → Fin 351 := fun v =>
    if v = r then r else (treePath hT v r).snd
  have hpar_adj : ∀ v : Fin 351, v ≠ r → T.Adj v (parent v) := by
    intro v hv
    obtain ⟨p, hvp, _, hp⟩ := dist_parent_step hT r v hv
    simpa [parent, hv, hp] using hvp
  have hpar_dist : ∀ v : Fin 351, v ≠ r → T.dist r (parent v) + 1 = T.dist r v := by
    intro v hv
    obtain ⟨p, _, hd, hp⟩ := dist_parent_step hT r v hv
    simpa [parent, hv, hp] using hd
  have hpar_eq_of_adj_dist : ∀ {a b : Fin 351}, T.Adj a b → T.dist r b = T.dist r a + 1 →
      parent b = a := by
    intro a b hab hd
    have hbr : b ≠ r := by
      intro h; subst h; simp at hd
    have hpath := treePath_cons_eq hT hab hd
    have hrev : treePath hT b r = SimpleGraph.Walk.cons hab.symm (treePath hT a r) := by
      rw [← treePath_reverse hT r b, hpath, SimpleGraph.Walk.reverse_concat,
          treePath_reverse hT r a]
    simp [parent, hbr, hrev]
  have hpar_last_edge : ∀ (v : Fin 351) (hv : v ≠ r),
      treePath hT r v = (treePath hT r (parent v)).concat (hpar_adj v hv).symm := by
    intro v hv
    exact treePath_cons_eq hT (hpar_adj v hv).symm (hpar_dist v hv).symm
  -- Subtree of v rooted at r
  let subtree : Fin 351 → Set (Fin 351) := fun v => {w | v ∈ (treePath hT r w).support}
  have hmem_self : ∀ v, v ∈ subtree v := fun v => SimpleGraph.Walk.end_mem_support _
  have hsub_root : ∀ w, w ∈ subtree r := fun w => SimpleGraph.Walk.start_mem_support _
  have hsub_iff_not_reach : ∀ (v : Fin 351) (hv : v ≠ r) (w : Fin 351),
      w ∈ subtree v ↔ ¬ (T.deleteEdges {s(v, parent v)}).Reachable r w := by
    intro v hv w
    rw [isTree_not_reachable_deleteEdge_iff hT]
    constructor
    · intro hvw
      have hpre := treePath_take_prefix hT hvw
      have he : s(v, parent v) ∈ (treePath hT r v).edges := by
        rw [hpar_last_edge v hv, SimpleGraph.Walk.edges_concat]
        simp [Sym2.eq_swap]
      rw [← hpre] at he
      exact SimpleGraph.Walk.edges_takeUntil_subset_edges _ hvw he
    · intro he
      have hmem := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
      exact hmem
  -- Parent-child partition of subtree v
  let children : Fin 351 → Finset (Fin 351) := fun v =>
    Finset.univ.filter fun c => c ≠ r ∧ parent c = v
  have hchild_mem_sub : ∀ {v c w : Fin 351}, c ∈ children v → w ∈ subtree c → w ∈ subtree v := by
    intro v c w hc hwc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hcr, hpc⟩
    have hpre := treePath_take_prefix hT hwc
    have hvc : v ∈ (treePath hT r c).support := by
      rw [hpar_last_edge c hcr, SimpleGraph.Walk.support_concat, ← hpc]
      simp [SimpleGraph.Walk.end_mem_support]
    rw [← hpre] at hvc
    exact SimpleGraph.Walk.support_takeUntil_subset_support _ hwc hvc
  have hsub_decomp : ∀ v w : Fin 351,
      w ∈ subtree v ↔ w = v ∨ ∃ c ∈ children v, w ∈ subtree c := by
    intro v w
    constructor
    · intro hvw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        have hspec : ∃ u, u ∈ (treePath hT r w).support ∧ u ≠ r ∧ parent u = v := by
          -- Walk back from w to v along parent
          have hdesc : ∀ (d : ℕ) (u : Fin 351), T.dist r u - T.dist r v = d →
              u ∈ subtree v → u ≠ v → ∃ c, c ∈ subtree v ∧ u ∈ subtree c ∧ c ≠ r ∧ parent c = v := by
            intro d
            induction d with
            | zero =>
              intro u hd huv hne
              have hpre := treePath_take_prefix hT huv
              have hlt : T.dist r v < T.dist r u := by
                rw [← treePath_length_eq_dist hT r v, ← treePath_length_eq_dist hT r u, ← hpre]
                exact SimpleGraph.Walk.length_takeUntil_lt_length huv hne.symm
              omega
            | succ d ih =>
              intro u hd huv hne
              have hur : u ≠ r := by
                intro h; subst h
                have hpre := treePath_take_prefix hT huv
                have hle : T.dist r v ≤ T.dist r r := by
                  rw [← treePath_length_eq_dist hT r v, ← treePath_length_eq_dist hT r r, ← hpre]
                  exact SimpleGraph.Walk.length_takeUntil_le_length _ huv
                simp at hle
                exact hne (hle.resolve_right (not_not.mpr (hT.connected r v)))
              by_cases hpu : parent u = v
              · exact ⟨u, huv, hmem_self u, hur, hpu⟩
              · have hp_sub : parent u ∈ subtree v := by
                  have hlast := hpar_last_edge u hur
                  have : v ∈ (treePath hT r (parent u)).support := by
                    change v ∈ (treePath hT r u).support at huv
                    rw [hlast, SimpleGraph.Walk.support_concat] at huv
                    rw [List.mem_append, List.mem_singleton] at huv
                    exact huv.resolve_right hne.symm
                  exact this
                have hd' : T.dist r (parent u) - T.dist r v = d := by
                  have := hpar_dist u hur
                  have hpre := treePath_take_prefix hT hp_sub
                  have hle : T.dist r v ≤ T.dist r (parent u) := by
                    rw [← treePath_length_eq_dist hT r v, ← treePath_length_eq_dist hT r (parent u), ← hpre]
                    exact SimpleGraph.Walk.length_takeUntil_le_length _ hp_sub
                  omega
                obtain ⟨c, hcv, hpc, hcr, hpcv⟩ := ih (parent u) hd' hp_sub hpu
                refine ⟨c, hcv, ?_, hcr, hpcv⟩
                change c ∈ (treePath hT r u).support
                rw [hpar_last_edge u hur, SimpleGraph.Walk.support_concat]
                exact List.mem_append_left _ hpc
          obtain ⟨c, _, hwc, hcr, hpcv⟩ := hdesc (T.dist r w - T.dist r v) w rfl hvw hwv
          exact ⟨c, hwc, hcr, hpcv⟩
        rcases hspec with ⟨c, hwc, hcr, hpcv⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr, hpcv⟩, hwc⟩
    · rintro (rfl | ⟨c, hc, hwc⟩)
      · exact hmem_self w
      · exact hchild_mem_sub hc hwc
  have hchild_disj : ∀ {v c₁ c₂ w : Fin 351},
      c₁ ∈ children v → c₂ ∈ children v → w ∈ subtree c₁ → w ∈ subtree c₂ → c₁ = c₂ := by
    intro v c₁ c₂ w hc₁ hc₂ h1 h2
    rcases (Finset.mem_filter.mp hc₁).2 with ⟨hc₁r, hpc₁⟩
    rcases (Finset.mem_filter.mp hc₂).2 with ⟨hc₂r, hpc₂⟩
    have hpre1 := treePath_take_prefix hT h1
    have hpre2 := treePath_take_prefix hT h2
    have hd_eq : T.dist r c₁ = T.dist r c₂ := by
      have h1d := hpar_dist c₁ hc₁r
      have h2d := hpar_dist c₂ hc₂r
      rw [hpc₁] at h1d; rw [hpc₂] at h2d; omega
    have hlen_eq : (treePath hT r c₁).length = (treePath hT r c₂).length := by
      rw [treePath_length_eq_dist hT, treePath_length_eq_dist hT, hd_eq]
    have hp1 : (treePath hT r c₁).support.IsPrefix (treePath hT r w).support := by
      rw [← hpre1]; exact SimpleGraph.Walk.support_takeUntil_prefix_support _ h1
    have hp2 : (treePath hT r c₂).support.IsPrefix (treePath hT r w).support := by
      rw [← hpre2]; exact SimpleGraph.Walk.support_takeUntil_prefix_support _ h2
    have hsup_eq : (treePath hT r c₁).support = (treePath hT r c₂).support := by
      have hlen_sup : (treePath hT r c₁).support.length = (treePath hT r c₂).support.length := by
        simp [SimpleGraph.Walk.length_support, hlen_eq]
      rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h | h
      · exact h.eq_of_length hlen_sup
      · exact (h.eq_of_length hlen_sup.symm).symm
    have hl1 := SimpleGraph.Walk.getLast_support (treePath hT r c₁)
    have hl2 := SimpleGraph.Walk.getLast_support (treePath hT r c₂)
    calc c₁ = (treePath hT r c₁).support.getLast (SimpleGraph.Walk.support_ne_nil _) := hl1.symm
      _ = (treePath hT r c₂).support.getLast (SimpleGraph.Walk.support_ne_nil _) := by congr 1
      _ = c₂ := hl2
  have hnot_child_self : ∀ v : Fin 351, ∀ c ∈ children v, v ∉ subtree c := by
    intro v c hc hvc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hcr, hpc⟩
    have hpre := treePath_take_prefix hT hvc
    have h1 := hpar_dist c hcr
    rw [hpc] at h1
    have hle' : T.dist r c ≤ T.dist r v := by
      rw [← treePath_length_eq_dist hT r c, ← treePath_length_eq_dist hT r v, ← hpre]
      exact SimpleGraph.Walk.length_takeUntil_le_length _ hvc
    omega
  -- Define 5th root of unity and weights in Q(zeta_5)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ5 : ζ ^ 5 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 = 1
    rw [← Complex.exp_nat_mul]
    have : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp only [ζ] at hre
    rw [show (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hpos : 0 < 2 * Real.pi / 5 := by positivity
    have hlt : 2 * Real.pi / 5 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / 5) < 1 := by
      have h1 : Real.cos (2 * Real.pi / 5) ≤ 1 := Real.cos_le_one _
      refine lt_of_le_of_ne h1 fun heq => ?_
      rw [Real.cos_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hk1 : (k : ℝ) = 1 / 5 := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
        nlinarith
      have : (0 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast this
      omega
    linarith
  have hcyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
    rw [hζ5, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne)
  let a1 : ℂ := -ζ - ζ ^ 3
  let a2 : ℂ := -ζ - ζ ^ 2
  let a0 : ℂ := (1 / 2 : ℂ)
  have ha1_inv : (1 + ζ) * a1 = 1 := by
    change (1 + ζ) * (-ζ - ζ ^ 3) = 1
    linear_combination -hcyc
  have ha2_inv : (1 + ζ ^ 2) * a2 = 1 := by
    change (1 + ζ ^ 2) * (-ζ - ζ ^ 2) = 1
    linear_combination -hcyc
  have ha1_ne : a1 ≠ 0 := fun h => by rw [h, mul_zero] at ha1_inv; exact zero_ne_one ha1_inv
  have ha2_ne : a2 ≠ 0 := fun h => by rw [h, mul_zero] at ha2_inv; exact zero_ne_one ha2_inv
  have ha0_ne : a0 ≠ 0 := by norm_num [a0]
  have ha1_eq : (1 - a1) ^ 5 = a1 ^ 5 := by
    have h : 1 - a1 = ζ * a1 := by
      change 1 - (-ζ - ζ ^ 3) = ζ * (-ζ - ζ ^ 3)
      linear_combination hcyc
    rw [h, mul_pow, hζ5, one_mul]
  have ha2_eq : (1 - a2) ^ 5 = a2 ^ 5 := by
    have h : 1 - a2 = ζ ^ 2 * a2 := by
      change 1 - (-ζ - ζ ^ 2) = ζ ^ 2 * (-ζ - ζ ^ 2)
      linear_combination hcyc
    rw [h, mul_pow, ← pow_mul, show (2 : ℕ) * 5 = 5 * 2 by norm_num, pow_mul, hζ5, one_pow, one_mul]
  have ha0_eq : (1 - a0) ^ 5 = a0 ^ 5 := by norm_num [a0]
  have ha1_pow5 : a1 ^ 5 = 8 + 5 * ζ ^ 2 + 5 * ζ ^ 3 := by
    change (-ζ - ζ ^ 3) ^ 5 = 8 + 5 * ζ ^ 2 + 5 * ζ ^ 3
    linear_combination (-ζ ^ 11 + ζ ^ 10 - 5 * ζ ^ 9 + 5 * ζ ^ 8 - 10 * ζ ^ 7 + 9 * ζ ^ 6 - 9 * ζ ^ 5 + 5 * ζ ^ 4 - 5 * ζ ^ 2 + 8 * ζ - 8) * hcyc
  have ha2_pow5 : a2 ^ 5 = 3 - 5 * ζ ^ 2 - 5 * ζ ^ 3 := by
    change (-ζ - ζ ^ 2) ^ 5 = 3 - 5 * ζ ^ 2 - 5 * ζ ^ 3
    linear_combination (-ζ ^ 6 - 4 * ζ ^ 5 - 5 * ζ ^ 4 + 5 * ζ ^ 2 + 3 * ζ - 3) * hcyc
  have hsum_zero : 31 * (1 - a1 ^ 5) + 31 * (1 - a2 ^ 5) + 288 * (1 - a0 ^ 5) = 0 := by
    rw [ha1_pow5, ha2_pow5]
    norm_num [a0]
    ring
  -- Assign cut values to non-root vertices via a bijection with Fin 350
  have hcard : Fintype.card {v : Fin 351 // v ≠ r} = 350 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin 351 // x = r} = 1 := Fintype.card_unique
    omega
  let eqv : {v : Fin 351 // v ≠ r} ≃ Fin 350 := Fintype.equivFinOfCardEq hcard
  let sval : Fin 350 → ℂ := fun i =>
    if i.val < 31 then a1 else if i.val < 62 then a2 else a0
  let s : Fin 351 → ℂ := fun v =>
    if h : v = r then 1 else sval (eqv ⟨v, h⟩)
  let x : Fin 351 → ℂ := fun v => s v - ∑ c ∈ children v, s c
  have hsub_sum : ∀ v : Fin 351,
      (∑ w ∈ Finset.univ.filter (fun w => w ∈ subtree v), x w) = s v := by
    have haux : ∀ (d : ℕ) (v : Fin 351), 351 - T.dist r v = d →
        (∑ w ∈ Finset.univ.filter (fun w => w ∈ subtree v), x w) = s v := by
      intro d
      induction d with
      | zero =>
        intro v hd
        have hd_lt : T.dist r v < 351 := by
          have := (treePath_isPath hT r v).support_nodup.length_le_card
          rw [SimpleGraph.Walk.length_support, treePath_length_eq_dist hT, Fintype.card_fin] at this
          omega
        omega
      | succ d ih =>
        intro v hd
        have hch_eq : ∀ c ∈ children v,
            (∑ w ∈ Finset.univ.filter (fun w => w ∈ subtree c), x w) = s c := by
          intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨hcr, hpc⟩
          have hdc := hpar_dist c hcr
          rw [hpc] at hdc
          have hd_lt : T.dist r c < 351 := by
            have := (treePath_isPath hT r c).support_nodup.length_le_card
            rw [SimpleGraph.Walk.length_support, treePath_length_eq_dist hT, Fintype.card_fin] at this
            omega
          exact ih c (by omega)
        have hpart : Finset.univ.filter (fun w => w ∈ subtree v) =
            insert v ((children v).biUnion fun c => Finset.univ.filter (fun w => w ∈ subtree c)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_biUnion]
          exact hsub_decomp v w
        rw [hpart, Finset.sum_insert]
        · rw [Finset.sum_biUnion]
          · rw [Finset.sum_congr rfl hch_eq]
            simp [x]
          · intro c₁ hc₁ c₂ hc₂ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro w h1 h2
            exact hne (hchild_disj hc₁ hc₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
        · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          exact fun c hc => hnot_child_self v c hc
    intro v
    exact haux (351 - T.dist r v) v rfl
  have hS : (∑ u : Fin 351, x u) = 1 := by
    have h := hsub_sum r
    have huniv : Finset.univ.filter (fun w => w ∈ subtree r) = Finset.univ := by
      ext w; simp [hsub_root w]
    rw [huniv] at h
    simpa [s] using h
  -- x ≠ 0: pick vertex of maximum distance from r; it has no children and is ≠ r
  have hx_ne : x ≠ 0 := by
    obtain ⟨vm, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 351))
      (fun v => T.dist r v) ⟨r, Finset.mem_univ r⟩
    have hvm_ne : vm ≠ r := by
      intro h; subst h
      have h1 := hmax (1 : Fin 351) (Finset.mem_univ 1)
      have h0 : T.dist r 1 = 0 := by simpa using h1
      have : (1 : Fin 351) = r := ((hT.connected r 1).dist_eq_zero_iff.mp h0).symm
      exact absurd this (by decide)
    have hno_ch : children vm = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc => ?_
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcr, hpc⟩
      have h1 := hpar_dist c hcr
      rw [hpc] at h1
      have h2 := hmax c (Finset.mem_univ c)
      omega
    have hxv : x vm = sval (eqv ⟨vm, hvm_ne⟩) := by simp [x, hno_ch, s, hvm_ne]
    have hsv_ne : sval (eqv ⟨vm, hvm_ne⟩) ≠ 0 := by
      dsimp only [sval]
      split_ifs
      · exact ha1_ne
      · exact ha2_ne
      · exact ha0_ne
    intro hz
    exact hsv_ne (by rw [← hxv, hz]; rfl)
  -- Contracted sum = 0 for every u
  have hcontract : ∀ u : Fin 351,
      (∑ w : Fin 5 → Fin 351,
        (steinerDist T (Fin.cons u w) : ℂ) * ∏ i : Fin 5, x (w i)) = 0 := by
    intro u
    rw [edge_cut_sum_formula hT 5 x u, hS, one_pow]
    -- Bijection between non-root vertices and edgeFinset
    let ef : {v : Fin 351 // v ≠ r} → Sym2 (Fin 351) := fun v => s(v.1, parent v.1)
    have hef_mem : ∀ v : {v : Fin 351 // v ≠ r}, ef v ∈ T.edgeFinset := fun v =>
      SimpleGraph.mem_edgeFinset.mpr (hpar_adj v.1 v.2)
    have hef_inj : Function.Injective ef := by
      intro v₁ v₂ hEq
      apply Subtype.ext
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hd1 := hpar_dist v₁.1 v₁.2
        have hd2 := hpar_dist v₂.1 v₂.2
        have h1' : T.dist r v₁.1 = T.dist r (parent v₂.1) := congrArg (T.dist r) h1
        have h2' : T.dist r (parent v₁.1) = T.dist r v₂.1 := congrArg (T.dist r) h2
        omega
    have hef_surj : ∀ e ∈ T.edgeFinset, ∃ v : {v : Fin 351 // v ≠ r}, ef v = e := by
      intro e he
      have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      revert heT
      refine Sym2.ind (fun a b => ?_) e
      intro hab
      have hne_d := hT.dist_ne_of_adj r hab
      rcases hT.dist_eq_dist_add_one_of_adj r hab with hd | hd
      · have har : a ≠ r := by intro h; subst h; simp at hd
        refine ⟨⟨a, har⟩, ?_⟩
        simp only [ef, hpar_eq_of_adj_dist hab.symm hd]
      · have hbr : b ≠ r := by intro h; subst h; simp at hd
        refine ⟨⟨b, hbr⟩, ?_⟩
        simp only [ef, hpar_eq_of_adj_dist hab hd, Sym2.eq_swap]
    have hbij : (∑ e ∈ T.edgeFinset, (1 - (sideSum T e u x) ^ 5)) =
        ∑ v : {v : Fin 351 // v ≠ r}, (1 - (sideSum T (ef v) u x) ^ 5) := by
      symm
      refine Finset.sum_nbij ef (fun v _ => hef_mem v) (fun v₁ _ v₂ _ h => hef_inj h)
        (fun e he => by rcases hef_surj e he with ⟨v, hv⟩; exact ⟨v, Finset.mem_univ v, hv⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hterm : ∀ v : {v : Fin 351 // v ≠ r},
        (sideSum T (ef v) u x) ^ 5 = (sval (eqv v)) ^ 5 := by
      intro v
      have hsr : (∑ w : Fin 351, if ¬ (T.deleteEdges {ef v}).Reachable r w then x w else 0) =
          sval (eqv v) := by
        have hEq : (∑ w ∈ Finset.univ.filter (fun w => w ∈ subtree v.1), x w) = sval (eqv v) := by
          simpa [s, v.2] using hsub_sum v.1
        rw [← hEq, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ef]
        exact (hsub_iff_not_reach v.1 v.2 w).symm
      have hcomp_eq : sideSum T (ef v) r x = 1 - sval (eqv v) := by
        have hsplit : sideSum T (ef v) r x +
            (∑ w : Fin 351, if ¬ (T.deleteEdges {ef v}).Reachable r w then x w else 0) =
            ∑ w : Fin 351, x w := by
          unfold sideSum
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : (T.deleteEdges {ef v}).Reachable r w <;> simp [h]
        rw [hsr, hS] at hsplit
        linear_combination hsplit
      have hsval_eq : (1 - sval (eqv v)) ^ 5 = (sval (eqv v)) ^ 5 := by
        dsimp only [sval]
        split_ifs
        · exact ha1_eq
        · exact ha2_eq
        · exact ha0_eq
      by_cases hru : (T.deleteEdges {ef v}).Reachable r u
      · have : sideSum T (ef v) u x = sideSum T (ef v) r x := by
          unfold sideSum
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : (T.deleteEdges {ef v}).Reachable u w ↔ (T.deleteEdges {ef v}).Reachable r w :=
            ⟨fun h => hru.trans h, fun h => hru.symm.trans h⟩
          by_cases h : (T.deleteEdges {ef v}).Reachable r w <;> simp [h, hiff]
        rw [this, hcomp_eq, hsval_eq]
      · have : sideSum T (ef v) u x =
            (∑ w : Fin 351, if ¬ (T.deleteEdges {ef v}).Reachable r w then x w else 0) := by
          unfold sideSum
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : (T.deleteEdges {ef v}).Reachable u w ↔ ¬ (T.deleteEdges {ef v}).Reachable r w :=
            ⟨fun h hrw => hru (hrw.trans h.symm),
             fun hnrw => isTree_deleteEdge_two_comps hT (hpar_adj v.1 v.2) r u w hru hnrw⟩
          by_cases h : (T.deleteEdges {ef v}).Reachable r w <;> simp [h, hiff]
        rw [this, hsr]
    simp_rw [hterm]
    rw [Equiv.sum_comp eqv (fun i : Fin 350 => 1 - (sval i) ^ 5)]
    -- Split Fin 350 into [0,31), [31,62), [62,350)
    have hfin_sum : (∑ i : Fin 350, (1 - (sval i) ^ 5)) =
        31 * (1 - a1 ^ 5) + 31 * (1 - a2 ^ 5) + 288 * (1 - a0 ^ 5) := by
      let A := Finset.univ.filter fun i : Fin 350 => i.val < 31
      let B := Finset.univ.filter fun i : Fin 350 => 31 ≤ i.val ∧ i.val < 62
      let C := Finset.univ.filter fun i : Fin 350 => 62 ≤ i.val
      have hA_card : A.card = 31 := by
        rw [← Fintype.card_fin 31]
        symm
        refine Finset.card_nbij (fun j : Fin 31 => (⟨j.val, by omega⟩ : Fin 350)) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
      have hB_card : B.card = 31 := by
        rw [← Fintype.card_fin 31]
        symm
        refine Finset.card_nbij (fun j : Fin 31 => (⟨j.val + 31, by omega⟩ : Fin 350)) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          exact ⟨⟨i.val - 31, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      have hC_card : C.card = 288 := by
        rw [← Fintype.card_fin 288]
        symm
        refine Finset.card_nbij (fun j : Fin 288 => (⟨j.val + 62, by omega⟩ : Fin 350)) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val - 62, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      have hsplit : (∑ i : Fin 350, (1 - (sval i) ^ 5)) =
          (∑ i ∈ A, (1 - (sval i) ^ 5)) + (∑ i ∈ B, (1 - (sval i) ^ 5)) +
          (∑ i ∈ C, (1 - (sval i) ^ 5)) := by
        rw [← Finset.sum_union, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, A, B, C]
          exact ⟨fun _ => by omega, fun _ => trivial⟩
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at hi1 hi2
          omega
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hi1 hi2
          omega
      rw [hsplit]
      have hSA : (∑ i ∈ A, (1 - (sval i) ^ 5)) = 31 * (1 - a1 ^ 5) := by
        have : ∀ i ∈ A, 1 - (sval i) ^ 5 = 1 - a1 ^ 5 := fun i hi => by
          have h := (Finset.mem_filter.mp hi).2; simp [sval, h]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hA_card, nsmul_eq_mul]; ring
      have hSB : (∑ i ∈ B, (1 - (sval i) ^ 5)) = 31 * (1 - a2 ^ 5) := by
        have : ∀ i ∈ B, 1 - (sval i) ^ 5 = 1 - a2 ^ 5 := fun i hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          simp [sval, show ¬ i.val < 31 by omega, h2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hB_card, nsmul_eq_mul]; ring
      have hSC : (∑ i ∈ C, (1 - (sval i) ^ 5)) = 288 * (1 - a0 ^ 5) := by
        have : ∀ i ∈ C, 1 - (sval i) ^ 5 = 1 - a0 ^ 5 := fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp [sval, show ¬ i.val < 31 by omega, show ¬ i.val < 62 by omega]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hC_card, nsmul_eq_mul]; ring
      rw [hSA, hSB, hSC]
    rw [hfin_sum, hsum_zero]
  refine ⟨x, hx_ne, hS, ?_, hcontract⟩
  intro u
  rw [eval_pderiv_steinerPoly hT 5 x u, hcontract u, mul_zero]

/-! ### Part 4: Real theorem (all even `k ≥ 2`) and complex `k = 4` theorem -/

private lemma eq_zero_of_edge_sums_zero {V K : Type} [Fintype V] [DecidableEq V]
    [CommRing K] {T : SimpleGraph V} (hT : T.IsTree) (x : V → K)
    (hS : (∑ v : V, x v) = 0)
    (hedge : ∀ {a b : V}, T.Adj a b → sideSum T s(a, b) b x = 0) :
    x = 0 := by
  ext v
  have hpart : ∀ u : V, u ≠ v →
      ∃! w : V, T.Adj v w ∧ (T.deleteEdges {s(v, w)}).Reachable w u := by
    intro u huv
    have hlen : 0 < (treePath hT v u).length := by
      rw [treePath_length_eq_dist hT]
      exact Nat.pos_of_ne_zero fun h => huv ((hT.connected v u).dist_eq_zero_iff.mp h).symm
    have hnd : ¬ (treePath hT v u).Nil := SimpleGraph.Walk.not_nil_of_ne huv.symm
    let w0 := (treePath hT v u).snd
    have hvw0 : T.Adj v w0 := (treePath hT v u).adj_snd hnd
    have htail : (treePath hT v u).tail = treePath hT w0 u :=
      treePath_unique hT _ (treePath_isPath hT v u).tail
    have hreach0 : (T.deleteEdges {s(v, w0)}).Reachable w0 u := by
      by_contra hnr
      rw [isTree_not_reachable_deleteEdge_iff hT, ← htail] at hnr
      have hcons : treePath hT v u = SimpleGraph.Walk.cons hvw0 (treePath hT v u).tail :=
        (SimpleGraph.Walk.cons_tail_eq (treePath hT v u) hnd).symm
      have hp := (treePath_isPath hT v u).support_nodup
      rw [hcons, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
      exact hp.1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hnr)
    refine ⟨w0, ⟨hvw0, hreach0⟩, ?_⟩
    rintro w ⟨hvw, hwu⟩
    by_contra hw_ne
    have hvw_ne : s(v, w) ≠ s(v, w0) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hw_ne h
      · exact hvw0.ne h1
    -- From hwu, s(v, w) is not on treePath w u, so treePath v u starts with v -> w -> ...
    have hpath_vu : treePath hT v u = SimpleGraph.Walk.cons hvw (treePath hT w u) := by
      refine (treePath_unique hT (SimpleGraph.Walk.cons hvw (treePath hT w u)) ?_).symm
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨treePath_isPath hT w u, fun hvm => ?_⟩
      have hnr : ¬ (T.deleteEdges {s(v, w)}).Reachable w u := by
        rw [isTree_not_reachable_deleteEdge_iff hT]
        have hpre := treePath_take_prefix hT hvm
        have heq : treePath hT w v = SimpleGraph.Walk.cons hvw.symm SimpleGraph.Walk.nil := by
          refine (treePath_unique hT _ ?_).symm
          rw [SimpleGraph.Walk.isPath_def]; simp [hvw.ne.symm]
        have he : s(v, w) ∈ (treePath hT w v).edges := by rw [heq]; simp [Sym2.eq_swap]
        rw [← hpre] at he
        exact SimpleGraph.Walk.edges_takeUntil_subset_edges _ hvm he
      exact hnr hwu
    have : w = w0 := by
      change w = (treePath hT v u).snd
      simp [hpath_vu]
    exact hw_ne this
  let nbrs := Finset.univ.filter fun w : V => T.Adj v w
  have huniv : (Finset.univ : Finset V) =
      insert v (nbrs.biUnion fun w =>
        Finset.univ.filter fun u => (T.deleteEdges {s(v, w)}).Reachable w u) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
      true_and, true_iff, nbrs]
    by_cases huv : u = v
    · exact Or.inl huv
    · rcases (hpart u huv).exists with ⟨w, hw⟩
      exact Or.inr ⟨w, hw⟩
  have hdisj : (nbrs : Set V).PairwiseDisjoint
      (fun w => Finset.univ.filter fun u => (T.deleteEdges {s(v, w)}).Reachable w u) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have huv : u ≠ v := by
      intro h; subst h
      exact isTree_deleteEdge_not_reachable_of_adj hT (Finset.mem_filter.mp hw₁).2 h1'.symm
    have := (hpart u huv).unique ⟨(Finset.mem_filter.mp hw₁).2, h1'⟩
      ⟨(Finset.mem_filter.mp hw₂).2, h2'⟩
    exact hne this
  have hv_not : v ∉ nbrs.biUnion
      (fun w => Finset.univ.filter fun u => (T.deleteEdges {s(v, w)}).Reachable w u) := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, nbrs]
    intro w hvw hrv
    exact isTree_deleteEdge_not_reachable_of_adj hT hvw hrv.symm
  have hsum := hS
  rw [huniv, Finset.sum_insert hv_not, Finset.sum_biUnion hdisj] at hsum
  have hzero : ∀ w ∈ nbrs,
      (∑ u ∈ Finset.univ.filter (fun u => (T.deleteEdges {s(v, w)}).Reachable w u), x u) = 0 := by
    intro w hw
    have := hedge (Finset.mem_filter.mp hw).2
    unfold sideSum at this
    rw [Finset.sum_filter]
    convert this
  rw [Finset.sum_eq_zero hzero, add_zero] at hsum
  exact hsum

private theorem part4_real_and_c4 :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V),
      T.IsTree → 2 ≤ Fintype.card V →
        (∀ (k : ℕ), Even k → 2 ≤ k → ∀ (x : V → ℝ),
          (∀ u : V, MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℝ T k)) = 0) ↔
            x = 0) ∧
        (∀ (x : V → ℂ),
          (∀ u : V, MvPolynomial.eval x (MvPolynomial.pderiv u (steinerPoly ℂ T 4)) = 0) ↔
            x = 0) := by
  intro V _ _ T hT hcard
  have hE_card : 1 ≤ T.edgeFinset.card := by
    have := hT.card_edgeFinset
    omega
  have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u0 : V := Classical.arbitrary V
  constructor
  · -- Part 4(a): Real, all even k ≥ 2
    intro k hk_even hk2 x
    constructor
    · intro hgrad
      let m := k - 1
      have hk_eq : k = m + 1 := by omega
      have hm_odd : Odd m := by
        rcases hk_even with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      have hcon : ∀ u : V,
          (∑ w : Fin m → V, (steinerDist T (Fin.cons u w) : ℝ) * ∏ i : Fin m, x (w i)) = 0 := by
        intro u
        have h := hgrad u
        rw [hk_eq, eval_pderiv_steinerPoly hT m x u] at h
        exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
      let S : ℝ := ∑ v : V, x v
      have hhalf : ∀ {a b : V}, T.Adj a b → sideSum T s(a, b) a x = S / 2 := by
        intro a b hab
        have hdiff := edge_diff_formula hT m x hab
        rw [hcon a, hcon b, sub_self] at hdiff
        have hpow_eq : (sideSum T s(a, b) a x) ^ m = (sideSum T s(a, b) b x) ^ m := by
          linarith
        have heq_ab : sideSum T s(a, b) a x = sideSum T s(a, b) b x :=
          hm_odd.strictMono_pow.injective hpow_eq
        have hsum_ab : sideSum T s(a, b) a x + sideSum T s(a, b) b x = S := by
          unfold sideSum
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hiff := isTree_reachable_deleteEdge_iff_same_side hT hab v
          by_cases ha : (T.deleteEdges {s(a, b)}).Reachable a v <;> simp [ha, hiff]
        linarith
      have hsum_u0 := hcon u0
      rw [edge_cut_sum_formula hT m x u0] at hsum_u0
      have hterm : ∀ e ∈ T.edgeFinset,
          S ^ m - (sideSum T e u0 x) ^ m = S ^ m - (S / 2) ^ m := by
        intro e he
        have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
        revert heT
        refine Sym2.ind (fun a b => ?_) e
        intro hab
        congr 2
        by_cases ha : (T.deleteEdges {s(a, b)}).Reachable a u0
        · have : sideSum T s(a, b) u0 x = sideSum T s(a, b) a x := by
            unfold sideSum
            refine Finset.sum_congr rfl fun v _ => ?_
            have hiff : (T.deleteEdges {s(a, b)}).Reachable u0 v ↔
                (T.deleteEdges {s(a, b)}).Reachable a v :=
              ⟨fun h => ha.trans h, fun h => ha.symm.trans h⟩
            by_cases h : (T.deleteEdges {s(a, b)}).Reachable a v <;> simp [h, hiff]
          rw [this, hhalf hab]
        · have hb : (T.deleteEdges {s(a, b)}).Reachable b u0 :=
            (isTree_reachable_deleteEdge_iff_same_side hT hab u0).mpr ha
          have : sideSum T s(a, b) u0 x = sideSum T s(a, b) b x := by
            unfold sideSum
            refine Finset.sum_congr rfl fun v _ => ?_
            have hiff : (T.deleteEdges {s(a, b)}).Reachable u0 v ↔
                (T.deleteEdges {s(a, b)}).Reachable b v :=
              ⟨fun h => hb.trans h, fun h => hb.symm.trans h⟩
            by_cases h : (T.deleteEdges {s(a, b)}).Reachable b v <;> simp [h, hiff]
          rw [this]
          have := hhalf hab.symm
          rwa [Sym2.eq_swap] at this
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hsum_u0
      have hSm : S ^ m - (S / 2) ^ m = 0 :=
        (mul_eq_zero.mp hsum_u0).resolve_left (by exact_mod_cast (show T.edgeFinset.card ≠ 0 by omega))
      have hfac : S ^ m - (S / 2) ^ m = ((2 : ℝ) ^ m - 1) * (S / 2) ^ m := by
        have : S = 2 * (S / 2) := by ring
        conv_lhs => rw [this, mul_pow]
        ring
      rw [hfac] at hSm
      have h2m : (2 : ℝ) ^ m - 1 ≠ 0 := by
        have hpos : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      have hS2 : (S / 2) ^ m = 0 := (mul_eq_zero.mp hSm).resolve_left h2m
      have hS0 : S = 0 := by
        have := eq_zero_of_pow_eq_zero hS2
        linarith
      refine eq_zero_of_edge_sums_zero hT x hS0 fun {a b} hab => ?_
      have := hhalf hab.symm
      rw [Sym2.eq_swap] at this
      rw [this, hS0]; ring
    · intro hx; subst hx
      intro u
      rw [show k = (k - 1) + 1 by omega, eval_pderiv_steinerPoly hT (k - 1) 0 u]
      simp [zero_pow (by omega : k - 1 ≠ 0)]
  · -- Part 4(b): Complex, k = 4
    intro x
    constructor
    · intro hgrad
      have hcon : ∀ u : V,
          (∑ w : Fin 3 → V, (steinerDist T (Fin.cons u w) : ℂ) * ∏ i : Fin 3, x (w i)) = 0 := by
        intro u
        have h := hgrad u
        rw [eval_pderiv_steinerPoly hT 3 x u] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      let S : ℂ := ∑ v : V, x v
      by_cases hS0 : S = 0
      · refine eq_zero_of_edge_sums_zero hT x hS0 fun {a b} hab => ?_
        have hdiff := edge_diff_formula hT 3 x hab
        rw [hcon a, hcon b, sub_self] at hdiff
        have hsum_ab : sideSum T s(a, b) a x + sideSum T s(a, b) b x = 0 := by
          unfold sideSum
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun v _ => ?_).trans hS0
          have hiff := isTree_reachable_deleteEdge_iff_same_side hT hab v
          by_cases ha : (T.deleteEdges {s(a, b)}).Reachable a v <;> simp [ha, hiff]
        have ha_eq : sideSum T s(a, b) a x = -sideSum T s(a, b) b x :=
          eq_neg_of_add_eq_zero_left hsum_ab
        rw [ha_eq] at hdiff
        have h2b3 : 2 * (sideSum T s(a, b) b x) ^ 3 = 0 := by linear_combination -hdiff
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2b3).resolve_left (by norm_num))
      · -- S ≠ 0: each edge contributes Re(1 - t^3) ≥ 7/8 > 0
        have hcube_re : ∀ t : ℂ, t ^ 3 = (1 - t) ^ 3 → (7 / 8 : ℝ) ≤ (1 - t ^ 3).re := by
          intro t ht
          have hfac : (2 * t - 1) * (t ^ 2 - t + 1) = 0 := by linear_combination ht
          rcases mul_eq_zero.mp hfac with h1 | h2
          · have ht_half : t = 1 / 2 := by linear_combination h1 / 2
            rw [ht_half]; norm_num
          · have ht3 : t ^ 3 = -1 := by linear_combination (t + 1) * h2
            rw [ht3]; norm_num
        have hsum_u0 := hcon u0
        rw [edge_cut_sum_formula hT 3 x u0] at hsum_u0
        have hdiv0 : (∑ e ∈ T.edgeFinset, (1 - (sideSum T e u0 x / S) ^ 3)) = 0 := by
          have hS3 : S ^ 3 ≠ 0 := pow_ne_zero 3 hS0
          have : (∑ e ∈ T.edgeFinset, (S ^ 3 - (sideSum T e u0 x) ^ 3)) / S ^ 3 = 0 := by
            rw [hsum_u0, zero_div]
          rw [Finset.sum_div] at this
          refine (Finset.sum_congr rfl fun e _ => ?_).symm.trans this
          rw [sub_div, div_self hS3, div_pow]
        have hre0 : (∑ e ∈ T.edgeFinset, (1 - (sideSum T e u0 x / S) ^ 3).re) = 0 := by
          have := congrArg Complex.re hdiv0
          simpa using this
        have hge : (T.edgeFinset.card : ℝ) * (7 / 8) ≤
            ∑ e ∈ T.edgeFinset, (1 - (sideSum T e u0 x / S) ^ 3).re := by
          calc (T.edgeFinset.card : ℝ) * (7 / 8)
              = ∑ _e ∈ T.edgeFinset, (7 / 8 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun e he => by
                apply hcube_re
                have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
                revert heT
                refine Sym2.ind (fun a b => ?_) e
                intro hab
                have hdiff := edge_diff_formula hT 3 x hab
                rw [hcon a, hcon b, sub_self] at hdiff
                have hsum_ab : sideSum T s(a, b) a x + sideSum T s(a, b) b x = S := by
                  unfold sideSum
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  have hiff := isTree_reachable_deleteEdge_iff_same_side hT hab v
                  by_cases ha : (T.deleteEdges {s(a, b)}).Reachable a v <;> simp [ha, hiff]
                by_cases ha : (T.deleteEdges {s(a, b)}).Reachable a u0
                · have hEqA : sideSum T s(a, b) u0 x = sideSum T s(a, b) a x := by
                    unfold sideSum
                    refine Finset.sum_congr rfl fun v _ => ?_
                    have hiff : (T.deleteEdges {s(a, b)}).Reachable u0 v ↔
                        (T.deleteEdges {s(a, b)}).Reachable a v :=
                      ⟨fun h => ha.trans h, fun h => ha.symm.trans h⟩
                    by_cases h : (T.deleteEdges {s(a, b)}).Reachable a v <;> simp [h, hiff]
                  rw [hEqA]
                  have h1sub : 1 - sideSum T s(a, b) a x / S = sideSum T s(a, b) b x / S := by
                    field_simp [hS0]; linear_combination -hsum_ab
                  rw [h1sub, div_pow, div_pow]
                  congr 1; linear_combination hdiff
                · have hb : (T.deleteEdges {s(a, b)}).Reachable b u0 :=
                    (isTree_reachable_deleteEdge_iff_same_side hT hab u0).mpr ha
                  have hEqB : sideSum T s(a, b) u0 x = sideSum T s(a, b) b x := by
                    unfold sideSum
                    refine Finset.sum_congr rfl fun v _ => ?_
                    have hiff : (T.deleteEdges {s(a, b)}).Reachable u0 v ↔
                        (T.deleteEdges {s(a, b)}).Reachable b v :=
                      ⟨fun h => hb.trans h, fun h => hb.symm.trans h⟩
                    by_cases h : (T.deleteEdges {s(a, b)}).Reachable b v <;> simp [h, hiff]
                  rw [hEqB]
                  have h1sub : 1 - sideSum T s(a, b) b x / S = sideSum T s(a, b) a x / S := by
                    field_simp [hS0]; linear_combination -hsum_ab
                  rw [h1sub, div_pow, div_pow]
                  congr 1; linear_combination -hdiff
        have hpos : (0 : ℝ) < (T.edgeFinset.card : ℝ) * (7 / 8) := by
          have : (0 : ℝ) < T.edgeFinset.card := by exact_mod_cast (show 0 < T.edgeFinset.card by omega)
          linarith
        linarith
    · intro hx; subst hx
      intro u
      rw [eval_pderiv_steinerPoly hT 3 0 u]
      simp

end LP5_2402

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621_c2.main :=
  ⟨LP5_2402.part1_prop21,
   LP5_2402.part2_steinerDist_eq_cut_ncard,
   LP5_2402.part3_complex_ce,
   LP5_2402.part4_real_and_c4⟩
