import OMAStatements.S_opg_lovasz_path_removal_conjecture

-- Credit: @Qwert-ly

/-!
# Lovász path removal by enlargement of a connected set

Work at connectivity demand at least three. A feasible set induces a k-connected graph
and leaves room for some walk between the prescribed ends. We maximize its cardinality
before minimizing the length of the walk, so an enlargement may reroute the walk.

H1 is Mader's minimum degree lemma, stated inside an arbitrary nonempty vertex set.
For its density argument, minimize n among induced subgraphs with n ≥ 2k vertices
and more than 2k(n - k) edges. The degree hypothesis starts the search. The complete
graph bound excludes n = 2k, so deleting one vertex shows every degree exceeds 2k.
Both sides of a separation of order s < k, each including the separator, therefore
have more than 2k vertices. Minimality bounds their combined edge count by
2k(n + s - 2k), too small to cover all edges.

H2 records the elementary shortcut bounds for a shortest walk avoiding a forbidden set.
An edge across a gap of length at least two shortens the walk, as do two edges through
an allowed vertex across a gap of length at least three.

The first application of H1 gives a feasible set off a global shortest walk. At a
maximum, each remaining vertex has fewer than k neighbors in the set, since otherwise
it can be attached even after fewer than k deletions. Losing at most three more neighbors
on the walk leaves minimum degree at least t - k - 2. Thus a second application of H1
produces a disjoint k-connected set whenever any vertices remain. H3 is the open
enlargement step in precisely this configuration.
-/

namespace OMA.R_opg_lovasz_path_removal_conjecture_R3

open OMA.S_opg_lovasz_path_removal_conjecture

private lemma lower_demand {V : Type} {G : SimpleGraph V} {k m : ℕ}
    (h : IsKConnected G m) (hle : k ≤ m) : IsKConnected G k :=
  ⟨lt_of_le_of_lt hle h.1, fun S hS => h.2 S (lt_of_lt_of_le hS hle)⟩

private lemma after_deletion {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : IsKConnected G t) (S : Set V) (hs : S.ncard < t) :
    (G.induce Sᶜ).Connected := by
  rw [Set.ncard_eq_toFinset_card S] at hs
  have hc := h.2 _ hs
  rw [Set.Finite.coe_toFinset] at hc
  exact hc

private lemma connected_of_positive {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : IsKConnected G t) (ht : 0 < t) : G.Connected := by
  have hc := after_deletion h ∅ (by rw [Set.ncard_empty]; exact ht)
  rw [Set.compl_empty] at hc
  exact (SimpleGraph.induceUnivIso G).connected_iff.mp hc

-- Deleting all neighbors would isolate v while leaving a second vertex.
private lemma degree_bound {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : IsKConnected G t) (v : V) : t ≤ (G.neighborSet v).ncard := by
  by_contra! hsmall
  have hc := after_deletion h (G.neighborSet v) hsmall
  have hlt : (insert v (G.neighborSet v)).ncard < (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ]
    have hle := Set.ncard_insert_le v (G.neighborSet v)
    exact lt_of_le_of_lt (hle.trans (Nat.succ_le_of_lt hsmall)) h.1
  obtain ⟨w, _, hw⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  let a : {u : V // u ∉ G.neighborSet v} := ⟨v, G.notMem_neighborSet_self⟩
  let b : {u : V // u ∉ G.neighborSet v} := ⟨w, fun hh => hw (Or.inr hh)⟩
  have hab : a ≠ b := fun he => hw (Or.inl (congrArg Subtype.val he.symm))
  obtain ⟨z, hz⟩ := (hc a b).nonempty_neighborSet_left hab
  exact z.property hz

-- Pull a deletion back to the old set. A surviving neighbor serves as a common
-- base point for the old vertices and for the new vertex if it survives.
private lemma attach_vertex {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {C : Set V} {v : V} (hc : IsKConnected (G.induce C) k)
    (hn : k ≤ (G.neighborSet v ∩ C).ncard) :
    IsKConnected (G.induce (insert v C)) k := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    have hsize : k < C.ncard := hc.1
    exact lt_of_lt_of_le hsize (Set.ncard_le_ncard_insert v C)
  intro S hs
  let D : Set V := insert v C
  let A : Set V := (fun z : D => z.val) '' (S : Set D)
  let B : Set C := {z | z.val ∈ A}
  have ha : A.ncard < k := by
    have hle : A.ncard ≤ (S : Set D).ncard :=
      Set.ncard_image_le (f := fun z : D => z.val) S.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    exact lt_of_le_of_lt hle hs
  have hb : B.ncard < k := by
    refine lt_of_le_of_lt ?_ ha
    exact Set.ncard_le_ncard_of_injOn (s := B) (t := A) (fun z : C => z.val) (fun _ h => h)
      Subtype.val_injective.injOn
  have hbase := after_deletion hc B hb
  obtain ⟨w, hw, hwa⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (lt_of_lt_of_le ha hn)
  let root : {z : C // z ∉ B} := ⟨⟨w, hw.2⟩, hwa⟩
  let incl : SimpleGraph.Hom ((G.induce C).induce Bᶜ)
      ((G.induce D).induce (S : Set D)ᶜ) := {
    toFun := fun z =>
      let u : D := ⟨z.val.val, Or.inr z.val.property⟩
      ⟨u, fun hz => z.property ⟨u, hz, rfl⟩⟩
    map_rel' := by
      intro a b hab
      exact hab
  }
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨incl root, ?_⟩
  intro z
  rcases Set.mem_insert_iff.mp z.val.property with hz | hz
  · apply SimpleGraph.Adj.reachable
    change G.Adj w z.val.val
    rw [hz]
    exact ((G.mem_neighborSet v w).mp hw.1).symm
  · have hza : z.val.val ∉ A := by
      rintro ⟨u, hu, he⟩
      have hue : u = z.val := Subtype.ext he
      exact z.property (hue ▸ hu)
    let u : {a : C // a ∉ B} := ⟨⟨z.val.val, hz⟩, hza⟩
    exact (hbase root u).map incl

private def feasible {V : Type} (G : SimpleGraph V) (k : ℕ) (x y : V) (C : Set V) : Prop :=
  IsKConnected (G.induce C) k ∧ ∃ p : G.Walk x y, C ⊆ {v | v ∉ p.support}

private def rest {V : Type} {G : SimpleGraph V} {x y : V} (C : Set V) (p : G.Walk x y) :
    Set V := {v | v ∉ C ∧ v ∉ p.support}

private lemma shortest_avoiding {V : Type} {G : SimpleGraph V} {x y : V} {C : Set V}
    (h : ∃ p : G.Walk x y, C ⊆ {v | v ∉ p.support}) :
    ∃ p : G.Walk x y, C ⊆ {v | v ∉ p.support} ∧
      ∀ q : G.Walk x y, C ⊆ {v | v ∉ q.support} → p.length ≤ q.length := by
  let W : Set (G.Walk x y) := {p | C ⊆ {v | v ∉ p.support}}
  let len : G.Walk x y → ℕ := fun p => p.length
  exact ⟨Function.argminOn len W h, Function.argminOn_mem len W h,
    fun q hq => Function.argminOn_le len W (a := q) hq⟩

private lemma few_neighbors {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {x y : V} {C : Set V} {p : G.Walk x y} (hc : IsKConnected (G.induce C) k)
    (hp : C ⊆ {w | w ∉ p.support})
    (hmax : ∀ D, feasible G k x y D → D.ncard ≤ C.ncard)
    (v : V) (hv : v ∈ rest C p) : (G.neighborSet v ∩ C).ncard < k := by
  by_contra! hn
  have hnew : feasible G k x y (insert v C) := by
    refine ⟨attach_vertex hc hn, p, ?_⟩
    exact Set.insert_subset_iff.mpr ⟨hv.2, hp⟩
  have hle := hmax _ hnew
  rw [Set.ncard_insert_of_notMem hv.1] at hle
  omega

private lemma residual_degree {V : Type} [Finite V] {G : SimpleGraph V} {k t : ℕ}
    {x y : V} {C : Set V} {p : G.Walk x y} (hg : IsKConnected G t)
    (v : V) (hc : (G.neighborSet v ∩ C).ncard < k)
    (hp : (G.neighborSet v ∩ {w | w ∈ p.support}).ncard ≤ 3) :
    t - k - 2 ≤ (G.neighborSet v ∩ rest C p).ncard := by
  let N := G.neighborSet v
  let P : Set V := {w | w ∈ p.support}
  have hcover : N ⊆ (N ∩ C) ∪ (N ∩ P) ∪ (N ∩ rest C p) := by
    intro w hw
    by_cases hC : w ∈ C
    · exact Or.inl (Or.inl ⟨hw, hC⟩)
    by_cases hP : w ∈ P
    · exact Or.inl (Or.inr ⟨hw, hP⟩)
    exact Or.inr ⟨hw, hC, hP⟩
  have hsum : t ≤ (N ∩ C).ncard + (N ∩ P).ncard + (N ∩ rest C p).ncard :=
    calc
      t ≤ N.ncard := degree_bound hg v
      _ ≤ ((N ∩ C) ∪ (N ∩ P) ∪ (N ∩ rest C p)).ncard := Set.ncard_le_ncard hcover
      _ ≤ ((N ∩ C) ∪ (N ∩ P)).ncard + (N ∩ rest C p).ncard := Set.ncard_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le (N ∩ C) (N ∩ P)) _
  change (N ∩ C).ncard < k at hc
  change (N ∩ P).ncard ≤ 3 at hp
  change t - k - 2 ≤ (N ∩ rest C p).ncard
  omega

private lemma off_walk_nonempty {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {x y : V} {p : G.Walk x y} (hg : IsKConnected G t) (ht : 1 < t)
    (hx : (G.neighborSet x ∩ {w | w ∈ p.support}).ncard ≤ 1) :
    (rest ∅ p).Nonempty := by
  have hlt := lt_of_le_of_lt hx (lt_of_lt_of_le ht (degree_bound hg x))
  obtain ⟨w, hw, hout⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  exact ⟨w, Set.notMem_empty w, fun h => hout ⟨hw, h⟩⟩

private lemma complement_of_exhaustion {V : Type} {G : SimpleGraph V} {x y : V}
    {C : Set V} {p : G.Walk x y} (hp : C ⊆ {v | v ∉ p.support})
    (hempty : ¬(rest C p).Nonempty) : C = {v | v ∉ p.support} := by
  refine Set.Subset.antisymm hp ?_
  intro v hv
  by_contra h
  exact hempty ⟨v, h, hv⟩

def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V),
    U.Nonempty → (∀ v ∈ U, 4 * k ≤ (G.neighborSet v ∩ U).ncard) →
    ∃ C : Set V, C ⊆ U ∧ IsKConnected (G.induce C) k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x y : V) (C : Set V) (p : G.Walk x y),
    C ⊆ {v | v ∉ p.support} →
    (∀ q : G.Walk x y, C ⊆ {v | v ∉ q.support} → p.length ≤ q.length) →
    IsInducedPath p ∧ (G.neighborSet x ∩ {w | w ∈ p.support}).ncard ≤ 1 ∧
      ∀ v ∉ C, (G.neighborSet v ∩ {w | w ∈ p.support}).ncard ≤ 3

def H3 : Prop :=
  ∃ t : ℕ → ℕ, ∀ k, 3 ≤ k → 6 * k + 3 ≤ t k ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G (t k) →
    ∀ x y : V, x ≠ y → ∀ C : Set V, IsKConnected (G.induce C) k →
    ∀ p : G.Walk x y, C ⊆ {v | v ∉ p.support} → IsInducedPath p →
    (∀ q : G.Walk x y, C ⊆ {v | v ∉ q.support} → p.length ≤ q.length) →
    let R : Set V := {v | v ∉ C ∧ v ∉ p.support}
    (∀ v ∈ R, (G.neighborSet v ∩ C).ncard < k ∧
      (G.neighborSet v ∩ {w | w ∈ p.support}).ncard ≤ 3 ∧
      t k - k - 2 ≤ (G.neighborSet v ∩ R).ncard) →
    (∃ D : Set V, D ⊆ R ∧ IsKConnected (G.induce D) k) →
    ∃ E : Set V, C.ncard < E.ncard ∧ IsKConnected (G.induce E) k ∧
      ∃ q : G.Walk x y, E ⊆ {v | v ∉ q.support}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_lovasz_path_removal_conjecture.main := by
  rintro mader shortcut ⟨t, enlarge⟩
  refine ⟨fun d => t (max 3 d), ?_⟩
  intro d V _ G hg x y hxy
  let k := max 3 d
  have hk : 3 ≤ k := le_max_left _ _
  change IsKConnected G (t k) at hg
  obtain ⟨ht, grow⟩ := enlarge k hk
  have hbudget : 4 * k ≤ t k - k - 2 := by omega
  have extract := mader k hk V G
  -- Start with a shortest walk in the whole graph.
  have hstart : ∃ p : G.Walk x y, (∅ : Set V) ⊆ {v | v ∉ p.support} := by
    obtain ⟨p⟩ := (connected_of_positive hg (by omega)) x y
    exact ⟨p, Set.empty_subset _⟩
  obtain ⟨p₀, ha, hmin₀⟩ := shortest_avoiding hstart
  obtain ⟨_, hx, hnear⟩ := shortcut V G x y ∅ p₀ ha hmin₀
  have hseed := off_walk_nonempty (p := p₀) hg (by omega) hx
  have hdeg₀ : ∀ v ∈ rest ∅ p₀, 4 * k ≤ (G.neighborSet v ∩ rest ∅ p₀).ncard := by
    intro v hv
    have hzero : (G.neighborSet v ∩ (∅ : Set V)).ncard < k := by
      rw [Set.inter_empty, Set.ncard_empty]
      omega
    exact hbudget.trans (residual_degree (p := p₀) hg v hzero (hnear v hv.1))
  obtain ⟨C₀, hsub, hc₀⟩ := extract _ hseed hdeg₀
  -- Optimize over sets, keeping the witnessing walk free to change.
  let F : Set (Set V) := {C | feasible G k x y C}
  have hf : F.Nonempty := ⟨C₀, hc₀, p₀, fun _ hv => (hsub hv).2⟩
  obtain ⟨C, hC, hmax⟩ := Set.exists_max_image F Set.ncard F.toFinite hf
  obtain ⟨hc, hroute⟩ := show feasible G k x y C from hC
  obtain ⟨p, hp, hmin⟩ := shortest_avoiding hroute
  obtain ⟨hind, _, hpath⟩ := shortcut V G x y C p hp hmin
  have hempty : ¬(rest C p).Nonempty := by
    intro hr
    have hs := few_neighbors hc hp hmax
    have hd : ∀ v ∈ rest C p, t k - k - 2 ≤ (G.neighborSet v ∩ rest C p).ncard :=
      fun v hv => residual_degree (p := p) hg v (hs v hv) (hpath v hv.1)
    have hcore := extract (rest C p) hr (fun v hv => hbudget.trans (hd v hv))
    obtain ⟨E, hlt, he⟩ := grow V G hg x y hxy C hc p hp hind hmin
      (fun v hv => ⟨hs v hv, hpath v hv.1, hd v hv⟩) hcore
    exact (not_lt_of_ge (hmax E he)) hlt
  refine ⟨p, hind, ?_⟩
  rw [← complement_of_exhaustion hp hempty]
  exact lower_demand hc (le_max_right 3 d)

end OMA.R_opg_lovasz_path_removal_conjecture_R3
