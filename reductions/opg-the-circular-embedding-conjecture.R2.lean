import OMAStatements.S_opg_the_circular_embedding_conjecture

-- Reduction opg-the-circular-embedding-conjecture.R2 of The circular embedding conjecture
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_the_circular_embedding_conjecture_R2

open OMA.S_opg_the_circular_embedding_conjecture SimpleGraph Set

-- S is the active vertex set. Keeping the other vertices isolated lets both sides
-- of a separation use the same vertex type. The test with P says that deleting
-- any two vertices leaves no nontrivial cut on the remaining active vertices.
--
-- F x y is a pair of colors on an edge, empty off the graph. Each color is
-- allowed to trace several disjoint cycles. At v the pairs themselves are the
-- edges of a graph on colors. We will split colors into faces only at the end.

-- The cubic case asks for a cycle double cover only when a proper three-edge
-- coloring is unavailable. There is no link condition in this step.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    4 ≤ S.ncard → (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    (∀ v ∈ S, (G.neighborSet v).ncard = 3) →
    (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
      ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

-- Remove a maximum-degree vertex a. Its neighbors are terminals. Find an
-- order σ of the terminals and label the edges of the smaller graph twice.
-- Each terminal v has degree one in colors f v and f (σ v). Thus each terminal
-- color traces a path between successive terminals, possibly with extra cycles.
-- Only the remaining high-degree stars need a connectivity test. The induction
-- gives embeddings after any single vertex deletion. Wheels are handled below.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    3 ≤ S.ncard → (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ a : V, 4 ≤ (G.neighborSet a).ncard → (∀ v, (G.neighborSet v).ncard ≤ (G.neighborSet a).ncard) →
    (∃ x ∈ S, x ≠ a ∧ (¬G.Adj a x ∨ 4 ≤ (G.neighborSet x).ncard)) →
    (∀ v ∈ S, HasCircularEmbedding (G.deleteIncidenceSet v)) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C) (f : V → C) (σ : Equiv.Perm V),
    σ.IsCycle ∧ (∀ x, σ x ≠ x ↔ G.Adj a x) ∧ InjOn f (G.neighborSet a) ∧
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y) ∧
    (∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧
      ({x | i ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (i = f v ∨ i = f (σ v)))) ∧
    (∀ v, v ≠ a → 4 ≤ (G.neighborSet v).ncard → ∀ P : C → Prop,
      (∀ x, ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)

-- The cycle supplied by IsCycles has the right vertices. Equality of two-element
-- neighbor sets upgrades this to an exact description of its edges.
lemma extract {V : Type} {G : SimpleGraph V} [Finite V] {F : SimpleGraph V} (le : F ≤ G)
    (hc : F.IsCycles) (c : F.ConnectedComponent)
    (ha : ∃ x ∈ c.supp, (F.neighborSet x).Nonempty) :
    ∃ p : Σ x, G.Walk x x, p.2.IsCycle ∧
      ∀ x y, s(x,y) ∈ p.2.edges ↔ F.Adj x y ∧ x ∈ c.supp := by
  obtain ⟨a, ha, hb⟩ := ha
  obtain ⟨p, hp, he⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hb
  have sub : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
    fun _ h => edgeSet_mono le (p.edges_subset_edgeSet h)
  refine ⟨⟨a, p.transfer G sub⟩, hp.transfer sub, ?_⟩
  intro x y
  rw [Walk.edges_transfer, ← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, ← he]
  refine ⟨fun h => ⟨h.adj_sub, h.fst_mem⟩, ?_⟩
  rintro ⟨hxy, hx⟩
  rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at hx
  obtain ⟨e, h, h'⟩ := hx
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h'
  have hxw : p.toSubgraph.Adj x w := Subgraph.mem_edgeSet.mp (p.mem_edges_toSubgraph.mpr h)
  have hsub : p.toSubgraph.spanningCoe.neighborSet x ⊆ F.neighborSet x :=
    fun _ h => Subgraph.Adj.adj_sub h
  have eq := eq_of_subset_of_ncard_le hsub
    (le_of_eq ((hc ⟨y,hxy⟩).trans (hp.isCycles_spanningCoe_toSubgraph ⟨w,hxw⟩).symm))
  exact show y ∈ p.toSubgraph.spanningCoe.neighborSet x from eq.symm ▸
    (show y ∈ F.neighborSet x from hxy)

-- Index faces by a color and a nontrivial component of that color.
-- The projection to colors is bijective on the faces using any fixed edge.
lemma realize {V : Type} {G : SimpleGraph V} [Finite V] {C : Type} [Finite C] (F : C → SimpleGraph V)
    (hle : ∀ i, F i ≤ G) (cyc : ∀ i, (F i).IsCycles)
    (cov : ∀ x y, G.Adj x y → {i | (F i).Adj x y}.ncard = 2)
    (link : ∀ v (P : C → Prop), (∀ x i j, (F i).Adj v x → (F j).Adj v x → P i → P j) →
      ∀ x y i j, (F i).Adj v x → (F j).Adj v y → P i → P j) :
    HasCircularEmbedding G := by
  classical
  let I := Σ i : C, {c : (F i).ConnectedComponent // ∃ x ∈ c.supp, ((F i).neighborSet x).Nonempty}
  have ex (k : I) : ∃ p : Σ x, G.Walk x x, p.2.IsCycle ∧
      ∀ x y, s(x,y) ∈ p.2.edges ↔ (F k.1).Adj x y ∧ x ∈ k.2.val.supp :=
    extract (hle k.1) (cyc k.1) _ k.2.property
  choose p hp he using ex
  let _ : Fintype I := Fintype.ofFinite _
  let b := Fintype.equivFin I
  let face := fun k => p (b.symm k)
  have mk (i : C) (x y : V) (h : (F i).Adj x y) :
      ∃ k : I, k.1 = i ∧ s(x,y) ∈ (p k).2.edges ∧
        ∀ z, (F i).Adj x z → s(x,z) ∈ (p k).2.edges := by
    let c := (F i).connectedComponentMk x
    have hx : x ∈ c.supp := (c.mem_supp_iff x).mpr rfl
    let k : I := ⟨i,c,x,hx,y,h⟩
    exact ⟨k,rfl,(he k x y).mpr ⟨h,hx⟩,fun z hz => (he k x z).mpr ⟨hz,hx⟩⟩
  refine ⟨Fintype.card I, face, fun k => hp _, ?_, ?_⟩
  · rintro ⟨x,y⟩ h
    rw [← cov x y h]
    refine ncard_congr (fun k _ => (b.symm k).1) (fun k h => ((he _ x y).mp h).1) ?_ ?_
    · intro k l hk hl hkl
      apply b.symm.injective
      have uniq (k l : I) (hk : s(x,y) ∈ (p k).2.edges)
          (hl : s(x,y) ∈ (p l).2.edges) (e : k.1 = l.1) : k = l := by
        rcases k with ⟨i,c⟩
        rcases l with ⟨j,d⟩
        change i = j at e
        subst j
        have a := ((he ⟨i,c⟩ x y).mp hk).2
        have a' := ((he ⟨i,d⟩ x y).mp hl).2
        have cd : c = d := Subtype.ext (((c.val.mem_supp_iff x).mp a).symm.trans
          ((d.val.mem_supp_iff x).mp a'))
        rw [cd]
      exact uniq _ _ hk hl hkl
    · intro i hi
      obtain ⟨k, hk, hm, _⟩ := mk i x y hi
      refine ⟨b k, ?_, ?_⟩
      · change s(x,y) ∈ (p (b.symm (b k))).2.edges
        rwa [b.symm_apply_apply]
      · rwa [b.symm_apply_apply]
  · intro v e he' f hf' hv hw
    obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hw
    have pick (x) (hx : G.Adj v x) : ∃ i, (F i).Adj v x :=
      Set.nonempty_of_ncard_ne_zero (s := {i | (F i).Adj v x}) (by rw [cov v x hx]; decide)
    obtain ⟨i,hi⟩ := pick x he'
    obtain ⟨j,hj⟩ := pick y hf'
    let R := Relation.ReflTransGen (CornerAdj face v) s(v,x)
    let P := fun i => ∃ z, (F i).Adj v z ∧ R s(v,z)
    have extend (i z) (h : (F i).Adj v z) (hi : P i) : R s(v,z) := by
      obtain ⟨w,hw,hr⟩ := hi
      by_cases e : s(v,w) = s(v,z)
      · exact e ▸ hr
      obtain ⟨k, -, hk, hh⟩ := mk i v w hw
      refine hr.tail ⟨b k, e, by simp, by simp, ?_, ?_⟩
      · change s(v,w) ∈ (p (b.symm (b k))).2.edges
        rwa [b.symm_apply_apply]
      · change s(v,z) ∈ (p (b.symm (b k))).2.edges
        rw [b.symm_apply_apply]
        exact hh z h
    exact extend _ _ hj (link v P (fun z i j h g u => ⟨z,g,extend i z h u⟩)
      x y i j hi hj ⟨x,hi,.refl⟩)

lemma fromPairs {V : Type} {G : SimpleGraph V} [Finite V] {C : Type} [Finite C] (F : V → V → Set C)
    (sym : ∀ x y, F x y = F y x)
    (le : ∀ x y i, i ∈ F x y → G.Adj x y)
    (cov : ∀ x y, G.Adj x y → (F x y).ncard = 2)
    (deg : ∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)
    (rob : ∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) :
    HasCircularEmbedding G := by
  let H : C → SimpleGraph V := fun i => {
    Adj x y := i ∈ F x y
    symm := ⟨fun x y h => by rw [sym]; exact h⟩
    loopless := ⟨fun x h => (le x x i h).ne rfl⟩ }
  refine realize H (fun i x y h => le x y i h) (fun i v => deg v i) cov ?_
  intro v P hp x y i j hi hj
  exact rob v v P (fun z _ a ha b hb => hp z a b ha hb) x y i hi j hj

lemma partner {C : Type} {s : Set C} {x : C} (h : s.ncard = 2) (hx : x ∈ s) :
    ∃ y, y ≠ x ∧ s = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp h
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,hab.symm,rfl⟩
  · exact ⟨a,hab,pair_comm _ _⟩

-- Two sets of two neighbors in a subcubic star intersect. If differently
-- valued colors can meet only at z, the other label of an edge away from z
-- forces a third color there. This proves connectivity even after skipping z.
lemma low {V : Type} {G : SimpleGraph V} [Finite V] {C : Type} [Finite C] (F : V → V → Set C)
    (le : ∀ x y i, i ∈ F x y → G.Adj x y)
    (cov : ∀ x y, G.Adj x y → (F x y).ncard = 2)
    (deg : ∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)
    (v : V) (small : (G.neighborSet v).ncard ≤ 3) (z : V) (P : C → Prop)
    (h : ∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) :
    ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j := by
  intro x y i hi j hj pi
  by_contra nj
  let S := fun i => {x | i ∈ F v x}
  have sub (i) : S i ⊆ G.neighborSet v := fun x hx => le v x i hx
  have meet (k w) (hk : k ∈ F v w) (pk : P k) : k ∈ F v z ∧ j ∈ F v z := by
    have eq := ncard_union_add_ncard_inter (S k) (S j)
    have hk' : (S k).ncard = 2 := deg v k ⟨w,hk⟩
    have hj' : (S j).ncard = 2 := deg v j ⟨y,hj⟩
    have bd := (ncard_le_ncard (union_subset (sub k) (sub j))).trans small
    obtain ⟨u,hu,hj⟩ := nonempty_of_ncard_ne_zero (s := S k ∩ S j) (by omega)
    have uz : u = z := by
      by_contra hne
      exact nj (h u hne k hu j hj pk)
    subst u
    exact ⟨hu,hj⟩
  obtain ⟨iz,jz⟩ := meet i x hi pi
  obtain ⟨u,uz,eu⟩ := partner (deg v i ⟨x,hi⟩) (x := z) iz
  have iu : i ∈ F v u := show u ∈ S i from (by unfold S; rw [eu]; simp)
  obtain ⟨k,ki,ek⟩ := partner (cov v u (le _ _ i iu)) iu
  have ku : k ∈ F v u := by rw [ek]; simp
  have pk := h u uz i iu k ku pi
  have kz := (meet k u ku pk).1
  have ij : i ≠ j := fun e => nj (e ▸ pi)
  have pair : F v z = {i,j} := (eq_of_subset_of_ncard_le (pair_subset iz jz)
    (by rw [cov _ _ (le _ _ i iz), ncard_pair ij])).symm
  rw [pair, mem_insert_iff, mem_singleton_iff] at kz
  exact nj (kz.resolve_left ki ▸ pk)

lemma agree {C : Type} [Finite C] {A B : Set C} (ha : A.ncard = 2) (hb : B.ncard = 2)
    (P : C → Prop) (ub : ∀ i ∈ B, ∀ j ∈ B, P i → P j)
    (ud : ∀ i ∈ symmDiff A B, ∀ j ∈ symmDiff A B, P i → P j) :
    ∀ i ∈ A, ∀ j ∈ A, P i → P j := by
  by_cases h : B ⊆ A
  · rw [← eq_of_subset_of_ncard_le h (by omega)]
    exact ub
  obtain ⟨k,hk,hka⟩ := not_subset.mp h
  have hd : k ∈ symmDiff A B := mem_symmDiff.mpr (Or.inr ⟨hk,hka⟩)
  have mid (i) (hi : i ∈ A) : P i ↔ P k := by
    by_cases e : i ∈ B
    · exact ⟨ub _ e _ hk, ub _ hk _ e⟩
    · have h' : i ∈ symmDiff A B := mem_symmDiff.mpr (.inl ⟨hi,e⟩)
      exact ⟨ud _ h' _ hd, ud _ hd _ h'⟩
  exact fun i hi j hj => (mid j hj).mpr ∘ (mid i hi).mp

-- At a separator vertex, w points to the other separator vertex. If z is
-- on our side, use connectivity on the far side to recover agreement at w.
lemma halfLink {V : Type} {C : Type} [Finite C] (X Y : V → Set C) (w z : V) (P : C → Prop)
    (hx : (X w).ncard = 2) (hy : (Y w).ncard = 2)
    (sep : ∀ x, x ≠ w → X x = ∅ ∨ Y x = ∅)
    (rx : ∀ t, (∀ x, x ≠ t → ∀ i ∈ X x, ∀ j ∈ X x, P i → P j) →
      ∀ x y, ∀ i ∈ X x, ∀ j ∈ X y, P i → P j)
    (ry : ∀ t, (∀ x, x ≠ t → ∀ i ∈ Y x, ∀ j ∈ Y x, P i → P j) →
      ∀ x y, ∀ i ∈ Y x, ∀ j ∈ Y y, P i → P j)
    (u : ∀ x, x ≠ z → ∀ i ∈ symmDiff (X x) (Y x), ∀ j ∈ symmDiff (X x) (Y x), P i → P j) :
    ∀ x y, ∀ i ∈ X x, ∀ j ∈ X y, P i → P j := by
  have aux (x) (hw : x ≠ w) (hz : x ≠ z) : ∀ i ∈ X x, ∀ j ∈ X x, P i → P j := by
    rcases sep x hw with e|e
    · simp [e]
    · simpa [e,symmDiff_def] using u x hz
  by_cases wz : z = w
  · exact rx w (fun x h => aux x h (wz.symm ▸ h))
  rcases sep z wz with xz|yz
  · apply rx w
    intro x h
    by_cases e : x = z
    · simp [e,xz]
    exact aux x h e
  have byY : ∀ i ∈ Y w, ∀ j ∈ Y w, P i → P j := by
    apply ry w _ w w
    intro x h
    by_cases e : x = z
    · simp [e,yz]
    rcases sep x h with l|r
    · simpa [l,symmDiff_def] using u x e
    · simp [r]
  apply rx z
  intro x h
  by_cases e : x = w
  · subst x
    exact agree hx hy P byY (u w h)
  exact aux x e h

lemma starLink {V : Type} {C : Type} [Finite C] (X Y : V → Set C)
    (together : (∃ x, (X x).Nonempty) → (∃ y, (Y y).Nonempty) →
      ∃ w, (X w).ncard = 2 ∧ (Y w).ncard = 2 ∧ (∃ c ∈ X w, c ∈ Y w) ∧
        ∀ x, x ≠ w → X x = ∅ ∨ Y x = ∅)
    (z : V) (P : C → Prop)
    (rx : ∀ t, (∀ x, x ≠ t → ∀ i ∈ X x, ∀ j ∈ X x, P i → P j) →
      ∀ x y, ∀ i ∈ X x, ∀ j ∈ X y, P i → P j)
    (ry : ∀ t, (∀ x, x ≠ t → ∀ i ∈ Y x, ∀ j ∈ Y x, P i → P j) →
      ∀ x y, ∀ i ∈ Y x, ∀ j ∈ Y y, P i → P j)
    (u : ∀ x, x ≠ z → ∀ i ∈ symmDiff (X x) (Y x), ∀ j ∈ symmDiff (X x) (Y x), P i → P j) :
    ∀ x y, ∀ i ∈ symmDiff (X x) (Y x), ∀ j ∈ symmDiff (X y) (Y y), P i → P j := by
  by_cases a : ∃ x, (X x).Nonempty
  swap
  · push Not at a
    have e x := a x
    simp [e, symmDiff_def] at u ⊢
    exact ry z u
  by_cases b : ∃ x, (Y x).Nonempty
  swap
  · push Not at b
    have e x := b x
    simp [e, symmDiff_def] at u ⊢
    exact rx z u
  obtain ⟨w,hx,hy,⟨c,cx,cy⟩,sep⟩ := together a b
  have ux := halfLink X Y w z P hx hy sep rx ry u
  have uy := halfLink Y X w z P hy hx (fun x h => (sep x h).symm) ry rx
    (fun x h => by rw [symmDiff_comm]; exact u x h)
  intro x y i hi j hj pi
  have pc : P c := by
    rcases mem_symmDiff.mp hi with h|h
    · exact ux x w i h.1 c cx pi
    · exact uy x w i h.1 c cy pi
  rcases mem_symmDiff.mp hj with h|h
  · exact ux w y c cx j h.1 pc
  · exact uy w y c cy j h.1 pc

-- A shared color has one common neighbor on the two sides. Cancelling it
-- leaves the two distinct outer neighbors.
lemma starDeg {V : Type} (A B : Set V)
    (ha : A.Nonempty → A.ncard = 2) (hb : B.Nonempty → B.ncard = 2)
    (both : A.Nonempty → B.Nonempty → ∃ w, w ∈ A ∧ w ∈ B ∧ ∀ x ∈ A, x ∈ B → x = w)
    (ne : (symmDiff A B).Nonempty) : (symmDiff A B).ncard = 2 := by
  by_cases a : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp a] at ne ⊢
    simp [symmDiff_def] at ne ⊢
    exact hb ne
  by_cases b : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp b] at ne ⊢
    simp [symmDiff_def] at ne ⊢
    exact ha ne
  obtain ⟨w,hw,hv,uniq⟩ := both a b
  obtain ⟨u,hu,ea⟩ := partner (ha a) hw
  obtain ⟨v,hv',eb⟩ := partner (hb b) hv
  have uv : u ≠ v := by
    rintro rfl
    exact hu (uniq u (by rw [ea]; simp) (by rw [eb]; simp))
  refine ncard_eq_two.mpr ⟨u,v,uv,?_⟩
  ext x
  simp only [ea, eb, mem_symmDiff, mem_insert_iff, mem_singleton_iff]
  grind

lemma relabel {V : Type} {G : SimpleGraph V} {C : Type} {D : Type} (F : V → V → Set C)
    (sym : ∀ x y, F x y = F y x)
    (le : ∀ x y i, i ∈ F x y → G.Adj x y)
    (cov : ∀ x y, G.Adj x y → (F x y).ncard = 2)
    (deg : ∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)
    (rob : ∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)
    (f : C → D) (hf : Function.Injective f) :
    let X := fun x y => f '' F x y
    (∀ x y, X x y = X y x) ∧
    (∀ x y i, i ∈ X x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (X x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ X v x}.Nonempty → {x | i ∈ X v x}.ncard = 2) ∧
    (∀ v z (P : D → Prop), (∀ x, x ≠ z → ∀ i ∈ X v x, ∀ j ∈ X v x, P i → P j) →
      ∀ x y, ∀ i ∈ X v x, ∀ j ∈ X v y, P i → P j) := by
  dsimp only
  refine ⟨fun x y => congrArg (Set.image f) (sym x y), ?_, ?_, ?_, ?_⟩
  · rintro x y _ ⟨i,hi,rfl⟩
    exact le x y i hi
  · intro x y h
    rw [ncard_image_of_injective _ hf, cov x y h]
  · rintro v _ ⟨x,i,hi,rfl⟩
    have e : {y | f i ∈ f '' F v y} = {y | i ∈ F v y} := by
      ext y
      simp [hf.eq_iff]
    rw [e]
    exact deg v i ⟨x,hi⟩
  · rintro v z P h x y _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact rob v z (P ∘ f) (fun w hw a ha b hb =>
      h w hw _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)) x y i hi j hj

-- Combine the two labelings by symmetric difference on the virtual edge.
-- At every other edge the sum is just the old pair from its unique side.
lemma glueSame {V : Type} {G : SimpleGraph V} {C : Type} [Finite C] {M N : SimpleGraph V}
    (a b : V) (ma : M.Adj a b) (na : N.Adj a b)
    (touch : ∀ v x y, M.Adj v x → N.Adj v y → v ∈ s(a,b))
    (both : ∀ v x, M.Adj v x → N.Adj v x → s(v,x) = s(a,b))
    (out : ∀ v x, s(v,x) ≠ s(a,b) → (G.Adj v x ↔ M.Adj v x ∨ N.Adj v x))
    (X Y : V → V → Set C)
    (symX : ∀ x y, X x y = X y x)
    (leX : ∀ x y i, i ∈ X x y → M.Adj x y)
    (covX : ∀ x y, M.Adj x y → (X x y).ncard = 2)
    (degX : ∀ v i, {x | i ∈ X v x}.Nonempty → {x | i ∈ X v x}.ncard = 2)
    (robX : ∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ X v x, ∀ j ∈ X v x, P i → P j) →
      ∀ x y, ∀ i ∈ X v x, ∀ j ∈ X v y, P i → P j)
    (symY : ∀ x y, Y x y = Y y x)
    (leY : ∀ x y i, i ∈ Y x y → N.Adj x y)
    (covY : ∀ x y, N.Adj x y → (Y x y).ncard = 2)
    (degY : ∀ v i, {x | i ∈ Y v x}.Nonempty → {x | i ∈ Y v x}.ncard = 2)
    (robY : ∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ Y v x, ∀ j ∈ Y v x, P i → P j) →
      ∀ x y, ∀ i ∈ Y v x, ∀ j ∈ Y v y, P i → P j)
    (overlap : ∀ v x y c, c ∈ X v x → c ∈ Y v y → c ∈ X a b ∧ c ∈ Y a b)
    (common : ∃ c ∈ X a b, c ∈ Y a b)
    (present : G.Adj a b → (symmDiff (X a b) (Y a b)).ncard = 2)
    (absent : ¬G.Adj a b → X a b = Y a b) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  have border (v w : V) (hw : s(v,w) = s(a,b)) :
      X v w = X a b ∧ Y v w = Y a b ∧ (G.Adj v w ↔ G.Adj a b) := by
    rcases Sym2.eq_iff.mp hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,Iff.rfl⟩
    · exact ⟨symX _ _, symY _ _, G.adj_comm _ _⟩
  have sep (v w : V) (hw : s(v,w) = s(a,b)) (x : V) (h : x ≠ w) :
      X v x = ∅ ∨ Y v x = ∅ := by
    by_contra! hh
    obtain ⟨i,hi⟩ := hh.1
    obtain ⟨j,hj⟩ := hh.2
    have e := both v x (leX v x i hi) (leY v x j hj)
    have fix := Sym2.eq_iff.mp (e.trans hw.symm)
    exact h (by grind)
  refine ⟨C, inferInstance, fun v x => symmDiff (X v x) (Y v x), ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro v x
    rw [symX v x, symY v x]
  · intro v x i hi
    by_cases h : s(v,x) = s(a,b)
    · obtain ⟨hx,hy,hg⟩ := border v x h
      apply hg.mpr
      by_contra hn
      rw [hx,hy,absent hn] at hi
      simp at hi
    apply (out v x h).mpr
    rcases mem_symmDiff.mp hi with u|u
    · exact .inl (leX v x i u.1)
    · exact .inr (leY v x i u.1)
  · intro v x hv
    by_cases h : s(v,x) = s(a,b)
    · obtain ⟨hx,hy,hg⟩ := border v x h
      rw [hx,hy]
      exact present (hg.mp hv)
    rcases (out v x h).mp hv with m|n
    · have e : Y v x = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨i,hi⟩ =>
        h (both v x m (leY v x i hi))
      simpa [e,symmDiff_def] using covX v x m
    · have e : X v x = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨i,hi⟩ =>
        h (both v x (leX v x i hi) n)
      simpa [e,symmDiff_def] using covY v x n
  · intro v i
    apply starDeg {x | i ∈ X v x} {x | i ∈ Y v x} (degX v i) (degY v i)
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp (touch v x y (leX _ _ i hx) (leY _ _ i hy))
    obtain ⟨u,t,_⟩ := border v w hw.symm
    obtain ⟨m,n⟩ := overlap v x y i hx hy
    refine ⟨w, show i ∈ X v w from u.symm ▸ m, show i ∈ Y v w from t.symm ▸ n, ?_⟩
    intro z hz hz'
    have fix := Sym2.eq_iff.mp ((both v z (leX _ _ _ hz) (leY _ _ _ hz')).trans hw)
    grind
  · intro v z P
    refine starLink (X v) (Y v) ?_ z P (fun t => robX v t P) (fun t => robY v t P)
    rintro ⟨x,i,hx⟩ ⟨y,j,hy⟩
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp (touch v x y (leX _ _ i hx) (leY _ _ j hy))
    obtain ⟨u,t,_⟩ := border v w hw.symm
    refine ⟨w, ?_, ?_, ?_, sep v w hw.symm⟩
    · rw [u, covX _ _ ma]
    · rw [t, covY _ _ na]
    · rwa [u,t]

-- Identify both virtual colors if the edge disappears. If it stays,
-- identify just one so that the two remaining colors label the edge.
lemma align {C : Type} {D : Type} (A : Set C) (B : Set D) (ha : A.ncard = 2) (hb : B.ncard = 2) (keep : Prop) :
    ∃ (f : C → C ⊕ D) (g : D → C ⊕ D), Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i = g j → i ∈ A ∧ j ∈ B) ∧
      (∃ c ∈ f '' A, c ∈ g '' B) ∧
      (keep → (symmDiff (f '' A) (g '' B)).ncard = 2) ∧ (¬keep → f '' A = g '' B) := by
  classical
  obtain ⟨p,q,hp,rfl⟩ := ncard_eq_two.mp ha
  obtain ⟨r,s,hr,rfl⟩ := ncard_eq_two.mp hb
  let g : D → C ⊕ D := fun j => if j = r then .inl p else
    if j = s ∧ ¬keep then .inl q else .inr j
  refine ⟨Sum.inl, g, Sum.inl_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold g
    split_ifs <;> simp_all
    grind
  · intro i j
    unfold g
    split_ifs <;> simp_all
  · exact ⟨Sum.inl p, mem_image_of_mem _ (by simp), ⟨r, by simp, by simp [g]⟩⟩
  · intro hk
    refine ncard_eq_two.mpr ⟨Sum.inl q,Sum.inr s,by simp,?_⟩
    ext x
    simp [Set.image_pair, g, hr.symm, hk, mem_symmDiff]
    grind
  · intro hk
    simp [Set.image_pair, g, hr.symm, hk]

lemma glue {V : Type} {G : SimpleGraph V} {M N : SimpleGraph V}
    (a b : V) (ma : M.Adj a b) (na : N.Adj a b)
    (touch : ∀ v x y, M.Adj v x → N.Adj v y → v ∈ s(a,b))
    (both : ∀ v x, M.Adj v x → N.Adj v x → s(v,x) = s(a,b))
    (out : ∀ v x, s(v,x) ≠ s(a,b) → (G.Adj v x ↔ M.Adj v x ∨ N.Adj v x))
    (left : ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j))
    (right : ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → N.Adj x y) ∧
    (∀ x y, N.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  obtain ⟨C,hC,F,sf,lf,cf,df,rf⟩ := left
  obtain ⟨D,hD,H,sh,lh,ch,dh,rh⟩ := right
  obtain ⟨f,g,hf,hg,ov,co,pr,ab⟩ := align _ _ (cf _ _ ma) (ch _ _ na) (G.Adj a b)
  obtain ⟨sx,lx,cx,dx,rx⟩ := relabel F sf lf cf df rf f hf
  obtain ⟨sy,ly,cy,dy,ry⟩ := relabel H sh lh ch dh rh g hg
  refine glueSame a b ma na touch both out (fun x y => f '' F x y) (fun x y => g '' H x y)
    sx lx cx dx rx sy ly cy dy ry ?_ co pr ab
  rintro v x y _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
  obtain ⟨u,w⟩ := ov i j e.symm
  exact ⟨mem_image_of_mem _ u, j, w, e⟩

-- Extend a cut on one side to the whole graph by giving the outside the
-- common value at the surviving ends of the virtual edge.
lemma side {V : Type} {G : SimpleGraph V} {S A : Set V} {M : SimpleGraph V}
    (con : ∀ a (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → y ≠ a → (P x ↔ P y))
    (sub : A ⊆ S)
    (a b : V) (ab : M.Adj a b) (ha : a ∈ A) (hb : b ∈ A)
    (ports : ∀ x ∈ A, ∀ y, y ∉ A → G.Adj x y → x = a ∨ x = b)
    (inside : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → M.Adj x y) :
    ∀ a (P : V → Prop),
      (∀ x y, M.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ a → y ≠ a → (P x ↔ P y) := by
  classical
  intro z P h x hx y hy xz yz
  let Q := fun x => if x ∈ A then P x else if a = z then P b else P a
  have pin (x) (hx : x = a ∨ x = b) (ne : x ≠ z) :
      P x ↔ (if a = z then P b else P a) := by
    rcases hx with rfl|rfl
    · simp [ne]
    · by_cases e : a = z
      · simp [e]
      simpa [e] using (h _ _ ab e ne).symm
  have closed : ∀ u v, G.Adj u v → u ≠ z → v ≠ z → (Q u ↔ Q v) := by
    intro u v uv hu hv
    unfold Q
    by_cases su : u ∈ A <;> by_cases sv : v ∈ A
    · simpa [su,sv] using h u v (inside u su v sv uv) hu hv
    · simpa [su,sv] using pin u (ports _ su _ sv uv) hu
    · simpa [su,sv] using (pin v (ports _ sv _ su uv.symm) hv).symm
    · simp [su,sv]
  simpa [Q,hx,hy] using con z Q closed x (sub hx) y (sub hy) xz yz

lemma makeSide {V : Type} {G : SimpleGraph V} [Finite V] {S : Set V}
    (con : ∀ a (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → y ≠ a → (P x ↔ P y))
    (ih : ∀ (A : Set V) (M : SimpleGraph V), A.ncard < S.ncard → 3 ≤ A.ncard →
      (∀ x y, M.Adj x y → x ∈ A) →
      (∀ a (P : V → Prop),
      (∀ x y, M.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j))
    (a b : V) (ne : a ≠ b) (A : Set V) (sub : A ⊆ S) (ha : a ∈ A) (hb : b ∈ A)
    (p q : V) (hp : p ∈ A) (pa : p ≠ a) (pb : p ≠ b) (hq : q ∈ S) (out : q ∉ A)
    (ports : ∀ x ∈ A, ∀ y, y ∉ A → G.Adj x y → x = a ∨ x = b) :
    ∃ M : SimpleGraph V, (∀ v x, M.Adj v x ↔ v ∈ A ∧ x ∈ A ∧ (G.Adj v x ∨ s(v,x) = s(a,b))) ∧
    (∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)) := by
  let M : SimpleGraph V := {
    Adj v x := v ∈ A ∧ x ∈ A ∧ (G.Adj v x ∨ s(v,x) = s(a,b))
    symm := ⟨fun v x h => ⟨h.2.1,h.1,h.2.2.imp (fun g => g.symm)
      (fun e => (Sym2.eq_swap).trans e)⟩⟩
    loopless := ⟨by
      rintro v ⟨_,_,h|h⟩
      · exact h.ne rfl
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ne rfl⟩ }
  have small := ncard_lt_ncard ((ssubset_iff_of_subset sub).mpr ⟨q,hq,out⟩)
  have card : 3 ≤ A.ncard := by
    have h : {p,a,b} ⊆ A := insert_subset hp (pair_subset ha hb)
    exact (ncard_eq_three.mpr ⟨p,a,b,pa,pb,ne,rfl⟩).symm.le.trans (ncard_le_ncard h)
  have edge : M.Adj a b := ⟨ha,hb,.inr rfl⟩
  exact ⟨M, fun _ _ => Iff.rfl, ih A M small card (fun _ _ h => h.1)
    (side con sub a b edge ha hb ports (fun _ h _ k u => ⟨h,k,.inl u⟩))⟩

-- Split a failure of connectivity after two deletions. Each side has two
-- ports and an interior vertex, and omits an interior vertex of the other.
lemma splitPair {V : Type} {G : SimpleGraph V} [Finite V] {S : Set V}
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (con : ∀ a (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → y ≠ a → (P x ↔ P y))
    (ih : ∀ (A : Set V) (M : SimpleGraph V), A.ncard < S.ncard → 3 ≤ A.ncard →
      (∀ x y, M.Adj x y → x ∈ A) →
      (∀ a (P : V → Prop),
      (∀ x y, M.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j))
    (sep : ¬ (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y))) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  push Not at sep
  obtain ⟨a,b,P,h,x,hx,y,hy,xa,xb,ya,yb,diff⟩ := sep
  have dis : ¬(P x ↔ P y) := by
    rintro e
    exact diff.elim (fun k => k.2 (e.mp k.1)) (fun k => k.1 (e.mpr k.2))
  have ne : a ≠ b := by
    rintro rfl
    exact dis (con a P (fun u v e i j => h u v e i i j j) x hx y hy xa ya)
  have ha : a ∈ S := by
    by_contra hn
    have aux (u v) (e : G.Adj u v) : u ≠ a := fun k => hn (k ▸ sup u v e)
    exact dis (con b P (fun u v e i j => h u v e (aux _ _ e) i (aux _ _ e.symm) j)
      x hx y hy xb yb)
  have hb : b ∈ S := by
    by_contra hn
    have aux (u v) (e : G.Adj u v) : u ≠ b := fun k => hn (k ▸ sup u v e)
    exact dis (con a P (fun u v e i j => h u v e i (aux _ _ e) j (aux _ _ e.symm))
      x hx y hy xa ya)
  let A := {u ∈ S | u = a ∨ u = b ∨ (P u ↔ P x)}
  let B := {u ∈ S | u = a ∨ u = b ∨ ¬(P u ↔ P x)}
  have aA : a ∈ A := ⟨ha,.inl rfl⟩
  have aB : a ∈ B := ⟨ha,.inl rfl⟩
  have bA : b ∈ A := ⟨hb,.inr (.inl rfl)⟩
  have bB : b ∈ B := ⟨hb,.inr (.inl rfl)⟩
  have px : x ∈ A := ⟨hx,.inr (.inr Iff.rfl)⟩
  have qy : y ∈ B := ⟨hy,.inr (.inr (fun e => dis e.symm))⟩
  have meet (u) (i : u ∈ A) (j : u ∈ B) : u = a ∨ u = b := by
    by_contra! hn
    exact ((j.2.resolve_left hn.1).resolve_left hn.2) ((i.2.resolve_left hn.1).resolve_left hn.2)
  have cross (u v) (e : G.Adj u v) (i : u ∈ A) (j : v ∈ B) :
      (u = a ∨ u = b) ∨ v = a ∨ v = b := by
    by_contra! h'
    obtain ⟨⟨ua,ub⟩,va,vb⟩ := h'
    have eq := h u v e ua ub va vb
    exact ((j.2.resolve_left va).resolve_left vb)
      (eq.symm.trans ((i.2.resolve_left ua).resolve_left ub))
  have union (u) (hu : u ∈ S) : u ∈ A ∨ u ∈ B :=
    (Classical.em (P u ↔ P x)).imp (fun e => ⟨hu,.inr (.inr e)⟩) (fun e => ⟨hu,.inr (.inr e)⟩)
  obtain ⟨M,em,l⟩ := makeSide con ih a b ne A (fun _ u => u.1) aA bA x y px xa xb hy
    (fun k => (meet y k qy).elim ya yb) (by
      intro u i v j e
      have d := cross u v e i ((union v (sup _ _ e.symm)).resolve_left j)
      exact d.resolve_right (by rintro (rfl|rfl) <;> contradiction))
  obtain ⟨N,en,r⟩ := makeSide con ih a b ne B (fun _ u => u.1) aB bB y x qy ya yb hx
    (fun k => (meet x px k).elim xa xb) (by
      intro u i v j e
      have d := cross v u e.symm ((union v (sup _ _ e.symm)).resolve_right j) i
      exact d.resolve_left (by rintro (rfl|rfl) <;> contradiction))
  have ma := (em a b).mpr ⟨aA,bA,.inr rfl⟩
  have na := (en a b).mpr ⟨aB,bB,.inr rfl⟩
  refine glue a b ma na ?_ ?_ ?_ l r
  · intro u v w i j
    exact Sym2.mem_iff.mpr (meet u ((em _ _).mp i).1 ((en _ _).mp j).1)
  · intro u v i j
    have u' := meet u ((em _ _).mp i).1 ((en _ _).mp j).1
    have v' := meet v ((em _ _).mp i).2.1 ((en _ _).mp j).2.1
    have uv := i.ne
    rw [Sym2.eq_iff]
    clear * - u' v' uv
    grind
  · intro u v uv
    rw [em,en]
    constructor
    · intro e
      rcases union u (sup _ _ e) with i|i <;> rcases union v (sup _ _ e.symm) with j|j
      · exact .inl ⟨i,j,.inl e⟩
      · rcases cross u v e i j with (rfl|rfl)|rfl|rfl
        · exact .inr ⟨aB,j,.inl e⟩
        · exact .inr ⟨bB,j,.inl e⟩
        · exact .inl ⟨i,aA,.inl e⟩
        · exact .inl ⟨i,bA,.inl e⟩
      · rcases cross v u e.symm j i with (rfl|rfl)|rfl|rfl
        · exact .inr ⟨i,aB,.inl e⟩
        · exact .inr ⟨i,bB,.inl e⟩
        · exact .inl ⟨aA,j,.inl e⟩
        · exact .inl ⟨bA,j,.inl e⟩
      · exact .inr ⟨i,j,.inl e⟩
    · rintro (⟨_,_,d⟩|⟨_,_,d⟩) <;> exact d.resolve_right uv

lemma sumPair {C : Type} [Fintype C] (s : Set C) (a b : C) (ab : a ≠ b)
    (e : s = {a,b}) (f : C → ZMod 2) [DecidablePred (· ∈ s)] :
    (∑ i : C, if i ∈ s then f i else 0) = f a + f b := by
  classical
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (· ∈ s) = {a,b} := by ext; simp [e]
  rw [h,Finset.sum_pair ab]

-- Parity makes the link test robust. Every label occurs twice, so a cut
-- of the color graph cannot cross just one edge.
lemma bridge {V : Type} {C : Type} [Finite V] [Finite C] (X : V → Set C)
    (two : ∀ x, (X x).Nonempty → (X x).ncard = 2)
    (deg : ∀ i, {x | i ∈ X x}.Nonempty → {x | i ∈ X x}.ncard = 2)
    (z : V) (P : C → Prop)
    (h : ∀ x, x ≠ z → ∀ i ∈ X x, ∀ j ∈ X x, P i → P j) :
    ∀ x, ∀ i ∈ X x, ∀ j ∈ X x, P i → P j := by
  classical
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype C := Fintype.ofFinite _
  let f : C → ZMod 2 := fun i => if P i then 1 else 0
  let g : V → ZMod 2 := fun x => ∑ i, if i ∈ X x then f i else 0
  have twice (a : ZMod 2) : a + a = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have total : ∑ x, g x = 0 := by
    unfold g
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : {x | i ∈ X x}.Nonempty
    · obtain ⟨a,b,ab,e⟩ := ncard_eq_two.mp (deg i hi)
      exact (sumPair _ _ _ ab e (fun _ => f i)).trans (twice _)
    · have ht : ∀ x, i ∉ X x := fun x k => hi ⟨x,k⟩
      simp [ht]
  have zero (x : V) (_ : x ∈ Finset.univ) (hx : x ≠ z) : g x = 0 := by
    by_cases k : (X x).Nonempty
    · obtain ⟨a,b,ab,e⟩ := ncard_eq_two.mp (two x k)
      have ha : a ∈ X x := by simp [e]
      have hb : b ∈ X x := by simp [e]
      have eq : P a ↔ P b := ⟨h x hx _ ha _ hb,h x hx _ hb _ ha⟩
      unfold g
      rw [sumPair _ _ _ ab e f, show f a = f b by simp [f,eq], twice]
    · simp [g, not_nonempty_iff_eq_empty.mp k]
  rw [Finset.sum_eq_single z zero (by simp)] at total
  intro x i hi j hj pi
  by_cases e : x = z
  swap
  · exact h x e i hi j hj pi
  subst x
  by_contra nj
  have ij : i ≠ j := fun e => nj (e ▸ pi)
  have xij := (eq_of_subset_of_ncard_le (pair_subset hi hj)
    (by rw [two _ ⟨i,hi⟩,ncard_pair ij])).symm
  unfold g at total
  rw [sumPair _ _ _ ij xij f] at total
  simp [f,pi,nj] at total

lemma around {V : Type} {G : SimpleGraph V} {C : Type} [Finite V] (a : V) (f : V → C) (σ : Equiv.Perm V)
    (cy : σ.IsCycle) (mov : ∀ x, σ x ≠ x ↔ G.Adj a x) (P : C → Prop)
    (step : ∀ x, G.Adj a x → (P (f x) ↔ P (f (σ x)))) :
    ∀ x y, G.Adj a x → G.Adj a y → P (f x) → P (f y) := by
  intro x y hx hy px
  obtain ⟨n,rfl⟩ := cy.exists_pow_eq ((mov x).mpr hx) ((mov y).mpr hy)
  clear hy
  induction n with
  | zero => exact px
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    by_cases h : σ ((σ ^ n) x) = (σ ^ n) x
    · rwa [h]
    exact (step _ ((mov _).mp h)).mp ih

-- At the new vertex the spoke pairs run around one permutation cycle.
lemma makeRing {V : Type} {G : SimpleGraph V} {C : Type} [Finite V] (a : V) (f : V → C) (σ : Equiv.Perm V)
    (cy : σ.IsCycle) (mov : ∀ x, σ x ≠ x ↔ G.Adj a x) (inj : InjOn f (G.neighborSet a))
    (T : V → Set C)
    (spec : ∀ x i, i ∈ T x ↔ G.Adj a x ∧ (i = f x ∨ i = f (σ x))) :
    (∀ x, G.Adj a x → (T x).ncard = 2) ∧
    (∀ i, {x | i ∈ T x}.Nonempty → {x | i ∈ T x}.ncard = 2) ∧
    (∀ P : C → Prop, (∀ x, ∀ i ∈ T x, ∀ j ∈ T x, P i → P j) →
      ∀ x y, ∀ i ∈ T x, ∀ j ∈ T y, P i → P j) := by
  have next (x) (hx : G.Adj a x) : G.Adj a (σ x) :=
    (mov _).mp (fun h => (mov _).mpr hx (σ.injective h))
  have prev (x) (hx : G.Adj a x) : G.Adj a (σ.symm x) := by
    apply (mov _).mp
    rw [σ.apply_symm_apply]
    intro h
    exact (mov _).mpr hx ((congrArg σ h).trans (σ.apply_symm_apply _))
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    have ne : f x ≠ f (σ x) := fun e => (mov _).mpr h (inj (next _ h) h e.symm)
    exact ncard_eq_two.mpr ⟨_,_,ne,by ext i; simp [spec,h]⟩
  · rintro i ⟨x,hx⟩
    obtain ⟨x,h,rfl⟩ : ∃ x, G.Adj a x ∧ i = f x := by
      obtain ⟨g,e|e⟩ := (spec x i).mp hx
      · exact ⟨_,g,e⟩
      · exact ⟨_,next _ g,e⟩
    have ne : x ≠ σ.symm x := fun e => (mov _).mpr h ((congrArg σ e).trans (σ.apply_symm_apply _))
    refine ncard_eq_two.mpr ⟨_,_,ne,?_⟩
    ext y
    rw [mem_ofPred, spec, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hy,e|e⟩
      · exact .inl (inj hy h e.symm)
      · exact .inr (σ.injective ((inj (next y hy) h e.symm).trans (σ.apply_symm_apply _).symm))
    · rintro (rfl|rfl)
      · exact ⟨h,.inl rfl⟩
      · exact ⟨prev _ h,.inr (by rw [σ.apply_symm_apply])⟩
  · intro P u x y i hi j hj pi
    have start (x) (h : G.Adj a x) : f x ∈ T x := (spec _ _).mpr ⟨h,.inl rfl⟩
    have finish (x) (h : G.Adj a x) : f (σ x) ∈ T x := (spec _ _).mpr ⟨h,.inr rfl⟩
    have hx := ((spec x i).mp hi).1
    have hy := ((spec y j).mp hj).1
    exact u y _ (start y hy) j hj (around a f σ cy mov P
      (fun w h => ⟨u w _ (start _ h) _ (finish _ h), u w _ (finish _ h) _ (start _ h)⟩)
      x y hx hy (u x i hi _ (start x hx) pi))

-- Add the spokes. Their labels fill exactly the degree-one deficits.
-- A color on a new spoke also occurs at its old endpoint in the smaller graph.
lemma cap {V : Type} {G : SimpleGraph V} {C : Type} [Finite V] [hC : Finite C]
    (a : V) (F : V → V → Set C) (T : V → Set C)
    (sym : ∀ x y, F x y = F y x)
    (le : ∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y)
    (cov : ∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2)
    (deg : ∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧ ({x | i ∈ F v x}.ncard = 1 ↔ i ∈ T v))
    (link : ∀ v, v ≠ a → 4 ≤ (G.neighborSet v).ncard → ∀ P : C → Prop,
      (∀ x, ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)
    (sub : ∀ x i, i ∈ T x → G.Adj a x)
    (tc : ∀ x, G.Adj a x → (T x).ncard = 2)
    (td : ∀ i, {x | i ∈ T x}.Nonempty → {x | i ∈ T x}.ncard = 2)
    (tl : ∀ P : C → Prop, (∀ x, ∀ i ∈ T x, ∀ j ∈ T x, P i → P j) →
      ∀ x y, ∀ i ∈ T x, ∀ j ∈ T y, P i → P j) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  let X := fun x y => if x = a then T y else if y = a then T x else F x y
  have symX (x y) : X x y = X y x := by
    by_cases h : x = a <;> by_cases k : y = a <;> simp [X,h,k,sym x y]
  have leX (x y i) (hi : i ∈ X x y) : G.Adj x y := by
    by_cases h : x = a
    · subst x
      exact sub y i (by simpa [X] using hi)
    by_cases k : y = a
    · subst y
      exact (sub x i (by simpa [X,h] using hi)).symm
    exact (deleteIncidenceSet_adj.mp (le x y i (by simpa [X,h,k] using hi))).1
  have covX (x y) (h : G.Adj x y) : (X x y).ncard = 2 := by
    by_cases u : x = a
    · subst x
      simpa [X] using tc _ h
    by_cases v : y = a
    · subst y
      simpa [X,u] using tc _ h.symm
    simpa [X,u,v] using cov x y (deleteIncidenceSet_adj.mpr ⟨h,u,v⟩)
  have miss (v i) : a ∉ {x | i ∈ F v x} :=
    fun h => (deleteIncidenceSet_adj.mp (le v a i h)).2.2 rfl
  have diff (v) (hv : v ≠ a) (i) :
      {x | i ∈ X v x} = if i ∈ T v then insert a {x | i ∈ F v x} else {x | i ∈ F v x} := by
    ext x
    have h : i ∉ F v a := miss v i
    by_cases k : x = a <;> by_cases l : i ∈ T v <;> simp [X,hv,k,l,h]
  have degX (v i) (hi : {x | i ∈ X v x}.Nonempty) : {x | i ∈ X v x}.ncard = 2 := by
    by_cases e : v = a
    · subst v
      simpa [X] using td i (by simpa [X] using hi)
    rw [diff v e i] at hi ⊢
    have one : {x | i ∈ F v x}.ncard = 1 ↔ i ∈ T v := (deg v i).2
    split_ifs at hi ⊢ with h
    · rw [ncard_insert_of_notMem (miss v i),one.mpr h]
    · have lo := (ncard_pos (s := {x | i ∈ F v x})).mpr hi
      have up := (deg v i).1
      have no := one.not.mpr h
      omega
  have internal (v) (hv : v ≠ a) (x i) (hi : i ∈ X v x) : ∃ w, i ∈ F v w := by
    by_cases k : x = a
    · subst x
      have e := (deg v i).2.mpr (show i ∈ T v by simpa [X,hv] using hi)
      exact (ncard_pos (s := {x | i ∈ F v x})).mp (show 0 < {x | i ∈ F v x}.ncard by omega)
    exact ⟨x,by simpa [X,hv,k] using hi⟩
  refine ⟨C,hC,X,symX,leX,covX,degX,?_⟩
  intro v z P h
  by_cases small : (G.neighborSet v).ncard ≤ 3
  · exact low X leX covX degX v small z P h
  have closed := bridge (X v) (fun x ⟨i,hi⟩ => covX v x (leX _ _ i hi)) (degX v) z P h
  by_cases e : v = a
  · subst v
    simpa [X] using tl P (by simpa [X] using closed)
  have lift (x i) (hi : i ∈ F v x) : i ∈ X v x := by
    have hx := (deleteIncidenceSet_adj.mp (le _ _ _ hi)).2.2
    simpa [X,e,hx] using hi
  intro x y i hi j hj
  obtain ⟨u,hu⟩ := internal v e x i hi
  obtain ⟨w,hw⟩ := internal v e y j hj
  exact link v e (by omega) P (fun x i hi j hj =>
    closed x i (lift _ _ hi) j (lift _ _ hj)) u w i hu j hw

lemma apex {V : Type} {G : SimpleGraph V} [Finite V] (a : V)
    (paths : ∃ (C : Type) (_ : Finite C) (F : V → V → Set C) (f : V → C) (σ : Equiv.Perm V),
    σ.IsCycle ∧ (∀ x, σ x ≠ x ↔ G.Adj a x) ∧ InjOn f (G.neighborSet a) ∧
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y) ∧
    (∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧
      ({x | i ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (i = f v ∨ i = f (σ v)))) ∧
    (∀ v, v ≠ a → 4 ≤ (G.neighborSet v).ncard → ∀ P : C → Prop,
      (∀ x, ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  obtain ⟨C,hC,F,f,σ,cy,mov,inj,sym,le,cov,deg,link⟩ := paths
  let T := fun x => {i | G.Adj a x ∧ (i = f x ∨ i = f (σ x))}
  obtain ⟨tc,td,tl⟩ := makeRing a f σ cy mov inj T (fun _ _ => Iff.rfl)
  exact cap a F T sym le cov deg link (fun _ _ h => h.1) tc td tl

lemma sizeBound {V : Type} {G : SimpleGraph V} [Finite V] {S : Set V} (sz : 3 ≤ S.ncard)
    (strong : ∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y))
    (v : V) (hv : v ∈ S) (small : (G.neighborSet v).ncard ≤ 2) :
    S.ncard ≤ (G.neighborSet v).ncard + 1 := by
  classical
  have shrink (a b : V) (ha : v ≠ a) (hb : v ≠ b)
      (sub : G.neighborSet v ⊆ {a,b}) : S ⊆ {v,a,b} := by
    have h (u w : V) (e : G.Adj u w) (ua : u ≠ a) (ub : u ≠ b) (wa : w ≠ a) (wb : w ≠ b) :
        u = v ↔ w = v := by
      constructor
      · rintro rfl
        exact False.elim ((mem_insert_iff.mp (sub e)).elim wa wb)
      · rintro rfl
        exact False.elim ((mem_insert_iff.mp (sub e.symm)).elim ua ub)
    intro x hx
    by_cases xa : x = a
    · simp [xa]
    by_cases xb : x = b
    · simp [xb]
    have xv := (strong a b (fun y => y = v) h v hv x hx ha hb xa xb).mp rfl
    simp [xv]
  have non : (G.neighborSet v).Nonempty := by
    by_contra! h
    have card := ncard_sdiff_singleton_of_mem hv
    obtain ⟨w,_,hw⟩ := (ncard_pos (s := S \ {v})).mp (by omega)
    have ne : v ≠ w := (show w ≠ v from hw).symm
    have sub : G.neighborSet v ⊆ {w,w} := by rw [h]; exact empty_subset _
    have k := ncard_le_ncard (shrink w w ne ne sub)
    rw [pair_eq_singleton, ncard_pair ne] at k
    omega
  have sub : S ⊆ insert v (G.neighborSet v) := by
    by_cases h : (G.neighborSet v).ncard = 2
    · obtain ⟨a,b,_,e⟩ := ncard_eq_two.mp h
      have ha : G.Adj v a := show a ∈ G.neighborSet v by simp [e]
      have hb : G.Adj v b := show b ∈ G.neighborSet v by simp [e]
      rw [e]
      exact shrink a b ha.ne hb.ne e.subset
    · have pos := (ncard_pos (s := G.neighborSet v)).mpr non
      obtain ⟨a,e⟩ := ncard_eq_one.mp (show (G.neighborSet v).ncard = 1 by omega)
      have ha : G.Adj v a := show a ∈ G.neighborSet v by simp [e]
      simpa [e] using shrink a a ha.ne ha.ne (by simp [e])
  exact (ncard_le_ncard sub).trans (ncard_insert_le _ _)

-- Replace each edge color by the complementary pair of colors.
lemma colored {V : Type} {G : SimpleGraph V} [Finite V] {S : Set V}
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (reg : ∀ v ∈ S, (G.neighborSet v).ncard = 3)
    (col : ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
      ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) := by
  obtain ⟨c,sym,hc⟩ := col
  let F := fun x y => {i | G.Adj x y ∧ i ≠ c x y}
  refine ⟨Fin 3,inferInstance,F,?_,fun _ _ _ h => h.1,?_,?_⟩
  · intro x y
    ext i
    exact and_congr (G.adj_comm x y) (by rw [sym])
  · intro x y e
    have eq : F x y = univ \ {c x y} := by ext; simp [F,e]
    rw [eq,ncard_sdiff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_fin]
  · rintro v i ⟨x,hx⟩
    have hv := sup v x hx.1
    obtain ⟨w,hw,rfl⟩ := (hc v hv).surjOn (mem_univ i)
    have eq : {y | c v w ∈ F v y} = G.neighborSet v \ {w} := by
      ext y
      constructor
      · exact fun h => ⟨h.1,fun e => h.2 (by rw [show y = w from e])⟩
      · exact fun h => ⟨h.1,fun e => h.2 ((hc v hv).injOn h.1 hw e.symm)⟩
    rw [eq,ncard_sdiff_singleton_of_mem hw,reg v hv]

-- The rim is a single color. Each rim edge also names its own triangle.
lemma wheel {V : Type} {G : SimpleGraph V} [Finite V] {S : Set V} (sz : 3 ≤ S.ncard)
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (strong : ∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y))
    (a : V) (high : 4 ≤ (G.neighborSet a).ncard)
    (simple : ¬(∃ x ∈ S, x ≠ a ∧ (¬G.Adj a x ∨ 4 ≤ (G.neighborSet x).ncard))) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  push Not at simple
  let H := G.deleteIncidenceSet a
  have big := high.trans (ncard_le_ncard (show G.neighborSet a ⊆ S from
    fun x h => sup x a (show G.Adj a x from h).symm))
  have rim (x y) (h : H.Adj x y) : G.Adj a x := by
    obtain ⟨e,hx,-⟩ := deleteIncidenceSet_adj.mp h
    exact (simple x (sup x y e) hx).1
  have count (x) (h : G.Adj a x) : (H.neighborSet x).ncard = 2 := by
    have hx := sup x a h.symm
    have lo := sizeBound sz strong x hx
    have hi := (simple x hx h.ne.symm).2
    have eq : H.neighborSet x = G.neighborSet x \ {a} := by
      ext y
      simp [H,deleteIncidenceSet_adj,h.ne.symm]
    rw [eq,ncard_sdiff_singleton_of_mem (show a ∈ G.neighborSet x from h.symm)]
    omega
  let tag : V → V → Option (Sym2 V) := fun x y => some s(x,y)
  have flip (x y) : tag x y = tag y x := congrArg some Sym2.eq_swap
  have inj (x) : Function.Injective (tag x) := by
    intro y z he
    have e := Sym2.eq_iff.mp (Option.some.inj he)
    grind
  let T := fun x => tag x '' H.neighborSet x
  let F := fun x y => {i | H.Adj x y ∧ (i = none ∨ i = tag x y)}
  refine cap a F T ?_ (fun _ _ _ h => h.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y
    ext i
    simp only [F,mem_ofPred,H.adj_comm x y,flip x y]
  · intro x y h
    have e : F x y = {none,tag x y} := by ext; simp [F,show H.Adj x y from h]
    exact ncard_eq_two.mpr ⟨_,_,by simp [tag],e⟩
  · intro v i
    by_cases ht : i ∈ T v
    · obtain ⟨w,hw,rfl⟩ := ht
      have eq : {x | tag v w ∈ F v x} = {w} := by
        ext x
        simp only [F,mem_ofPred,mem_singleton_iff]
        constructor
        · rintro ⟨_,h|h⟩
          · contradiction
          exact (inj _ h).symm
        · rintro rfl
          exact ⟨hw,.inr rfl⟩
      rw [eq,ncard_singleton]
      exact ⟨by decide, iff_of_true rfl (mem_image_of_mem _ hw)⟩
    by_cases h : {x | i ∈ F v x}.Nonempty
    · obtain ⟨x,hx,e|e⟩ := h
      · subst i
        have eq : {x | none ∈ F v x} = H.neighborSet v := by ext; simp [F]
        rw [eq,count v (rim v x hx)]
        simp [ht]
      exact (ht ⟨x,hx,e.symm⟩).elim
    rw [not_nonempty_iff_eq_empty.mp h,ncard_empty]
    simp [ht]
  · intro v h g
    obtain ⟨x,hx⟩ := (ncard_pos (s := G.neighborSet v)).mp (by omega)
    exact ((simple v (sup v x hx) h).2.not_ge g).elim
  · rintro x _ ⟨w,hw,rfl⟩
    exact rim _ _ hw
  · intro x h
    unfold T
    rw [ncard_image_of_injective _ (inj x),count x h]
  · rintro _ ⟨x,y,hy,rfl⟩
    have e : {v | tag x y ∈ T v} = {x,y} := by
      ext v
      rw [mem_ofPred,mem_insert_iff,mem_singleton_iff]
      constructor
      · rintro ⟨u,_,h⟩
        exact (Sym2.eq_iff.mp (Option.some.inj h)).imp And.left And.left
      · rintro (rfl|rfl)
        · exact mem_image_of_mem _ hy
        exact ⟨_,(show H.Adj x v from hy).symm,flip _ _⟩
    rw [e,ncard_pair (show H.Adj x y from hy).ne]
  · intro P h x y i hi j hj pi
    let Q := fun v => ∃ c ∈ T v, P c
    have pass (u v) (e : H.Adj u v) (q : Q u) : Q v := by
      obtain ⟨c,hc,pc⟩ := q
      exact ⟨tag u v, ⟨u,e.symm,flip _ _⟩,h _ _ hc _ (mem_image_of_mem _ e) pc⟩
    have closed (u v) (e : G.Adj u v) (ua _ : u ≠ a) (va _ : v ≠ a) : Q u ↔ Q v := by
      have d : H.Adj u v := deleteIncidenceSet_adj.mpr ⟨e,ua,va⟩
      exact ⟨pass u v d,pass v u d.symm⟩
    have hx : G.Adj a x := by obtain ⟨u,hu,_⟩ := hi; exact rim x u hu
    have hy : G.Adj a y := by obtain ⟨v,hv,_⟩ := hj; exact rim y v hv
    obtain ⟨k,hk,pk⟩ := (strong a a Q closed x (sup _ _ hx.symm) y (sup _ _ hy.symm)
      hx.ne.symm hx.ne.symm hy.ne.symm hy.ne.symm).mp ⟨i,hi,pi⟩
    exact h y k hk j hj pk

lemma subcubic {V : Type} {G : SimpleGraph V} [Fintype V] {S : Set V} (h₁ : H1)
    (sz : 3 ≤ S.ncard)
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (strong : ∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y))
    (small : ∀ v, (G.neighborSet v).ncard ≤ 3) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  suffices h : ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) by
    obtain ⟨C,hC,F,s,l,c,d⟩ := h
    exact ⟨C,hC,F,s,l,c,d,fun v => low F l c d v (small v)⟩
  by_cases big : 4 ≤ S.ncard
  · have reg (v) (h : v ∈ S) : (G.neighborSet v).ncard = 3 := by
      have u := small v
      have b := sizeBound sz strong v h
      omega
    by_cases col : ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
      ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ
    · exact colored sup reg col
    exact h₁ V S G big sup strong reg col
  let F := fun x y => { _i : Fin 2 | G.Adj x y}
  refine ⟨Fin 2,inferInstance,F,?_,fun _ _ _ h => h,?_,?_⟩
  · intro x y
    ext
    exact G.adj_comm _ _
  · intro x y e
    rw [show F x y = univ by ext; simp [F,e],ncard_univ,Nat.card_fin]
  · rintro v i ⟨x,hx⟩
    change (G.neighborSet v).ncard = 2
    have hv := sup v x hx
    have sub : G.neighborSet v ⊆ S \ {v} := fun y h =>
      ⟨sup _ _ (show G.Adj v y from h).symm, (show G.Adj v y from h).ne.symm⟩
    have up := ncard_le_ncard sub
    rw [ncard_sdiff_singleton_of_mem hv] at up
    have b := sizeBound sz strong v hv
    omega

lemma dropVertex {V : Type} {G : SimpleGraph V} [Fintype V] {S : Set V}
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (strong : ∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y))
    (ih : ∀ (A : Set V) (M : SimpleGraph V), A.ncard < S.ncard → 3 ≤ A.ncard →
      (∀ x y, M.Adj x y → x ∈ A) →
      (∀ a (P : V → Prop),
      (∀ x y, M.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j))
    (a : V) (high : 4 ≤ (G.neighborSet a).ncard) :
    ∀ v ∈ S, HasCircularEmbedding (G.deleteIncidenceSet v) := by
  have sz := high.trans (ncard_le_ncard (show G.neighborSet a ⊆ S from
    fun x h => sup x a (show G.Adj a x from h).symm))
  intro v hv
  have card := ncard_sdiff_singleton_of_mem hv
  have s (x y) (e : (G.deleteIncidenceSet v).Adj x y) : x ∈ S \ {v} :=
    ⟨sup _ _ (deleteIncidenceSet_adj.mp e).1,(deleteIncidenceSet_adj.mp e).2.1⟩
  have con : ∀ a (P : V → Prop),
      (∀ x y, (G.deleteIncidenceSet v).Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ (S \ {v}), ∀ y ∈ (S \ {v}), x ≠ a → y ≠ a → (P x ↔ P y) := by
    intro b P h x hx y hy xb yb
    exact strong v b P (fun u w uw uv ub wv wb =>
      h u w (deleteIncidenceSet_adj.mpr ⟨uw,uv,wv⟩) ub wb) x hx.1 y hy.1 hx.2 xb hy.2 yb
  obtain ⟨C,_,F,s,l,c,d,r⟩ := ih _ _ (by rw [card]; omega) (by omega) s con
  exact fromPairs F s l c d r

-- Induct on the number of active vertices, retaining the strengthened link
-- condition needed for the gluing step.
lemma inductPairs {V : Type} [Fintype V] (h₁ : H1) (h₂ : H2)
    (S : Set V) (G : SimpleGraph V) (sz : 3 ≤ S.ncard)
    (sup : ∀ x y, G.Adj x y → x ∈ S)
    (con : ∀ a (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → y ≠ a → (P x ↔ P y)) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  induction n : S.ncard using Nat.strong_induction_on generalizing S G with
  | h n ih =>
    have recStep : ∀ (A : Set V) (M : SimpleGraph V), A.ncard < S.ncard → 3 ≤ A.ncard →
      (∀ x y, M.Adj x y → x ∈ A) →
      (∀ a (P : V → Prop),
      (∀ x y, M.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → M.Adj x y) ∧
    (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2) ∧
    (∀ v z (P : C → Prop), (∀ x, x ≠ z → ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
      intro A M lt size support connected
      exact ih A.ncard (by omega) A M size support connected rfl
    by_cases strong : ∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)
    swap
    · exact splitPair sup con recStep strong
    obtain ⟨v,hv⟩ := (ncard_pos (s := S)).mp (by omega)
    obtain ⟨a,_,best⟩ := Finset.exists_max_image Finset.univ
      (fun x => (G.neighborSet x).ncard) ⟨v, Finset.mem_univ _⟩
    have mx : ∀ x, (G.neighborSet x).ncard ≤ (G.neighborSet a).ncard :=
      fun x => best x (Finset.mem_univ _)
    by_cases high : 4 ≤ (G.neighborSet a).ncard
    · by_cases rem : (∃ x ∈ S, x ≠ a ∧ (¬G.Adj a x ∨ 4 ≤ (G.neighborSet x).ncard))
      · exact apex a (h₂ V S G sz sup strong a high mx rem (dropVertex sup strong recStep a high))
      exact wheel sz sup strong a high rem
    exact subcubic h₁ sz sup strong (fun x => (mx x).trans (by omega))

lemma constantAlong {W : Type} {H : SimpleGraph W} (P : W → Prop)
    (closed : ∀ x y, H.Adj x y → (P x ↔ P y)) {x y : W} (r : H.Reachable x y) :
    P x ↔ P y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons h _ ih => exact (closed _ _ h).trans ih

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_circular_embedding_conjecture.main := by
  intro h₁ h₂ V _ G h
  have sz : 3 ≤ (univ : Set V).ncard := by
    rw [ncard_univ, Nat.card_eq_fintype_card]
    exact h.1
  have con : ∀ a (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → y ≠ a → (P x ↔ P y)) →
      ∀ x ∈ univ, ∀ y ∈ univ, x ≠ a → y ≠ a → (P x ↔ P y) := by
    intro a P closed x _ y _ xa ya
    have r := (h.2.2 a).preconnected ⟨x,xa⟩ ⟨y,ya⟩
    exact constantAlong (fun t => P t.val)
      (fun u v e => closed _ _ (induce_adj.mp e) u.property v.property) r
  obtain ⟨C,_,F,s,l,c,d,r⟩ := inductPairs h₁ h₂ univ G sz (fun _ _ _ => mem_univ _) con
  exact fromPairs F s l c d r

end OMA.R_opg_the_circular_embedding_conjecture_R2
