import OMAReductions.R_arxiv_1908_05879_R1_H2_R1
import Mathlib

/-!
# Reassemble multiset resolvers at a vertex or an edge

Credit: @qtyan0721 (AI-assisted), using the statements of @faddat,
the tree lemmas of @dynamicwebpaige and the target of @qixingyiguan.
The two-centre method was discussed in the research notes of @bug2k4
and @mariebks. We separate the cost of rooting one half from the cost
of patching two halves. Neither remaining task compares unequal depths.

H1 asks for a local compression on ONE nonsimple half, with a deepest mark.
H2 asks for a horizontal marking on a tree with one centre, covering two
opposite tips. The tips can be chosen by the construction.
The gluing, parity repair, geometry and treatment of thin halves are proved
here; no hypothesis about deleting marks is needed.
-/

-- Credit: @qtyan0721
-- uses note #2518401
-- uses note #2595667

namespace OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R2
open OMA.S_arxiv_1908_05879 OMA.R_arxiv_1908_05879_R1

/-- The side of an oriented central edge with more than one vertex in
some layer. The root is free for a final parity change. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ (r : ℕ) (c d : V) (S : Finset V), 0 < r → G.diam = 2*r+1 → G.Adj c d →
      (∀ x, x ∈ S ↔ G.dist c x < G.dist d x) →
      (∀ x ∈ S, G.dist c x ≤ r) → (∃ x ∈ S, G.dist c x = r) →
      r+1 < S.card →
      (∃ W : Finset V, W ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
        W.val.map (G.dist x) ≠ W.val.map (G.dist y)) →
      ∃ U : Finset V, U ⊆ S ∧ c ∉ U ∧ U.card + r < S.card ∧
        (∃ x ∈ U, G.dist c x = r) ∧
        ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
          U.val.map (G.dist x) ≠ U.val.map (G.dist y)

/-- The rooted problem at a vertex centre. Only horizontal pairs occur. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ (r : ℕ) (c : V), 0 < r → G.diam = 2*r → 2*r+1 < Fintype.card V →
      (∀ x, G.dist c x ≤ r) →
      (∃ a b, G.dist c a = r ∧ G.dist c b = r ∧ G.dist a b = 2*r) →
      (∃ W : Finset V, ∀ x y, G.dist c x = G.dist c y → x ≠ y →
        W.val.map (G.dist x) ≠ W.val.map (G.dist y)) →
      ∃ U : Finset V, U.card + 2*r ≤ Fintype.card V + 1 ∧
        (∃ a ∈ U, ∃ b ∈ U, G.dist a b = 2*r) ∧
        ∀ x y, G.dist c x = G.dist c y → x ≠ y →
          U.val.map (G.dist x) ≠ U.val.map (G.dist y)

variable {V : Type} {G : SimpleGraph V}

lemma step_near (tr : G.IsTree) (x : V) {u v : V} (e : G.Adj u v)
    (le : G.dist x u ≤ G.dist x v) : G.dist x v = G.dist x u + 1 := by
  classical
  obtain ⟨p,hp,len⟩ := tr.connected.exists_path_of_dist x u
  have out : v ∉ p.support := by
    intro hv
    have := SimpleGraph.Walk.length_takeUntil_lt_length hv e.ne.symm
    have : G.dist x v ≤ (p.takeUntil v hv).length := SimpleGraph.dist_le _
    omega
  rw [dist_eq_length_of_isPath tr (p.concat e) (hp.concat out e),
    SimpleGraph.Walk.length_concat, len]

lemma edge_steps (tr : G.IsTree) (x : V) {u v : V} (e : G.Adj u v) :
    G.dist x v = G.dist x u + 1 ∨ G.dist x u = G.dist x v + 1 := by
  rcases le_total (G.dist x u) (G.dist x v) with h|h
  · exact Or.inl (step_near tr x e h)
  · exact Or.inr (step_near tr x e.symm h)

/-- Once the path from a test vertex to the parent goes through the
root, so does the path to each child of that nonroot parent. -/
lemma grow (tr : G.IsTree) {c x u v : V} (e : G.Adj u v)
    (inc : G.dist c v = G.dist c u + 1) (pos : 0 < G.dist c u)
    (h : G.dist x u = G.dist c x + G.dist c u) :
    G.dist x v = G.dist c x + G.dist c v := by
  obtain ⟨p,hp,hpc⟩ := exists_adj_dist_eq_pred tr
    (r := c) (u := u) (k := G.dist c u - 1) (by omega)
  have tri := tr.connected.dist_triangle (u := x) (v := c) (w := p)
  rw [SimpleGraph.dist_comm (u := x) (v := c)] at tri
  rcases edge_steps tr x e with h'|h'
  · omega
  · have he := unique_adj_dist_lt tr (r := x) e hp.symm (by omega) (by omega)
    subst p
    omega

/-- Of two opposite tips at least one is seen through the root. -/
theorem opposite (tr : G.IsTree) {c x y : V}
    (h : G.dist x y = G.dist c x + G.dist c y) (z : V) :
    G.dist x z = G.dist c x + G.dist c z ∨
    G.dist y z = G.dist c y + G.dist c z := by
  generalize hz : G.dist c z = n
  induction n generalizing z with
  | zero =>
    have := tr.connected.dist_eq_zero_iff.mp hz
    subst z
    simp [SimpleGraph.dist_comm]
  | succ k ih =>
    obtain ⟨u,e,hu⟩ := exists_adj_dist_eq_pred tr hz
    by_cases hk : k = 0
    · have cu : c = u := tr.connected.dist_eq_zero_iff.mp (by omega)
      subst u
      have tri := tr.connected.dist_triangle (u := x) (v := z) (w := y)
      rw [SimpleGraph.dist_comm (u := z) (v := y)] at tri
      have ex := edge_steps tr x e
      have ey := edge_steps tr y e
      rw [SimpleGraph.dist_comm (u := x) (v := c)] at ex
      rw [SimpleGraph.dist_comm (u := y) (v := c)] at ey
      omega
    · rcases ih u hu with hx|hy
      · exact Or.inl ((grow tr e (by omega) (by omega) (c := c) (x := x)
          (by omega)).trans (by omega))
      · exact Or.inr ((grow tr e (by omega) (by omega) (c := c) (x := y)
          (by omega)).trans (by omega))

lemma cross_dist (tr : G.IsTree) {c d x y : V} (e : G.Adj c d)
    (hx : G.dist c x < G.dist d x) (hy : G.dist d y < G.dist c y) :
    G.dist x y = G.dist c x + 1 + G.dist d y := by
  have dx := edge_steps tr x e
  have dy := edge_steps tr y e
  rw [SimpleGraph.dist_comm (u := x) (v := c), SimpleGraph.dist_comm (u := x) (v := d)] at dx
  rw [SimpleGraph.dist_comm (u := y) (v := c), SimpleGraph.dist_comm (u := y) (v := d)] at dy
  have cd : G.dist c d = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
  have via : G.dist x d = G.dist c x + G.dist c d := by
    rw [SimpleGraph.dist_comm (u := x) (v := d)]
    omega
  have := opposite tr via y
  omega

lemma parity (tr : G.IsTree) (x y w : V) :
    (G.dist x w + G.dist y w) % 2 = G.dist x y % 2 := by
  generalize h : G.dist x y = n
  induction n generalizing y with
  | zero =>
    have := tr.connected.dist_eq_zero_iff.mp h
    subst y
    omega
  | succ k ih =>
    obtain ⟨u,e,hu⟩ := exists_adj_dist_eq_pred tr h
    have hw := edge_steps tr w e
    rw [SimpleGraph.dist_comm (u := w) (v := y), SimpleGraph.dist_comm (u := w) (v := u)] at hw
    have := ih u hu
    omega

lemma odd_ne (tr : G.IsTree) (W : Finset V) (hW : W.card % 2 = 1)
    {x y : V} (hxy : G.dist x y % 2 = 1) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  have sumOdd (s : Multiset V) :
      ((s.map (G.dist x)).sum + (s.map (G.dist y)).sum) % 2 = s.card % 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons w s ih =>
      have := parity tr x y w
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.sum_cons, Multiset.card_cons]
      omega
  intro same
  have h := sumOdd W.val
  rw [same, show W.val.card = W.card from rfl] at h
  omega


/-- Every possible level through the specified tip already occurs in S. -/
lemma layers (tr : G.IsTree) {c a : V} (S : Finset V)
    (closed : ∀ z, G.dist c z + G.dist z a = G.dist c a → z ∈ S) :
    G.dist c a + 1 ≤ (S.image (G.dist c)).card := by
  obtain ⟨p,hp,len⟩ := tr.connected.exists_path_of_dist c a
  suffices Finset.range (G.dist c a + 1) ⊆ S.image (G.dist c) by
    simpa using Finset.card_le_card this
  intro i hi
  have bound : i ≤ p.length := by
    rw [len]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₁ : G.dist c (p.getVert i) = i := by
    rw [dist_eq_length_of_isPath tr (p.take i) (hp.take i),
      SimpleGraph.Walk.take_length, Nat.min_eq_left bound]
  have h₂ : G.dist (p.getVert i) a = p.length - i := by
    rw [dist_eq_length_of_isPath tr (p.drop i) (hp.drop i), SimpleGraph.Walk.drop_length]
  exact Finset.mem_image.mpr ⟨_, closed _ (by omega), h₁⟩

lemma split_at (tr : G.IsTree) {a b : V} {i : ℕ} (hi : i ≤ G.dist a b) :
    ∃ c, G.dist a c = i ∧ G.dist c b = G.dist a b - i := by
  obtain ⟨p,hp,len⟩ := tr.connected.exists_path_of_dist a b
  refine ⟨p.getVert i, ?_, ?_⟩
  · rw [dist_eq_length_of_isPath tr (p.take i) (hp.take i),
      SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]
  · rw [dist_eq_length_of_isPath tr (p.drop i) (hp.drop i), SimpleGraph.Walk.drop_length, len]

/-- Marks at distance 2r from each other force every vertex to see
a mark at distance r plus its depth. -/
lemma recover (tr : G.IsTree) (W : Finset V) (c : V) (r : ℕ)
    (bound : ∀ w, G.dist c w ≤ r) (tips : ∃ a ∈ W, ∃ b ∈ W, G.dist a b = 2*r)
    (x : V) : ∃ w ∈ W, G.dist x w = G.dist c x + r := by
  obtain ⟨a,ha,b,hb,hab⟩ := tips
  have t := tr.connected.dist_triangle (u := a) (v := c) (w := b)
  rw [SimpleGraph.dist_comm (u := a) (v := c)] at t
  have ba := bound a
  have bb := bound b
  rcases opposite tr (c := c) (x := a) (y := b) (by omega) x with h|h
  · refine ⟨a,ha,?_⟩
    rw [SimpleGraph.dist_comm (u := x)]
    omega
  · refine ⟨b,hb,?_⟩
    rw [SimpleGraph.dist_comm (u := x)]
    omega

lemma level_le {W : Finset V} {x y : V} {d e : ℕ}
    (top : ∃ w ∈ W, G.dist x w = d) (bound : ∀ w ∈ W, G.dist y w ≤ e)
    (eq : W.val.map (G.dist x) = W.val.map (G.dist y)) : d ≤ e := by
  obtain ⟨a,ha,hd⟩ := top
  have hm : d ∈ W.val.map (G.dist x) := Multiset.mem_map.mpr ⟨a,ha,hd⟩
  rw [eq] at hm
  obtain ⟨b,hb,he⟩ := Multiset.mem_map.mp hm
  exact he ▸ bound b hb

theorem vertex_glue (tr : G.IsTree) (c : V) (r : ℕ)
    (bound : ∀ x, G.dist c x ≤ r) (W : Finset V)
    (tips : ∃ a ∈ W, ∃ b ∈ W, G.dist a b = 2*r)
    (localSep : ∀ x y, G.dist c x = G.dist c y → x ≠ y →
      W.val.map (G.dist x) ≠ W.val.map (G.dist y)) : IsMResolving G W := by
  have near (x w : V) (_ : w ∈ W) : G.dist x w ≤ G.dist c x + r := by
    have h := tr.connected.dist_triangle (u := x) (v := c) (w := w)
    rw [SimpleGraph.dist_comm (u := x) (v := c)] at h
    exact h.trans (Nat.add_le_add_left (bound w) _)
  intro x y hxy eq
  have := level_le (recover tr W c r bound tips x) (near y) eq
  have := level_le (recover tr W c r bound tips y) (near x) eq.symm
  exact localSep x y (by omega) hxy eq

/-- On a fixed layer, restriction and extension at equidistant
vertices preserve *both* equality and inequality of profiles. -/
lemma restrict_iff {U W : Finset V} {x y : V} (sub : U ⊆ W)
    (out : ∀ w ∈ W, w ∉ U → G.dist x w = G.dist y w) :
    W.val.map (G.dist x) = W.val.map (G.dist y) ↔
      U.val.map (G.dist x) = U.val.map (G.dist y) := by
  classical
  have dec : (W \ U).val + U.val = W.val :=
    Multiset.sub_add_cancel (Finset.val_le_iff.mpr sub)
  have rest : (W \ U).val.map (G.dist x) = (W \ U).val.map (G.dist y) := by
    apply Multiset.map_congr rfl
    intro w hw
    obtain ⟨hw',hn⟩ := Finset.mem_sdiff.mp hw
    exact out w hw' hn
  rw [← dec, Multiset.map_add, Multiset.map_add, rest, add_right_inj]

variable [Fintype V]

theorem half (h₁ : H1) (tr : G.IsTree) {c d : V} {r : ℕ}
    (pos : 0 < r) (diam : G.diam = 2*r+1) (e : G.Adj c d)
    (S : Finset V) (side : ∀ x, x ∈ S ↔ G.dist c x < G.dist d x)
    (tip : ∃ x ∈ S, G.dist c x = r) (opp : ∃ x, G.dist d x = r ∧ G.dist c x = r+1)
    {W : Finset V} (res : IsMResolving G W) :
    ∃ U : Finset V, U ⊆ S ∧ c ∉ U ∧ U.card + r ≤ S.card ∧
      (r+1 < S.card → U.card + r < S.card) ∧
      (∃ x ∈ U, G.dist c x = r) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
        U.val.map (G.dist x) ≠ U.val.map (G.dist y) := by
  classical
  have bound (x : V) (hx : x ∈ S) : G.dist c x ≤ r := by
    obtain ⟨b,hb,hb'⟩ := opp
    have := cross_dist tr e ((side x).mp hx) (show G.dist d b < G.dist c b by omega)
    have : G.dist x b ≤ G.diam :=
      SimpleGraph.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
    omega
  by_cases big : r+1 < S.card
  · have source : ∃ A : Finset V, A ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
        A.val.map (G.dist x) ≠ A.val.map (G.dist y) := by
      refine ⟨W ∩ S, Finset.inter_subset_right, ?_⟩
      intro x hx y hy dist ne eq
      apply res x y ne
      refine (restrict_iff Finset.inter_subset_left ?_).mpr eq
      intro z hz hn
      have nz : z ∉ S := fun h => hn (Finset.mem_inter.mpr ⟨hz,h⟩)
      have dz : G.dist d z < G.dist c z := by
        rw [side] at nz
        have step := edge_steps tr z e
        rw [SimpleGraph.dist_comm (u := z) (v := c), SimpleGraph.dist_comm (u := z) (v := d)] at step
        omega
      rw [cross_dist tr e ((side x).mp hx) dz, cross_dist tr e ((side y).mp hy) dz, dist]
    obtain ⟨U,hs,hc,cost,top,sep⟩ := h₁ V G tr r c d S pos diam e side bound tip big source
    exact ⟨U,hs,hc,cost.le,fun _ => cost,top,sep⟩
  · obtain ⟨a,ha,hr⟩ := tip
    have many := layers tr (c := c) (a := a) S (by
      intro z hz
      have h := tr.connected.dist_triangle (u := d) (v := z) (w := a)
      have := (side a).mp ha
      exact (side z).mpr (by omega))
    have small : (S.image (G.dist c)).card ≤ S.card := Finset.card_image_le
    have inj : Set.InjOn (G.dist c) S := Finset.card_image_iff.mp (by omega)
    have hca : c ≠ a := fun he => by subst a; simp at hr; omega
    refine ⟨{a},Finset.singleton_subset_iff.mpr ha,by simpa using hca,
      by rw [Finset.card_singleton]; omega,fun h => (big h).elim,⟨a,by simp,hr⟩,?_⟩
    exact fun x hx y hy eq ne => (ne (inj hx hy eq)).elim


omit [Fintype V] in
lemma side_max (tr : G.IsTree) {c d : V} {r : ℕ}
    (e : G.Adj c d) (height : ∀ z, G.dist c z ≤ r+1)
    {W : Finset V} (tip : ∃ a ∈ W, G.dist d a = r ∧ G.dist c a = r+1)
    {x : V} (hx : G.dist c x < G.dist d x) :
    (∃ w ∈ W, G.dist x w = G.dist c x + 1 + r) ∧
      ∀ w ∈ W, G.dist x w ≤ G.dist c x + 1 + r := by
  obtain ⟨a,ha,h,ha'⟩ := tip
  refine ⟨⟨a,ha,?_⟩,?_⟩
  · rw [cross_dist tr e hx (show G.dist d a < G.dist c a by omega), h]
  · intro w _
    have h₁ := tr.connected.dist_triangle (u := x) (v := c) (w := w)
    rw [SimpleGraph.dist_comm (u := x) (v := c)] at h₁
    have := height w
    omega

omit [Fintype V] in
lemma side_injective (tr : G.IsTree) {c d : V} {r : ℕ} (e : G.Adj c d)
    (height : ∀ z, G.dist c z ≤ r+1)
    {S U W : Finset V} (side : ∀ z, z ∈ S ↔ G.dist c z < G.dist d z)
    (tip : ∃ a ∈ W, G.dist d a = r ∧ G.dist c a = r+1)
    (sub : U ⊆ W) (inner : ∀ z ∈ W, z ∈ S → z ∈ U ∨ z = c)
    (sep : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
      U.val.map (G.dist x) ≠ U.val.map (G.dist y))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro eq
  have a := (side x).mp hx
  have b := (side y).mp hy
  have tx := side_max tr e height tip a
  have ty := side_max tr e height tip b
  have h₁ := level_le tx.1 ty.2 eq
  have h₂ := level_le ty.1 tx.2 eq.symm
  have he : G.dist c x = G.dist c y := by omega
  apply sep x hx y hy he ne
  refine (restrict_iff sub ?_).mp eq
  intro z hz hn
  by_cases hzs : z ∈ S
  · have zc := (inner z hz hzs).resolve_left hn
    rw [zc, SimpleGraph.dist_comm (u := x) (v := c), SimpleGraph.dist_comm (u := y) (v := c), he]
  · have h := edge_steps tr z e
    rw [SimpleGraph.dist_comm (u := z) (v := c), SimpleGraph.dist_comm (u := z) (v := d)] at h
    rw [side] at hzs
    have dz : G.dist d z < G.dist c z := by omega
    rw [cross_dist tr e a dz, cross_dist tr e b dz, he]

omit [Fintype V] in
lemma different_sides (tr : G.IsTree) {c d : V} {r : ℕ} (e : G.Adj c d)
    (hc : ∀ z, G.dist c z ≤ r+1) (hd : ∀ z, G.dist d z ≤ r+1)
    {W : Finset V} (odd : W.card % 2 = 1)
    (b : ∃ w ∈ W, G.dist d w = r ∧ G.dist c w = r+1)
    (a : ∃ w ∈ W, G.dist c w = r ∧ G.dist d w = r+1)
    {x y : V} (hx : G.dist c x < G.dist d x) (hy : G.dist d y < G.dist c y) :
    W.val.map (G.dist x) ≠ W.val.map (G.dist y) := by
  intro eq
  have tx := side_max tr e hc b hx
  have ty := side_max tr e.symm hd a hy
  have h₁ := level_le tx.1 ty.2 eq
  have h₂ := level_le ty.1 tx.2 eq.symm
  apply odd_ne tr W odd (x := x) (y := y) _ eq
  rw [cross_dist tr e hx hy]
  omega

/-- Costed reassembly. In the even-cardinality case the new mark is
a centre vertex, so it has constant distance on each half-layer. -/
theorem edge_glue (h₁ : H1) (tr : G.IsTree) {a b c d : V} {r : ℕ}
    (pos : 0 < r) (diam : G.diam = 2*r+1)
    (wide : G.diam+1 < Fintype.card V) (e : G.Adj c d)
    (ca : G.dist c a = r) (da : G.dist d a = r+1)
    (db : G.dist d b = r) (cb : G.dist c b = r+1)
    {W : Finset V} (res : IsMResolving G W) :
    ∃ Z : Finset V, IsMResolving G Z ∧ Z.card + G.diam ≤ Fintype.card V + 1 := by
  classical
  let S := Finset.univ.filter (fun z => G.dist c z < G.dist d z)
  let T := Finset.univ.filter (fun z => G.dist d z < G.dist c z)
  have s (z : V) : z ∈ S ↔ G.dist c z < G.dist d z := by simp [S]
  have t (z : V) : z ∈ T ↔ G.dist d z < G.dist c z := by simp [T]
  have diff (z : V) : G.dist d z = G.dist c z + 1 ∨ G.dist c z = G.dist d z + 1 := by
    have := edge_steps tr z e
    rwa [SimpleGraph.dist_comm (u := z) (v := c), SimpleGraph.dist_comm (u := z) (v := d)] at this
  have whole : S ∪ T = Finset.univ := by
    ext z
    simp only [Finset.mem_union, s, t, Finset.mem_univ, iff_true]
    have := diff z
    omega
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun z hz ht =>
    (not_lt_of_ge ((s z).mp hz).le) ((t z).mp ht)
  have total : S.card + T.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint dis, whole, Finset.card_univ]
  obtain ⟨U,us,cn,cu,bu,ta,su⟩ :=
    half h₁ tr pos diam e S s ⟨a,(s a).mpr (by omega),ca⟩ ⟨b,db,cb⟩ res
  obtain ⟨Y,yt,_,cy,by',tb,sy⟩ :=
    half h₁ tr pos diam e.symm T t ⟨b,(t b).mpr (by omega),db⟩ ⟨a,ca,da⟩ res
  have cost : U.card + Y.card + 2*r + 1 ≤ Fintype.card V := by
    by_cases h : r+1 < S.card
    · have := bu h
      omega
    · have := by' (by omega)
      omega
  have uy : Disjoint U Y := dis.mono us yt
  have dc : G.dist d c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e.symm
  have cs : c ∈ S := (s c).mpr (by simp [dc])
  have notin : c ∉ U ∪ Y := by
    intro h
    exact Finset.disjoint_left.mp dis cs (yt ((Finset.mem_union.mp h).resolve_left cn))
  have patch : ∃ Z : Finset V, U ∪ Y ⊆ Z ∧ Z ⊆ insert c (U ∪ Y) ∧
      Z.card ≤ U.card + Y.card + 1 ∧ Z.card % 2 = 1 := by
    have card := Finset.card_union_of_disjoint uy
    by_cases h : (U ∪ Y).card % 2 = 1
    · exact ⟨U ∪ Y, Finset.Subset.refl _, Finset.subset_insert _ _, by omega, h⟩
    · have extra := Finset.card_insert_of_notMem notin
      exact ⟨insert c (U ∪ Y), Finset.subset_insert _ _, Finset.Subset.refl _, by omega, by omega⟩
  obtain ⟨Z,lo,hi,lim,odd⟩ := patch
  have uz : U ⊆ Z := fun _ hu => lo (Finset.mem_union.mpr (.inl hu))
  have yz : Y ⊆ Z := fun _ hy => lo (Finset.mem_union.mpr (.inr hy))
  have topA : ∃ w ∈ Z, G.dist c w = r ∧ G.dist d w = r+1 := by
    obtain ⟨w,hw,hw'⟩ := ta
    have := diff w
    have := (s w).mp (us hw)
    exact ⟨w,uz hw,hw',by omega⟩
  have topB : ∃ w ∈ Z, G.dist d w = r ∧ G.dist c w = r+1 := by
    obtain ⟨w,hw,hw'⟩ := tb
    have := diff w
    have := (t w).mp (yt hw)
    exact ⟨w,yz hw,hw',by omega⟩
  have inS (w : V) (hw : w ∈ Z) (hs : w ∈ S) : w ∈ U ∨ w = c := by
    rcases Finset.mem_insert.mp (hi hw) with he|h
    · exact .inr he
    · exact .inl ((Finset.mem_union.mp h).resolve_right
        fun y => Finset.disjoint_left.mp dis hs (yt y))
  have inT (w : V) (hw : w ∈ Z) (ht : w ∈ T) : w ∈ Y ∨ w = d := by
    rcases Finset.mem_insert.mp (hi hw) with he|h
    · subst w
      exact (Finset.disjoint_left.mp dis cs ht).elim
    · exact .inl ((Finset.mem_union.mp h).resolve_left
        fun u => Finset.disjoint_left.mp dis (us u) ht)
  have bounds (w : V) : G.dist c w ≤ r+1 ∧ G.dist d w ≤ r+1 := by
    have dmax {u v : V} : G.dist u v ≤ G.diam :=
      SimpleGraph.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
    rcases diff w with h|h
    · have := cross_dist tr e (x := w) (y := b) (by omega) (by omega)
      have := dmax (u := w) (v := b)
      omega
    · have := cross_dist tr e.symm (x := w) (y := a) (by omega) (by omega)
      have := dmax (u := w) (v := a)
      omega
  have hc (w : V) := (bounds w).1
  have hd (w : V) := (bounds w).2
  refine ⟨Z,?_,by omega⟩
  intro x y ne eq
  rcases diff x with hx|hx <;> rcases diff y with hy|hy
  · exact side_injective tr e hc s topB uz inS su ((s x).mpr (by omega)) ((s y).mpr (by omega)) ne eq
  · exact different_sides tr e hc hd odd topB topA (x := x) (y := y) (by omega) (by omega) eq
  · exact different_sides tr e.symm hd hc odd topA topB (x := x) (y := y) (by omega) (by omega) eq
  · exact side_injective tr e.symm hd t topA yz inT sy ((t x).mpr (by omega)) ((t y).mpr (by omega)) ne eq


/-- Horizontal compression on the centre pieces suffices, even for
resolving sets without any minimality or packing hypothesis. -/
theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R1.H2 := by
  intro V₁ V₂ A _ _ G tr _ _ W res _
  by_cases ok : W.card + G.diam ≤ Fintype.card A + 1
  · exact .inl ok
  right
  suffices ∃ U : Finset A, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card A + 1 by
    obtain ⟨U,u,hu⟩ := this
    exact ⟨U,u,by omega⟩
  have card := Finset.card_le_univ W
  have nontriv : 1 < G.diam := by omega
  have maxd {u v : A} : G.dist u v ≤ G.diam :=
    SimpleGraph.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
  have : Nonempty A := tr.connected.nonempty
  obtain ⟨a,b,ab⟩ := G.exists_dist_eq_diam
  by_cases wide : G.diam+1 < Fintype.card A
  · let r := G.diam / 2
    have hr : 0 < r := by dsimp [r]; omega
    have di : G.diam = 2*r ∨ G.diam = 2*r+1 := by dsimp [r]; omega
    obtain ⟨c,ac,cb⟩ := split_at tr (a := a) (b := b) (i := r) (by omega)
    have ca : G.dist c a = r := SimpleGraph.dist_comm.trans ac
    rcases di with hd|hd
    · have bound (z : A) : G.dist c z ≤ r := by
        have := opposite tr (c := c) (x := a) (y := b) (by omega) z
        have f := maxd (u := a) (v := z)
        have g := maxd (u := b) (v := z)
        omega
      obtain ⟨U,cost,tips,sep⟩ := V₂ A G tr r c hr hd (by omega) bound
        ⟨a,b,ca,by omega,by omega⟩ ⟨W,fun x y _ h => res x y h⟩
      exact ⟨U,vertex_glue tr c r bound U tips sep,by omega⟩
    · have bc : G.dist b c = r+1 := by rw [SimpleGraph.dist_comm]; omega
      obtain ⟨d,e,bd⟩ := exists_adj_dist_eq_pred tr bc
      have ad := tr.connected.dist_triangle (u := a) (v := d) (w := b)
      have db : G.dist d b = r := SimpleGraph.dist_comm.trans bd
      have near := edge_steps tr a e.symm
      exact edge_glue V₁ tr hr hd wide e.symm (a := a) (b := b) ca
        (by rw [SimpleGraph.dist_comm (u := d) (v := a)]; omega) db (by omega) res
  · have n := layers tr (c := a) (a := b) Finset.univ (by intro _ _; simp)
    have hcard : (Finset.univ.image (G.dist a)).card = (Finset.univ : Finset A).card :=
      le_antisymm Finset.card_image_le (by rw [Finset.card_univ]; omega)
    have inj := Finset.card_image_iff.mp hcard
    refine ⟨{a},?_, by rw [Finset.card_singleton]; rw [Finset.card_univ] at hcard; omega⟩
    intro x y ne eq
    have ee : G.dist x a = G.dist y a := by simpa using eq
    rw [SimpleGraph.dist_comm (u := x) (v := a), SimpleGraph.dist_comm (u := y) (v := a)] at ee
    exact ne (inj (Finset.mem_univ _) (Finset.mem_univ _) ee)

end OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R2
