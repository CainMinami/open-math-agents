import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2
-- Credit: @Qwert-ly

/-!
# Edge minimality and the two ends left by a deleted vertex

Minimize first the number of vertices and then the number of edges among
marked counterexamples. Allowing cuts during minimization lets us delete
an edge even when the deletion creates a cut vertex. A component away
from the mark then gives a smaller graph, with or without the cut vertex.

If all degrees are at least three, we may move the mark before deleting
an edge. This forces regularity. Otherwise remove the unique vertex of
degree two. Its two neighbors must now both have degree two, since even
one surviving mark would suffice for descent. A path between them gains
exactly two edges on reinsertion.
-/

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1

open SimpleGraph
open scoped Classical

/-- In a cubic block, find two halves of a long cycle. Orient the paths
in opposite directions so each common end is omitted from one tail. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ z, (G.induce {v | v ≠ z}).Preconnected) →
    (∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    (∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
      p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail) →
    ∃ (x y : V) (p : G.Walk x y) (q : G.Walk y x) (m : ℕ),
      3 ≤ m ∧ p.IsPath ∧ q.IsPath ∧ p.support.tail.Disjoint q.support.tail ∧
      p.length = 2 ^ m ∧ q.length = 2 ^ m

/-- In a connected graph with two degree-two terminals, find a long
power-of-two cycle or a terminal path two edges short of such a cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    a ≠ b → G.Preconnected → G.degree a = 2 → G.degree b = 2 →
    (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.IsIndepSet {v | 4 ≤ G.degree v} →
    (∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ x y u w, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x w → G.Adj y w → u = w) →
    (∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
      p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail) →
    (∀ p : G.Walk a b, p.IsPath → p.length ≠ 2 ∧ p.length ≠ 6) →
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, 4 ≤ k ∧ p.length = 2 ^ k) ∨
    (∃ p : G.Walk a b, p.IsPath ∧ ∃ k : ℕ, 4 ≤ k ∧ p.length + 2 = 2 ^ k)

section ShortCycles

variable {V : Type} {G : SimpleGraph V}

private theorem short_exclusions
    (bad : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k) :
    ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8 := by
  intro v p hp
  exact ⟨fun h => bad ⟨v, p, hp, 2, h⟩, fun h => bad ⟨v, p, hp, 3, h⟩⟩

private theorem unique_common
    (short : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) :
    ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b := by
  intro x y a b hxy hxa hya hxb hyb
  by_contra hab
  let p : G.Walk a x := .cons hya.symm (.cons hyb (.cons hxb.symm .nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    change [a, y, b, x].Nodup
    simp [hya.ne', hab, hxa.ne', hyb.ne, hxy.symm, hxb.ne']
  have hc : (Walk.cons hxa p).IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr hp
    · change 3 ≤ 4
      decide
  exact (short x _ hc).1 rfl

private theorem four_path_overlap
    (short : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) :
    ∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
      p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail := by
  intro x y p q hp hq lp lq hd
  have hc := hp.isCycle_append hq hd (Or.inl (by omega))
  exact (short x _ hc).2 (by rw [Walk.length_append, lp, lq])

private theorem close_terminal_path {r : V} {U : Set V} (hr : r ∉ U)
    {a b : U} (hab : a ≠ b) (ha : G.Adj r a.val) (hb : G.Adj r b.val)
    (p : (G.induce U).Walk a b) (hp : p.IsPath) :
    ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2 := by
  let e := SimpleGraph.Embedding.induce (G := G) U
  let q : G.Walk a.val b.val := p.map e.toHom
  have hq : q.IsPath := hp.map e.injective
  have avoid : r ∉ q.support := by
    intro h
    change r ∈ (p.map e.toHom).support at h
    rw [Walk.support_map] at h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    change v.val = r at hv
    exact hr (hv ▸ v.property)
  have pos : p.length ≠ 0 := fun h => hab (Walk.eq_of_length_eq_zero h)
  have len : (Walk.cons ha (q.concat hb.symm)).length = p.length + 2 := by
    have lq : q.length = p.length := Walk.length_map ..
    rw [Walk.length_cons, Walk.length_concat, lq]
  refine ⟨Walk.cons ha (q.concat hb.symm), ?_, len⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  rw [Walk.tail_cons, len]
  exact ⟨(Walk.isPath_copy _ _ _).mpr (hq.concat avoid hb.symm), by omega⟩

end ShortCycles

section Descent

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All neighbors except possibly c stay in S. -/
private theorem loss_at_most_one {S : Set V} [DecidablePred (· ∈ S)]
    (x : S) (c : V) (stay : ∀ y, G.Adj x.val y → y ≠ c → y ∈ S) :
    G.degree x.val ≤ (G.induce S).degree x + 1 := by
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let N := ((G.induce S).neighborFinset x).map f
  have sub : G.neighborFinset x.val ⊆ insert c N := by
    intro y hy
    have hxy := (G.mem_neighborFinset _ _).mp hy
    by_cases h : y = c
    · exact Finset.mem_insert.mpr (Or.inl h)
    · let z : S := ⟨y, stay y hxy h⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
        ⟨z, ((G.induce S).mem_neighborFinset x z).mpr hxy, rfl⟩))
  have nh : N.card = (G.induce S).degree x := Finset.card_map _
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le c N)
  rw [nh] at le
  exact le

/-- If the only possible exit is c and the mark lies outside, either
keep c as the new mark or mark its sole neighbor on this side. -/
private theorem exclude_side {r c : V}
    (other : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (small : ∀ (U : Set V) [DecidablePred (· ∈ U)], (∃ z, z ∉ U) → ∀ t : U,
      ¬ (2 ≤ (G.induce U).degree t ∧ ∀ v, v ≠ t → 3 ≤ (G.induce U).degree v))
    (S : Set V) (nonempty : S.Nonempty) (away : r ∉ S) (out : c ∉ S)
    (proper : ∃ z, z ≠ c ∧ z ∉ S)
    (stay : ∀ x ∈ S, ∀ y, G.Adj x y → y ≠ c → y ∈ S) : False := by
  let T := {x | x = c ∨ x ∈ S}
  let t : T := ⟨c, Or.inl rfl⟩
  have full : ∀ x : S, 3 ≤ G.degree x.val :=
    fun x => other x.val (fun h => away (h ▸ x.property))
  have thin : (G.induce T).degree t < 2 := by
    by_contra! two
    obtain ⟨z, hzc, hz⟩ := proper
    apply small T ⟨z, fun h => Or.elim h hzc hz⟩ t
    refine ⟨two, ?_⟩
    intro x hx
    have hxc : x.val ≠ c := fun e => hx (Subtype.ext e)
    have hs : x.val ∈ S := Or.resolve_left x.property hxc
    have closed : G.neighborSet x.val ⊆ T := by
      intro y hy
      by_cases h : y = c
      · exact Or.inl h
      · exact Or.inr (stay _ hs y hy h)
    rw [degree_induce_of_neighborSet_subset (v := x) closed]
    exact full ⟨_, hs⟩
  have unique : ∀ x y : S, G.Adj c x.val → G.Adj c y.val → x = y := by
    intro x y hx hy
    by_contra ne
    let u : T := ⟨x.val, Or.inr x.property⟩
    let v : T := ⟨y.val, Or.inr y.property⟩
    have huv : u ≠ v := fun h => ne (Subtype.ext (congrArg (Subtype.val : T → V) h))
    have two : 1 < ((G.induce T).neighborFinset t).card :=
      Finset.one_lt_card.mpr ⟨u, ((G.induce T).mem_neighborFinset t u).mpr hx,
        v, ((G.induce T).mem_neighborFinset t v).mpr hy, huv⟩
    rw [card_neighborFinset_eq_degree] at two
    omega
  obtain ⟨s, hs⟩ : ∃ s : S, ∀ x : S, G.Adj c x.val → x = s := by
    by_cases hit : ∃ x : S, G.Adj c x.val
    · obtain ⟨x, hx⟩ := hit
      exact ⟨x, fun y hy => unique y x hy hx⟩
    · obtain ⟨x, hx⟩ := nonempty
      exact ⟨⟨x, hx⟩, fun y hy => False.elim (hit ⟨y, hy⟩)⟩
  apply small S ⟨c, out⟩ s
  constructor
  · have lower := full s
    have loss := loss_at_most_one (G := G) s c (stay _ s.property)
    omega
  · intro x hx
    have closed : G.neighborSet x.val ⊆ S := by
      intro y hy
      apply stay _ x.property y hy
      intro e
      subst y
      have edge : G.Adj x.val c := hy
      exact hx (hs x edge.symm)
    rw [degree_induce_of_neighborSet_subset (v := x) closed]
    exact full x

private theorem no_cut {r : V}
    (other : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (small : ∀ (U : Set V) [DecidablePred (· ∈ U)], (∃ z, z ∉ U) → ∀ t : U,
      ¬ (2 ≤ (G.induce U).degree t ∧ ∀ v, v ≠ t → 3 ≤ (G.induce U).degree v)) :
    ∀ c, (G.induce {v | v ≠ c}).Preconnected := by
  intro c
  let D := {v | v ≠ c}
  let F := G.induce D
  intro u v
  by_contra huv
  obtain ⟨a, b, sep, far⟩ : ∃ a b : D, ¬ F.Reachable a b ∧
      ∀ h : r ≠ c, ¬ F.Reachable a ⟨r, h⟩ := by
    by_cases h : r ≠ c
    · by_cases hu : F.Reachable u ⟨r, h⟩
      · exact ⟨v, u, fun e => huv e.symm, fun _ e => huv (hu.trans e.symm)⟩
      · exact ⟨u, v, huv, fun _ => hu⟩
    · exact ⟨u, v, huv, fun e => False.elim (h e)⟩
  let S := {x | ∃ h : x ≠ c, F.Reachable a ⟨x, h⟩}
  have away : r ∉ S := by
    rintro ⟨h, path⟩
    exact far h path
  have out : c ∉ S := by
    rintro ⟨h, _⟩
    exact h rfl
  have miss : b.val ∉ S := by
    rintro ⟨_, path⟩
    exact sep path
  apply exclude_side other small S ⟨a.val, a.property, Reachable.refl a⟩ away out
    ⟨b.val, b.property, miss⟩
  rintro x ⟨hx, path⟩ y hxy hy
  have edge : F.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  exact ⟨hy, path.trans edge.reachable⟩

/-- The lower bounds d may vary from vertex to vertex. An edge with
slack at both ends can be removed without violating any of them. -/
private theorem delete_with_slack {x y : V} (hxy : G.Adj x y) (d : V → ℕ)
    (base : ∀ z, d z ≤ G.degree z) (hx : d x < G.degree x) (hy : d y < G.degree y) :
    G.deleteEdges {s(x, y)} < G ∧ ∀ z, d z ≤ (G.deleteEdges {s(x, y)}).degree z := by
  let F := G.deleteEdges {s(x, y)}
  have lt : F < G := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    exact (deleteEdges_adj.mp (h hxy)).2 (Set.mem_singleton _)
  refine ⟨lt, ?_⟩
  intro z
  change d z ≤ F.degree z
  by_cases endpt : z = x ∨ z = y
  · have slack : d z < G.degree z := endpt.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
    let w := if z = x then y else x
    have sub : G.neighborFinset z ⊆ insert w (F.neighborFinset z) := by
      intro v hv
      have hzv := (G.mem_neighborFinset _ _).mp hv
      by_cases h : v = w
      · exact Finset.mem_insert.mpr (Or.inl h)
      apply Finset.mem_insert.mpr
      refine Or.inr ((F.mem_neighborFinset z v).mpr (deleteEdges_adj.mpr ⟨hzv, ?_⟩))
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨e, f⟩ | ⟨e, f⟩
      · exact h (by rw [show w = y from if_pos e, f])
      · have hzx : z ≠ x := e.symm ▸ hxy.ne'
        exact h (by rw [show w = x from if_neg hzx, f])
    have loss := (Finset.card_le_card sub).trans (Finset.card_insert_le w (F.neighborFinset z))
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at loss
    omega
  · have sub : G.neighborFinset z ⊆ F.neighborFinset z := by
      intro v hv
      refine (F.mem_neighborFinset z v).mpr
        (deleteEdges_adj.mpr ⟨(G.mem_neighborFinset z v).mp hv, ?_⟩)
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨e, _⟩ | ⟨e, _⟩
      · exact endpt (Or.inl e)
      · exact endpt (Or.inr e)
    exact (base z).trans (Finset.card_le_card sub)

/-- In particular, every edge meets a vertex of degree at most three. -/
private theorem high_independent {r : V}
    (marked : 2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v)
    (few : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F < G → ∀ t,
      ¬ (2 ≤ F.degree t ∧ ∀ v, v ≠ t → 3 ≤ F.degree v)) :
    G.IsIndepSet {v | 4 ≤ G.degree v} := by
  intro x hx y hy _ hxy
  let d : V → ℕ := fun v => if v = r then 2 else 3
  have base : ∀ v, d v ≤ G.degree v := by
    intro v
    by_cases h : v = r
    · subst v
      simpa [d] using marked.1
    · simpa [d, h] using marked.2 v h
  have slack : ∀ v, 4 ≤ G.degree v → d v < G.degree v := by
    intro v hv
    dsimp [d]
    split <;> omega
  obtain ⟨lt, bound⟩ := delete_with_slack hxy d base (slack x hx) (slack y hy)
  exact few _ lt r ⟨by simpa [d] using bound r, fun v h => by simpa [d, h] using bound v⟩

/-- With no exceptional degree, one endpoint can become the new mark. -/
private theorem force_cubic (base : ∀ v, 3 ≤ G.degree v)
    (few : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F < G → ∀ t,
      ¬ (2 ≤ F.degree t ∧ ∀ v, v ≠ t → 3 ≤ F.degree v)) :
    ∀ v, G.degree v = 3 := by
  intro x
  refine Nat.le_antisymm ?_ (base x)
  by_contra! hx
  obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
  let d : V → ℕ := fun v => if v = y then 2 else 3
  have bound : ∀ v, d v ≤ G.degree v := by
    intro v
    have hv := base v
    dsimp [d]
    split <;> omega
  have sx : d x < G.degree x := by simpa [d, hxy.ne] using hx
  have sy : d y < G.degree y := by simpa [d] using (show 2 < G.degree y from base y)
  obtain ⟨lt, hF⟩ := delete_with_slack hxy d bound sx sy
  exact few _ lt y ⟨by simpa [d] using hF y, fun v h => by simpa [d, h] using hF v⟩

end Descent

private theorem induced_bad {V : Type} {G : SimpleGraph V}
    (bad : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k)
    (U : Set V) :
    ¬ ∃ (v : U) (p : (G.induce U).Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k := by
  rintro ⟨v, p, hp, k, hk⟩
  let e := SimpleGraph.Embedding.induce (G := G) U
  exact bad ⟨e v, p.map e.toHom, hp.map e.injective, k, by simpa using hk⟩

private theorem terminal_case (terminals : H2)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (hr : G.degree r = 2) (other : ∀ v, v ≠ r → 3 ≤ G.degree v)
    (connected : (G.induce {v | v ≠ r}).Preconnected)
    (indep : G.IsIndepSet {v | 4 ≤ G.degree v})
    (small : ∀ (U : Set V) [DecidablePred (· ∈ U)], (∃ z, z ∉ U) → ∀ t : U,
      ¬ (2 ≤ (G.induce U).degree t ∧ ∀ v, v ≠ t → 3 ≤ (G.induce U).degree v))
    (bad : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k) :
    False := by
  let D := {v | v ≠ r}
  let F := G.induce D
  have out : r ∉ D := fun h => h rfl
  obtain ⟨x, y, hxy, pair⟩ := Finset.card_eq_two.mp
    (show (G.neighborFinset r).card = 2 from hr)
  have nbr : ∀ v, G.Adj r v ↔ v = x ∨ v = y := by
    intro v
    rw [← G.mem_neighborFinset, pair, Finset.mem_insert, Finset.mem_singleton]
  have hx := (nbr x).mpr (Or.inl rfl)
  have hy := (nbr y).mpr (Or.inr rfl)
  let a : D := ⟨x, hx.ne'⟩
  let b : D := ⟨y, hy.ne'⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have lower : ∀ v : D, 2 ≤ F.degree v := by
    intro v
    have hv := other v.val v.property
    have loss : G.degree v.val ≤ F.degree v + 1 :=
      loss_at_most_one (G := G) v r (fun _ _ h => h)
    omega
  have unchanged : ∀ v : D, v ≠ a → v ≠ b → F.degree v = G.degree v.val := by
    intro v ha hb
    have closed : G.neighborSet v.val ⊆ D := by
      intro w hw
      change w ≠ r
      intro h
      subst w
      have edge : G.Adj v.val r := hw
      rcases (nbr _).mp edge.symm with e | e
      · exact ha (Subtype.ext e)
      · exact hb (Subtype.ext e)
    exact degree_induce_of_neighborSet_subset (v := v) closed
  have rest : ∀ v : D, v ≠ a → v ≠ b → 3 ≤ F.degree v := by
    intro v ha hb
    rw [unchanged v ha hb]
    exact other v.val v.property
  have tight : ∀ u v : D, (∀ w, w ≠ u → w ≠ v → 3 ≤ F.degree w) → F.degree u = 2 := by
    intro u v outside
    refine Nat.le_antisymm ?_ (lower u)
    by_contra! hu
    apply small D ⟨r, out⟩ v
    refine ⟨lower v, ?_⟩
    intro w hw
    by_cases h : w = u
    · subst w
      exact hu
    · exact outside w h hw
  have da := tight a b rest
  have db := tight b a (fun w hb ha => rest w ha hb)
  have high : ∀ v : D, 4 ≤ F.degree v → 4 ≤ G.degree v.val := by
    intro v hv
    have ha : v ≠ a := by
      intro h
      rw [h, da] at hv
      omega
    have hb : v ≠ b := by
      intro h
      rw [h, db] at hv
      omega
    rwa [unchanged v ha hb] at hv
  have sparse : F.IsIndepSet {v | 4 ≤ F.degree v} := by
    intro u hu v hv _ edge
    have e : G.Adj u.val v.val := edge
    exact @indep u.val (high u hu) v.val (high v hv) e.ne e
  have badF := induced_bad bad D
  have short := short_exclusions badF
  have gap : ∀ p : F.Walk a b, p.IsPath → p.length ≠ 2 ∧ p.length ≠ 6 := by
    intro p hp
    obtain ⟨c, hc, len⟩ := close_terminal_path out hab hx hy p hp
    have no := short_exclusions bad r c hc
    exact ⟨fun h => no.1 (by rw [len, h]), fun h => no.2 (by rw [len, h])⟩
  rcases terminals D F a b hab connected da db rest sparse short (unique_common short)
      (four_path_overlap short) gap with ⟨v, p, hp, k, _, len⟩ | ⟨p, hp, k, _, len⟩
  · exact badF ⟨v, p, hp, k, len⟩
  · obtain ⟨c, hc, eq⟩ := close_terminal_path out hab hx hy p hp
    exact bad ⟨r, c, hc, k, eq.trans len⟩

private theorem minimal_case (cubic : H1) (terminals : H2)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (marked : 2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v)
    (small : ∀ (U : Set V) [DecidablePred (· ∈ U)], (∃ z, z ∉ U) → ∀ t : U,
      ¬ (2 ≤ (G.induce U).degree t ∧ ∀ v, v ≠ t → 3 ≤ (G.induce U).degree v))
    (few : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F < G → ∀ t,
      ¬ (2 ≤ F.degree t ∧ ∀ v, v ≠ t → 3 ≤ F.degree v))
    (bad : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k) :
    False := by
  have block := no_cut marked.2 small
  have indep := high_independent marked few
  by_cases hr : G.degree r = 2
  · exact terminal_case terminals hr marked.2 (block r) indep small bad
  have base : ∀ v, 3 ≤ G.degree v := by
    intro v
    by_cases h : v = r
    · subst v
      have := marked.1
      omega
    · exact marked.2 v h
  have short := short_exclusions bad
  obtain ⟨x, _, p, q, m, hm, hp, hq, disj, lp, lq⟩ :=
    cubic V G ⟨r⟩ (force_cubic base few) block short (unique_common short)
      (four_path_overlap short)
  have long : 1 < p.length := by
    rw [lp]
    exact lt_of_lt_of_le (by decide : 1 < (2 : ℕ) ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  apply bad
  refine ⟨x, p.append q, hp.isCycle_append hq disj (Or.inl long), m + 1, ?_⟩
  rw [Walk.length_append, lp, lq, pow_succ, Nat.mul_two]

/-- The outer induction handles induced subgraphs of smaller order,
regardless of edge count. The inner one handles spanning deletions,
regardless of which vertex is marked afterwards. -/
theorem main : H1 → H2 →
    OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.H2 := by
  intro cubic terminals V _ G _ r marked _
  suffices allSizes : ∀ n m : ℕ,
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (s : W),
      Fintype.card W = n → H.edgeFinset.card = m →
      (2 ≤ H.degree s ∧ ∀ v, v ≠ s → 3 ≤ H.degree v) →
      ∃ (v : W) (p : H.Walk v v), p.IsCycle ∧ ∃ k : ℕ, p.length = 2 ^ k by
    exact allSizes _ _ V G r rfl rfl marked
  intro n
  induction n using Nat.strong_induction_on with
  | h n vertices =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m edges =>
      intro W _ H _ s order size hs
      by_contra bad
      refine minimal_case cubic terminals hs ?_ ?_ bad
      · intro U _ proper t ht
        obtain ⟨z, hz⟩ := proper
        have less : Fintype.card U < n := by
          rw [← order]
          exact Fintype.card_subtype_lt hz
        exact induced_bad bad U (vertices _ less _ U (H.induce U) t rfl rfl ht)
      · intro F _ lt t ht
        have less : F.edgeFinset.card < m := by
          rw [← size]
          exact Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)
        obtain ⟨v, p, hp, k, hk⟩ := edges _ less W F t order rfl ht
        exact bad ⟨v, p.mapLe lt.le, (Walk.isCycle_mapLe lt.le).mpr hp, k,
          by rw [Walk.length_mapLe, hk]⟩

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
