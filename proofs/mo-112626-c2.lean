import OMAStatements.S_mo_112626_c2

namespace OMA.S_mo_112626_c2

def table : Program :=
  ⟨1, 1, ([(0, 1)], 1), ([(0, 1), (1, 2), (2, 0)], 2)⟩

variable {n : ℕ}

lemma emit_two (x y : Fin n) :
    table.emit (.two x y) = ([(x,y)], 1) := rfl

lemma emit_three (x y z : Fin n) :
    table.emit (.three x y z) = ([(x,y), (y,z), (z,x)], 2) := rfl

lemma emit_empty : table.emit (Row.empty (n := n)) = ([], 1) := rfl

lemma emit_one (x : Fin n) : table.emit (.one x) = ([], 1) := rfl

lemma bounds (H : List (Row n)) :
    (table.run H).steps ≤ 13 * H.length + 1 ∧
    (table.run H).edges.length ≤ 3 * H.length ∧
    (table.run H).threshold ≤ 2 * H.length := by
  induction H with
  | nil => simp [Program.run]
  | cons r rs ih =>
    cases r <;>
      simp only [Program.run, emit_empty, emit_one, emit_two, emit_three, Row.vertices,
        List.length_append, List.length_cons, List.length_nil] <;> omega

/- 二元边至多割一条，三角形至多割两条。空边和单点边的阈值为一，
   且无法贡献分数，故恰好排除了这些不可染色的实例。 -/
lemma block_score (c : Fin n → Bool) (r : Row n) :
    cutSize c (table.emit r).1 ≤ (table.emit r).2 ∧
    (Both c r ↔ (table.emit r).2 ≤ cutSize c (table.emit r).1) := by
  cases r with
  | empty => simp [Both, Row.vertices, emit_empty, cutSize]
  | one x => simp [Both, Row.vertices, emit_one, cutSize]
  | two x y =>
    cases hx : c x <;> cases hy : c y <;>
      simp [Both, Row.vertices, emit_two, cutSize, hx, hy]
  | three x y z =>
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;>
      simp [Both, Row.vertices, emit_three, cutSize, hx, hy, hz]

lemma cut_append (c : Fin n → Bool) (G G' : List (Edge n)) :
    cutSize c (G ++ G') = cutSize c G + cutSize c G' := by
  simp [cutSize]

lemma score (c : Fin n → Bool) (H : List (Row n)) :
    cutSize c (table.run H).edges ≤ (table.run H).threshold ∧
    ((∀ r ∈ H, Both c r) ↔ (table.run H).threshold ≤ cutSize c (table.run H).edges) := by
  induction H with
  | nil => simp [Program.run, cutSize]
  | cons r rs ih =>
    have hb := block_score c r
    simp only [Program.run, cut_append, List.forall_mem_cons]
    rw [hb.2, ih.2]
    omega

lemma origin (H : List (Row n)) (hn : ∀ r ∈ H, r.vertices.Nodup)
    (e : Edge n) (he : e ∈ (table.run H).edges) :
    ∃ r ∈ H, e.1 ≠ e.2 ∧ e.1 ∈ r.vertices ∧ e.2 ∈ r.vertices := by
  induction H with
  | nil => simp [Program.run] at he
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hn
    simp only [Program.run, List.mem_append] at he
    rcases he with h | h
    · refine ⟨r, List.mem_cons_self, ?_⟩
      have hd := hn.1
      cases r <;>
        simp [emit_empty, emit_one, emit_two, emit_three, Row.vertices] at hd h ⊢ <;>
        grind
    · obtain ⟨s, hs, h'⟩ := ih hn.2 h
      exact ⟨s, List.mem_cons_of_mem _ hs, h'⟩

/- 同一条超边容纳不了两条没有公共端点的边。 -/
lemma no_four (r : Row n) (e f : Edge n) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hi : Independent e f) (ha : e.1 ∈ r.vertices) (hb : e.2 ∈ r.vertices)
    (hc : f.1 ∈ r.vertices) (hd : f.2 ∈ r.vertices) : False := by
  have sub : ({e.1, e.2, f.1, f.2} : Finset (Fin n)) ⊆ r.vertices.toFinset := by
    simp [Finset.insert_subset_iff, ha, hb, hc, hd]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hi
  have lo := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have upper : r.vertices.length ≤ 3 := by cases r <;> simp [Row.vertices]
  simp [he, hf, h₁, h₂, h₃, h₄] at lo
  omega

/- 每条输出边在相应面内走，只额外允许它的两个端点。 -/
def zone (d : Drawing n) (e : Edge n) (q : Plane) : Set Plane :=
  insert (d.pos e.1) (insert (d.pos e.2) (pathComponentIn d.free q))

lemma zone_path (d : Drawing n) (e : Edge n) (q : Plane) (hq : q ∈ d.free)
    (ha : Incident (d.pos e.1) (pathComponentIn d.free q))
    (hb : Incident (d.pos e.2) (pathComponentIn d.free q)) :
    JoinedIn (zone d e q) (d.pos e.1) (d.pos e.2) := by
  have hq' := mem_pathComponentIn_self hq
  refine ((ha q hq').mono ?_).trans ((hb q hq').symm.mono ?_)
  · intro x hx
    simp only [zone, Set.mem_insert_iff] at hx ⊢
    tauto
  · exact Set.subset_insert _ _

lemma zone_vertex {d : Drawing n} {e : Edge n} {q : Plane} {v : Fin n}
    (h : d.pos v ∈ zone d e q) : v = e.1 ∨ v = e.2 := by
  simp only [zone, Set.mem_insert_iff] at h
  rcases h with h | h | h
  · exact Or.inl (d.inj h)
  · exact Or.inr (d.inj h)
  · exact ((pathComponentIn_subset h).1 v rfl).elim

lemma disjoint_zones {d : Drawing n} {e f : Edge n} {q q' : Plane}
    (hi : Independent e f) (hne : pathComponentIn d.free q ≠ pathComponentIn d.free q') :
    Disjoint (zone d e q) (zone d f q') := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' := hx
  simp only [zone, Set.mem_insert_iff] at hx'
  rcases hx' with rfl | rfl | hx'
  · exact (zone_vertex hy).elim hi.1 hi.2.1
  · exact (zone_vertex hy).elim hi.2.2.1 hi.2.2.2
  simp only [zone, Set.mem_insert_iff] at hy
  rcases hy with rfl | rfl | hy
  · exact (pathComponentIn_subset hx').1 _ rfl
  · exact (pathComponentIn_subset hx').1 _ rfl
  · exact hne ((pathComponentIn_congr hx').symm.trans (pathComponentIn_congr hy))

lemma planar (H : List (Row n)) (hn : ∀ r ∈ H, r.vertices.Nodup) (hp : Facial H) :
    PlanarSupport (table.run H).edges := by
  obtain ⟨d, hd⟩ := hp
  let E := {e // e ∈ (table.run H).edges}
  have witness : ∀ e : E, ∃ (r : Row n) (q : Plane), q ∈ d.free ∧
      (∀ v, v ∈ r.vertices ↔ Incident (d.pos v) (pathComponentIn d.free q)) ∧
      e.val.1 ≠ e.val.2 ∧ e.val.1 ∈ r.vertices ∧ e.val.2 ∈ r.vertices := by
    intro e
    obtain ⟨r, hr, he⟩ := origin H hn e.val e.property
    obtain ⟨q, hq, inc⟩ := hd r hr
    exact ⟨r, q, hq, inc, he⟩
  choose r q hq inc ne left right using witness
  have paths : ∀ e : E, JoinedIn (zone d e.val (q e)) (d.pos e.val.1) (d.pos e.val.2) :=
    fun e => zone_path d e.val (q e) (hq e)
      ((inc e _).mp (left e)) ((inc e _).mp (right e))
  refine ⟨d.pos, d.inj, fun e => (paths e).somePath, ?_, ?_⟩
  · intro e
    refine ⟨ne e, ?_⟩
    intro t v heq
    apply zone_vertex (d := d) (q := q e)
    rw [← heq]
    exact (paths e).somePath_mem t
  · intro e f hi s t heq
    have diff : pathComponentIn d.free (q e) ≠ pathComponentIn d.free (q f) := by
      intro same
      have transfer : ∀ v, v ∈ (r f).vertices → v ∈ (r e).vertices := by
        intro v hv
        apply (inc e v).mpr
        rw [same]
        exact (inc f v).mp hv
      exact no_four (r e) e.val f.val (ne e) (ne f) hi (left e) (right e)
        (transfer _ (left f)) (transfer _ (right f))
    have h := (paths e).somePath_mem s
    rw [heq] at h
    exact Set.disjoint_left.mp (disjoint_zones hi diff) h ((paths f).somePath_mem t)

end OMA.S_mo_112626_c2

open OMA.S_mo_112626_c2

theorem OMA.solution : type_of% @OMA.S_mo_112626_c2.main := by
  refine ⟨table, ?_⟩
  intro n H hn hp
  obtain ⟨ht, he, hk⟩ := bounds H
  refine ⟨ht, he, hk, planar H hn hp, fun c => (score c H).2, ?_⟩
  exact exists_congr fun c => (score c H).2
