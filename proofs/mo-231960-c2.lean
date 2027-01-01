import OMAStatements.S_mo_231960_c2

namespace OMA.S_mo_231960_c2

variable {n : ℕ} {W : Type}
variable {e : MatrixOf n W} {T : W} {s : Fin n} {a b : Label n W} {l : List (Label n W)}
variable [LinearOrder W] [AddCommMonoid W]

lemma pick_cost : (pick T l).2 = l.length + 1 := by
  induction l <;> simp [pick, *]

lemma advance_cost : (advance e a l).2 = l.length + 1 := by
  induction l <;> simp [advance, *]

lemma pick_spec : match (pick T l).1 with
    | none => ∀ b ∈ l, T ≤ b.d
    | some a => a ∈ l ∧ a.d < T ∧ ∀ b ∈ l, a.d ≤ b.d := by
  induction l with
  | nil => simp [pick]
  | cons b l ih =>
    simp only [pick]
    cases h : (pick T l).1 <;> simp only [h] at ih ⊢ <;> split_ifs <;> grind

lemma relax_vertex : (relax e a b).v = b.v := by grind [relax]

lemma relax_le : (relax e a b).d ≤ b.d := by grind [relax]

lemma relax_edge {w} (h : e a.v b.v = some w) : (relax e a b).d ≤ a.d + w := by grind [relax]

lemma advance_eq : (advance e a l).1 = (l.filter (·.v ≠ a.v)).map (relax e a) := by
  induction l <;> grind [advance]

lemma advance_mem {c} : c ∈ (advance e a l).1 ↔ ∃ b ∈ l, b.v ≠ a.v ∧ relax e a b = c := by
  simp [advance_eq, and_assoc]

def Active (l : List (Label n W)) (v : Fin n) : Prop := ∃ b ∈ l, b.v = v

lemma active_advance {v} : Active (advance e a l).1 v ↔ Active l v ∧ v ≠ a.v := by
  unfold Active; grind [advance_mem, relax_vertex]

lemma initial_active (T : W) (s v : Fin n) : Active (initial T s) v :=
  ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, rfl⟩

/-- 暂定路径上的前驱都已确定。 -/
def ValidPath (e : MatrixOf n W) (s : Fin n) (l : List (Label n W)) (a : Label n W) : Prop :=
  Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧ ∀ x ∈ a.via, ¬ Active l x

/-- 对任意从已确定区域进入剩余区域的走法，最后一条边已经松弛过。 -/
structure Frontier (e : MatrixOf n W) (T : W) (s : Fin n) (l : List (Label n W)) : Prop where
  valid : ∀ b ∈ l, b.d < T → ValidPath e s l b
  seed : ∀ b ∈ l, b.v = s → b.d ≤ 0
  crossing : ∀ b ∈ l, ∀ x p d w, ¬ Active l x → Walk e s x p d →
    e x b.v = some w → d + w < T → b.d ≤ d + w

lemma initial_frontier : Frontier e T s (initial T s) := by
  refine ⟨fun b hb ht => ?_, fun b hb he => ?_, fun _ _ x _ _ _ h => (h (initial_active T s x)).elim⟩
  all_goals obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
  · by_cases h : v = s
    · simp [ValidPath, h, Walk.start]
    · simp [h] at ht
  · simp_all

lemma advance_valid (I : Frontier e T s l) (ha : a ∈ l) (ht : a.d < T)
    (hb : b ∈ l) (hne : b.v ≠ a.v) (hd : (relax e a b).d < T) :
    ValidPath e s (advance e a l).1 (relax e a b) := by
  have keep : b.d < T → ValidPath e s (advance e a l).1 b := fun h =>
    have ⟨hw, hn, hp⟩ := I.valid b hb h
    ⟨hw, hn, fun x hx k => hp x hx (active_advance.mp k).1⟩
  unfold relax at hd ⊢
  cases he : e a.v b.v with
  | none => simp only [he] at hd ⊢; exact keep hd
  | some w =>
    simp only [he] at hd ⊢
    split_ifs at hd ⊢
    · have ⟨hw, hn, hx⟩ := I.valid a ha ht
      exact ⟨hw.step he, hn.cons (List.not_mem_cons_of_ne_of_not_mem hne fun h => hx _ h ⟨b, hb, rfl⟩),
        List.forall_mem_cons.mpr ⟨fun k => (active_advance.mp k).2 rfl,
          fun x h k => hx x h (active_advance.mp k).1⟩⟩
    · exact keep hd

def Shortest (e : MatrixOf n W) (s : Fin n) (a : Label n W) : Prop :=
  ∀ p d, Walk e s a.v p d → a.d ≤ d

variable [IsOrderedAddMonoid W]

/-- 沿任意低于阈值且终点尚未确定的走法，找到一个不比该走法长的候选。 -/
lemma candidate (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (I : Frontier e T s l)
    {t p d} (hw : Walk e s t p d) (ha : Active l t) (ht : d < T) : ∃ b ∈ l, b.d ≤ d := by
  induction hw with
  | start =>
    have ⟨b, hb, h⟩ := ha
    exact ⟨b, hb, I.seed b hb h⟩
  | @step x y p d w prev edge ih =>
    by_cases hx : Active l x
    · have h := le_add_of_nonneg_right (a := d) (hpos _ _ _ edge)
      have ⟨b, hb, hbd⟩ := ih hx (h.trans_lt ht)
      exact ⟨b, hb, hbd.trans h⟩
    · obtain ⟨b, hb, rfl⟩ := ha
      exact ⟨b, hb, I.crossing b hb x p d w hx prev edge ht⟩

lemma best_shortest (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (I : Frontier e T s l)
    (ha : a ∈ l) (ht : a.d < T) (hm : ∀ b ∈ l, a.d ≤ b.d) : Shortest e s a := fun _ d hw =>
  (lt_or_ge d T).elim
    (fun hd => have ⟨b, hb, h⟩ := candidate hpos I hw ⟨a, ha, rfl⟩ hd; (hm b hb).trans h)
    ht.le.trans

lemma advance_frontier (I : Frontier e T s l) (ha : a ∈ l) (ht : a.d < T)
    (hs : Shortest e s a) : Frontier e T s (advance e a l).1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro c hc <;> obtain ⟨b, hb, hne, rfl⟩ := advance_mem.mp hc <;>
    try rw [relax_vertex]
  · exact advance_valid I ha ht hb hne
  · exact fun h => relax_le.trans (I.seed b hb h)
  · intro x p d w hx hw he hd
    by_cases h : x = a.v
    · subst h
      exact (relax_edge he).trans (add_le_add_left (hs p d hw) w)
    · exact relax_le.trans (I.crossing b hb x p d w (fun k => hx (active_advance.mpr ⟨k, h⟩)) hw he hd)

lemma loop_spec (hpos : ∀ x y w, e x y = some w → 0 ≤ w)
    (k : ℕ) (hkn : k ≤ n) (hl : l.length ≤ k) (I : Frontier e T s l) :
    ((loop e T k l).1.map Label.v).Nodup ∧
    (∀ t, t ∈ (loop e T k l).1.map Label.v ↔ Active l t ∧ ∃ p d, Walk e s t p d ∧ d < T) ∧
    (∀ a ∈ (loop e T k l).1, Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧
      a.d < T ∧ Shortest e s a) ∧
    (loop e T k l).2 ≤ (2 * (loop e T k l).1.length + 1) * (n + 1) := by
  induction k generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    simp [loop, Active]
  | succ k ih =>
    have H := pick_spec (T := T) (l := l)
    have hln := hl.trans hkn
    simp only [loop]
    cases hp : (pick T l).1 with
    | none =>
      simp only [hp] at H
      refine ⟨List.nodup_nil, fun t => ⟨by simp, fun ⟨hact, p, d, hw, hd⟩ => ?_⟩, by simp,
        by simpa [pick_cost] using hln⟩
      have ⟨b, hb, h⟩ := candidate hpos I hw hact hd
      exact (hd.not_ge ((H b hb).trans h)).elim
    | some a =>
      simp only [hp] at H ⊢
      obtain ⟨ha, ht, hm⟩ := H
      have hs := best_shortest hpos I ha ht hm
      have hlt : (advance e a l).1.length < l.length := by
        rw [advance_eq, List.length_map, List.length_filter_lt_length_iff_exists]
        exact ⟨a, ha, by simp⟩
      have ⟨hu, hdom, hsound, hwork⟩ := ih (l := (advance e a l).1) (by omega) (by omega)
        (advance_frontier I ha ht hs)
      have ⟨hw, hn, _⟩ := I.valid a ha ht
      refine ⟨List.nodup_cons.mpr ⟨fun h => (active_advance.mp ((hdom _).mp h).1).2 rfl, hu⟩,
        fun t => ?_, List.forall_mem_cons.mpr ⟨⟨hw, hn, ht, hs⟩, hsound⟩, ?_⟩
      · simp only [List.map_cons, List.mem_cons, hdom, active_advance]
        by_cases h : t = a.v
        · exact iff_of_true (.inl h) (h ▸ ⟨⟨a, ha, rfl⟩, _, _, hw, ht⟩)
        · simp [h]
      · simp only [List.length_cons, pick_cost, advance_cost]
        linarith

lemma batch_spec (hpos : ∀ x y w, e x y = some w → 0 ≤ w) (T : W) (ss : List (Fin n)) :
    (batch e T ss).1.map Prod.fst = ss ∧
    (∀ s row, (s, row) ∈ (batch e T ss).1 → (row.map Label.v).Nodup ∧
      (∀ t, t ∈ row.map Label.v ↔ ∃ p d, Walk e s t p d ∧ d < T) ∧
      ∀ a ∈ row, Walk e s a.v a.via a.d ∧ (a.v :: a.via).Nodup ∧ a.d < T ∧ Shortest e s a) ∧
    pairCount (batch e T ss).1 ≤ ss.length * n ∧
    (batch e T ss).2 ≤ 2 * (n + 1) * (ss.length + pairCount (batch e T ss).1) + 2 * ss.length + 2 := by
  induction ss with
  | nil => simp [batch, pairCount]
  | cons s ss ih =>
    have ⟨hk, hr, hsz, hwk⟩ := ih
    have ⟨hu, hdom, hsound, hwork⟩ := loop_spec (l := initial T s) hpos n le_rfl
      (by simp [initial]) (initial_frontier (e := e))
    have := hu.length_le_card
    simp only [List.length_map, Fintype.card_fin] at this
    simp only [batch, List.map_cons, hk, List.length_cons, pairCount, List.sum_cons] at hsz hwk ⊢
    refine ⟨trivial, fun t row h => ?_, by linarith, by linarith⟩
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hu, fun v => (hdom v).trans (and_iff_right (initial_active ..)), hsound⟩
    · exact hr t row h

end OMA.S_mo_231960_c2

open OMA.S_mo_231960_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_231960_c2.main := by
  intro n W _ _ _ e T _ hpos
  have ⟨h1, h2, h3, h4⟩ := batch_spec hpos T (List.finRange n)
  rw [List.length_finRange] at h3 h4
  exact ⟨h1, h2, by rwa [sq], h4.trans_eq (by unfold allPairs; ring)⟩
