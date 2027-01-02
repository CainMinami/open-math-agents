import OMAStatements.S_mo_333438_c2
import Mathlib

namespace W333438
open OMA.S_mo_333438_c2

def Pat (l : List Bool) : Prop := l = [true, false, true, false] ∨ l = [false, true, false, true]
instance : DecidablePred Pat := fun _ => inferInstanceAs (Decidable (_ ∨ _))

def six : List (List Bool) := [[true, true, false, false], [true, false, true, false],
  [true, false, false, true], [false, true, true, false], [false, true, false, true],
  [false, false, true, true]]

lemma six_mem (l : List Bool) (h1 : l.count true = 2) (h2 : l.count false = 2) : l ∈ six := by
  have h := List.count_true_add_count_false l
  match l, h with
  | [p, q, r, s], _ => revert p q r s; decide
  | [], h => simp at h1
  | [_], h => simp only [List.length] at h; omega
  | [_, _], h => simp only [List.length] at h; omega
  | [_, _, _], h => simp only [List.length] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _, h => simp only [List.length] at h; omega

lemma dec1 : ∀ l ∈ six, ∀ i < 5, ∀ j < 5,
    (Pat (l.take i ++ (((l.drop i).take j).reverse ++ (l.drop i).drop j)) ↔
      ¬ (Pat l ↔ (((l.drop i).take j).count true = 1 ∧ ((l.drop i).take j).count false = 1))) := by
  decide

lemma boolkey (A M B : List Bool) (h1 : (A ++ (M ++ B)).count true = 2)
    (h2 : (A ++ (M ++ B)).count false = 2) :
    (Pat (A ++ (M.reverse ++ B)) ↔
      ¬ (Pat (A ++ (M ++ B)) ↔ (M.count true = 1 ∧ M.count false = 1))) := by
  have h := List.count_true_add_count_false (A ++ (M ++ B))
  rw [h1, h2, List.length_append, List.length_append] at h
  have := dec1 _ (six_mem _ h1 h2) A.length (by omega) M.length (by omega)
  simpa using this

variable {V : Type} [DecidableEq V]

abbrev F (x y : V) (l : List V) : List V := l.filter (fun z => z = x ∨ z = y)

def g (x y : V) (b : Bool) : V := if b then x else y

lemma g_inj {x y : V} (h : x ≠ y) : Function.Injective (g x y) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [g, eq_comm]

lemma toBool {x y : V} (h : x ≠ y) (l : List V) :
    ∃ l' : List Bool, F x y l = l'.map (g x y) ∧ l'.count true = l.count x ∧
      l'.count false = l.count y := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    by_cases hx : a = x
    · subst hx
      exact ⟨true :: l', by simp [F] at h1 ⊢; simp [h1, g], by simp [h2], by simp [h3, h]⟩
    · by_cases hy : a = y
      · subst hy
        exact ⟨false :: l', by simp [F] at h1 ⊢; simp [h1, g], by simp [h2, hx], by simp [h3]⟩
      · exact ⟨l', by simp [F, hx, hy] at h1 ⊢; simp [h1], by simp [h2, hx], by simp [h3, hy]⟩

lemma pat_iff {x y : V} (h : x ≠ y) (l : List Bool) :
    (l.map (g x y) = [x, y, x, y] ∨ l.map (g x y) = [y, x, y, x]) ↔ Pat l := by
  have h1 : [x, y, x, y] = [true, false, true, false].map (g x y) := rfl
  have h2 : [y, x, y, x] = [false, true, false, true].map (g x y) := rfl
  rw [h1, h2, (List.map_injective_iff.2 (g_inj h)).eq_iff, (List.map_injective_iff.2 (g_inj h)).eq_iff]
  rfl

lemma F_cons {x y v : V} (hx : x ≠ v) (hy : y ≠ v) (l : List V) : F x y (v :: l) = F x y l := by
  simp [F, hx.symm, hy.symm]

lemma F_append (x y : V) (l l' : List V) : F x y (l ++ l') = F x y l ++ F x y l' := by simp [F]

lemma adj_other {x y v : V} (hx : x ≠ v) (hy : y ≠ v) (h : x ≠ y) (a m b : List V)
    (c1 : (a ++ v :: (m ++ v :: b)).count x = 2) (c2 : (a ++ v :: (m ++ v :: b)).count y = 2) :
    (graph (a ++ v :: (m.reverse ++ v :: b))).Adj x y ↔
      ¬ ((graph (a ++ v :: (m ++ v :: b))).Adj x y ↔ (m.count x = 1 ∧ m.count y = 1)) := by
  obtain ⟨A, a1, a2, a3⟩ := toBool h a
  obtain ⟨M, m1, m2, m3⟩ := toBool h m
  obtain ⟨B, b1, b2, b3⟩ := toBool h b
  have e1 : F x y (a ++ v :: (m ++ v :: b)) = (A ++ (M ++ B)).map (g x y) := by
    rw [F_append, F_cons hx hy, F_append, F_cons hx hy, a1, m1, b1]; simp
  have e2 : F x y (a ++ v :: (m.reverse ++ v :: b)) = (A ++ (M.reverse ++ B)).map (g x y) := by
    have : F x y m.reverse = M.reverse.map (g x y) := by
      rw [List.map_reverse, ← m1]; exact List.filter_reverse
    rw [F_append, F_cons hx hy, F_append, F_cons hx hy, a1, this, b1]; simp
  have key := boolkey A M B (by simp [hx.symm] at c1 ⊢; omega) (by simp [hy.symm] at c2 ⊢; omega)
  have k1 : (graph (a ++ v :: (m.reverse ++ v :: b))).Adj x y ↔ Pat (A ++ (M.reverse ++ B)) := by
    rw [← pat_iff h, ← e2]; exact and_iff_right h
  have k2 : (graph (a ++ v :: (m ++ v :: b))).Adj x y ↔ Pat (A ++ (M ++ B)) := by
    rw [← pat_iff h, ← e1]; exact and_iff_right h
  rw [k1, k2, key, m2, m3]

lemma F_rep {x v : V} (l : List V) (h : v ∉ l) : F v x l = List.replicate (l.count x) x := by
  rw [← List.filter_eq]
  refine List.filter_congr (fun z hz => ?_)
  have : z ≠ v := fun e => h (e ▸ hz)
  simp [this]

lemma adj_v {x v : V} (hx : x ≠ v) (a m b : List V) (ha : v ∉ a) (hm : v ∉ m) (hb : v ∉ b)
    (c1 : (a ++ v :: (m ++ v :: b)).count x = 2) :
    (graph (a ++ v :: (m ++ v :: b))).Adj v x ↔ m.count x = 1 := by
  have hc : ∀ l, F v x (v :: l) = v :: F v x l := fun l => by simp [F]
  have e : F v x (a ++ v :: (m ++ v :: b)) = List.replicate (a.count x) x ++
      v :: (List.replicate (m.count x) x ++ v :: List.replicate (b.count x) x) := by
    rw [F_append, hc, F_append, hc, F_rep a ha, F_rep m hm, F_rep b hb]
  have h1 : (graph (a ++ v :: (m ++ v :: b))).Adj v x ↔
      (F v x (a ++ v :: (m ++ v :: b)) = [v, x, v, x] ∨
        F v x (a ++ v :: (m ++ v :: b)) = [x, v, x, v]) := and_iff_right hx.symm
  rw [h1, e]
  have c2 : a.count x + m.count x + b.count x = 2 := by simp [hx.symm] at c1; omega
  generalize a.count x = i at *
  generalize m.count x = j at *
  generalize b.count x = k at *
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  obtain rfl : k = 2 - i - j := by omega
  interval_cases i <;> interval_cases j <;> simp_all [List.replicate]

lemma split (w : List V) (v : V) (h : w.count v = 2) :
    ∃ a m b, w = a ++ v :: (m ++ v :: b) ∧ v ∉ a ∧ v ∉ m ∧ v ∉ b := by
  obtain ⟨a, r, rfl, ha⟩ := List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega : 0 < w.count v))
  have h1 : r.count v = 1 := by
    rw [List.count_append, List.count_eq_zero_of_not_mem ha, List.count_cons_self] at h; omega
  obtain ⟨m, b, rfl, hm⟩ := List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega : 0 < r.count v))
  refine ⟨a, m, b, rfl, ha, hm, ?_⟩
  rw [List.count_append, List.count_eq_zero_of_not_mem hm, List.count_cons_self] at h1
  exact List.count_eq_zero.1 (by omega)

lemma tw (v : V) (a r : List V) (ha : v ∉ a) :
    (a ++ v :: r).takeWhile (· ≠ v) = a ∧ ((a ++ v :: r).dropWhile (· ≠ v)).tail = r := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x ≠ v := fun e => ha (by simp [e])
    have := ih (fun h => ha (List.mem_cons_of_mem _ h))
    simp only [List.cons_append]
    rw [List.takeWhile_cons_of_pos (by simpa using hx), List.dropWhile_cons_of_pos (by simpa using hx)]
    exact ⟨by rw [this.1], this.2⟩

lemma flip_eq (v : V) (a m b : List V) (ha : v ∉ a) (hm : v ∉ m) :
    OMA.S_mo_333438_c2.flip v (a ++ v :: (m ++ v :: b)) = a ++ v :: (m.reverse ++ v :: b) := by
  unfold OMA.S_mo_333438_c2.flip
  simp only [(tw v a _ ha).1, (tw v a _ ha).2, (tw v m _ hm).1, (tw v m _ hm).2]

lemma part1 (w : List V) (v : V) (hw : IsDOW w) :
    IsDOW (OMA.S_mo_333438_c2.flip v w) ∧
      graph (OMA.S_mo_333438_c2.flip v w) = lc (graph w) v := by
  obtain ⟨a, m, b, rfl, ha, hm, hb⟩ := split w v (hw v)
  rw [flip_eq v a m b ha hm]
  have hw' : IsDOW (a ++ v :: (m.reverse ++ v :: b)) := fun x => by
    have := hw x; simpa [List.count_cons] using this
  refine ⟨hw', ?_⟩
  have hv : ∀ x, x ≠ v → ((graph (a ++ v :: (m.reverse ++ v :: b))).Adj v x ↔
      (graph (a ++ v :: (m ++ v :: b))).Adj v x) := fun x hx => by
    rw [adj_v hx a m b ha hm hb (hw x),
      adj_v hx a m.reverse b ha (by simpa using hm) hb (hw' x), List.count_reverse]
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  have hlc : (lc (graph (a ++ v :: (m ++ v :: b))) v).Adj x y ↔
      Xor ((graph (a ++ v :: (m ++ v :: b))).Adj x y)
        ((graph (a ++ v :: (m ++ v :: b))).Adj v x ∧ (graph (a ++ v :: (m ++ v :: b))).Adj v y) :=
    and_iff_right hxy
  rw [hlc]
  by_cases hx : x = v
  · subst hx
    rw [hv y (Ne.symm hxy)]; simp [Xor]
  by_cases hy : y = v
  · subst hy
    rw [SimpleGraph.adj_comm, hv x hx, SimpleGraph.adj_comm]; simp [Xor]
  rw [adj_other hx hy hxy a m b (hw x) (hw y), adj_v hx a m b ha hm hb (hw x),
    adj_v hy a m b ha hm hb (hw y), xor_iff_not_iff]

lemma lc_lc (G : SimpleGraph V) (v : V) : lc (lc G v) v = G := by
  have hv : ∀ x, (lc G v).Adj v x ↔ G.Adj v x := fun x => by
    show v ≠ x ∧ Xor _ _ ↔ _
    by_cases h : v = x
    · subst h; simp
    · simp [Xor, h]
  ext x y
  show x ≠ y ∧ Xor (x ≠ y ∧ Xor _ _) _ ↔ _
  rw [hv, hv]
  by_cases h : x = y
  · subst h; simp
  · simp only [Xor, ne_eq, h, not_false_eq_true, true_and]; tauto

lemma idx {x y : V} (h : x ≠ y) (l : List V) (hx : l.count x = 1) (hy : l.count y = 1) :
    (F x y l = [x, y] ∧ l.idxOf x < l.idxOf y) ∨ (F x y l = [y, x] ∧ l.idxOf y < l.idxOf x) := by
  have rep : ∀ (u v : V) (l : List V), l.count u = 0 → F u v l = List.replicate (l.count v) v :=
    fun u v l h0 => F_rep l (List.count_eq_zero.1 h0)
  have sw : ∀ l : List V, F x y l = F y x l := fun l => by simp only [F, or_comm]
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax
      left
      have h0 : l.count a = 0 := by simpa using hx
      have h1 : l.count y = 1 := by simpa [h] using hy
      refine ⟨?_, ?_⟩
      · have : F a y (a :: l) = a :: F a y l := by simp [F]
        rw [this, rep a y l h0, h1]; rfl
      · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ h]; omega
    · by_cases hay : a = y
      · subst hay
        right
        have h0 : l.count a = 0 := by simpa using hy
        have h1 : l.count x = 1 := by simpa [Ne.symm h] using hx
        refine ⟨?_, ?_⟩
        · have : F x a (a :: l) = a :: F x a l := by simp [F]
          rw [this, sw, rep a x l h0, h1]; rfl
        · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hax]; omega
      · rw [F_cons (Ne.symm hax) (Ne.symm hay), List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
        have := ih (by simpa [hax] using hx) (by simpa [hay] using hy)
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩

lemma two {B A : List V} {p q : V} (h : B ++ A = [p, q]) :
    (B = [] ∧ A = [p, q]) ∨ (B = [p] ∧ A = [q]) ∨ (B = [p, q] ∧ A = []) := by
  match B, h with
  | [], h => exact Or.inl ⟨rfl, h⟩
  | [b], h => simp at h; exact Or.inr (Or.inl (by simp [h]))
  | [b, c], h => simp at h; exact Or.inr (Or.inr (by simp [h]))
  | _ :: _ :: _ :: _, h => simp at h

lemma part3 (w : List V) (hw : IsDOW w) (v : V) : ∃ R : V → V → Prop,
    (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
    ∀ x y, (graph w).Adj v x → (graph w).Adj v y → ((graph w).Adj x y ↔ R x y ∨ R y x) := by
  obtain ⟨a, m, b, rfl, ha, hm, hb⟩ := split w v (hw v)
  refine ⟨fun x y => m.idxOf x < m.idxOf y ∧ (b ++ a).idxOf x < (b ++ a).idxOf y,
    fun x h => lt_irrefl _ h.1, fun x y z h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩, ?_⟩
  intro x y hx hy
  by_cases hxy : x = y
  · subst hxy; simp
  have hxv : x ≠ v := hx.ne'
  have hyv : y ≠ v := hy.ne'
  rw [adj_v hxv a m b ha hm hb (hw x)] at hx
  rw [adj_v hyv a m b ha hm hb (hw y)] at hy
  have cx := hw x
  have cy := hw y
  simp [hxv.symm, hx] at cx
  simp [hyv.symm, hy] at cy
  have i1 := idx hxy m hx hy
  have i2 := idx hxy (b ++ a) (by rw [List.count_append]; omega) (by rw [List.count_append]; omega)
  have h1 : (graph (a ++ v :: (m ++ v :: b))).Adj x y ↔
      (F x y a ++ (F x y m ++ F x y b) = [x, y, x, y] ∨
        F x y a ++ (F x y m ++ F x y b) = [y, x, y, x]) := by
    have : F x y (a ++ v :: (m ++ v :: b)) = F x y a ++ (F x y m ++ F x y b) := by
      rw [F_append, F_cons hxv hyv, F_append, F_cons hxv hyv]
    rw [← this]; exact and_iff_right hxy
  rw [h1]
  rw [F_append] at i2
  have hyx := Ne.symm hxy
  rcases i1 with ⟨e1, l1⟩ | ⟨e1, l1⟩ <;> rcases i2 with ⟨e2, l2⟩ | ⟨e2, l2⟩ <;>
    rcases two e2 with ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> rw [e1, e3, e4] <;>
    simp [hxy, hyx, l1, l2, l1.not_gt, l2.not_gt]

instance : DecidableRel W5.Adj := by unfold W5; infer_instance

lemma part4 : ¬ IsCircle W5 := by
  rintro ⟨w, hw, hG⟩
  obtain ⟨R, _, tr, hR⟩ := part3 w hw 5
  rw [hG] at hR
  have n02 : ¬ (R 0 2 ∨ R 2 0) := fun h => absurd ((hR 0 2 (by decide) (by decide)).2 h) (by decide)
  have n13 : ¬ (R 1 3 ∨ R 3 1) := fun h => absurd ((hR 1 3 (by decide) (by decide)).2 h) (by decide)
  have n24 : ¬ (R 2 4 ∨ R 4 2) := fun h => absurd ((hR 2 4 (by decide) (by decide)).2 h) (by decide)
  have n30 : ¬ (R 3 0 ∨ R 0 3) := fun h => absurd ((hR 3 0 (by decide) (by decide)).2 h) (by decide)
  have n41 : ¬ (R 4 1 ∨ R 1 4) := fun h => absurd ((hR 4 1 (by decide) (by decide)).2 h) (by decide)
  have a01 := (hR 0 1 (by decide) (by decide)).1 (by decide)
  have a12 := (hR 1 2 (by decide) (by decide)).1 (by decide)
  have a23 := (hR 2 3 (by decide) (by decide)).1 (by decide)
  have a34 := (hR 3 4 (by decide) (by decide)).1 (by decide)
  have a40 := (hR 4 0 (by decide) (by decide)).1 (by decide)
  push Not at n02 n13 n24 n30 n41
  rcases a01 with h | h
  · have h1 := a12.resolve_left (fun k => n02.1 (tr _ _ _ h k))
    have h2 := a23.resolve_right (fun k => n13.2 (tr _ _ _ k h1))
    have h3 := a34.resolve_left (fun k => n24.1 (tr _ _ _ h2 k))
    have h4 := a40.resolve_right (fun k => n30.2 (tr _ _ _ k h3 |> fun z => z))
    exact n41.1 (tr _ _ _ h4 h)
  · have h1 := a12.resolve_right (fun k => n02.2 (tr _ _ _ k h))
    have h2 := a23.resolve_left (fun k => n13.1 (tr _ _ _ h1 k))
    have h3 := a34.resolve_right (fun k => n24.2 (tr _ _ _ k h2))
    have h4 := a40.resolve_left (fun k => n30.1 (tr _ _ _ h3 k))
    exact n41.2 (tr _ _ _ h h4)

end W333438

open W333438 OMA.S_mo_333438_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_333438_c2.main := by
  refine ⟨fun V _ _ => ⟨part1, fun G v => ?_, ?_⟩, part4⟩
  · have h : ∀ G : SimpleGraph V, IsCircle G → IsCircle (lc G v) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, part1 w v hw⟩
    exact ⟨h G, fun hG => by have := h _ hG; rwa [lc_lc] at this⟩
  · rintro _ ⟨w, hw, rfl⟩ v
    exact part3 w hw v
