import OMAStatements.S_wp_representation_c2

/-!
# 每个至少有四个顶点的可用词表示的图，都有表示数上界 ⌊n/2⌋

本文件移植并合并 Cinna Davis 与 OpenAI Codex（含 c1-08、c2-01）等贡献者的 KitaevTours 证明。
原题 https://lefttosolve.com/p/wp-representation
证明与归属 https://itsdavis.com/solved-conjectures/results/kitaev-word-representation/
主定理 https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/KitaevSharp.lean
源码 https://github.com/1337isnot1337/solved-conjectures/tree/c41c35010048389165cc7188c742e4e818aef12f/lean/Conjectures

从表示词构造半传递定向，用有向代价和匹配分解构造等重表示词。
按依赖顺序合并 KitaevSharp 所需的模块，顶点类型取 Type，
先证明题面的二字母投影交替条件等价于双向间隔条件，再将上界应用于给定的等重表示词。
-/

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- KitaevTours -/
/-! The count-vector construction in the proof of Kitaev's half-order bound.
The tour need not be simple. Only the directed triangle inequality and
the two possible round-trip costs enter the construction. -/

namespace OMA.S_wp_representation_c2

open Finset

variable {V : Type}

/-- 词中任意两次出现的 x 之间至少出现一次 y。 -/
def Separated {V : Type} (x y : V) (w : List V) : Prop :=
  ∀ p q r, w = p ++ x :: (q ++ x :: r) → y ∈ q

/-- 词覆盖所有顶点，且两个不同顶点相邻当且仅当对应字母交替出现。 -/
structure Represents {V : Type} (G : SimpleGraph V) (w : List V) : Prop where
  covers : ∀ v, v ∈ w
  edges : ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y)

/-- 投影中相邻字母不同，故相同字母之间必有另一字母。 -/
private theorem separated_of_chain {x y : V} {w : List V} {P : V → Bool}
    (hp : ∀ z, P z ↔ z = x ∨ z = y)
    (h : (w.filter P).IsChain (· ≠ ·)) : Separated x y w := by
  intro p q r he
  have hx := (hp x).mpr (Or.inl rfl)
  rw [he, List.filter_append] at h
  have ht := h.right_of_append
  simp only [List.filter_cons_of_pos hx, List.filter_append] at ht
  cases e : q.filter P with
  | nil =>
    rw [e, List.nil_append] at ht
    exact ((List.isChain_cons_cons.mp ht).1 rfl).elim
  | cons a t =>
    have ha : a ∈ q.filter P := by rw [e]; simp
    obtain ⟨hq, hPa⟩ := List.mem_filter.mp ha
    rw [e, List.cons_append] at ht
    have hay := ((hp a).mp hPa).resolve_left (Ne.symm (List.isChain_cons_cons.mp ht).1)
    exact hay ▸ hq

/-- 若投影出现相邻的相同字母，原词中它们之间的部分不含另一字母。 -/
private theorem chain_of_separated {x y : V} {w : List V} {P : V → Bool}
    (hp : ∀ z, P z ↔ z = x ∨ z = y)
    (h : Separated x y w) (g : Separated y x w) : (w.filter P).IsChain (· ≠ ·) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ht := ih (fun p q r e => h (a :: p) q r (by rw [e]; rfl))
      (fun p q r e => g (a :: p) q r (by rw [e]; rfl))
    rw [List.filter_cons]
    split
    · cases e : w.filter P with
      | nil => simp
      | cons b t =>
        rw [e] at ht
        refine List.isChain_cons_cons.mpr ⟨?_, ht⟩
        intro hab
        subst b
        obtain ⟨p,q,he,hn,ha,_⟩ := List.filter_eq_cons_iff.mp e
        rcases (hp a).mp ha with hax | hay
        · subst a
          exact hn y (h [] p q (by rw [he]; rfl)) ((hp y).mpr (Or.inr rfl))
        · subst a
          exact hn x (g [] p q (by rw [he]; rfl)) ((hp x).mpr (Or.inl rfl))
    · exact ht

theorem alternate_iff_separated {n : ℕ} (w : List (Fin n)) (x y : Fin n) :
    Alternate w x y ↔ Separated x y w ∧ Separated y x w := by
  unfold Alternate
  constructor
  · intro h
    exact ⟨separated_of_chain (x := x) (y := y) (fun z => by simp) h,
      separated_of_chain (x := y) (y := x) (fun z => by simp [or_comm]) h⟩
  · rintro ⟨h, g⟩
    exact chain_of_separated (fun z => by simp) h g

/-- The two letters alternate if their counts differ by at most one in
every contiguous block. A block between two successive equal letters in
the two-letter projection detects any failure of alternation. -/
def Alternates [DecidableEq V] (x y : V) (w : List V) : Prop :=
  ∀ p q r : List V, w = p ++ q ++ r →
    q.count x ≤ q.count y + 1 ∧ q.count y ≤ q.count x + 1

section
variable [DecidableEq V] {x y : V} {w : List V}

private theorem block_bound (h : Separated x y w) :
    w.count x ≤ w.count y + 1 ∧
    ((∀ p q, w = p ++ x :: q → y ∈ p) → w.count x ≤ w.count y) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ht : Separated x y w := fun p q r he => h (a :: p) q r (by rw [he]; rfl)
    obtain ⟨hle,hstrong⟩ := ih ht
    by_cases ha : a = x
    · subst a
      have hc := hstrong (fun p q he => h [] p q (by rw [he]; rfl))
      constructor
      · rw [List.count_cons_self, List.count_cons]
        omega
      · intro hf
        exact (List.not_mem_nil (hf [] w rfl)).elim
    rw [List.count_cons_of_ne ha]
    by_cases hb : a = y
    · subst a
      rw [List.count_cons_self]
      exact ⟨by omega, fun _ => hle⟩
    rw [List.count_cons_of_ne hb]
    refine ⟨hle, fun hf => hstrong ?_⟩
    intro p q he
    exact (List.mem_cons.mp (hf (a :: p) q (by rw [he]; rfl))).resolve_left (Ne.symm hb)

private theorem separated_of_bound (hne : x ≠ y)
    (hb : ∀ p q r, w = p ++ q ++ r → q.count x ≤ q.count y + 1) :
    Separated x y w := by
  intro p q r he
  have := hb p (x :: (q ++ [x])) r (by simp [he])
  simp only [List.count_cons_self, List.count_cons_of_ne hne, List.count_append,
    List.count_nil] at this
  exact List.count_pos_iff.mp (by omega)

theorem alternates_iff (hne : x ≠ y) :
    Alternates x y w ↔ Separated x y w ∧ Separated y x w := by
  constructor
  · exact fun h => ⟨separated_of_bound hne (fun p q r he => (h p q r he).1),
      separated_of_bound hne.symm (fun p q r he => (h p q r he).2)⟩
  rintro ⟨hx,hy⟩ p q r rfl
  have sub {i j : V} (h : Separated i j (p ++ q ++ r)) : Separated i j q := by
    intro a b c he
    exact h (p ++ a) b (c ++ r) (by simp [he])
  exact ⟨(block_bound (sub hx)).1,(block_bound (sub hy)).1⟩

end

structure Costs (V : Type) where
  c : V → V → ℕ
  diag : ∀ x, c x x = 0
  tri : ∀ x y z, c x z ≤ c x y + c y z
  pair : ∀ x y, x ≠ y → c x y + c y x = 1 ∨ c x y + c y x = 2

namespace Costs
variable (D : Costs V) {h g : V → ℕ}

def Legal (h : V → ℕ) : Prop := ∀ x y, h x ≤ h y + D.c x y

variable [DecidableEq V]

def after (h : V → ℕ) (w : List V) (x : V) := h x + w.count x

def Walk (h g : V → ℕ) (w : List V) : Prop :=
  after h w = g ∧ ∀ p q, w = p ++ q → D.Legal (after h p)

@[simp] theorem after_nil (h : V → ℕ) : after h [] = h := by
  funext x; simp [after]

theorem after_append (h : V → ℕ) (u v : List V) :
    after h (u ++ v) = after (after h u) v := by
  funext x
  simp [after, add_assoc]

theorem join {k : V → ℕ} {u v : List V} (hu : D.Walk h g u) (hv : D.Walk g k v) :
    D.Walk h k (u ++ v) := by
  refine ⟨by rw [after_append, hu.1, hv.1], ?_⟩
  intro p q he
  rcases List.append_eq_append_iff.mp he with ⟨s,rfl,_⟩ | ⟨s,hs,_⟩
  · rw [after_append, hu.1]
    exact hv.2 _ _ (by assumption)
  · exact hu.2 _ _ hs

variable [Fintype V]

/-- If an unfinished coordinate is blocked, it is blocked by another
unfinished coordinate with larger total slack. -/
private theorem move (hh : D.Legal h) (hg : D.Legal g) (hne : ∃ x, h x < g x) :
    ∃ x, h x < g x ∧ D.Legal (after h [x]) := by
  let S := univ.filter fun x => h x < g x
  let slack (x y : V) := h y + D.c x y - h x
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => ∑ z, slack x z) hS
  have hxg := (mem_filter.mp hx).2
  refine ⟨x,hxg,?_⟩
  intro i j
  by_cases hi : x = i
  · subst i
    by_cases hj : x = j
    · subst j
      exact Nat.le_add_right _ _
    simp only [after, List.count_cons_self, List.count_cons_of_ne hj, List.count_nil, add_zero]
    by_contra! hbad
    have ht : h x = h j + D.c x j := by have := hh x j; omega
    have hjg : h j < g j := by have := hg x j; omega
    apply (not_lt_of_ge (hmax j (mem_filter.mpr ⟨mem_univ _,hjg⟩)))
    apply sum_lt_sum
    · intro z _
      dsimp [slack]
      have := D.tri x j z
      omega
    · refine ⟨x,mem_univ _,?_⟩
      dsimp [slack]
      rw [D.diag]
      have := D.pair x j hj
      omega
  simp only [after, List.count_cons_of_ne hi, List.count_nil, add_zero]
  have := hh i j
  omega

theorem walk {h : V → ℕ} (hh : D.Legal h) (hg : D.Legal g) (hle : ∀ x, h x ≤ g x) :
    ∃ w, D.Walk h g w := by
  by_cases hn : ∃ x, h x < g x
  · obtain ⟨x,hx,hstep⟩ := D.move hh hg hn
    have hm : ∀ y, after h [x] y ≤ g y := by
      intro y
      by_cases he : x = y
      · subst y
        simpa [after] using Nat.succ_le_of_lt hx
      simpa [after, List.count_cons_of_ne he] using hle y
    obtain ⟨w,hw⟩ := walk hstep hg hm
    refine ⟨[x] ++ w,D.join (g := after h [x]) ⟨rfl,?_⟩ hw⟩
    intro p q he
    cases p with
    | nil => simpa using hh
    | cons a p =>
      simp at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact hstep
  push Not at hn
  have he : h = g := funext fun x => Nat.le_antisymm (hle x) (hn x)
  subst g
  refine ⟨[],by simp [hh,Walk]⟩
termination_by ∑ i, (g i - h i)
decreasing_by
  apply sum_lt_sum
  · intro i _
    unfold after
    omega
  · refine ⟨x,mem_univ _,?_⟩
    simp [after]
    omega


def point (v : V) (t : ℕ) (x : V) := D.c x v + t

omit [Fintype V] [DecidableEq V] in
theorem legal_point (v : V) (t : ℕ) : D.Legal (D.point v t) := by
  intro x y
  unfold point
  have := D.tri x y v
  omega

/-- Sum directed costs on the way from z to u through the reversed list. -/
def cost (u : V) (z : V) : List V → ℕ
  | [] => D.c z u
  | v :: vs => D.c v u + cost v z vs

def Visits (h : V → ℕ) (w : List V) (v : V) :=
  ∃ p q t, w = p ++ q ∧ after h p = D.point v t

theorem realize (u z : V) (vs : List V) (t : ℕ) :
    ∃ w, D.Walk (D.point u t) (D.point z (t + D.cost u z vs)) w ∧
      ∀ x ∈ u :: vs, D.Visits (D.point u t) w x := by
  induction vs generalizing u t with
  | nil =>
    obtain ⟨w,hw⟩ := D.walk (D.legal_point u t) (D.legal_point z (t + D.c z u))
      (fun x => by unfold point; have := D.tri x z u; omega)
    refine ⟨w,hw,?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨[],w,t,rfl,by funext i; simp [after]⟩
  | cons v vs ih =>
    obtain ⟨w,hw⟩ := D.walk (D.legal_point u t) (D.legal_point v (t + D.c v u))
      (fun x => by unfold point; have := D.tri x v u; omega)
    obtain ⟨w',hw',hv⟩ := ih v (t + D.c v u)
    refine ⟨w ++ w',by rw [cost,← add_assoc]; exact D.join hw hw',?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],_,t,rfl,by funext i; simp [after]⟩
    obtain ⟨p,q,s,rfl,he⟩ := hv x hx
    exact ⟨w ++ p,q,s,(List.append_assoc ..).symm,by rw [after_append,hw.1,he]⟩

omit [Fintype V] in
theorem edge_alternates {w : List V} (hw : D.Walk h g w)
    (x y : V) (he : D.c x y + D.c y x = 1) : Alternates x y w := by
  intro p q r hr
  have a := hw.2 p (q ++ r) (by rw [hr,List.append_assoc])
  have b := hw.2 (p ++ q) r hr
  have a₁ := a x y
  have a₂ := a y x
  have b₁ := b x y
  have b₂ := b y x
  simp only [after,List.count_append] at a₁ a₂ b₁ b₂
  omega

omit [Fintype V] in
theorem visits_force {w : List V} {x y : V}
    (hx : D.Visits h w x) (hy : D.Visits h w y) (ha : Alternates x y w) :
    D.c x y + D.c y x ≤ 1 := by
  obtain ⟨p,q,t,hp,ep⟩ := hx
  obtain ⟨r,s,u,hr,er⟩ := hy
  have e₁ := congrFun ep x
  have e₂ := congrFun ep y
  have e₃ := congrFun er x
  have e₄ := congrFun er y
  simp only [after,point,D.diag] at e₁ e₂ e₃ e₄
  rcases List.append_eq_append_iff.mp (hp.symm.trans hr) with ⟨l,rfl,_⟩ | ⟨l,rfl,_⟩
  · have := ha p l s hr
    simp only [List.count_append] at e₃ e₄
    omega
  · have := ha r l q hp
    simp only [List.count_append] at e₁ e₂
    omega

/-- A closed tour covering every vertex produces a uniform word of
exactly its cost. Cost-one round trips are precisely the alternating pairs. -/
theorem tour_word (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    ∃ w : List V, (∀ x, w.count x = D.cost u u vs) ∧
      ∀ x y, x ≠ y → (Alternates x y w ↔ D.c x y + D.c y x = 1) := by
  obtain ⟨w,hw,hv⟩ := D.realize u u vs 0
  refine ⟨w,?_,?_⟩
  · intro x
    have := congrFun hw.1 x
    simpa [after,point] using this
  intro x y hne
  refine ⟨fun ha => ?_,D.edge_alternates hw x y⟩
  have := D.visits_force (hv x (cover x)) (hv y (cover y)) ha
  have := D.pair x y hne
  omega

theorem cost_pos [Nontrivial V] (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    0 < D.cost u u vs := by
  obtain ⟨x,hx⟩ := exists_ne u
  obtain ⟨w,hw,hv⟩ := D.realize u u vs 0
  obtain ⟨p,q,t,rfl,he⟩ := hv x (cover x)
  have e₁ := congrFun he x
  have e₂ := congrFun he u
  have e₃ := congrFun hw.1 u
  simp only [after, point, D.diag, List.count_append] at e₁ e₂ e₃
  have := D.pair x u hx
  omega

end Costs
end OMA.S_wp_representation_c2

/- KitaevCosts -/
namespace OMA.S_wp_representation_c2
noncomputable section
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- An acyclic orientation. Whenever the ends of a directed path are
adjacent, every pair of distinct vertices along that path is adjacent. -/
structure SemiTransitive (G : SimpleGraph V) where
  arc : V → V → Prop
  adj : ∀ {x y}, G.Adj x y ↔ arc x y ∨ arc y x
  antisymm : ∀ {x y}, Relation.ReflTransGen arc x y → Relation.ReflTransGen arc y x → x = y
  clique : ∀ {x u v y}, G.Adj x y → Relation.ReflTransGen arc x u →
    Relation.ReflTransGen arc u v → Relation.ReflTransGen arc v y → u ≠ v → G.Adj u v

/-- Count the edges on a route, including the last step to the endpoint. -/
def edgeSteps (G : SimpleGraph V) (u z : V) : List V → ℕ
  | [] => if G.Adj u z then 1 else 0
  | v :: vs => (if G.Adj u v then 1 else 0) + edgeSteps G v z vs

private theorem cost_snoc (D : Costs V) (u v z : V) (vs : List V) :
    D.cost u z (vs ++ [v]) = D.cost u v vs + D.c z v := by
  induction vs generalizing u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

namespace SemiTransitive
variable (D : SemiTransitive G)

abbrev Reach := Relation.ReflTransGen D.arc

/-- The entry in row x and column y is the cost of going from y to x. -/
def entry (x y : V) : ℕ :=
  if D.Reach y x then 0 else if D.Reach x y ∧ ¬ G.Adj x y then 2 else 1

private theorem entry_pos {x y : V} (h : ¬D.Reach y x) : 1 ≤ D.entry x y := by
  rw [entry,if_neg h]
  split <;> decide

theorem triangle (x y z : V) : D.entry x z ≤ D.entry x y + D.entry y z := by
  by_cases hzx : D.Reach z x
  · rw [entry,if_pos hzx]
    exact Nat.zero_le _
  rw [entry,if_neg hzx]
  split
  · next h =>
      have hne : x ≠ z := by rintro rfl; exact hzx .refl
      by_cases hyx : D.Reach y x
      · have hzy : ¬D.Reach z y := fun hz => hzx (hz.trans hyx)
        have hny : ¬G.Adj y z := fun e => h.2 (D.clique e hyx h.1 .refl hne)
        have he : D.entry y z = 2 := by simp [entry,hzy,hyx.trans h.1,hny]
        omega
      by_cases hzy : D.Reach z y
      · have hny : ¬G.Adj x y := fun e => h.2 (D.clique e .refl h.1 hzy hne)
        have he : D.entry x y = 2 := by simp [entry,hyx,h.1.trans hzy,hny]
        omega
      exact Nat.add_le_add (D.entry_pos hyx) (D.entry_pos hzy)
  by_cases hyx : D.Reach y x
  · have hzy : ¬D.Reach z y := fun hz => hzx (hz.trans hyx)
    exact (D.entry_pos hzy).trans (Nat.le_add_left _ _)
  exact (D.entry_pos hyx).trans (Nat.le_add_right _ _)

theorem pair_sum (x y : V) (hne : x ≠ y) :
    D.entry x y + D.entry y x = if G.Adj x y then 1 else 2 := by
  have hs : G.Adj y x ↔ G.Adj x y := ⟨fun h => h.symm,fun h => h.symm⟩
  by_cases hxy : D.Reach x y
  · have hyx : ¬D.Reach y x := fun h => hne (D.antisymm hxy h)
    by_cases he : G.Adj x y <;> simp [entry,hxy,hyx,he]
  by_cases hyx : D.Reach y x
  · by_cases he : G.Adj x y <;> simp [entry,hxy,hyx,hs,he]
  have he : ¬G.Adj x y := fun h => (D.adj.mp h).elim
    (fun e => hxy (.single e)) (fun e => hyx (.single e))
  simp [entry,hxy,hyx,he]

def costs : Costs V where
  c := D.entry
  diag x := if_pos (show D.Reach x x from .refl)
  tri := D.triangle
  pair x y h := by rw [D.pair_sum x y h]; split <;> simp

theorem pair_iff (x y : V) (hne : x ≠ y) :
    D.costs.c x y + D.costs.c y x = 1 ↔ G.Adj x y := by
  change D.entry x y + D.entry y x = 1 ↔ _
  rw [D.pair_sum x y hne]
  split <;> simp_all

private theorem step_bound (x y : V) :
    D.costs.c y x + D.costs.c x y + (if G.Adj x y then 1 else 0) ≤ 2 := by
  by_cases h : x = y
  · subst y
    simp [D.costs.diag]
  rw [add_comm (D.costs.c y x)]
  change D.entry x y + D.entry y x + _ ≤ _
  rw [D.pair_sum x y h]
  split <;> decide

/-- The two directions together pay one per edge and at most two per
other step, even on a route with repeated vertices. -/
theorem reverse_bound (u z : V) (vs : List V) :
    D.costs.cost u z vs + D.costs.cost z u vs.reverse + edgeSteps G u z vs ≤
      2 * (vs.length+1) := by
  induction vs generalizing u with
  | nil => simpa only [Costs.cost,List.reverse_nil,edgeSteps,List.length_nil] using D.step_bound u z
  | cons v vs ih =>
    rw [List.reverse_cons,cost_snoc,Costs.cost,edgeSteps,List.length_cons]
    have := D.step_bound u v
    have := ih v
    omega

private theorem edgeSteps_chain {u z : V} {vs : List V}
    (h : List.IsChain G.Adj (u :: (vs ++ [z]))) :
    edgeSteps G u z vs = vs.length+1 := by
  induction vs generalizing u with
  | nil =>
    have he : G.Adj u z := (List.isChain_cons_cons.mp h).1
    simp [edgeSteps,he]
  | cons v vs ih =>
    obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp h
    rw [edgeSteps,if_pos he,ih ht,List.length_cons,add_comm 1]

variable [DecidableEq V] [Fintype V] [Nontrivial V]
include D

/-- A tour of length n containing b graph edges gives a representing
word with a positive number k of copies satisfying 2k + b ≤ 2n. -/
theorem word_bound (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ 2*k + edgeSteps G u u vs ≤ 2 * (vs.length+1) ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have h := D.reverse_bound u u vs
  obtain ⟨xs,hcover,hcost⟩ : ∃ xs : List V, (∀ v, v ∈ u :: xs) ∧
      2 * D.costs.cost u u xs + edgeSteps G u u vs ≤ 2 * (vs.length+1) := by
    by_cases hle : D.costs.cost u u vs ≤ D.costs.cost u u vs.reverse
    · exact ⟨vs,cover,by omega⟩
    exact ⟨vs.reverse,fun v => by simpa using cover v,by omega⟩
  obtain ⟨w,hw,ha⟩ := D.costs.tour_word u xs hcover
  refine ⟨_,w,D.costs.cost_pos u xs hcover,hcost,hw,fun x y hne => ?_⟩
  rw [← alternates_iff hne,ha x y hne,D.pair_iff x y hne]

/-- A cyclic ordering with b adjacent steps saves at least ⌈b/2⌉ copies. -/
theorem cyclic_bound (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ k + (edgeSteps G u u vs + 1)/2 ≤ Fintype.card V ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have hall : (u :: vs).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (cover v)
  have hn := List.toFinset_card_of_nodup unique
  rw [hall,Finset.card_univ,List.length_cons] at hn
  obtain ⟨k,w,hp,hk,hw⟩ := D.word_bound u vs cover
  exact ⟨k,w,hp,by omega,hw⟩

/-- A Hamilton cycle gives the half-order bound. -/
theorem hamiltonian_bound (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) (cycle : List.IsChain G.Adj (u :: (vs ++ [u]))) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have hall : (u :: vs).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (cover v)
  have hn := List.toFinset_card_of_nodup unique
  rw [hall,Finset.card_univ,List.length_cons] at hn
  obtain ⟨k,w,hp,hk,hw⟩ := D.cyclic_bound u vs unique cover
  rw [edgeSteps_chain cycle] at hk
  exact ⟨k,w,hp,by omega,hw⟩

end SemiTransitive
end
end OMA.S_wp_representation_c2

/- KitaevOpenCost -/
/-! An open list has no closing step. Leaving a neighbor of the
independent set across an edge costs one extra copy. -/

namespace OMA.S_wp_representation_c2.OpenList
open scoped Classical
noncomputable section

variable {V : Type}

def step (G : SimpleGraph V) (S : Finset V) (F : Costs V) (u v : V) : ℕ :=
  F.c v u + if u ∈ S ∧ G.Adj u v then 1 else 0

def cost (G : SimpleGraph V) (S : Finset V) (F : Costs V) (u : V) : List V → ℕ
  | [] => 0
  | v :: vs => step G S F u v + cost G S F v vs

def price (G : SimpleGraph V) (S : Finset V) (F : Costs V) : List V → ℕ
  | [] => 0
  | u :: vs => cost G S F u vs

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevOpenInsert -/
/-! Insertion in an open list. If no placement of a block meets the
budget, sum the mandatory increases over all slots, including both ends.
For a matched edge the two possible orientations are added together. -/

namespace OMA.S_wp_representation_c2.OpenList
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {F : Costs V}
  {a b : V} {xs : List V}

def countIn (S : Finset V) : List V → ℕ
  | [] => 0
  | v :: vs => (if v ∈ S then 1 else 0) + countIn S vs

private def incoming (G : SimpleGraph V) (S : Finset V) (F : Costs V) (p : Option V) (a : V) :=
  p.elim 0 fun v => step G S F v a

private def segment (G : SimpleGraph V) (S : Finset V) (F : Costs V) (p : Option V)
    (xs : List V) := p.elim (price G S F xs) fun v => cost G S F v xs

private theorem start_insert (p : Option V) (v : V) (vs : List V) :
    segment G S F p (v::vs) = incoming G S F p v + cost G S F v vs := by
  cases p <;> simp [segment,incoming,price,cost]

private def charge (G : SimpleGraph V) (S : Finset V) (F : Costs V) (a b : V) : List V → ℕ
  | [] => 0
  | v :: vs => step G S F b v + step G S F v a + charge G S F a b vs

private theorem all_slots (block : List V) (r k : ℕ)
    (inside : ∀ p ys, segment G S F p (block ++ ys) = incoming G S F p a + r + cost G S F b ys)
    (p : Option V)
    (bad : ∀ ys, ys.Perm (block ++ xs) →
      segment G S F p xs + k < segment G S F p ys) :
    (xs.length+1)*(k+1) + segment G S F p xs ≤
      incoming G S F p a + (xs.length+1)*r + charge G S F a b xs := by
  induction xs generalizing p with
  | nil =>
    have h := bad _ (List.Perm.refl _)
    rw [inside,cost] at h
    simp only [List.length_nil,zero_add,one_mul,charge]
    omega
  | cons v vs ih =>
    have ht := ih (some v) (by
      intro ys hys
      have h := bad (v::ys) ((hys.cons v).trans List.perm_middle.symm)
      rw [start_insert,start_insert] at h
      change cost G S F v vs + k < cost G S F v ys
      omega)
    have h := bad _ (List.Perm.refl _)
    rw [inside,cost,start_insert] at h
    change (vs.length+1)*(k+1) + cost G S F v vs ≤
      step G S F v a + (vs.length+1)*r + charge G S F a b vs at ht
    rw [start_insert,charge,List.length_cons,Nat.add_mul,Nat.add_mul (vs.length+1) 1 r]
    simp only [one_mul] at *
    omega

private theorem opposite (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (x y : V) :
    step G S F x y + step G S F y x ≤ 2 + (if x ∈ S then 1 else 0) := by
  by_cases eq : x = y
  · subst y
    simp [step,F.diag]
  by_cases adj : G.Adj x y
  · have h := (graph x y eq).mpr adj
    simp only [step,adj,adj.symm,and_true]
    split_ifs <;> omega
  have h := F.pair x y eq
  have rev : ¬G.Adj y x := fun he => adj he.symm
  simp only [step,adj,rev,and_false,ite_false]
  omega

private theorem single_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a : V) (xs : List V) :
    charge G S F a a xs ≤ 2 * xs.length + countIn S xs := by
  induction xs with
  | nil => simp [charge,countIn]
  | cons v vs ih =>
    have h := opposite (S:=S) graph v a
    rw [charge,List.length_cons,countIn]
    omega

private theorem pair_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (ha : a ∉ S) (hb : b ∉ S) (xs : List V) :
    charge G S F a b xs + charge G S F b a xs ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [charge]
  | cons v vs ih =>
    have h := opposite (S:=S) graph a v
    have g := opposite (S:=S) graph b v
    rw [if_neg ha] at h
    rw [if_neg hb] at g
    rw [charge,charge,List.length_cons]
    omega

/-- The incoming cost of a vertex across the old list. Differences of
these potentials telescope when the cuts run around an inserted tour. -/
def potential (G : SimpleGraph V) (S : Finset V) (F : Costs V) (a : V) : List V → ℕ
  | [] => 0
  | x :: xs => step G S F x a + potential G S F a xs

private theorem charge_le (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hb : b ∉ S) (a : V) (xs : List V) :
    charge G S F a b xs + potential G S F b xs ≤ 2*xs.length + potential G S F a xs := by
  induction xs with
  | nil => simp [potential,charge]
  | cons x xs ih =>
    have h := opposite (S:=S) graph b x
    rw [if_neg hb] at h
    rw [charge,potential,potential,List.length_cons]
    omega

private theorem inside_cost (G : SimpleGraph V) (S : Finset V) (F : Costs V)
    (a b : V) (vs : List V) (out : ∀ x ∈ a :: vs, x ∉ S) (ys : List V) :
    cost G S F a ((vs ++ [b]) ++ ys) = F.cost a b vs + cost G S F b ys := by
  induction vs generalizing a with
  | nil => simp [cost,step,out a List.mem_cons_self,Costs.cost]
  | cons v vs ih =>
    have h := ih v (fun x hx => out x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append,cost,step,if_neg (show ¬(a ∈ S ∧ G.Adj a v) from
      fun e => out a List.mem_cons_self e.1),add_zero,h,Costs.cost,add_assoc]

theorem slot_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a b : V) (vs : List V) (out : ∀ x ∈ (a :: vs) ++ [b], x ∉ S)
    (k : ℕ) (bad : ∀ ys, ys.Perm (((a :: vs) ++ [b]) ++ xs) →
      price G S F xs + k < price G S F ys) :
    (xs.length+1)*(k+1) + price G S F xs + potential G S F b xs ≤
      (xs.length+1)*F.cost a b vs + 2*xs.length + potential G S F a xs := by
  have inside (p : Option V) (ys : List V) :
      segment G S F p (((a :: vs) ++ [b]) ++ ys) =
        incoming G S F p a + F.cost a b vs + cost G S F b ys := by
    rw [List.cons_append,List.cons_append,start_insert,inside_cost G S F a b vs
      (fun x hx => out x (List.mem_append_left _ hx)),add_assoc]
  have h : (xs.length+1)*(k+1) + price G S F xs ≤
      0 + (xs.length+1)*F.cost a b vs + charge G S F a b xs :=
    all_slots (G:=G) (S:=S) (F:=F) (a:=a) (b:=b) (xs:=xs)
      ((a :: vs) ++ [b]) (F.cost a b vs) k inside none bad
  have := charge_le graph (out b (by simp)) a xs
  omega

theorem insert_vertex (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a : V) {r : ℕ} (hr : 1 ≤ r) (h : price G S F xs + 2 ≤ r + countIn S xs) :
    ∃ ys, List.Perm ys (a :: xs) ∧ price G S F ys + 2 ≤ r + countIn S xs + 1 := by
  by_contra! hn
  let k := r + countIn S xs - 1 - price G S F xs
  have ht := all_slots (G:=G) (S:=S) (F:=F) (a:=a) (b:=a) (xs:=xs) [a] 0 k
    (fun p ys => by simp only [List.cons_append,List.nil_append,start_insert,add_zero]) none (by
      intro ys hy
      have hh := hn ys hy
      change price G S F xs + k < price G S F ys
      unfold k
      omega)
  change (xs.length+1)*(k+1) + price G S F xs ≤ 0 + _ + _ at ht
  have hk : 1 ≤ k := by unfold k; omega
  have hs := single_bound (S:=S) graph a xs
  rcases hk.eq_or_lt with he|he
  · have he' : price G S F xs + 2 = r + countIn S xs := by unfold k at he; omega
    rw [← he] at ht
    omega
  have hlen : countIn S xs ≤ xs.length := by
    clear ht hn hs h hk he
    induction xs with
    | nil => simp [countIn]
    | cons v vs ih => rw [countIn,List.length_cons]; split <;> omega
  have := Nat.mul_le_mul_left (xs.length+1) (show 3 ≤ k+1 by omega)
  omega

theorem insert_matched (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (ha : a ∉ S) (hb : b ∉ S) (adj : G.Adj a b)
    {r : ℕ} (h : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys, List.Perm ys (a :: b :: xs) ∧ price G S F ys ≤ r+1 := by
  by_contra! hn
  let k := r + 1 - price G S F xs
  have bad (ys : List V) (hy : ys.Perm (a::b::xs)) : price G S F xs + k < price G S F ys := by
    have := hn ys hy
    unfold k
    omega
  have aux (x y : V) (perm : List.Perm (x::y::xs) (a::b::xs)) :
      (xs.length+1)*(k+1) + price G S F xs ≤
        0 + (xs.length+1)*step G S F x y + charge G S F x y xs := by
    exact all_slots (G:=G) (S:=S) (F:=F) (a:=x) (b:=y) (xs:=xs) [x,y] (step G S F x y) k
      (fun p ys => by simp only [List.cons_append,List.nil_append,start_insert,cost,add_assoc])
      none (fun ys hy => bad ys (hy.trans perm))
  have pair : step G S F a b + step G S F b a = 1 := by
    simp only [step,ha,hb,false_and,ite_false,add_zero]
    rw [add_comm]
    exact (graph _ _ adj.ne).mpr adj
  have eq := congrArg (fun t => (xs.length+1)*t) pair
  simp only [Nat.mul_add,mul_one] at eq
  have left := aux a b (List.Perm.refl _)
  have right := aux b a (List.Perm.swap _ _ _)
  have both := pair_bound graph ha hb xs
  by_cases full : price G S F xs = r
  · have he : k = 1 := by unfold k; omega
    rw [he] at left right
    omega
  have := Nat.mul_le_mul_left (xs.length+1) (show 3 ≤ k+1 by unfold k; omega)
  omega

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevTriple -/
/-! # Joining three good odd tours

Choose one step per tour, controlling all three exchange costs at once.
The extremal case follows from the impossibility of covering a product
by three disjoint, nonempty sets of bad pairs in the three projections.
-/

namespace OMA.S_wp_representation_c2
open Finset
open scoped Classical
noncomputable section

section Selection
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]

private theorem high_pair (p : I → J → ℤ) {m : ℤ} (hm : 0 < m)
    (h : 4 * Fintype.card I * Fintype.card J * m ≤ 3 * m * ∑ i, ∑ j, p i j) :
    ∃ i j, 1 < p i j := by
  by_contra! low
  have he : (∑ i, ∑ j, p i j) ≤ (Fintype.card I : ℤ) * Fintype.card J := by
    simpa using sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
      (fun j _ => low i j))
  have hpos : 0 < (Fintype.card I : ℤ) * Fintype.card J * m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)) hm
  linarith only [hpos, h, mul_le_mul_of_nonneg_left he hm.le]

/-- If all exchange costs are at least one and each of the three mean
costs is at most 4/3, a single triple attains one in every pair. -/
theorem triple_selection (p : I → J → ℤ) (q : J → K → ℤ) (r : I → K → ℤ)
    (hp : ∀ i j, 1 ≤ p i j) (hq : ∀ j k, 1 ≤ q j k) (hr : ∀ i k, 1 ≤ r i k)
    (mp : 3 * (∑ i, ∑ j, p i j) ≤ 4 * (Fintype.card I : ℤ) * Fintype.card J)
    (mq : 3 * (∑ j, ∑ k, q j k) ≤ 4 * (Fintype.card J : ℤ) * Fintype.card K)
    (mr : 3 * (∑ i, ∑ k, r i k) ≤ 4 * (Fintype.card I : ℤ) * Fintype.card K) :
    ∃ i j k, p i j = 1 ∧ q j k = 1 ∧ r i k = 1 := by
  by_contra fail
  let c (x : I × J × K) := p x.1 x.2.1 + q x.2.1 x.2.2 + r x.1 x.2.2
  have hl (x : I × J × K) (_ : x ∈ univ) : 4 ≤ c x := by
    obtain ⟨i,j,k⟩ := x
    have hn : ¬(p i j = 1 ∧ q j k = 1 ∧ r i k = 1) := fun h => fail ⟨i,j,k,h⟩
    change 4 ≤ p i j + q j k + r i k
    specialize hp i j
    specialize hq j k
    specialize hr i k
    omega
  have pi : (0:ℤ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have pj : (0:ℤ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have pk : (0:ℤ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have up := mul_le_mul_of_nonneg_left mp pk.le
  have uq := mul_le_mul_of_nonneg_left mq pi.le
  have ur := mul_le_mul_of_nonneg_left mr pj.le
  have equality : (∑ _x : I × J × K, (4:ℤ)) = ∑ x, c x := by
    refine le_antisymm (sum_le_sum hl) ?_
    simp only [Fintype.sum_prod_type, c, sum_add_distrib, sum_const, card_univ,
      Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, ← mul_sum]
    linarith only [up,uq,ur]
  have total (i j k) : p i j + q j k + r i k = 4 :=
    ((sum_eq_sum_iff_of_le hl).mp equality (i,j,k) (mem_univ _)).symm
  simp only [Fintype.sum_prod_type, c, sum_add_distrib, sum_const, card_univ,
    Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, ← mul_sum] at equality
  obtain ⟨i,j,hij⟩ := high_pair p pk (by linarith only [equality,uq,ur])
  obtain ⟨j',k,hjk⟩ := high_pair q pi (by linarith only [equality,up,ur])
  obtain ⟨i',k',hik⟩ := high_pair r pj (by linarith only [equality,up,uq])
  -- Each witness excludes a bad pair sharing either of its two entries.
  have ht := total i' j k
  linarith only [ht, total i' j k', total i j k, total i' j' k,
    hij, hjk, hik, hq j k', hr i k, hp i' j']
end Selection

/-- A rooted nonempty list. Costs are evaluated by the existing tour walk. -/
structure Tour (V : Type) where
  root : V
  tail : List V

namespace Tour
variable {V : Type}

def nodes (T : Tour V) := T.root :: T.tail

def price (T : Tour V) (D : Costs V) := D.cost T.root T.root T.tail

/-- Oriented as in the list. The cost of (a,b) is D.c b a. -/
private def links (u z : V) : List V → List (V × V)
  | [] => [(u,z)]
  | v :: vs => (u,v) :: links v z vs

private theorem links_length (u z : V) (vs : List V) :
    (links u z vs).length = vs.length + 1 := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp [links,ih]

private abbrev Steps (T : Tour V) := Fin (links T.root T.root T.tail).length

private instance (T : Tour V) : Nonempty T.Steps :=
  ⟨⟨0,by rw [links_length]; omega⟩⟩

private def step (T : Tour V) (i : T.Steps) :=
  (links T.root T.root T.tail).get i

private theorem size (T : Tour V) : Fintype.card T.Steps = T.nodes.length := by
  unfold Steps
  rw [Fintype.card_fin, links_length, nodes, List.length_cons]

private theorem sum_get {α : Type} (l : List α) (f : α → ℤ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f)

private theorem balance (u z : V) (vs : List V) (f : V → ℤ) :
    ((links u z vs).map (fun e => f e.1)).sum + f z =
      ((links u z vs).map (fun e => f e.2)).sum + f u := by
  induction vs generalizing u with
  | nil => simp [links, add_comm]
  | cons v vs ih =>
    simp only [links, List.map_cons, List.sum_cons]
    linarith [ih v]

private theorem step_sum (T : Tour V) (f : V → ℤ) :
    ∑ i, f (T.step i).1 = ∑ i, f (T.step i).2 := by
  unfold step
  rw [sum_get _ (fun e : V × V => f e.1), sum_get _ (fun e : V × V => f e.2)]
  exact add_right_cancel (balance _ _ _ _)

variable (D : Costs V)

private theorem cost_sum (u z : V) (vs : List V) :
    ((links u z vs).map (fun e => (D.c e.2 e.1 : ℤ))).sum = D.cost u z vs := by
  induction vs generalizing u with
  | nil => simp [links, Costs.cost]
  | cons v vs ih => simp [links, Costs.cost, ih]

private theorem prices (T : Tour V) :
    ∑ i, (D.c (T.step i).2 (T.step i).1 : ℤ) = T.price D := by
  unfold step
  rw [sum_get _ (fun e : V × V => (D.c e.2 e.1 : ℤ))]
  exact cost_sum D _ _ _

private def delta (S T : Tour V) (i : S.Steps) (j : T.Steps) : ℤ :=
  (D.c (T.step j).2 (S.step i).1 : ℤ) + D.c (S.step i).2 (T.step j).1 -
    D.c (S.step i).2 (S.step i).1 - D.c (T.step j).2 (T.step j).1

private theorem exchange_sum (S T : Tour V) :
    (∑ i, ∑ j, delta D S T i j) ≤
      2 * (S.nodes.length : ℤ) * T.nodes.length -
      (T.nodes.length : ℤ) * S.price D - (S.nodes.length : ℤ) * T.price D := by
  have he : (∑ i, ∑ j, (D.c (T.step j).2 (S.step i).1 : ℤ)) +
      (∑ i, ∑ j, (D.c (S.step i).2 (T.step j).1 : ℤ)) ≤
      2 * (S.nodes.length : ℤ) * T.nodes.length := by
    have h₁ (i : S.Steps) := T.step_sum (fun x => (D.c x (S.step i).1 : ℤ))
    have h₂ (j : T.Steps) := S.step_sum (fun x => (D.c x (T.step j).1 : ℤ))
    rw [sum_comm (f := fun i j => (D.c (S.step i).2 (T.step j).1 : ℤ))]
    simp_rw [← h₁, ← h₂]
    rw [sum_comm (f := fun j i => (D.c (S.step i).1 (T.step j).1 : ℤ)),
      ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    refine le_trans (b := ∑ _i : S.Steps, ∑ _j : T.Steps, (2:ℤ)) ?_ ?_
    · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : (T.step j).1 = (S.step i).1
      · simp [h,D.diag]
      have hh := D.pair _ _ h
      omega
    simp only [sum_const, card_univ, size, nsmul_eq_mul]
    exact le_of_eq (by ring)
  simp only [delta, sum_sub_distrib, sum_add_distrib, prices, sum_const, card_univ, size,
    nsmul_eq_mul, ← mul_sum]
  linarith

private theorem price_append (x y z : V) (xs ys : List V) :
    D.cost x z (xs ++ y :: ys) = D.cost x y xs + D.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih => simp only [List.cons_append, Costs.cost, ih, add_assoc]

private theorem cut_path (u z : V) (xs ys : List V) {a b : V}
    (h : (a,b) ∈ links u z xs) :
    ∃ w : List V, (a :: b :: w).Perm ((u :: xs) ++ (z :: ys)) ∧
      D.c b a + D.cost b a w = D.cost u z xs + D.cost z u ys := by
  induction xs generalizing u ys with
  | nil =>
    simp only [links, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨ys,List.Perm.refl _,rfl⟩
  | cons v xs ih =>
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      refine ⟨xs ++ z :: ys,List.Perm.refl _,?_⟩
      rw [price_append, Costs.cost, add_assoc]
    obtain ⟨w,hw,he⟩ := ih v (ys ++ [u]) tail
    refine ⟨w,hw.trans ?_,?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    rw [price_append, Costs.cost] at he
    rw [Costs.cost]
    omega

private theorem cut (T : Tour V) (ht : 2 ≤ T.nodes.length) (i : T.Steps) :
    ∃ w : List V, ((T.step i).1 :: (T.step i).2 :: w).Perm T.nodes ∧
      D.c (T.step i).2 (T.step i).1 +
        D.cost (T.step i).2 (T.step i).1 w = T.price D := by
  have h : T.step i ∈ links T.root T.root T.tail := List.get_mem _ _
  generalize T.step i = e at h ⊢
  obtain ⟨a,b⟩ := e
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [nodes] at ht
  | cons v vs =>
    change (a,b) ∈ (u,v) :: links v u vs at h
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      exact ⟨vs,List.Perm.refl _,rfl⟩
    obtain ⟨w,hw,he⟩ := cut_path D v u vs [] tail
    refine ⟨w,hw.trans List.perm_append_comm,?_⟩
    simp only [price, Costs.cost] at he ⊢
    omega

private theorem splice_pair (S T : Tour V) (hs : 2 ≤ S.nodes.length)
    (ht : 2 ≤ T.nodes.length) (i : S.Steps) (j : T.Steps) :
    ∃ U : Tour V, U.nodes.Perm (S.nodes ++ T.nodes) ∧
      (U.price D : ℤ) = S.price D + (T.price D : ℤ) + delta D S T i j := by
  obtain ⟨xs,px,hx⟩ := cut D S hs i
  obtain ⟨ys,py,hy⟩ := cut D T ht j
  refine ⟨⟨(S.step i).1, (T.step j).2 :: (ys ++ (T.step j).1 :: (S.step i).2 :: xs)⟩,
    List.Perm.trans ?_ (px.append py),?_⟩
  · apply List.perm_iff_count.mpr
    intro x
    simp only [nodes, List.count_append, List.count_cons]
    omega
  simp only [price, Costs.cost, price_append, delta] at hx hy ⊢
  omega

private theorem splice_three (S T U : Tour V)
    (hs : 2 ≤ S.nodes.length) (ht : 2 ≤ T.nodes.length) (hu : 2 ≤ U.nodes.length)
    (i : S.Steps) (j : T.Steps) (k : U.Steps)
    (hst : delta D S T i j = 1) (htu : delta D T U j k = 1) (hsu : delta D S U i k = 1) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧
      W.price D ≤ S.price D + T.price D + U.price D + 1 := by
  obtain ⟨xs,px,hx⟩ := cut D S hs i
  obtain ⟨ys,py,hy⟩ := cut D T ht j
  obtain ⟨zs,pz,hz⟩ := cut D U hu k
  let P : Tour V := ⟨(S.step i).1, (T.step j).2 :: (ys ++ (T.step j).1 ::
    (U.step k).2 :: (zs ++ (U.step k).1 :: (S.step i).2 :: xs))⟩
  let Q : Tour V := ⟨(S.step i).1, (U.step k).2 :: (zs ++ (U.step k).1 ::
    (T.step j).2 :: (ys ++ (T.step j).1 :: (S.step i).2 :: xs))⟩
  have he : P.price D + Q.price D = 2 * (S.price D + T.price D + U.price D) + 3 := by
    simp only [P, Q, price, Costs.cost, price_append, delta] at hx hy hz hst htu hsu ⊢
    omega
  have bound : P.price D ≤ S.price D + T.price D + U.price D + 1 ∨
      Q.price D ≤ S.price D + T.price D + U.price D + 1 := by omega
  rcases bound with hb|hb
  · refine ⟨P, List.Perm.trans ?_ ((px.append py).append pz), hb⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [P, nodes, List.count_append, List.count_cons]
    omega
  · refine ⟨Q, List.Perm.trans ?_ ((px.append py).append pz), hb⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [Q, nodes, List.count_append, List.count_cons]
    omega

private theorem direct (u z : V) (vs : List V) : D.c z u ≤ D.cost u z vs := by
  induction vs generalizing u with
  | nil => exact le_rfl
  | cons v vs ih =>
    rw [Costs.cost]
    have ht := D.tri z v u
    specialize ih v
    omega

theorem price_pos (T : Tour V) (ht : 2 ≤ T.nodes.length) (hn : T.nodes.Nodup) :
    0 < T.price D := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [nodes] at ht
  | cons v vs =>
    have hne : u ≠ v := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hp := D.pair u v hne
    change 0 < D.c v u + D.cost v u vs
    have hl := direct D v u vs
    omega

/-- Two tours can be joined with a cost increase of at most one. -/
theorem pair_rule (S T : Tour V) (hs : 2 ≤ S.nodes.length)
    (ht : 2 ≤ T.nodes.length) (hn : T.nodes.Nodup) :
    ∃ U : Tour V, U.nodes.Perm (S.nodes ++ T.nodes) ∧ U.price D ≤ S.price D + T.price D + 1 := by
  have h : ∃ i j, delta D S T i j ≤ 1 := by
    by_contra! bad
    have low : (∑ _i : S.Steps, ∑ _j : T.Steps, (2 : ℤ)) ≤
        ∑ i, ∑ j, delta D S T i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by specialize bad i j; omega
    simp only [sum_const,card_univ,size,nsmul_eq_mul] at low
    have hp := price_pos D T ht hn
    have hp' : (0:ℤ) < S.nodes.length * (T.price D : ℤ) := by
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp)
    have hz : (0:ℤ) ≤ T.nodes.length * (S.price D : ℤ) := by positivity
    linarith only [hp',hz,low,exchange_sum D S T]
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨U,perm,he⟩ := splice_pair D S T hs ht i j
  exact ⟨U,perm,by omega⟩

/-- A good odd tour of order 2a+1. -/
structure Good (T : Tour V) (a : ℕ) : Prop where
  unique : T.nodes.Nodup
  size : T.nodes.length = 2 * a + 1
  positive : 0 < a
  cheap : T.price D ≤ a

variable {D} {S T U : Tour V} {a b c : ℕ}

private theorem Good.large (h : Good D S a) : 2 ≤ S.nodes.length := by
  have := h.size
  have := h.positive
  omega

private def Affordable (D : Costs V) (S T : Tour V) (a b : ℕ) :=
  ∃ P : Tour V, P.nodes.Perm (S.nodes ++ T.nodes) ∧ P.price D ≤ a + b

private theorem expensive (hs : Good D S a) (ht : Good D T b)
    (bad : ¬ Affordable D S T a b) :
    S.price D = a ∧ T.price D = b ∧ ∀ i j, 1 ≤ delta D S T i j := by
  obtain ⟨P,perm,hp⟩ := pair_rule D S T hs.large ht.large ht.unique
  have hgt : a + b < P.price D := lt_of_not_ge fun h => bad ⟨P,perm,h⟩
  have hc := hs.cheap
  have hc' := ht.cheap
  refine ⟨by omega, by omega, ?_⟩
  intro i j
  obtain ⟨Q,pq,hq⟩ := splice_pair D S T hs.large ht.large i j
  have : a + b < Q.price D := lt_of_not_ge fun h => bad ⟨Q,pq,h⟩
  omega

private theorem mean_bound (hs : Good D S a) (ht : Good D T b)
    (ps : S.price D = a) (pt : T.price D = b) :
    3 * (∑ i, ∑ j, delta D S T i j) ≤
      4 * (Fintype.card S.Steps : ℤ) * Fintype.card T.Steps := by
  have he := exchange_sum D S T
  rw [ps,pt,hs.size,ht.size] at he
  rw [size,size,hs.size,ht.size]
  push_cast at he ⊢
  have h₁ : 1 ≤ (a:ℤ) := by exact_mod_cast hs.positive
  have h₂ : 1 ≤ (b:ℤ) := by exact_mod_cast ht.positive
  nlinarith only [he,h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem finish (hs : Good D S a) (hu : Good D U c)
    (h : Affordable D S T a b) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ W.price D ≤ a+b+c+1 := by
  obtain ⟨P,perm,hp⟩ := h
  have hlen : 2 ≤ P.nodes.length := by
    rw [perm.length_eq, List.length_append]
    exact hs.large.trans (Nat.le_add_right _ _)
  obtain ⟨W,pw,hw⟩ := pair_rule D P U hlen hu.large hu.unique
  have hh := hu.cheap
  exact ⟨W,pw.trans (perm.append_right _),by omega⟩

/-- Joining three odd tours preserves the combined list up to permutation.
A strict saving in a pair pays for joining the third tour. Otherwise each
tour uses its whole allowance and the finite selection lemma applies. -/
theorem triple_rule (hs : Good D S a) (ht : Good D T b) (hu : Good D U c) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ W.price D ≤ a+b+c+1 := by
  by_cases hst : Affordable D S T a b
  · exact finish hs hu hst
  by_cases htu : Affordable D T U b c
  · obtain ⟨W,pw,hw⟩ := finish ht hs htu
    refine ⟨W,pw.trans ?_,by omega⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  by_cases hsu : Affordable D S U a c
  · obtain ⟨W,pw,hw⟩ := finish hs ht hsu
    refine ⟨W,pw.trans ?_,by omega⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  obtain ⟨ps,pt,h₁⟩ := expensive hs ht hst
  obtain ⟨_,pu,h₂⟩ := expensive ht hu htu
  obtain ⟨_,_,h₃⟩ := expensive hs hu hsu
  obtain ⟨i,j,k,hij,hjk,hik⟩ := triple_selection _ _ _ h₁ h₂ h₃
    (mean_bound hs ht ps pt) (mean_bound ht hu pt pu) (mean_bound hs hu ps pu)
  obtain ⟨W,pw,hw⟩ := splice_three D S T U hs.large ht.large hu.large i j k hij hjk hik
  exact ⟨W,pw,by omega⟩

/-- Three disjoint good odd tours combine into one good odd tour. -/
theorem triple_good (hs : Good D S a) (ht : Good D T b) (hu : Good D U c)
    (disjoint : (S.nodes ++ T.nodes ++ U.nodes).Nodup) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ Good D W (a+b+c+1) := by
  obtain ⟨W,pw,hw⟩ := triple_rule hs ht hu
  refine ⟨W,pw,pw.nodup_iff.mpr disjoint,?_,by omega,hw⟩
  rw [pw.length_eq,List.length_append,List.length_append,hs.size,ht.size,hu.size]
  omega

end Tour
end
end OMA.S_wp_representation_c2

/- KitaevEvenInsert -/
/-!
# Inserting an arbitrary even tour into an open list

A weighted average over cuts selects a block with a favorable sum of
cross costs. Then the average over slots applies to that one block.
-/

namespace OMA.S_wp_representation_c2.OpenList
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {F : Costs V} {S : Finset V}

private theorem concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem turn_list (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂:=[x])

/-- If the sum of the weighted steps covers the target, one step pays
for the target and the change in potential. The return segment records
the complementary path at the chosen cut. -/
private theorem search (F : Costs V) (q : V → ℕ) (L t : ℕ) (u z : V) (vs ws : List V)
    (h : (vs.length+1)*t + q z ≤ L * F.cost u z vs + q u) :
    ∃ a b ys, ((a :: ys) ++ [b]).Perm (u :: (vs ++ z :: ws)) ∧
      F.cost a b ys + F.c a b = F.cost u z vs + F.cost z u ws ∧
      t + q a ≤ L * F.c a b + q b := by
  induction vs generalizing u ws with
  | nil =>
    simp only [List.length_nil,zero_add,one_mul,Costs.cost] at h
    exact ⟨z,u,ws,turn_list u (z :: ws),Nat.add_comm _ _,h⟩
  | cons v vs ih =>
    rw [Costs.cost,List.length_cons,Nat.add_mul,one_mul,Nat.mul_add] at h
    by_cases e : t + q v ≤ L * F.c v u + q u
    · refine ⟨v,u,vs ++ z :: ws,turn_list u _,?_,e⟩
      rw [concat,Costs.cost]
      omega
    obtain ⟨a,b,ys,perm,eq,ineq⟩ := ih v (ws ++ [u]) (by omega)
    rw [concat F z u v ws [],Costs.cost] at eq
    refine ⟨a,b,ys,perm.trans ?_,?_,ineq⟩
    · simpa only [List.cons_append,List.append_assoc] using turn_list u (v :: (vs ++ z :: ws))
    rw [Costs.cost]
    omega

theorem weighted_cut (F : Costs V) (T : Tour V) (q : V → ℕ) (L t : ℕ)
    (large : 2 ≤ T.nodes.length) (h : T.nodes.length*t ≤ L*T.price F) :
    ∃ a b ys, ((a :: ys) ++ [b]).Perm T.nodes ∧
      F.cost a b ys + F.c a b = T.price F ∧ t + q a ≤ L * F.c a b + q b := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [Tour.nodes] at large
  | cons v vs =>
    change (vs.length+1+1)*t ≤ L*(F.c v u + F.cost v u vs) at h
    rw [Nat.add_mul,one_mul,Nat.mul_add] at h
    by_cases e : t + q v ≤ L * F.c v u + q u
    · exact ⟨v,u,vs,turn_list u _,Nat.add_comm _ _,e⟩
    obtain ⟨a,b,ys,perm,eq,ineq⟩ := search F q L t v u vs [] (by omega)
    rw [Costs.cost] at eq
    exact ⟨a,b,ys,perm.trans (turn_list u (v :: vs)),eq.trans (Nat.add_comm _ _),ineq⟩

theorem insert_even (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (T : Tour V) (out : ∀ v ∈ T.nodes, v ∉ S) {m : ℕ} (len : T.nodes.length = 2*m)
    (cheap : T.price F ≤ m) (xs : List V) {r : ℕ}
    (bound : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys, ys.Perm (T.nodes ++ xs) ∧ price G S F ys ≤ r+m := by
  let L := xs.length+1
  let q (v : V) := 2*potential G S F v xs
  let t := if T.price F = m then L else 0
  have large : 2 ≤ T.nodes.length := by
    simp only [Tour.nodes,List.length_cons] at len ⊢
    omega
  have h : T.nodes.length*t ≤ (2*L)*T.price F := by
    unfold t
    split
    · next he => rw [len,he]; exact le_of_eq (by ring)
    simp
  obtain ⟨a,b,vs,perm,eq,paid⟩ := weighted_cut F T q (2*L) t large h
  by_contra! bad
  let k := r+m-price G S F xs
  have all := slot_bound (xs:=xs) graph a b vs (fun x hx => out x (perm.mem_iff.mp hx)) k
    (fun ys hy => by
      have := bad ys (hy.trans (perm.append_right xs))
      unfold k
      omega)
  have e₁ := congrArg (fun n => L*n) eq
  have e₂ := congrArg (fun n => L*n) (show k + price G S F xs = r+m by unfold k; omega)
  simp only [Nat.mul_add] at e₁ e₂
  have slack : L*price G S F xs + (r-price G S F xs) ≤ L*r := by
    have z := Nat.mul_le_mul_left xs.length bound
    unfold L
    rw [Nat.add_mul,Nat.add_mul xs.length 1 r,one_mul,one_mul]
    omega
  have slack' : L*T.price F + (m-T.price F) ≤ L*m := by
    have z := Nat.mul_le_mul_left xs.length cheap
    unfold L
    rw [Nat.add_mul,Nat.add_mul xs.length 1 m,one_mul,one_mul]
    omega
  have save : 2*(L*T.price F) + L ≤ 2*(L*m) + t := by
    unfold t
    split
    · next he => rw [he]
    next he =>
      have hh := Nat.mul_le_mul_left L (show T.price F + 1 ≤ m by omega)
      rw [Nat.mul_add,mul_one] at hh
      omega
  change L*(k+1) + _ + _ ≤ L*_ + _ + _ at all
  rw [Nat.mul_add,mul_one] at all
  unfold q at paid
  rw [Nat.mul_assoc] at paid
  have : L = xs.length+1 := rfl
  omega

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevOrientation -/
/-! The orientation needed by the count-vector argument, from a representing word.
This is the forward direction of Halldórsson–Kitaev–Pyatkin, Theorem 3.
Prefix counts avoid choosing a first-occurrence order. -/

namespace OMA.S_wp_representation_c2

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w : List V}

private def Ahead (w : List V) (x y : V) : Prop :=
  ∀ p q, w = p ++ q → p.count y ≤ p.count x

private theorem comparable {x y : V} (ha : Alternates x y w) :
    Ahead w x y ∨ Ahead w y x := by
  by_contra! hn
  unfold Ahead at hn
  push Not at hn
  obtain ⟨⟨p,q,hp,hx⟩,r,s,hr,hy⟩ := hn
  rcases List.append_eq_append_iff.mp (hp.symm.trans hr) with ⟨l,rfl,_⟩ | ⟨l,rfl,_⟩
  · have := ha p l s hr
    simp only [List.count_append] at hy
    omega
  · have := ha r l q hp
    simp only [List.count_append] at hx
    omega

namespace Represents
variable (hw : Represents G w)
include hw

omit hw in
private theorem reach {x y : V}
    (h : Relation.ReflTransGen (fun a b => G.Adj a b ∧ Ahead w a b) x y) :
    Ahead w x y := by
  induction h with
  | refl => exact fun _ _ _ => le_rfl
  | tail _ hz ih => exact fun p q he => (hz.2 p q he).trans (ih p q he)

private theorem edge {x y : V} (h : G.Adj x y) : Alternates x y w :=
  (alternates_iff h.ne).mpr ((hw.edges x y h.ne).mpr h)

def orientation : SemiTransitive G where
  arc x y := G.Adj x y ∧ Ahead w x y
  adj := by
    intro x y
    constructor
    · intro h
      exact (comparable (hw.edge h)).imp (fun a => ⟨h,a⟩) (fun a => ⟨h.symm,a⟩)
    · exact fun h => h.elim (fun a => a.1) (fun a => a.1.symm)
  antisymm := by
    intro x y hxy hyx
    by_contra hne
    obtain ⟨p,q,hp⟩ := List.append_of_mem (hw.covers x)
    have h₁ := reach hxy p _ hp
    have h₂ := reach hyx (p ++ [x]) q (by simp [hp])
    simp only [List.count_append,List.count_cons_self,List.count_cons_of_ne hne,
      List.count_nil] at h₂
    omega
  clique := by
    intro x u v y h hxu huv hvy hne
    have bound (p q : List V) (hp : w = p ++ q) :
        p.count v ≤ p.count u ∧ p.count u ≤ p.count v + 1 := by
      have a := reach hxu p q hp
      have b := reach hvy p q hp
      have c := hw.edge h [] p q hp
      exact ⟨reach huv p q hp, by omega⟩
    apply (hw.edges u v hne).mp
    apply (alternates_iff hne).mp
    intro p q r he
    have a := bound p (q ++ r) (by rw [he,List.append_assoc])
    have b := bound (p ++ q) r he
    simp only [List.count_append] at b
    omega

variable [Fintype V] [Nontrivial V]

theorem tour (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k + (edgeSteps G u u vs + 1)/2 ≤ Fintype.card V ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨k,out,hp,hb,hm,ha⟩ := hw.orientation.cyclic_bound u vs unique cover
  exact ⟨k,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),ha⟩

theorem hamiltonian (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) (cycle : List.IsChain G.Adj (u :: (vs ++ [u]))) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨k,out,hp,hb,hm,ha⟩ := hw.orientation.hamiltonian_bound u vs unique cover cycle
  exact ⟨k,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),ha⟩

end Represents
end OMA.S_wp_representation_c2

/- KitaevMatching -/
/-! Inserting matched edges into a tour of even length.
For each step, compare both orders of the two new vertices. The cost
terms at the step endpoints telescope along the tour. -/

namespace OMA.S_wp_representation_c2
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

namespace SemiTransitive
variable (D : SemiTransitive G) {a b : V}

private theorem expensive_step (hab : G.Adj a b) (u v : V) (s : ℕ)
    (first : D.costs.c v u + s + 2 ≤ D.costs.c a u + D.costs.c b a + D.costs.c v b)
    (second : D.costs.c v u + s + 2 ≤ D.costs.c b u + D.costs.c a b + D.costs.c v a) :
    2 * (D.costs.c v u + s) + (D.costs.c a v + D.costs.c b v) +
      (if G.Adj v a then 1 else 0) ≤ 1 + (D.costs.c a u + D.costs.c b u) := by
  have hp := (D.pair_iff a b hab.ne).mpr hab
  have ha := D.reverse_bound v a []
  have hb := D.reverse_bound v b []
  simp only [Costs.cost, List.reverse_nil, List.length_nil, edgeSteps] at ha hb
  omega

private def CanInsert (u z a b : V) (vs : List V) (s : ℕ) : Prop :=
  ∃ ys : List V, ys.length = vs.length + 2 ∧
    (∀ t, t ∈ ys ↔ t = a ∨ t = b ∨ t ∈ vs) ∧
    D.costs.cost u z ys ≤ D.costs.cost u z vs + s + 1

private theorem expensive_route (hab : G.Adj a b) (u z : V) (vs : List V) (s : ℕ)
    (bad : ¬ D.CanInsert u z a b vs s) :
    2 * (D.costs.cost u z vs + s) + (D.costs.c a z + D.costs.c b z) +
        (if ∃ x ∈ z :: vs, G.Adj x a then 1 else 0) ≤
      vs.length + 1 + (D.costs.c a u + D.costs.c b u) := by
  induction vs generalizing u with
  | nil =>
    have h := D.expensive_step hab u z s (by
      by_contra! h
      exact bad ⟨[a,b],rfl,by simp,by simp only [Costs.cost]; omega⟩) (by
      by_contra! h
      exact bad ⟨[b,a],rfl,by simp [or_comm],by simp only [Costs.cost]; omega⟩)
    simpa only [Costs.cost,List.length_nil,List.mem_singleton,exists_eq_left] using h
  | cons v vs ih =>
    have h := D.expensive_step hab u v s (by
      by_contra! h
      exact bad ⟨a :: b :: v :: vs,rfl,by simp,by simp only [Costs.cost]; omega⟩) (by
      by_contra! h
      exact bad ⟨b :: a :: v :: vs,rfl,by simp [or_left_comm],by simp only [Costs.cost]; omega⟩)
    have ht := ih v (by
      rintro ⟨ys,hlen,hmem,hcost⟩
      exact bad ⟨v :: ys,by simp [hlen],by simp only [List.mem_cons,hmem]; tauto,
        by simp only [Costs.cost]; omega⟩)
    have hi : (if ∃ x ∈ z :: v :: vs, G.Adj x a then 1 else 0 : ℕ) ≤
        (if G.Adj v a then 1 else 0) + (if ∃ x ∈ z :: vs, G.Adj x a then 1 else 0) := by
      split
      · next hlink =>
          obtain ⟨x,hx,hxa⟩ := hlink
          rcases List.mem_cons.mp hx with rfl|hx
          · rw [if_pos (show ∃ y ∈ x :: vs, G.Adj y a from ⟨_,by simp,hxa⟩)]
            omega
          rcases List.mem_cons.mp hx with rfl|hx
          · rw [if_pos hxa]; omega
          rw [if_pos (show ∃ x ∈ z :: vs, G.Adj x a from ⟨_,by simp [hx],hxa⟩)]
          omega
      · exact Nat.zero_le _
    rw [Costs.cost,List.length_cons]
    omega

/-- If a matched edge has a link to a balanced even tour, insert the edge
in one of its two orders so the larger tour is still balanced. -/
theorem insert_edge (hab : G.Adj a b) (u : V) (vs : List V) (r : ℕ)
    (hlen : vs.length + 1 = 2 * r) (hcost : D.costs.cost u u vs ≤ r)
    (link : ∃ x ∈ u :: vs, G.Adj x a) :
    ∃ ys : List V, ys.length + 1 = 2 * (r+1) ∧
      (∀ t, t ∈ ys ↔ t = a ∨ t = b ∨ t ∈ vs) ∧ D.costs.cost u u ys ≤ r + 1 := by
  have h : D.CanInsert u u a b vs (r - D.costs.cost u u vs) := by
    by_contra bad
    have hx := D.expensive_route hab u u vs _ bad
    rw [if_pos link] at hx
    omega
  obtain ⟨ys,hy,hm,hc⟩ := h
  exact ⟨ys,by omega,hm,by omega⟩

variable [DecidableEq V] [Fintype V]

def Closed (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S

private theorem extend_matching (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (A : Finset V) (hA : Closed G A)
    (u : V) (fuel : ℕ) (S : Finset V) (vs : List V) (r : ℕ)
    (hsize : Fintype.card V ≤ S.card + fuel)
    (sub : S ⊆ A) (seen : ∀ t, t ∈ S ↔ t ∈ u :: vs)
    (closed : ∀ t ∈ S, mate t ∈ S)
    (ncard : S.card = 2*r)
    (hlen : vs.length + 1 = 2*r) (hcost : D.costs.cost u u vs ≤ r) :
    ∃ T : Finset V, T ⊆ A ∧ u ∈ T ∧ Closed G T ∧
      ∃ ys : List V, (∀ v ∈ T, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ T.card / 2 := by
  induction fuel generalizing S vs r with
  | zero =>
    have heq : S = Finset.univ :=
      Finset.eq_univ_of_card S (Nat.le_antisymm (Finset.card_le_univ S) hsize)
    exact ⟨S,sub,(seen u).mpr (by simp),by simp [Closed,heq],vs,fun t => (seen t).mp,by omega⟩
  | succ fuel ih =>
    by_cases hall : Closed G S
    · exact ⟨S,sub,(seen u).mpr (by simp),hall,vs,fun t => (seen t).mp,by omega⟩
    unfold Closed at hall
    push Not at hall
    obtain ⟨x,hx,a,hadj,ha⟩ := hall
    have hb : mate a ∉ S := fun h => ha (inv a ▸ closed _ h)
    have hnew : a ∉ insert (mate a) S := by simp [ha,(edge a).ne]
    have hn : (insert a (insert (mate a) S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem hnew,Finset.card_insert_of_notMem hb]
    obtain ⟨ys,hy,hm,hc⟩ :=
      D.insert_edge (edge a) u vs r hlen hcost ⟨x,(seen x).mp hx,hadj⟩
    refine ih (insert a (insert (mate a) S)) ys (r+1) (by omega) ?_ ?_ ?_ (by omega) hy hc
    · have ha' := hA x (sub hx) a hadj
      exact Finset.insert_subset ha' (Finset.insert_subset (hA a ha' _ (edge a)) sub)
    · intro t
      simp only [Finset.mem_insert,List.mem_cons,hm,seen]
      tauto
    · intro t ht
      simp only [Finset.mem_insert] at ht ⊢
      rcases ht with rfl | rfl | ht
      · exact .inr (.inl rfl)
      · exact .inl (inv a)
      · exact .inr (.inr (closed t ht))

/-- Inside any union of components we can tour a smaller, nonempty union
using at most half its order, starting at the chosen vertex. -/
theorem component_tour (u : V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (A : Finset V) (hA : Closed G A) (hu : u ∈ A) :
    ∃ T : Finset V, T ⊆ A ∧ u ∈ T ∧ Closed G T ∧
      ∃ ys : List V, (∀ v ∈ T, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ T.card / 2 := by
  have h := (edge u).ne
  refine D.extend_matching mate inv edge A hA u (Fintype.card V) {u,mate u} [mate u] 1
    (by omega) (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (hA u hu _ (edge u)))) (by simp) ?_ (by simp [h]) rfl ?_
  · intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl
    · exact .inr rfl
    · exact .inl (inv u)
  · rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ h).mpr (edge u)]

/-- Connectedness is stated in cut form. The mate involution specifies
a perfect matching of graph edges. -/
theorem matching_tour (u : V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x))
    (cut : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → ∃ x ∈ s, ∃ a ∉ s, G.Adj x a) :
    ∃ ys : List V, (∀ v, v ∈ u :: ys) ∧ D.costs.cost u u ys ≤ Fintype.card V / 2 := by
  obtain ⟨T,_,hu,hT,ys,cover,hb⟩ :=
    D.component_tour u mate inv edge Finset.univ (by simp [Closed]) (Finset.mem_univ u)
  have hall : T = Finset.univ := by
    by_contra h
    obtain ⟨x,hx,a,ha,hxa⟩ := cut T ⟨u,hu⟩ h
    exact ha (hT x hx a hxa)
  subst T
  exact ⟨ys,fun t => cover t (Finset.mem_univ t),by simpa using hb⟩

end SemiTransitive

/-- The half-order bound for a connected graph with a perfect matching,
starting with any representing word. -/
theorem Represents.perfect_matching [DecidableEq V] [Fintype V] [Nontrivial V]
    {w : List V} (hw : Represents G w)
    (mate : V → V) (inv : Function.Involutive mate) (edge : ∀ x, G.Adj x (mate x))
    (cut : ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → ∃ x ∈ s, ∃ a ∉ s, G.Adj x a) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  let D := hw.orientation
  obtain ⟨ys,cover,hb⟩ := D.matching_tour u mate inv edge cut
  obtain ⟨out,hm,ha⟩ := D.costs.tour_word u ys cover
  have hp := D.costs.cost_pos u ys cover
  refine ⟨_,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ha x y hne,D.pair_iff x y hne]

end
end OMA.S_wp_representation_c2

/- KitaevComponents -/
/-! Pad a tour realization to a prescribed multiplicity and concatenate
the resulting words on disjoint unions of connected components. -/

namespace OMA.S_wp_representation_c2

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {w : List V} {S T : Finset V} {k : ℕ}

theorem alternates_filter (p : V → Bool) (hx : p x) (hy : p y) :
    Alternates x y (w.filter p) ↔ Alternates x y w := by
  constructor
  · intro h a b c he
    have := h (a.filter p) (b.filter p) (c.filter p) (by rw [he]; simp)
    simpa only [List.count_filter hx,List.count_filter hy] using this
  · intro h a b c he
    obtain ⟨ab',c',hw,hab,hc⟩ := List.filter_eq_append_iff.mp he
    obtain ⟨a',b',he',ha,hb⟩ := List.filter_eq_append_iff.mp hab
    rw [← hb,List.count_filter hx,List.count_filter hy]
    exact h a' b' c' (by rw [hw,he'])

structure OnSet (G : SimpleGraph V) (S : Finset V) (k : ℕ) (w : List V) : Prop where
  inside : ∀ x ∈ w, x ∈ S
  copies : ∀ x ∈ S, w.count x = k
  adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (Alternates x y w ↔ G.Adj x y)

theorem SemiTransitive.pad [Fintype V] (D : SemiTransitive G) (u : V) (vs : List V)
    (cover : ∀ v ∈ S, v ∈ u :: vs) (budget : D.costs.cost u u vs ≤ k) :
    ∃ w : List V, OnSet G S k w := by
  obtain ⟨a,ha,hv⟩ := D.costs.realize u u vs 0
  obtain ⟨b,hb⟩ := D.costs.walk (D.costs.legal_point u (0 + D.costs.cost u u vs))
    (D.costs.legal_point u k) (by intro x; unfold Costs.point; omega)
  have h := D.costs.join ha hb
  have visit : ∀ x ∈ S, D.costs.Visits (D.costs.point u 0) (a ++ b) x := by
    intro x hx
    obtain ⟨p,q,t,he,hp⟩ := hv x (cover x hx)
    exact ⟨p,q ++ b,t,by rw [he,List.append_assoc],hp⟩
  let keep := fun x => decide (x ∈ S)
  have ok : ∀ x ∈ S, keep x := fun _ hx => decide_eq_true hx
  refine ⟨(a ++ b).filter keep,fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_,?_⟩
  · intro x hx
    rw [List.count_filter (ok x hx)]
    simpa [Costs.after, Costs.point] using congrFun h.1 x
  · intro x hx y hy hne
    rw [alternates_filter keep (ok x hx) (ok y hy),← D.pair_iff x y hne]
    refine ⟨fun hxy => ?_,D.costs.edge_alternates h x y⟩
    have := D.costs.visits_force (visit x hx) (visit y hy) hxy
    have := D.costs.pair x y hne
    omega

namespace OnSet

variable {a b : List V}

private theorem project (ha : OnSet G S k a) (hb : OnSet G T k b) (hd : Disjoint S T) :
    (a ++ b).filter (fun x => decide (x ∈ S)) = a ∧
    (b ++ a).filter (fun x => decide (x ∈ S)) = a := by
  have h₁ : a.filter (fun x => decide (x ∈ S)) = a :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (ha.inside x hx)
  have h₂ : b.filter (fun x => decide (x ∈ S)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    exact fun hs => Finset.disjoint_left.mp hd hs (hb.inside x hx)
  simp only [List.filter_append, h₁, h₂, List.append_nil, List.nil_append, and_self]

theorem concat (ha : OnSet G S k a) (hb : OnSet G T k b)
    (hd : Disjoint S T) (hS : SemiTransitive.Closed G S) (hk : 2 ≤ k) :
    OnSet G (S ∪ T) k (a ++ b) := by
  have na : ∀ x ∈ T, a.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => Finset.disjoint_left.mp hd (ha.inside _ h) hx)
  have nb : ∀ x ∈ S, b.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => Finset.disjoint_left.mp hd hx (hb.inside _ h))
  constructor
  · intro x hx
    exact Finset.mem_union.mpr ((List.mem_append.mp hx).imp (ha.inside x) (hb.inside x))
  · intro x hx
    rw [List.count_append]
    rcases Finset.mem_union.mp hx with hs|ht
    · rw [ha.copies _ hs, nb _ hs, add_zero]
    · rw [hb.copies _ ht, na _ ht, zero_add]
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · rw [← alternates_filter (fun t => decide (t ∈ S)) (decide_eq_true hx) (decide_eq_true hy),
        (ha.project hb hd).1,ha.adj x hx y hy hne]
    · constructor
      · intro h
        have := (h [] a b rfl).1
        rw [ha.copies _ hx,na _ hy] at this
        omega
      · exact fun h => (Finset.disjoint_left.mp hd (hS x hx y h) hy).elim
    · constructor
      · intro h
        have := (h [] a b rfl).2
        rw [ha.copies _ hy,na _ hx] at this
        omega
      · exact fun h => (Finset.disjoint_left.mp hd (hS y hy x h.symm) hx).elim
    · rw [← alternates_filter (fun t => decide (t ∈ T)) (decide_eq_true hx) (decide_eq_true hy),
        (hb.project ha hd.symm).2,hb.adj x hx y hy hne]

end OnSet

open SemiTransitive

private theorem on_components [Fintype V] (D : SemiTransitive G) (mate : V → V)
    (inv : Function.Involutive mate) (edge : ∀ x, G.Adj x (mate x)) (hk : 2 ≤ k)
    (S : Finset V) (hS : Closed G S) (budget : S.card / 2 ≤ k) :
    ∃ a : List V, OnSet G S k a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨u,hu⟩ := hs
      obtain ⟨T,sub,ht,hT,ys,cover,hb⟩ := D.component_tour u mate inv edge S hS hu
      have hlt := Finset.sdiff_ssubset sub ⟨u,ht⟩
      have hc : Closed G (S \ T) := by
        intro x hx y hxy
        obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hS x hx y hxy, fun h => hx' (hT y h x hxy.symm)⟩
      obtain ⟨a,ha⟩ := D.pad u ys cover
        (show D.costs.cost u u ys ≤ k from by have := Finset.card_le_card sub; omega)
      obtain ⟨b,hb⟩ := ih _ hlt hc (by have := Finset.card_lt_card hlt; omega)
      have hd : Disjoint T (S \ T) :=
        Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
      exact ⟨a ++ b, by simpa only [Finset.union_sdiff_of_subset sub] using ha.concat hb hd hT hk⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨[],by constructor <;> simp⟩

/-- Every word-representable graph of order at least four with a
perfect matching has a word with exactly ⌊n/2⌋ copies per letter.
There is no connectedness requirement. -/
theorem Represents.matched [Fintype V] (hw : Represents G w)
    (hn : 4 ≤ Fintype.card V) (mate : V → V) (inv : Function.Involutive mate)
    (edge : ∀ x, G.Adj x (mate x)) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨out,ho⟩ := on_components hw.orientation mate inv edge
    (show 2 ≤ Fintype.card V / 2 by omega) Finset.univ (by simp [Closed]) (by simp)
  have hc := fun x => ho.copies x (Finset.mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ho.adj x (Finset.mem_univ x) y (Finset.mem_univ y) hne]

end OMA.S_wp_representation_c2

/- KitaevOddTours -/
/-!
# Combining a family of odd cycles and inserting the matching

Orient the cycles cheaply and reduce any nonempty family to one or two
good tours. For even order, pair the last two tours and insert the matched
edges. Closed sets with no further insertion can be handled separately.
-/

namespace OMA.S_wp_representation_c2
open Finset SemiTransitive
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

namespace Tour

/-- A simple graph cycle of length 2a+1, with a positive. -/
def OddCycle (G : SimpleGraph V) (T : Tour V) : Prop :=
  (∃ a : ℕ, 0 < a ∧ T.nodes.length = 2*a+1) ∧ T.nodes.Nodup ∧
    List.IsChain G.Adj (T.nodes ++ [T.root])

private theorem all_edges {u z : V} {xs : List V}
    (h : List.IsChain G.Adj (u :: (xs ++ [z]))) :
    edgeSteps G u z xs = xs.length + 1 := by
  induction xs generalizing u with
  | nil =>
    have ha : G.Adj u z := (List.isChain_cons_cons.mp h).1
    simp [edgeSteps, ha]
  | cons v xs ih =>
    obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp h
    rw [edgeSteps,if_pos ha,ih hb,List.length_cons,add_comm 1]

theorem OddCycle.orient (D : SemiTransitive G) {T : Tour V} (h : OddCycle G T) :
    ∃ S : Tour V, ∃ a, Good D.costs S a ∧ S.nodes.Perm T.nodes := by
  obtain ⟨⟨a,ha,hsize⟩,hn,hadj⟩ := h
  have he := D.reverse_bound T.root T.root T.tail
  rw [all_edges hadj] at he
  simp only [nodes,List.length_cons] at hsize
  by_cases hle : T.price D.costs ≤ a
  · exact ⟨T,a,⟨hn,hsize,ha,hle⟩,List.Perm.refl _⟩
  let S : Tour V := ⟨T.root,T.tail.reverse⟩
  have perm : S.nodes.Perm T.nodes := (List.reverse_perm T.tail).cons _
  refine ⟨S,a,⟨perm.nodup_iff.mpr hn, perm.length_eq.trans hsize,ha,?_⟩,perm⟩
  unfold price at hle
  change D.costs.cost T.root T.root T.tail.reverse ≤ a
  omega

/-- The two possible stopping states after repeated triple joins. -/
def Reduced (D : Costs V) (xs : List V) : Prop :=
  (∃ S : Tour V, ∃ a, Good D S a ∧ S.nodes.Perm xs) ∨
  (∃ S T : Tour V, ∃ a b, Good D S a ∧ Good D T b ∧ (S.nodes ++ T.nodes).Perm xs)

/-- A list of pairwise disjoint odd graph cycles reduces to one or two
good tours whose vertices are exactly the original list, up to order. -/
theorem reduce_cycles (D : SemiTransitive G) (ts : List (Tour V)) (hne : ts ≠ [])
    (cycles : ∀ T ∈ ts, OddCycle G T) (unique : (ts.flatMap nodes).Nodup) :
    Reduced D.costs (ts.flatMap nodes) := by
  induction ts with
  | nil => exact (hne rfl).elim
  | cons T ts ih =>
    obtain ⟨S,a,hs,hp⟩ := (cycles T (by simp)).orient D
    rw [List.flatMap_cons] at unique ⊢
    by_cases h : ts = []
    · subst ts
      exact .inl ⟨S,a,hs,by simpa using hp⟩
    rcases ih h (fun U hu => cycles U (List.mem_cons_of_mem _ hu))
        (List.nodup_append'.mp unique).2.1 with ⟨U,b,hu,hq⟩|⟨U,W,b,c,hu,hw,hq⟩
    · exact .inr ⟨S,U,a,b,hs,hu,hp.append hq⟩
    have p : (S.nodes ++ U.nodes ++ W.nodes).Perm (T.nodes ++ ts.flatMap nodes) := by
      rw [List.append_assoc]
      exact hp.append hq
    obtain ⟨Z,hz,hg⟩ := triple_good hs hu hw (p.nodup_iff.mpr unique)
    exact .inl ⟨Z,_,hg,hz.trans p⟩

end Tour

variable [DecidableEq V] {S R : Finset V} {mate : V → V}

/-- A matching is needed only on the vertices outside the cycles. -/
def MatchingOn (G : SimpleGraph V) (R : Finset V) (mate : V → V) : Prop :=
  ∀ x ∈ R, mate x ∈ R ∧ mate (mate x) = x ∧ G.Adj x (mate x)

private theorem MatchingOn.split (h : MatchingOn G R mate) {x : V} (hx : x ∈ R) :
    {x,mate x} ⊆ R ∧ ({x,mate x} : Finset V).card = 2 ∧
    MatchingOn G (R \ {x,mate x}) mate := by
  obtain ⟨hm,hi,ha⟩ := h x hx
  refine ⟨insert_subset hx (singleton_subset_iff.mpr hm), by simp [ha.ne], ?_⟩
  intro y hy
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hy
  obtain ⟨hm',hi',ha'⟩ := h y hr
  refine ⟨mem_sdiff.mpr ⟨hm',?_⟩,hi',ha'⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (hyx|hyx)
  · exact hn (.inr (hi'.symm.trans (congrArg mate hyx)))
  exact hn (.inl (hi'.symm.trans ((congrArg mate hyx).trans hi)))

theorem MatchingOn.even (h : MatchingOn G R mate) : Even R.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨sub,hc,rest⟩ := h.split hx
      obtain ⟨n,hn⟩ := ih _ (sdiff_ssubset sub ⟨x,mem_insert_self _ _⟩) rest
      have hl := card_le_card sub
      rw [card_sdiff_of_subset sub] at hn
      exact ⟨n+1,by omega⟩
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨0,rfl⟩

namespace SemiTransitive
variable (D : SemiTransitive G)

/-- A tour on exactly S, of even length, at cost at most half its size. -/
def Balanced (S : Finset V) : Prop :=
  ∃ (u : V) (vs : List V) (r : ℕ), (∀ x, x ∈ S ↔ x ∈ u :: vs) ∧
    S.card = 2*r ∧ vs.length + 1 = 2*r ∧ D.costs.cost u u vs ≤ r

private theorem edge_balance {a b : V} (ha : G.Adj a b) : D.Balanced {a,b} := by
  refine ⟨a,[b],1,by simp,by simp [ha.ne],rfl,?_⟩
  rw [Costs.cost, Costs.cost, add_comm, (D.pair_iff a b ha.ne).mpr ha]

variable {D}

private theorem Balanced.insert_pair {a b : V} (hs : D.Balanced S) (ha : G.Adj a b)
    (hd : Disjoint S {a,b}) (link : ∃ x ∈ S, G.Adj x a) : D.Balanced (S ∪ {a,b}) := by
  obtain ⟨u,vs,r,seen,hc,hlen,cost⟩ := hs
  obtain ⟨x,hx,hadj⟩ := link
  obtain ⟨ys,hy,hm,hb⟩ :=
    D.insert_edge ha u vs r hlen cost ⟨x,(seen x).mp hx,hadj⟩
  refine ⟨u,ys,r+1,?_,?_,hy,hb⟩
  · intro y
    simp only [mem_union,mem_insert,mem_singleton,seen,List.mem_cons,hm]
    tauto
  rw [card_union_of_disjoint hd,hc,show ({a,b} : Finset V).card = 2 by simp [ha.ne]]
  omega

private theorem balance_of_reduced {xs : List V} (h : Tour.Reduced D.costs xs)
    (hn : xs.Nodup) (he : Even xs.length) : D.Balanced xs.toFinset := by
  rcases h with ⟨S,a,hs,hperm⟩|⟨S,T,a,b,hs,ht,hperm⟩
  · have h := hperm.length_eq
    have := hs.size
    obtain ⟨n,hn⟩ := he
    omega
  have hS : 2 ≤ S.nodes.length := by rw [hs.size]; have := hs.positive; omega
  have hT : 2 ≤ T.nodes.length := by rw [ht.size]; have := ht.positive; omega
  obtain ⟨U,hu,hcost⟩ := Tour.pair_rule D.costs S T hS hT ht.unique
  have p := hu.trans hperm
  have len := hperm.length_eq
  rw [List.length_append, hs.size, ht.size] at len
  refine ⟨U.root,U.tail,a+b+1,?_,?_,?_,?_⟩
  · intro x
    rw [List.mem_toFinset]
    exact p.mem_iff.symm
  · rw [List.toFinset_card_of_nodup hn]
    omega
  · have hlen := p.length_eq
    rw [Tour.nodes,List.length_cons] at hlen
    omega
  change U.price D.costs ≤ a+b+1
  have := hs.cheap
  have := ht.cheap
  omega

variable [Fintype V] {k : ℕ}

private theorem Balanced.word (hs : D.Balanced S) (cost : S.card ≤ 2*k) :
    ∃ w, OnSet G S k w := by
  obtain ⟨u,vs,r,seen,hc,_,bound⟩ := hs
  exact D.pad u vs (fun x => (seen x).mp) (by omega)

/-- Insert pairs with a link to the tour until its vertices form a closed
set. Restart with any remaining matched edge and concatenate the words. -/
theorem Balanced.finish (hs : D.Balanced S) (matching : MatchingOn G R mate)
    (disjoint : Disjoint S R) (closed : Closed G (S ∪ R))
    (hk : 2 ≤ k) (budget : (S ∪ R).card ≤ 2*k) :
    ∃ w, OnSet G (S ∪ R) k w := by
  induction R using Finset.strongInductionOn generalizing S with
  | _ R ih =>
    by_cases ne : R.Nonempty
    · have choice : ∃ a ∈ R, ¬ Closed G S → ∃ x ∈ S, G.Adj x a := by
        by_cases hc : Closed G S
        · obtain ⟨a,ha⟩ := ne
          exact ⟨a,ha,fun h => (h hc).elim⟩
        unfold Closed at hc
        push Not at hc
        obtain ⟨x,hx,a,hxa,ha⟩ := hc
        exact ⟨a,(mem_union.mp (closed x (mem_union_left _ hx) a hxa)).resolve_left ha,
          fun _ => ⟨x,hx,hxa⟩⟩
      obtain ⟨a,ha,link⟩ := choice
      obtain ⟨sub,_,rest⟩ := matching.split ha
      have hb := (matching a ha).2.2
      have hlt := sdiff_ssubset sub ⟨a,mem_insert_self _ _⟩
      have hd : Disjoint {a,mate a} (R \ {a,mate a}) :=
        disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx
      by_cases hc : Closed G S
      · have hr : Closed G R := by
          intro x hx y hxy
          exact (mem_union.mp (closed x (mem_union_right _ hx) y hxy)).resolve_left
            (fun h => disjoint_left.mp disjoint (hc y h x hxy.symm) hx)
        have hsmall := (card_le_card (show R ⊆ S ∪ R from fun _ h => mem_union_right _ h)).trans budget
        have hsmall' := (card_le_card (show S ⊆ S ∪ R from fun _ h => mem_union_left _ h)).trans budget
        obtain ⟨v,hv⟩ := hs.word hsmall'
        have hw := ih _ hlt (D.edge_balance hb) rest hd
          (by rwa [union_sdiff_of_subset sub]) (by rwa [union_sdiff_of_subset sub])
        rw [union_sdiff_of_subset sub] at hw
        obtain ⟨w,hw⟩ := hw
        exact ⟨v ++ w,hv.concat hw disjoint hc hk⟩
      have hj := hs.insert_pair hb (disjoint.mono_right sub) (link hc)
      have he : S ∪ {a,mate a} ∪ (R \ {a,mate a}) = S ∪ R := by
        rw [union_assoc, union_sdiff_of_subset sub]
      have hd' : Disjoint (S ∪ {a,mate a}) (R \ {a,mate a}) :=
        disjoint_union_left.mpr ⟨disjoint.mono_right sdiff_subset,hd⟩
      have hw := ih _ hlt hj rest hd' (by rwa [he]) (by rwa [he])
      rwa [he] at hw
    rw [not_nonempty_iff_eq_empty.mp ne, union_empty] at budget ⊢
    exact hs.word budget

end SemiTransitive

/-- The even-order case for vertices partitioned into matching edges and
odd graph cycles. The graph may be disconnected. -/
theorem Represents.even_fractional [Fintype V] {w : List V} (hw : Represents G w)
    (hn : 4 ≤ Fintype.card V) (he : Even (Fintype.card V))
    (cycles : List (Tour V)) (odd : ∀ T ∈ cycles, T.OddCycle G)
    (unique : (cycles.flatMap Tour.nodes).Nodup)
    (matching : MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases empty : cycles = []
  · subst cycles
    simp only [List.flatMap_nil,List.toFinset_nil,sdiff_empty] at matching
    exact hw.matched hn mate (fun x => (matching x (mem_univ x)).2.1)
      (fun x => (matching x (mem_univ x)).2.2)
  let D := hw.orientation
  let S := (cycles.flatMap Tour.nodes).toFinset
  have even : Even (cycles.flatMap Tour.nodes).length := by
    have hh := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ,List.toFinset_card_of_nodup unique] at hh
    have le := card_le_univ S
    unfold S at le
    rw [List.toFinset_card_of_nodup unique] at le
    obtain ⟨m,hm⟩ := he
    obtain ⟨n,hsize⟩ := hh
    exact ⟨m-n,by omega⟩
  have hs : D.Balanced S :=
    balance_of_reduced (Tour.reduce_cycles D cycles empty odd unique) unique even
  have hd : Disjoint S (univ \ S) := disjoint_left.mpr fun _ h hx => (mem_sdiff.mp hx).2 h
  have eq := union_sdiff_of_subset (subset_univ S)
  have hall := hs.finish matching hd (by rw [eq]; simp [Closed])
    (show 2 ≤ Fintype.card V / 2 by omega)
    (by rw [eq,card_univ]; obtain ⟨a,ha⟩ := he; omega)
  rw [eq] at hall
  obtain ⟨out,ho⟩ := hall
  have hc := fun x => ho.copies x (mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,ho.adj x (mem_univ x) y (mem_univ y) hne]

end
end OMA.S_wp_representation_c2

/- KitaevObstruction -/
/-!
# The obstruction to inserting a matched pair into an odd tour

Indices carry a successor permutation. A step from x to y has cost D.c y x,
as in the list tour. The assertions below are local consequences of the
failure of cheap exchanges with the tour.
-/

namespace OMA.S_wp_representation_c2.Obstruction
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] {D : Costs V} {a : ℕ}

/-- Adjacency encoded by the permitted cost matrix. -/
def Link (D : Costs V) (x y : V) := D.c y x + D.c x y = 1

theorem Link.symm {x y : V} (h : Link D x y) : Link D y x := by
  rw [Link,add_comm]
  exact h

private theorem opposite (D : Costs V) (x y : V) : D.c y x + D.c x y ≤ 2 := by
  by_cases h : x = y
  · simp [h,D.diag]
  have := D.pair _ _ h
  omega

/-- A tour of length 2a+1 using its full allowance a. -/
structure Frame (D : Costs V) (I : Type) [Fintype I] (a : ℕ) where
  u : I → V
  next : Equiv.Perm I
  moves : ∀ i, next i ≠ i
  order : Fintype.card I = 2*a + 1
  price : ∑ i, D.c (u (next i)) (u i) = a

private theorem single_zero {f : I → ℕ} (small : ∀ i, f i ≤ 1)
    (total : (∑ i, f i) + 1 = Fintype.card I) : ∃! i, f i = 0 := by
  have hs : (∑ i, if f i = 0 then (1:ℕ) else 0) + (∑ i, f i) = Fintype.card I := by
    rw [← sum_add_distrib]
    have hh (i) : (if f i = 0 then (1:ℕ) else 0) + f i = 1 := by
      have := small i
      split <;> omega
    simp [hh]
  rw [sum_boole] at hs
  simp only [Nat.cast_id] at hs
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (univ.filter fun i => f i = 0).card = 1 by omega)
  have he (j) : f j = 0 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun i => f i = 0) ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i,(he i).mpr rfl,fun j hj => (he j).mp hj⟩

namespace Frame
variable (C : Frame D I a) {x y z t : V} {i : I}

/-- Slack of the triangle through the next position. -/
def b (i : I) (v : V) :=
  D.c (C.u (C.next i)) (C.u i) + D.c v (C.u (C.next i)) - D.c v (C.u i)

/-- Cost from v to w after changing the origin to the current position. -/
def h (i : I) (v w : V) := D.c v (C.u i) + D.c w v - D.c w (C.u i)

theorem b_eq (i : I) (v : V) :
    C.b i v + D.c v (C.u i) =
      D.c (C.u (C.next i)) (C.u i) + D.c v (C.u (C.next i)) := by
  unfold b
  apply Nat.sub_add_cancel
  rw [add_comm]
  exact D.tri _ _ _

theorem h_eq (i : I) (v w : V) :
    C.h i v w + D.c w (C.u i) = D.c v (C.u i) + D.c w v := by
  unfold h
  apply Nat.sub_add_cancel
  rw [add_comm]
  exact D.tri _ _ _

theorem sum_b (v : V) : ∑ i, C.b i v = a := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ => C.b_eq i v)
  rw [sum_add_distrib, sum_add_distrib, C.price,
    Equiv.sum_comp C.next (fun j => D.c v (C.u j))] at he
  exact Nat.add_right_cancel he

theorem change (i : I) (v w : V) :
    C.h (C.next i) v w + C.b i w = C.h i v w + C.b i v := by
  have := C.h_eq i v w
  have := C.h_eq (C.next i) v w
  have := C.b_eq i v
  have := C.b_eq i w
  omega

theorem opposite_h (i : I) (v w : V) :
    C.h i v w + C.h i w v = D.c w v + D.c v w := by
  have := C.h_eq i v w
  have := C.h_eq i w v
  omega

/-- Each exchange with the exterior step v → w costs at least one. -/
def Expensive (v w : V) : Prop :=
  ∀ i, D.c (C.u (C.next i)) (C.u i) + D.c w v + 1 ≤
    D.c w (C.u i) + D.c (C.u (C.next i)) v

structure Pair (v w : V) : Prop where
  edge : Link D v w
  forward : C.Expensive v w
  backward : C.Expensive w v

variable {C}

theorem Expensive.charge (e : C.Expensive x y) (i : I) :
    C.b i x + C.h i x y ≤ 1 ∧ (Link D (C.u (C.next i)) x → C.b i x + C.h i x y = 0) := by
  have := e i
  have := C.b_eq i x
  have := C.h_eq i x y
  have := opposite D (C.u (C.next i)) x
  unfold Link
  omega

namespace Pair

theorem flip (p : C.Pair x y) : C.Pair y x := ⟨p.edge.symm,p.backward,p.forward⟩

theorem sum_h (p : C.Pair x y) (i : I) : C.h i x y + C.h i y x = 1 :=
  (C.opposite_h i x y).trans p.edge

theorem flags (p : C.Pair x y) (i : I) : C.b i x + C.b i y ≤ 1 := by
  have := (p.forward.charge i).1
  have := (p.backward.charge i).1
  have := p.sum_h i
  omega

/-- Exactly one position is unused by the two endpoint sequences. -/
theorem unused (p : C.Pair x y) : ∃! i, C.b i x + C.b i y = 0 := by
  apply single_zero p.flags
  rw [sum_add_distrib, C.sum_b, C.sum_b, C.order]
  omega

theorem separated (p : C.Pair x y) (i : I) :
    C.b i x + C.b (C.next i) x ≤ 1 := by
  have := p.flags i
  have := C.change i x y
  have := (p.forward.charge (C.next i)).1
  have := (p.forward.charge i).1
  have := (p.backward.charge i).1
  have := p.sum_h i
  omega

/-- Each endpoint sequence has a unique consecutive pair of zeros. -/
theorem gap (p : C.Pair x y) : ∃! i, C.b i x + C.b (C.next i) x = 0 := by
  apply single_zero p.separated
  rw [sum_add_distrib, Equiv.sum_comp C.next (fun j => C.b j x), C.sum_b, C.order]
  omega

theorem mate_gap (p : C.Pair x y) (h₀ : C.b i x = 0) (h₁ : C.b (C.next i) x = 0) :
    C.h i x y = 1 := by
  have hx := p.sum_h i
  have hy := p.sum_h (C.next i)
  have := (p.backward.charge i).1
  have := (p.backward.charge (C.next i)).1
  have := C.change i x y
  by_contra hn
  exact C.moves i (p.unused.unique (by omega) (by omega))

theorem before_gap (p : C.Pair x y) (h₀ : C.b i x = 0) (h₁ : C.b (C.next i) x = 0) :
    C.b (C.next.symm i) x = 1 := by
  have h := p.separated (C.next.symm i)
  rw [C.next.apply_symm_apply] at h
  by_contra hn
  have he : C.next.symm i = i := p.gap.unique
    (by rw [C.next.apply_symm_apply]; omega) (by omega)
  exact C.moves i ((congrArg C.next he.symm).trans (C.next.apply_symm_apply i))

end Pair

/-- A contact of x with the successor of i determines the local pattern (4). -/
structure Attached (C : Frame D I a) (i : I) (x y : V) : Prop where
  bx : C.b i x = 0
  by0 : C.b i y = 0
  hx : C.h i x y = 0
  hy : C.h i y x = 1
  next_x : C.b (C.next i) x = 1
  next_y : C.b (C.next i) y = 0
  prev_y : C.b (C.next.symm i) y = 1
  later_y : C.b (C.next (C.next i)) y = 1

theorem Pair.attach (p : C.Pair x y) (contact : Link D (C.u (C.next i)) x) :
    C.Attached i x y := by
  have hh := (p.forward.charge i).2 contact
  have := p.sum_h i
  have := (p.backward.charge i).1
  have h₀ : C.b i y = 0 := by omega
  have := C.change i x y
  have := p.sum_h (C.next i)
  have := (p.backward.charge (C.next i)).1
  have h₁ : C.b (C.next i) y = 0 := by omega
  have hnx := p.flags (C.next i)
  have hne : C.b (C.next i) x = 1 := by
    by_contra h
    exact C.moves i (p.unused.unique (by omega) (by omega))
  refine ⟨by omega,h₀,by omega,by omega,hne,h₁,p.flip.before_gap h₀ h₁,?_⟩
  have := p.flip.separated (C.next i)
  by_contra h
  exact C.moves i (p.flip.gap.unique (by omega) (by omega))

theorem Pair.only_contact (p : C.Pair x y) (contact : Link D (C.u (C.next i)) x) :
    (∀ j, ¬ Link D (C.u j) y) ∧ (∀ j, Link D (C.u j) x → j = C.next i) := by
  have at_i := p.attach contact
  have unused : C.b i x + C.b i y = 0 := by rw [at_i.bx,at_i.by0]
  constructor
  · intro j hj
    obtain ⟨k,rfl⟩ := C.next.surjective j
    have at_k := p.flip.attach hj
    have he : k = i := p.unused.unique (by rw [at_k.by0, at_k.bx]) unused
    subst k
    exact absurd at_i.hy (by rw [at_k.hx]; decide)
  intro j hj
  obtain ⟨k,rfl⟩ := C.next.surjective j
  have at_k := p.attach hj
  exact congrArg C.next (p.unused.unique (by rw [at_k.bx,at_k.by0]) unused)

/-- For two matched edges, a tour on their four vertices cannot cost
less than two. If equality holds, each new step must be expensive. -/
def Four (C : Frame D I a) (v w z t : V) : Prop :=
  let cost := D.c w v + D.c z w + D.c t z + D.c v t
  2 ≤ cost ∧ (cost = 2 → C.Expensive v w ∧ C.Expensive z t)

private theorem alternatives (p : C.Pair x y) (q : C.Pair z t)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.Expensive z y ∨
    (C.Expensive t x ∧ ∀ i, C.h i y z + C.h i t x = C.h i y x + C.h i t z) := by
  have h₁ := p.edge
  have h₂ := q.edge
  have h₃ := opposite D x t
  unfold Link at h₁ h₂ edge
  dsimp only [Four] at one two
  by_cases h : D.c y z + D.c x y + D.c t x + D.c z t = 2
  · exact .inl (one.2 h).1
  refine .inr ⟨(two.2 (by omega)).2,?_⟩
  intro i
  have := C.h_eq i y z
  have := C.h_eq i t x
  have := C.h_eq i y x
  have := C.h_eq i t z
  omega

private theorem mate_at_origin (p : C.Pair x y) (q : C.Pair z t) (at_i : C.Attached i x y)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.h i y z = 1 := by
  have he : C.h i y z + C.h i z y = 1 := (C.opposite_h i y z).trans edge
  by_contra bad
  have hz : C.h i y z = 0 := by omega
  rcases alternatives p q edge one two with h|⟨h,hid⟩
  · have := (h.charge i).1
    have := C.change i z y
    have := at_i.by0
    have := (h.charge (C.next i)).1
    have before := q.before_gap (i := i) (by omega) (by omega)
    have ch := C.change (C.next.symm i) z y
    rw [C.next.apply_symm_apply] at ch
    have := at_i.prev_y
    have := (h.charge (C.next.symm i)).1
    omega
  · have := hid i
    have := at_i.hy
    have := (h.charge i).1
    have := C.change i t x
    have := at_i.bx
    have := (h.charge (C.next i)).1
    have := q.flip.mate_gap (i := i) (by omega) (by omega)
    omega

theorem neighbor_external (p : C.Pair x y) (q : C.Pair z t) (at_i : C.Attached i x y)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.h i y z = 1 ∧ ¬ Link D (C.u i) z := by
  have origin := mate_at_origin p q at_i edge one two
  refine ⟨origin,?_⟩
  intro hz
  have hz' : Link D (C.u (C.next (C.next.symm i))) z := by simpa
  have at_j := q.attach hz'
  rcases alternatives p q edge one two with h|⟨h,hid⟩
  · have := (h.charge (C.next.symm i)).2 hz'
    have ch := C.change (C.next.symm i) z y
    rw [C.next.apply_symm_apply] at ch
    have := at_i.prev_y
    omega
  · have hb := at_j.next_x
    have hc := at_j.later_y
    rw [C.next.apply_symm_apply] at hb hc
    have := q.sum_h i
    have := (q.forward.charge i).1
    have := hid i
    have := at_i.hy
    have := C.change i t x
    have := at_i.bx
    have := (h.charge (C.next i)).1
    omega

/-- Under the one-pair and two-pair exchange obstructions, every neighbor
of y = mate x has cost one from y in the origin at u_i and is a nonneighbor
of u_i. These are the two conclusions of (5). -/
theorem obstruction [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Frame D I a) (graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w))
    (mate : V → V)
    (matching : MatchingOn G (univ \ univ.image C.u) mate)
    (bad : ∀ v ∈ univ \ univ.image C.u, C.Expensive v (mate v))
    (four : ∀ v ∈ univ \ univ.image C.u, ∀ w ∈ univ \ univ.image C.u,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v)
    (hx : x ∈ univ \ univ.image C.u) (contact : G.Adj (C.u (C.next i)) x) :
    ∀ z, G.Adj (mate x) z → C.h i (mate x) z = 1 ∧ ¬ G.Adj (C.u i) z := by
  have pairs (v) (hv : v ∈ univ \ univ.image C.u) : C.Pair v (mate v) := by
    obtain ⟨hm,hi,ha⟩ := matching v hv
    have back := bad (mate v) hm
    rw [hi] at back
    exact ⟨(graph _ _ ha.ne).mpr ha,bad v hv,back⟩
  have p := pairs x hx
  have h := (graph _ _ contact.ne).mpr contact
  have attached := p.attach h
  obtain ⟨none,only⟩ := p.only_contact h
  intro z hz
  by_cases heq : x = z
  · subst z
    exact ⟨attached.hy, fun e => C.moves i (only i ((graph _ _ e.ne).mpr e)).symm⟩
  have hout : z ∈ univ \ univ.image C.u := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hin
    obtain ⟨j,_,rfl⟩ := mem_image.mp hin
    exact none j ((graph _ _ hz.symm.ne).mpr hz.symm)
  obtain ⟨one,two⟩ := four x hx z hout heq hz.ne hz
  obtain ⟨hc,hn⟩ := neighbor_external p (pairs z hout) attached
    ((graph _ _ hz.ne).mpr hz) one two
  exact ⟨hc,fun e => hn ((graph _ _ e.ne).mpr e)⟩

end Frame
end
end OMA.S_wp_representation_c2.Obstruction

/- KitaevReplacement -/
/-!
# Changing costs at the obstruction to an odd tour insertion

Use the potential c(p,v) + [v=p] for both origin changes at once, then
reassign only costs incident to y. In the directed formulas below, the
cost from v to w is D.c w v.
-/

namespace OMA.S_wp_representation_c2.Obstruction
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : Costs V} {p q x y z v w : V}

/-- The two conclusions about each neighbor of y needed for the change. -/
structure Corner (D : Costs V) (p y : V) : Prop where
  separate : p ≠ y
  nonedge : ¬ Link D p y
  neighbor : ∀ z, Link D y z →
    D.c y p + D.c z y - D.c z p = 1 ∧ ¬ Link D p z

namespace Corner

private def potential (D : Costs V) (p v : V) := D.c v p + if v = p then 1 else 0

private def shift (D : Costs V) (p v w : V) :=
  potential D p v + D.c w v - potential D p w

private theorem bounds (D : Costs V) (v w : V) : D.c w v + D.c v w ≤ 2 := by
  by_cases h : w = v
  · simp [h,D.diag]
  have := D.pair _ _ h
  omega

private theorem shift_eq (D : Costs V) (p v w : V) :
    shift D p v w + potential D p w = potential D p v + D.c w v := by
  unfold shift
  apply Nat.sub_add_cancel
  unfold potential
  have := D.tri w v p
  by_cases hw : w = p
  · subst w
    by_cases hv : v = p
    · subst v
      simp
    have := D.pair _ _ hv
    simp [hv, D.diag]
    omega
  rw [if_neg hw]
  omega

private theorem diagonal (D : Costs V) (p v : V) : shift D p v v = 0 := by
  simp [shift,D.diag]

private theorem out_p (hv : p ≠ v) : shift D p p v = 1 := by
  simp [shift,potential,hv.symm,D.diag]

private theorem opposite_sum (D : Costs V) (p v w : V) :
    shift D p v w + shift D p w v = D.c w v + D.c v w := by
  have := shift_eq D p v w
  have := shift_eq D p w v
  omega

private theorem triangle (D : Costs V) (p v w z : V) :
    shift D p v z ≤ shift D p v w + shift D p w z := by
  have := shift_eq D p v w
  have := shift_eq D p w z
  have := shift_eq D p v z
  have := D.tri z w v
  omega

private theorem neighbor_cost (h : Corner D p y) (e : Link D y z) :
    shift D p y z = 1 ∧ shift D p z y = 0 ∧ shift D p z p = 1 := by
  obtain ⟨hy,hp⟩ := h.neighbor z e
  have hz : p ≠ z := by
    rintro rfl
    exact h.nonedge e.symm
  have hs : shift D p y z = 1 := by
    simpa [shift, potential, hz.symm, h.separate.symm] using hy
  have := opposite_sum D p y z
  have := opposite_sum D p p z
  have := out_p (D := D) hz
  have := D.pair p z hz
  unfold Link at e hp
  omega

/-- Upward closure of the neighbors of y in the shifted zero-cost order. -/
private def up (D : Costs V) (p y v : V) :=
  ∃ z, Link D y z ∧ shift D p z v = 0

private theorem neighbor_up (p : V) (e : Link D y z) : up D p y z :=
  ⟨z,e,diagonal D p z⟩

private theorem outside (h : Corner D p y) : ¬ up D p y p := by
  rintro ⟨z,he,hz⟩
  rw [(h.neighbor_cost he).2.2] at hz
  contradiction

private theorem up_closed (hv : up D p y v) (hvw : shift D p v w = 0) : up D p y w := by
  obtain ⟨z,he,hz⟩ := hv
  have := triangle D p z v w
  exact ⟨z,he,by omega⟩

private theorem up_cost (h : Corner D p y) (hv : up D p y v) : shift D p y v ≤ 1 := by
  obtain ⟨z,he,hz⟩ := hv
  have := triangle D p y z v
  have := (h.neighbor_cost he).1
  omega

private theorem between (h : Corner D p y) (hne : v ≠ y) (hv : up D p y v)
    (hvw : shift D p v w = 0) (ew : Link D y w) : Link D y v := by
  have := triangle D p v w y
  have := (h.neighbor_cost ew).2.1
  have := h.up_cost hv
  have := opposite_sum D p y v
  have := D.pair _ _ hne
  unfold Link
  omega

private def outCost (D : Costs V) (p y v : V) := if up D p y v then 0 else 1
private def inCost (D : Costs V) (p y v : V) :=
  if up D p y v ∧ ¬ Link D y v then 2 else 1

private theorem source (D : Costs V) (p y v w : V) :
    outCost D p y w ≤ outCost D p y v + shift D p v w := by
  unfold outCost
  split_ifs with hw _ hv
  · omega
  · omega
  · have hne : shift D p v w ≠ 0 := fun he => hw (up_closed hv he)
    omega
  omega

private theorem sink (h : Corner D p y) (hv : v ≠ y) (w : V) :
    inCost D p y v ≤ shift D p v w + inCost D p y w := by
  unfold inCost
  split_ifs with h₁ h₂
  · omega
  · have hne : shift D p v w ≠ 0 := by
      intro he
      exact h₂ ⟨up_closed h₁.1 he, fun hw => h₁.2 (h.between hv h₁.1 he hw)⟩
    omega
  · omega
  omega

private theorem through (h : Corner D p y) (v w : V) :
    shift D p v w ≤ inCost D p y v + outCost D p y w := by
  have := opposite_sum D p v w
  have := bounds D v w
  unfold inCost outCost
  split_ifs with hv _ hw
  · omega
  · omega
  · by_cases he : Link D y v
    · have := triangle D p v y w
      have := (h.neighbor_cost he).2.1
      have := h.up_cost hw
      omega
    have hne : shift D p w v ≠ 0 := fun h0 => hv ⟨up_closed hw h0,he⟩
    omega
  omega

private def entry (D : Costs V) (p y v w : V) :=
  if v = y then (if w = y then 0 else outCost D p y w)
  else if w = y then inCost D p y v else shift D p v w

private theorem entry_diagonal (D : Costs V) (p y v : V) : entry D p y v v = 0 := by
  by_cases hv : v = y <;> simp [entry,hv,diagonal]

private theorem entry_triangle (h : Corner D p y) (u v w : V) :
    entry D p y u w ≤ entry D p y u v + entry D p y v w := by
  by_cases hu : u = y
  · subst u
    by_cases hw : w = y
    · subst w
      rw [entry_diagonal]
      exact Nat.zero_le _
    by_cases hv : v = y
    · subst v
      omega
    simpa [entry,hw,hv] using source D p y v w
  by_cases hw : w = y
  · subst w
    by_cases hv : v = y
    · subst v
      omega
    simpa [entry,hu,hv] using h.sink hu v
  by_cases hv : v = y
  · subst v
    simpa [entry,hu,hw] using h.through u w
  simpa [entry,hu,hv,hw] using triangle D p u v w

private theorem entry_pair (D : Costs V) (p y v w : V) :
    entry D p y v w + entry D p y w v = D.c w v + D.c v w := by
  have pair (z) (hz : z ≠ y) : outCost D p y z + inCost D p y z = D.c z y + D.c y z := by
    by_cases he : Link D y z
    · simpa [outCost,inCost,neighbor_up p he,he] using (show 1 = D.c z y + D.c y z from Eq.symm he)
    have hh : D.c z y + D.c y z = 2 := (D.pair _ _ hz).resolve_left he
    by_cases hu : up D p y z <;> simp [outCost,inCost,hu,he,hh]
  by_cases hv : v = y
  · subst v
    by_cases hw : w = y
    · subst w
      simp [entry_diagonal,D.diag]
    simpa [entry,hw] using pair w hw
  by_cases hw : w = y
  · subst w
    simpa [entry,hv,add_comm] using pair v hv
  simpa [entry,hv,hw] using opposite_sum D p v w

/-- Extend the shifted costs at y using the two columns in the proof. -/
def replace (h : Corner D p y) : Costs V where
  c v w := entry D p y w v
  diag v := entry_diagonal _ _ _ _
  tri u v w := by
    rw [add_comm]
    exact h.entry_triangle w v u
  pair v w hne := by
    rw [entry_pair]
    exact D.pair v w hne

theorem pairs (h : Corner D p y) (v w : V) :
    h.replace.c v w + h.replace.c w v = D.c v w + D.c w v :=
  entry_pair D p y w v

theorem links (h : Corner D p y) (v w : V) :
    Link h.replace v w ↔ Link D v w := by
  rw [Link,Link,h.pairs]

private theorem away (h : Corner D p y) (hv : v ≠ y) (hw : w ≠ y) :
    h.replace.c w v + potential D p w = potential D p v + D.c w v := by
  change entry D p y v w + _ = _
  rw [entry, if_neg hv, if_neg hw]
  exact shift_eq D p v w

private theorem path (h : Corner D p y) (u z : V) (xs : List V)
    (hu : u ≠ y) (hz : z ≠ y) (hx : y ∉ xs) :
    h.replace.cost u z xs + potential D p z = potential D p u + D.cost u z xs := by
  induction xs generalizing u with
  | nil => exact h.away hu hz
  | cons v vs ih =>
    have hv : v ≠ y := fun he => hx (by simp [he])
    have := h.away hu hv
    specialize ih v hv (fun he => hx (List.mem_cons_of_mem _ he))
    rw [Costs.cost, Costs.cost]
    omega

/-- The correction by a potential cancels on every tour avoiding y. -/
theorem tour (h : Corner D p y) (T : Tour V) (hy : y ∉ T.nodes) :
    T.price h.replace = T.price D := by
  have hu : T.root ≠ y := fun he => hy (by simp [Tour.nodes,he])
  have he := h.path T.root T.root T.tail hu hu (fun hv => hy (List.mem_cons_of_mem _ hv))
  unfold Tour.price
  omega

theorem insertion (h : Corner D p y) (hpq : p ≠ q) (hqy : q ≠ y)
    (hyx : Link D y x) (hqx : Link D q x) :
    h.replace.c y p + h.replace.c x y + h.replace.c q x ≤ h.replace.c q p + 1 := by
  have hxy : x ≠ y := by
    rintro rfl
    simp [Link,D.diag] at hyx
  have h₁ : h.replace.c y p = 1 := by
    change entry D p y p y = 1
    simp [entry,h.separate,inCost,h.outside]
  have h₂ : h.replace.c x y = 0 := by
    change entry D p y y x = 0
    simp [entry,hxy,outCost,neighbor_up p hyx]
  have h₃ : h.replace.c q p = 1 := by
    change entry D p y p q = 1
    simp [entry,h.separate,hqy,out_p hpq]
  have := (h.links q x).mpr hqx
  unfold Link at this
  omega

/-- Insert the matched pair into the specified step p → q. -/
theorem longer {a : ℕ} {vs : List V} (h : Corner D p y)
    (good : Tour.Good D ⟨p,q :: vs⟩ a)
    (fresh : (p :: y :: x :: q :: vs).Nodup)
    (hyx : Link D y x) (hqx : Link D q x) :
    Tour.Good h.replace ⟨p,y :: x :: q :: vs⟩ (a+1) := by
  have hpq : p ≠ q := fun e => (List.nodup_cons.mp fresh).1 (by simp [e])
  have hy := (List.nodup_cons.mp (List.nodup_cons.mp fresh).2).1
  have hn : y ∉ q :: vs := fun he => hy (List.mem_cons_of_mem _ he)
  have hqy : q ≠ y := fun e => hn (by simp [e])
  have ha : y ∉ p :: q :: vs := by simp [h.separate.symm,hn]
  refine ⟨fresh,?_,by omega,?_⟩
  · have hs := good.size
    simp only [Tour.nodes,List.length_cons] at hs ⊢
    omega
  have he := h.tour ⟨p,q :: vs⟩ ha
  have hi := h.insertion hpq hqy hyx hqx
  have hc := good.cheap
  simp only [Tour.price, Costs.cost] at he hc ⊢
  omega

end Corner

private theorem link_ne (e : Link D x y) : x ≠ y := by
  rintro rfl
  simp [Link,D.diag] at e

namespace Frame
variable {I : Type} [Fintype I] {a : ℕ} {i : I}

/-- The changed matrix agrees on the cost of the indexed tour. -/
theorem preserve (C : Frame D I a) (h : Corner D p y) (hy : ∀ j, C.u j ≠ y) :
    ∑ j, h.replace.c (C.u (C.next j)) (C.u j) = a := by
  have he := sum_congr (s₁ := univ) rfl
    (fun j _ => h.away (hy j) (hy (C.next j)))
  rw [sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp C.next (fun j => Corner.potential D p (C.u j)), C.price, add_comm _ a] at he
  exact Nat.add_right_cancel he

/-- The hypotheses that forced the obstruction now give a permitted
matrix on the same graph which has insertion into the specified step. -/
theorem replacement [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Frame D I a) (graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w))
    (mate : V → V)
    (matching : MatchingOn G (univ \ univ.image C.u) mate)
    (bad : ∀ v ∈ univ \ univ.image C.u, C.Expensive v (mate v))
    (four : ∀ v ∈ univ \ univ.image C.u, ∀ w ∈ univ \ univ.image C.u,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v)
    (hx : x ∈ univ \ univ.image C.u) (contact : G.Adj (C.u (C.next i)) x)
    (step : C.u i ≠ C.u (C.next i)) :
    ∃ E : Costs V, (∀ v w, E.c v w + E.c w v = D.c v w + D.c w v) ∧
      (∀ v w, v ≠ w → (Link E v w ↔ G.Adj v w)) ∧
      (∑ j, E.c (C.u (C.next j)) (C.u j)) = a ∧
      E.c (mate x) (C.u i) + E.c x (mate x) + E.c (C.u (C.next i)) x ≤
        E.c (C.u (C.next i)) (C.u i) + 1 ∧
      ∀ vs : List V, Tour.Good D ⟨C.u i,C.u (C.next i) :: vs⟩ a →
        (C.u i :: mate x :: x :: C.u (C.next i) :: vs).Nodup →
        Tour.Good E ⟨C.u i,mate x :: x :: C.u (C.next i) :: vs⟩ (a+1) := by
  obtain ⟨hy,inv,xy⟩ := matching x hx
  have outside (j) : C.u j ≠ mate x := by
    intro he
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨j,mem_univ _,he⟩)
  have hxy := (graph _ _ xy.ne).mpr xy
  have hqx := (graph _ _ contact.ne).mpr contact
  have pair : C.Pair x (mate x) := ⟨hxy, bad x hx, by
    have := bad _ hy
    rwa [inv] at this⟩
  have h : Corner D (C.u i) (mate x) := by
    refine ⟨outside i,(pair.only_contact hqx).1 i,?_⟩
    intro z e
    obtain ⟨hc,hn⟩ := C.obstruction graph mate matching bad four hx contact z
      ((graph _ _ (link_ne e)).mp e)
    exact ⟨hc,fun hz => hn ((graph _ _ (link_ne hz)).mp hz)⟩
  exact ⟨h.replace, h.pairs, fun v w hv => (h.links _ _).trans (graph _ _ hv),
    C.preserve h outside, h.insertion step (outside _) hxy.symm hqx,
    fun _ good fresh => h.longer good fresh hxy.symm hqx⟩

end Frame
end
end OMA.S_wp_representation_c2.Obstruction

/- KitaevMaximal -/
/-!
# A maximal odd tour leaves only separate components

Index the actual steps of a list tour by their ordered pairs of vertices.
If a remaining matched edge meets a longest good tour, the local exchange
tests force a new cost matrix which has a longer tour.
-/

namespace OMA.S_wp_representation_c2.Obstruction
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Costs V} {T : Tour V} {a : ℕ}

private def arcs (u z : V) : List V → List (V × V)
  | [] => [(u,z)]
  | v :: vs => (u,v) :: arcs v z vs

private theorem arc_data (D : Costs V) (u z : V) (vs : List V) :
    (arcs u z vs).map Prod.fst = u :: vs ∧ (arcs u z vs).map Prod.snd = vs ++ [z] ∧
    ((arcs u z vs).map (fun e => D.c e.2 e.1)).sum = D.cost u z vs := by
  induction vs generalizing u with
  | nil => simp [arcs,Costs.cost]
  | cons v vs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih v
    simp [arcs,Costs.cost,h₁,h₂,h₃]

private theorem append_cost (D : Costs V) (u v z : V) (xs ys : List V) :
    D.cost u z (xs ++ v :: ys) = D.cost u v xs + D.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons w xs ih => simp [Costs.cost,ih,add_assoc]

private theorem rotate_path (D : Costs V) (u z : V) (xs ys : List V) {v w : V}
    (h : (v,w) ∈ arcs u z xs) :
    ∃ l : List V, (v :: w :: l).Perm ((u :: xs) ++ (z :: ys)) ∧
      D.cost v v (w :: l) = D.cost u z xs + D.cost z u ys := by
  induction xs generalizing u ys with
  | nil =>
    simp only [arcs,List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨ys,List.Perm.refl _,rfl⟩
  | cons t xs ih =>
    rcases List.mem_cons.mp h with first|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      exact ⟨xs ++ z :: ys,List.Perm.refl _,by rw [Costs.cost,append_cost,Costs.cost,add_assoc]⟩
    obtain ⟨l,hl,hc⟩ := ih t (ys ++ [u]) tail
    refine ⟨l,hl.trans ?_,?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
    simp only [append_cost,Costs.cost] at hc ⊢
    omega

private theorem rotate_arc (D : Costs V) (T : Tour V) {v w : V}
    (size : 2 ≤ T.nodes.length) (h : (v,w) ∈ arcs T.root T.root T.tail) :
    ∃ vs, (v :: w :: vs).Perm T.nodes ∧ D.cost v v (w :: vs) = T.price D := by
  obtain ⟨u,xs⟩ := T
  cases xs with
  | nil => simp [Tour.nodes] at size
  | cons t xs =>
    change (v,w) ∈ (u,t) :: arcs t u xs at h
    rcases List.mem_cons.mp h with first|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      exact ⟨xs,List.Perm.refl _,rfl⟩
    obtain ⟨vs,hp,hc⟩ := rotate_path D t u xs [] tail
    exact ⟨vs,hp.trans List.perm_append_comm,hc.trans (Nat.add_comm _ _)⟩

variable [DecidableEq V] {I : Type} [Fintype I] {mate : V → V}

/-- The abstract indexed tour corresponds to actual rotations of a list. -/
structure Indexed (T : Tour V) (C : Frame D I a) : Prop where
  vertices : univ.image C.u = T.nodes.toFinset
  step : ∀ i, C.u i ≠ C.u (C.next i)
  cut : ∀ i, ∃ vs, (C.u i :: C.u (C.next i) :: vs).Perm T.nodes ∧
    D.cost (C.u i) (C.u i) (C.u (C.next i) :: vs) = a

theorem indexed_tour (hg : Tour.Good D T a) (cost : T.price D = a) :
    ∃ (J : Type) (_ : Fintype J) (C : Frame D J a), Indexed T C := by
  let L := arcs T.root T.root T.tail
  let P := L.toFinset
  have size : 2 ≤ T.nodes.length := by rw [hg.size]; have := hg.positive; omega
  obtain ⟨h₁,h₂,h₃⟩ := arc_data D T.root T.root T.tail
  have hf : (L.map Prod.fst).Nodup := h₁.symm ▸ hg.unique
  have hs : (L.map Prod.snd).Nodup := by
    rw [show L.map Prod.snd = _ from h₂]
    exact List.perm_append_comm.nodup_iff.mpr hg.unique
  let u (i : P) := i.val.1
  have image : univ.image u = T.nodes.toFinset := by
    ext x
    rw [List.mem_toFinset,Tour.nodes,← h₁,List.mem_map,mem_image]
    exact ⟨fun ⟨i,_,hi⟩ => ⟨i.1,List.mem_toFinset.mp i.2,hi⟩,
      fun ⟨e,he,hx⟩ => ⟨⟨e,List.mem_toFinset.mpr he⟩,mem_univ _,hx⟩⟩
  have follows (i : P) : ∃ j : P, u j = i.val.2 := by
    have hi : i.val.2 ∈ L.map Prod.snd := List.mem_map.mpr
      ⟨i.1,List.mem_toFinset.mp i.2,rfl⟩
    rw [show L.map Prod.snd = _ from h₂] at hi
    have hx : i.val.2 ∈ T.nodes := List.perm_append_comm.mem_iff.mp hi
    have him := List.mem_toFinset.mpr hx
    rw [← image] at him
    obtain ⟨j,_,hj⟩ := mem_image.mp him
    exact ⟨j,hj⟩
  choose s hnext using follows
  have inj : Function.Injective s := by
    intro i j h
    exact Subtype.ext (((List.nodup_map_iff_inj_on (List.Nodup.of_map _ hf)).mp hs) _ (List.mem_toFinset.mp i.2) _
      (List.mem_toFinset.mp j.2) ((hnext i).symm.trans ((congrArg u h).trans (hnext j))))
  let next := Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj)
  have hn (i : P) : u (next i) = i.val.2 := hnext i
  have rot (i : P) : ∃ vs, (u i :: u (next i) :: vs).Perm T.nodes ∧
      D.cost (u i) (u i) (u (next i) :: vs) = a := by
    rw [hn,← cost]
    exact rotate_arc D T size (List.mem_toFinset.mp i.2)
  have ne (i : P) : u i ≠ u (next i) := by
    obtain ⟨vs,hp,_⟩ := rot i
    exact fun he => (List.nodup_cons.mp (hp.nodup_iff.mpr hg.unique)).1 (by simp [he])
  have nd := List.Nodup.of_map _ hf
  have ho : Fintype.card P = 2*a + 1 := by
    have hl := congrArg List.length h₁
    rw [List.length_map] at hl
    rw [Fintype.card_coe, show P = L.toFinset from rfl, List.toFinset_card_of_nodup nd]
    exact hl.trans hg.size
  have hc : ∑ i, D.c (u (next i)) (u i) = a := by
    simp_rw [hn]
    exact (sum_coe_sort P (fun e => D.c e.2 e.1)).trans
      ((List.sum_toFinset _ nd).trans (h₃.trans cost))
  exact ⟨↥P,inferInstance,⟨u,next,fun i he => ne i (congrArg u he.symm),ho,hc⟩,
    image,ne,rot⟩

variable [Fintype V] {R : Finset V} {xs ys : List V} {x y z t : V}

private structure Bundle (R : Finset V) (mate : V → V) (l : List V) : Prop where
  nodup : l.Nodup
  outside : ∀ x ∈ l, x ∈ R
  closed : ∀ x ∈ l, mate x ∈ l

namespace Bundle
omit [DecidableEq V] [Fintype V]

private theorem perm (h : Bundle R mate xs) (p : ys.Perm xs) : Bundle R mate ys :=
  ⟨p.nodup_iff.mpr h.nodup, fun v hv => h.outside v (p.mem_iff.mp hv),
    fun v hv => p.mem_iff.mpr (h.closed v (p.mem_iff.mp hv))⟩

private theorem edge (m : MatchingOn G R mate) (hx : x ∈ R) : Bundle R mate [x,mate x] := by
  obtain ⟨hy,hi,ha⟩ := m x hx
  refine ⟨by simp [ha.ne],?_,?_⟩
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact hx
    exact hy
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> simp [hi]

private theorem two (m : MatchingOn G R mate) (hx : x ∈ R) (hz : z ∈ R)
    (hne : x ≠ z) (hne' : mate x ≠ z) : Bundle R mate [x,mate x,z,mate z] := by
  have h₁ := edge m hx
  have h₂ := edge m hz
  have hi := (m x hx).2.1
  have hj := (m z hz).2.1
  have h₃ : x ≠ mate z := fun h => hne' ((congrArg mate h).trans hj)
  have h₄ : mate x ≠ mate z := fun h =>
    hne (hi.symm.trans ((congrArg mate h).trans hj))
  change Bundle R mate ([x,mate x] ++ [z,mate z])
  refine ⟨List.nodup_append'.mpr ⟨h₁.nodup,h₂.nodup,?_⟩,?_,?_⟩
  · intro v hv hv'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv hv'
    rcases hv with rfl|rfl <;> tauto
  · intro v hv
    exact (List.mem_append.mp hv).elim (h₁.outside v) (h₂.outside v)
  intro v hv
  exact List.mem_append.mpr ((List.mem_append.mp hv).imp (h₁.closed v) (h₂.closed v))

end Bundle

/-- A candidate may use any permitted matrix on the same graph. The
initial matching is retained on the vertices outside the candidate. -/
structure Candidate (G : SimpleGraph V) (mate : V → V) (D : Costs V)
    (T : Tour V) (a : ℕ) : Prop where
  graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w)
  good : Tour.Good D T a
  rest : MatchingOn G (univ \ T.nodes.toFinset) mate

structure Longest (G : SimpleGraph V) (mate : V → V) (D : Costs V)
    (T : Tour V) (a : ℕ) : Prop extends Candidate G mate D T a where
  bound : ∀ {E U b}, Candidate G mate E U b → b ≤ a

private theorem Candidate.bound (h : Candidate G mate D T a) : a ≤ Fintype.card V := by
  have hh := card_le_univ T.nodes.toFinset
  rw [List.toFinset_card_of_nodup h.good.unique,h.good.size] at hh
  omega

theorem Candidate.longest (h : Candidate G mate D T a) :
    ∃ E U b, Longest G mate E U b := by
  let A := (range (Fintype.card V + 1)).filter fun b => ∃ E U, Candidate G mate E U b
  have ha : a ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.bound), D,T,h⟩
  obtain ⟨b,hb,maximal⟩ := exists_max_image A id ⟨a,ha⟩
  obtain ⟨E,U,hu⟩ := (mem_filter.mp hb).2
  refine ⟨E,U,b,hu,?_⟩
  intro F W c hc
  exact maximal c (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc.bound), F,W,hc⟩)

namespace Longest

variable {p : ℕ} {U : Tour V}

private theorem combined (h : Longest G mate D T a) (extra : Bundle (univ \ T.nodes.toFinset) mate xs) :
    (T.nodes ++ xs).Nodup := by
  refine List.nodup_append'.mpr ⟨h.good.unique,extra.nodup,?_⟩
  intro v hv hv'
  exact (mem_sdiff.mp (extra.outside v hv')).2 (List.mem_toFinset.mpr hv)

private theorem forbid (h : Longest G mate D T a) {E : Costs V}
    (graph : ∀ v w, v ≠ w → (Link E v w ↔ G.Adj v w))
    (extra : Bundle (univ \ T.nodes.toFinset) mate xs)
    (perm : U.nodes.Perm (T.nodes ++ xs)) (len : xs.length = 2*p) (pos : 0 < p)
    (cheap : U.price E ≤ a+p) : False := by
  have huge : Tour.Good E U (a+p) := by
    refine ⟨perm.nodup_iff.mpr (h.combined extra), ?_, by omega, cheap⟩
    rw [perm.length_eq, List.length_append, h.good.size, len]
    omega
  have rest : MatchingOn G (univ \ U.nodes.toFinset) mate := by
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    rw [List.mem_toFinset,perm.mem_iff,List.mem_append] at hn
    have hv' : v ∈ univ \ T.nodes.toFinset := mem_sdiff.mpr
      ⟨mem_univ _,fun he => hn (.inl (List.mem_toFinset.mp he))⟩
    obtain ⟨hm,inv,edge⟩ := h.rest v hv'
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,inv,edge⟩
    rw [List.mem_toFinset,perm.mem_iff,List.mem_append]
    rintro (hv|hv)
    · exact (mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hv)
    exact hn (.inr (inv ▸ extra.closed _ hv))
  exact (Nat.not_lt_of_ge (h.bound ⟨graph,huge,rest⟩)) (Nat.lt_add_of_pos_right pos)

/-- Joining at cost at most one rules out a cheap tour on the removed pairs. -/
private theorem budget (h : Longest G mate D T a)
    (extra : Bundle (univ \ T.nodes.toFinset) mate U.nodes)
    (len : U.nodes.length = 2*p) (pos : 0 < p) :
    a + p ≤ T.price D + U.price D := by
  have hs := h.good.size
  have hp := h.good.positive
  obtain ⟨W,perm,hw⟩ := Tour.pair_rule D T U (by omega) (by omega) extra.nodup
  by_contra! bad
  exact h.forbid h.graph extra perm len pos (by omega)

private theorem edge_price (h : Longest G mate D T a) (hx : x ∈ univ \ T.nodes.toFinset) :
    D.cost x x [mate x] = 1 := by
  have he := (h.rest x hx).2.2
  have hl := (h.graph _ _ he.ne).mpr he
  exact hl

theorem full_cost (h : Longest G mate D T a) (hx : x ∈ univ \ T.nodes.toFinset) :
    T.price D = a := by
  have he := h.budget (U := ⟨x,[mate x]⟩) (p := 1)
    (Bundle.edge h.rest hx) rfl (by decide)
  change a + 1 ≤ T.price D + D.cost x x [mate x] at he
  rw [h.edge_price hx] at he
  exact h.good.cheap.antisymm (Nat.le_of_add_le_add_right he)

variable {C : Frame D I a}

/-- A nonpositive head exchange would extend the current list by the
entire block, with no change of matrix. -/
private theorem charge (h : Longest G mate D T a) (idx : Indexed T C)
    (bundle : Bundle (univ \ T.nodes.toFinset) mate (x :: y :: xs))
    (len : (x :: y :: xs).length = 2*p) (pos : 0 < p)
    (cost : D.cost x x (y :: xs) ≤ p) : C.Expensive x y := by
  intro i
  obtain ⟨vs,perm,price⟩ := idx.cut i
  by_contra! small
  let U : Tour V := ⟨C.u i,y :: (xs ++ x :: C.u (C.next i) :: vs)⟩
  have hp : U.nodes.Perm (T.nodes ++ (x :: y :: xs)) := by
    refine List.Perm.trans ?_ (perm.append_right _)
    apply List.perm_iff_count.mpr
    intro v
    simp only [U,Tour.nodes,List.count_append,List.count_cons]
    omega
  apply h.forbid h.graph bundle hp len pos
  simp only [U,Tour.price,Costs.cost,append_cost] at cost price ⊢
  omega

private theorem four (h : Longest G mate D T a) (idx : Indexed T C)
    (bundle : Bundle (univ \ T.nodes.toFinset) mate [x,y,z,t]) : C.Four x y z t := by
  have hl := h.budget (U := ⟨x,[y,z,t]⟩) (p := 2) bundle rfl (by decide)
  have hu := h.good.cheap
  simp only [Tour.price,Costs.cost] at hl hu
  have rot : [z,t,x,y].Perm [x,y,z,t] := by
    apply List.perm_iff_count.mpr
    intro v
    simp only [List.count_cons,List.count_nil]
    omega
  dsimp only [Frame.Four]
  refine ⟨by omega,?_⟩
  intro he
  constructor
  · apply h.charge idx bundle (p := 2) rfl (by decide)
    simp only [Costs.cost]
    omega
  · apply h.charge idx (bundle.perm rot) (p := 2) rfl (by decide)
    simp only [Costs.cost]
    omega

private theorem no_contact (h : Longest G mate D T a) (idx : Indexed T C)
    (hx : x ∈ univ \ T.nodes.toFinset) (i : I) (contact : G.Adj (C.u (C.next i)) x) :
    False := by
  have bad : ∀ v ∈ univ \ T.nodes.toFinset, C.Expensive v (mate v) :=
    fun v hv => h.charge idx (Bundle.edge h.rest hv) (p := 1) rfl (by decide) (h.edge_price hv).le
  have tests : ∀ v ∈ univ \ T.nodes.toFinset, ∀ w ∈ univ \ T.nodes.toFinset,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v := by
    intro v hv w hw hne hne' _
    have both := Bundle.two h.rest hv hw hne hne'
    constructor
    · apply h.four idx (both.perm _)
      apply List.perm_iff_count.mpr
      intro u
      simp only [List.count_cons,List.count_nil]
      omega
    · apply h.four idx (both.perm _)
      apply List.perm_iff_count.mpr
      intro u
      simp only [List.count_cons,List.count_nil]
      omega
  have repl := C.replacement h.graph mate (by rw [idx.vertices]; exact h.rest)
    (by rw [idx.vertices]; exact bad) (by rw [idx.vertices]; exact tests)
    (by rw [idx.vertices]; exact hx) contact (idx.step _)
  obtain ⟨E,_,graph,_,_,longer⟩ := repl
  obtain ⟨vs,perm,cost⟩ := idx.cut i
  have good : Tour.Good D ⟨C.u i,C.u (C.next i) :: vs⟩ a :=
    ⟨perm.nodup_iff.mpr h.good.unique, perm.length_eq.trans h.good.size,
      h.good.positive,cost.le⟩
  let U : Tour V := ⟨C.u i,mate x :: x :: C.u (C.next i) :: vs⟩
  have hp : U.nodes.Perm (T.nodes ++ [x,mate x]) := by
    refine List.Perm.trans ?_ (perm.append_right _)
    apply List.perm_iff_count.mpr
    intro v
    simp only [U,Tour.nodes,List.count_append,List.count_cons,List.count_nil]
    omega
  have pair := Bundle.edge h.rest hx
  have extended := longer vs good (hp.nodup_iff.mpr (h.combined pair))
  exact h.forbid graph pair hp (p := 1) rfl (by decide) extended.cheap

/-- A good tour of maximum length has no edge to the remaining vertices. -/
theorem closed (h : Longest G mate D T a) : SemiTransitive.Closed G T.nodes.toFinset := by
  intro v hv x e
  by_contra hx
  have hout : x ∈ univ \ T.nodes.toFinset := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  obtain ⟨J,_,C,idx⟩ := indexed_tour h.good (h.full_cost hout)
  rw [← idx.vertices] at hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨i,rfl⟩ := C.next.surjective j
  exact h.no_contact idx hout i e

end Longest

/-- The maximal tour may use a changed cost matrix. Pad its realization
directly using the permitted pair sums. -/
private theorem Longest.pad (h : Longest G mate D T a) {k : ℕ} (budget : a ≤ k) :
    ∃ w, OnSet G T.nodes.toFinset k w := by
  obtain ⟨u,vs⟩ := T
  have cheap : D.cost u u vs ≤ k := h.good.cheap.trans budget
  obtain ⟨l,hl,hv⟩ := D.realize u u vs 0
  obtain ⟨r,hr⟩ := D.walk (D.legal_point u (0 + D.cost u u vs)) (D.legal_point u k)
    (by intro x; unfold Costs.point; omega)
  have hw := D.join hl hr
  let S := (u :: vs).toFinset
  let keep := fun x => decide (x ∈ S)
  have ok : ∀ x ∈ S, keep x := fun _ hx => decide_eq_true hx
  have visit (x) (hx : x ∈ S) : D.Visits (D.point u 0) (l ++ r) x := by
    obtain ⟨p,q,t,he,hp⟩ := hv x (List.mem_toFinset.mp hx)
    exact ⟨p,q ++ r,t,by rw [he,List.append_assoc],hp⟩
  change ∃ w, OnSet G S k w
  refine ⟨(l ++ r).filter keep,fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_,?_⟩
  · intro x hx
    rw [List.count_filter (ok x hx)]
    simpa [Costs.after,Costs.point] using congrFun hw.1 x
  · intro x hx y hy hn
    rw [alternates_filter keep (ok x hx) (ok y hy), ← h.graph x y hn, Link, add_comm]
    refine ⟨fun hxy => ?_,D.edge_alternates hw x y⟩
    have := D.visits_force (visit x hx) (visit y hy) hxy
    have := D.pair x y hn
    omega

private theorem matched_word (D : SemiTransitive G) (h : MatchingOn G R mate)
    (hc : SemiTransitive.Closed G R) {k : ℕ} (hk : 2 ≤ k) (budget : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  by_cases he : R.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hy,inv,edge⟩ := h x hx
    have hs : D.Balanced {x,mate x} := by
      refine ⟨x,[mate x],1,by simp,by simp [edge.ne],rfl,?_⟩
      rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ edge.ne).mpr edge]
    have hr : MatchingOn G (R \ {x,mate x}) mate := by
      intro v hv
      obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
      obtain ⟨hm,hi,ha⟩ := h v hv'
      refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,ha⟩
      simp only [mem_insert,mem_singleton] at hn ⊢
      rintro (h₁|h₂)
      · exact hn (.inr (hi.symm.trans (congrArg mate h₁)))
      exact hn (.inl (hi.symm.trans ((congrArg mate h₂).trans inv)))
    have sub : {x,mate x} ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
    have eq := union_sdiff_of_subset sub
    have result := hs.finish hr (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
      (by rwa [eq]) hk (by rwa [eq])
    rwa [eq] at result
  rw [not_nonempty_iff_eq_empty.mp he]
  exact ⟨[], by constructor <;> simp⟩

/-- A permitted good odd tour and a matching on its complement suffice
for the half-order bound, even if the graph is disconnected. -/
theorem Candidate.word (h : Candidate G mate D T a) (orientation : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨E,U,b,maximal⟩ := h.longest
  let S := U.nodes.toFinset
  have hS : SemiTransitive.Closed G S := maximal.closed
  have hr : SemiTransitive.Closed G (univ \ S) := by
    intro x hx y hxy
    exact mem_sdiff.mpr ⟨mem_univ _,fun hy => (mem_sdiff.mp hx).2 (hS y hy x hxy.symm)⟩
  have hs : S.card = 2*b+1 :=
    (List.toFinset_card_of_nodup maximal.good.unique).trans maximal.good.size
  have hsub := card_le_univ S
  have hk : 2 ≤ Fintype.card V / 2 := by omega
  obtain ⟨l,hl⟩ := maximal.pad (show b ≤ Fintype.card V / 2 by omega)
  have budget : (univ \ S).card ≤ 2 * (Fintype.card V / 2) := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    omega
  obtain ⟨r,hrr⟩ := matched_word orientation maximal.rest hr hk budget
  have hd : Disjoint S (univ \ S) :=
    disjoint_left.mpr fun _ hx h' => (mem_sdiff.mp h').2 hx
  have hw : OnSet G univ (Fintype.card V / 2) (l ++ r) := by
    have eq := union_sdiff_of_subset (subset_univ S)
    exact eq ▸ hl.concat hrr hd hS hk
  have hc := fun x => hw.copies x (mem_univ x)
  refine ⟨l ++ r,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,hw.adj x (mem_univ x) y (mem_univ y) hne]

end
end OMA.S_wp_representation_c2.Obstruction

namespace OMA.S_wp_representation_c2
open Finset Obstruction
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : List V} {mate : V → V}

/-- Kitaev's half-order bound for a partition into matching edges and
odd graph cycles, at every order at least four. -/
theorem Represents.edges_and_odd_cycles (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (cycles : List (Tour V)) (odd : ∀ T ∈ cycles, T.OddCycle G)
    (unique : (cycles.flatMap Tour.nodes).Nodup)
    (matching : MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases he : Even (Fintype.card V)
  · exact hw.even_fractional hn he cycles odd unique matching
  have no : ¬ Even (cycles.flatMap Tour.nodes).length := by
    rintro ⟨n,hs⟩
    have hr := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ,List.toFinset_card_of_nodup unique] at hr
    have sub := card_le_univ (cycles.flatMap Tour.nodes).toFinset
    rw [List.toFinset_card_of_nodup unique] at sub
    obtain ⟨m,hm⟩ := hr
    exact he ⟨n+m,by omega⟩
  have ne : cycles ≠ [] := by
    rintro rfl
    exact no ⟨0,rfl⟩
  let D := hw.orientation
  rcases Tour.reduce_cycles D cycles ne odd unique with ⟨T,a,good,perm⟩|⟨T,U,a,b,ht,hu,perm⟩
  · have h : Candidate G mate D.costs T a := by
      refine ⟨?_,good,?_⟩
      · intro x y hne
        rw [Link,add_comm]
        exact D.pair_iff x y hne
      rwa [List.toFinset_eq_of_perm _ _ perm]
    exact h.word D hn
  have hl := perm.length_eq
  rw [List.length_append,ht.size,hu.size] at hl
  exact (no ⟨a+b+1,by omega⟩).elim

end OMA.S_wp_representation_c2

/- KitaevFractional -/
/-!
# Kitaev's half-order bound from fractional perfect matching weights

Apply Hall to the positive entries of a doubly stochastic array. Each
cycle of the resulting permutation either supplies an odd graph cycle
or splits into disjoint edges along its list of vertices.
-/

namespace OMA.S_wp_representation_c2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {S R : Finset V}

/-- A doubly stochastic array supported on graph edges gives an injective
choice of a neighbor at each vertex. The array need not be symmetric. -/
theorem neighbor_permutation [Fintype V] (p : V → V → ℝ)
    (nonneg : ∀ x y, 0 ≤ p x y)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (rows : ∀ x, ∑ y, p x y = 1) (cols : ∀ y, ∑ x, p x y = 1) :
    ∃ f : V → V, Function.Injective f ∧ ∀ x, G.Adj x (f x) := by
  let N (x : V) := univ.filter (fun y => 0 < p x y)
  have hall (U : Finset V) : U.card ≤ (U.biUnion N).card := by
    have eq (x) (hx : x ∈ U) : ∑ y ∈ U.biUnion N, p x y = 1 := by
      rw [← rows x]
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      exact (nonneg x y).antisymm' (le_of_not_gt fun h =>
        hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    have bound (y) : ∑ x ∈ U, p x y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x y)).trans_eq (cols y)
    have size : (U.card:ℝ) ≤ (U.biUnion N).card := by
      calc
        _ = ∑ x ∈ U, ∑ y ∈ U.biUnion N, p x y := by
          rw [sum_congr rfl eq]
          simp
        _ = ∑ y ∈ U.biUnion N, ∑ x ∈ U, p x y := sum_comm
        _ ≤ ∑ _y ∈ U.biUnion N, (1:ℝ) := sum_le_sum fun y _ => bound y
        _ = _ := by simp
    exact_mod_cast size
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,hf,fun x => support x (f x) (mem_filter.mp (he x)).2⟩

variable [DecidableEq V]

theorem MatchingOn.join (h : Disjoint S R)
    (ms : ∃ f, MatchingOn G S f) (mr : ∃ g, MatchingOn G R g) :
    ∃ m, MatchingOn G (S ∪ R) m := by
  obtain ⟨f,hf⟩ := ms
  obtain ⟨g,hg⟩ := mr
  refine ⟨fun x => if x ∈ S then f x else g x,?_⟩
  intro x hx
  rcases mem_union.mp hx with hs|hr
  · obtain ⟨hy,hi,he⟩ := hf x hs
    simp only [if_pos hs, if_pos hy]
    exact ⟨mem_union_left _ hy,hi,he⟩
  obtain ⟨hy,hi,he⟩ := hg x hr
  have hnx := disjoint_right.mp h hr
  have hny := disjoint_right.mp h hy
  simp only [if_neg hnx, if_neg hny]
  exact ⟨mem_union_right _ hy,hi,he⟩

theorem MatchingOn.pair {x y : V} (edge : G.Adj x y) :
    ∃ mate, MatchingOn G ({x,y} : Finset V) mate := by
  refine ⟨fun v => if v = x then y else x,?_⟩
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · simp [edge.ne.symm,edge]
  · simp [edge.ne.symm,edge.symm]

/-- Match consecutive pairs in an even path. -/
theorem even_chain (xs : List V) (unique : xs.Nodup)
    (path : List.IsChain G.Adj xs) (even : Even xs.length) :
    ∃ mate, MatchingOn G xs.toFinset mate := by
  match xs with
  | [] => exact ⟨id,by simp [MatchingOn]⟩
  | [x] =>
    obtain ⟨n,hn⟩ := even
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | x :: y :: xs =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp path
    have htail : List.IsChain G.Adj xs := tail.tail
    have hn := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2
    have hlen : Even xs.length := by
      obtain ⟨n,he⟩ := even
      simp only [List.length_cons] at he
      exact ⟨n-1,by omega⟩
    have rest := even_chain xs hn htail hlen
    have hd : Disjoint ({x,y} : Finset V) xs.toFinset := by
      simpa [disjoint_insert_left,disjoint_singleton_left] using
        (show x ∉ xs ∧ y ∉ xs by simp at unique; tauto)
    simpa using MatchingOn.join hd (MatchingOn.pair edge) rest

variable [Fintype V] {f : V → V}

open Function in
private theorem orbit (hf : Injective f) (edges : ∀ x ∈ S, G.Adj x (f x))
    (closed : ∀ x ∈ S, f x ∈ S) {u : V} (hu : u ∈ S) :
    ∃ vs : List V, (u :: vs).Nodup ∧ List.IsChain G.Adj ((u :: vs) ++ [u]) ∧
      (u :: vs).toFinset ⊆ S ∧
      (∀ x ∈ S \ (u :: vs).toFinset, f x ∈ S \ (u :: vs).toFinset) := by
  let k := minimalPeriod f u
  let xs := (List.range k).map (fun i => f^[i] u)
  have hp : 0 < k := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts u)
  have period : f^[k] u = u := isPeriodicPt_minimalPeriod f u
  have unique : xs.Nodup := by
    unfold xs
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (List.mem_range.mp hi) (List.mem_range.mp hj)).mp he
  have each (i : ℕ) : f^[i] u ∈ S := by
    induction i with
    | zero => exact hu
    | succ i ih => rw [iterate_succ_apply']; exact closed _ ih
  have chain : List.IsChain G.Adj (xs ++ [u]) := by
    have h : List.IsChain G.Adj ((List.range k.succ).map (fun i => f^[i] u)) := by
      rw [List.isChain_map, List.isChain_range_succ]
      intro i _
      rw [iterate_succ_apply']
      exact edges _ (each i)
    rw [List.range_succ, List.map_append, List.map_singleton, period] at h
    exact h
  have sub : xs.toFinset ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact each i
  have image : xs.toFinset.image f = xs.toFinset := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ hf).ge
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i+1)%k,List.mem_range.mpr
      (Nat.mod_lt _ hp),?_⟩)
    change f^[(i+1) % minimalPeriod f u] u = _
    rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']
  have shape : ∃ vs, xs = u :: vs := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    unfold xs
    rw [hn,List.range_succ_eq_map,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨vs,hvs⟩ := shape
  refine ⟨vs, hvs ▸ unique, hvs ▸ chain, hvs ▸ sub,?_⟩
  rw [← hvs]
  intro x hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨closed x hs,?_⟩
  intro he
  obtain ⟨y,hy,eq⟩ := mem_image.mp (show f x ∈ xs.toFinset.image f by rwa [image])
  exact hn (hf eq ▸ hy)

/-- Split a closed set of vertices under a permutation into odd graph cycles
and paired edges. The permutation must follow graph edges only on this set. -/
theorem partition_on (hf : Function.Injective f) (S : Finset V)
    (edges : ∀ x ∈ S, G.Adj x (f x)) (closed : ∀ x ∈ S, f x ∈ S) :
    ∃ (cycles : List (Tour V)) (mate : V → V),
      (∀ T ∈ cycles, T.OddCycle G) ∧ (cycles.flatMap Tour.nodes).Nodup ∧
      (cycles.flatMap Tour.nodes).toFinset ⊆ S ∧
      MatchingOn G (S \ (cycles.flatMap Tour.nodes).toFinset) mate := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨u,hu⟩ := ne
      obtain ⟨vs,unique,chain,sub,rest⟩ := orbit hf edges closed hu
      let T : Tour V := ⟨u,vs⟩
      let A := T.nodes.toFinset
      have lt : S \ A ⊂ S :=
        sdiff_ssubset sub ⟨u,List.mem_toFinset.mpr (List.mem_cons_self)⟩
      obtain ⟨cs,mate,odd,hn,hsub,hm⟩ := ih _ lt (fun x hx => edges x (mem_sdiff.mp hx).1) rest
      let B := (cs.flatMap Tour.nodes).toFinset
      have disjoint : Disjoint A B :=
        disjoint_left.mpr fun _ hx hb => (mem_sdiff.mp (hsub hb)).2 hx
      by_cases even : Even T.nodes.length
      · have adjacent : T.nodes.IsChain G.Adj := chain.left_of_append
        have matching := even_chain T.nodes unique adjacent even
        have hd : Disjoint A ((S \ A) \ B) :=
          disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 hx
        obtain ⟨m,h⟩ := MatchingOn.join hd matching ⟨mate,hm⟩
        have eq : A ∪ ((S \ A) \ B) = S \ B := by
          ext x
          simp only [mem_union,mem_sdiff]
          have h₁ : x ∈ A → x ∈ S := fun hx => sub hx
          have h₂ : x ∈ A → x ∉ B := fun hx => disjoint_left.mp disjoint hx
          tauto
        rw [eq] at h
        exact ⟨cs,m,odd,hn,hsub.trans sdiff_subset,h⟩
      have size : 1 < T.nodes.length := by
        change 1 < (u :: vs).length
        cases vs with
        | nil => exact ((List.isChain_cons_cons.mp chain).1.ne rfl).elim
        | cons => simp
      have neq : T.nodes.length ≠ T.nodes.length / 2 + T.nodes.length / 2 :=
        fun h => even ⟨_,h⟩
      have ho : T.OddCycle G := ⟨⟨T.nodes.length / 2,by omega,by omega⟩,unique,chain⟩
      refine ⟨T :: cs,mate,?_,?_,?_,?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl|h
        · exact ho
        exact odd _ h
      · rw [List.flatMap_cons,List.nodup_append']
        exact ⟨unique,hn,fun x hx hy =>
          disjoint_left.mp disjoint (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)⟩
      · rw [List.flatMap_cons,List.toFinset_append]
        exact union_subset sub (hsub.trans sdiff_subset)
      · rw [List.flatMap_cons,List.toFinset_append, Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left']
        exact hm
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨[],id,by simp,by simp,by simp,by simp [MatchingOn]⟩

/-- An injection along graph edges splits into odd graph cycles and
a matching of all remaining vertices. -/
theorem partition_of_permutation (hf : Function.Injective f) (edges : ∀ x, G.Adj x (f x)) :
    ∃ (cycles : List (Tour V)) (mate : V → V),
      (∀ T ∈ cycles, T.OddCycle G) ∧ (cycles.flatMap Tour.nodes).Nodup ∧
      MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨cycles,mate,odd,unique,_,matching⟩ := partition_on hf univ (fun x _ => edges x) (by simp)
  exact ⟨cycles,mate,odd,unique,matching⟩

variable {w : List V}

theorem Represents.doubly_stochastic (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (p : V → V → ℝ) (nonneg : ∀ x y, 0 ≤ p x y)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (rows : ∀ x, ∑ y, p x y = 1) (cols : ∀ y, ∑ x, p x y = 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨_,hf,edges⟩ := neighbor_permutation p nonneg support rows cols
  obtain ⟨cycles,_,odd,unique,matching⟩ := partition_of_permutation hf edges
  exact hw.edges_and_odd_cycles hn cycles odd unique matching

/-- A perfect fractional matching suffices for Kitaev's half-order bound.
Weights are symmetric, supported on edges and sum to one at each vertex. -/
theorem Represents.fractional_matching (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (p : V → V → ℝ) (nonneg : ∀ x y, 0 ≤ p x y) (symm : ∀ x y, p x y = p y x)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (unit : ∀ x, ∑ y, p x y = 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  refine hw.doubly_stochastic hn p nonneg support unit fun y => ?_
  exact (sum_congr rfl fun x _ => symm x y).trans (unit y)

end
end OMA.S_wp_representation_c2

/- KitaevSurplus -/
/-!
# The initial surplus decomposition for Kitaev's question

Minimize the cardinality of a set of maximum surplus over *all* sets.
Removing its internal neighbors proves independence. The same optimization
gives the strict Hall condition toward the set and the ordinary Hall
condition on the remaining graph.
-/

namespace OMA.S_wp_representation_c2
open Finset
open scoped Classical
noncomputable section

namespace Surplus

variable {V : Type} {G : SimpleGraph V} {S X T : Finset V}

/-- Neighbors of U restricted to A. -/
def neighborsIn (G : SimpleGraph V) (A U : Finset V) : Finset V :=
  A.filter fun y => ∃ x ∈ U, G.Adj x y

theorem mem_within {x : V} : x ∈ neighborsIn G X S ↔ x ∈ X ∧ ∃ y ∈ S, G.Adj y x :=
  mem_filter

variable [DecidableEq V]

/-- Hall in the form used both for matching into the independent set
and for covering the remainder by cycles. -/
theorem hall_matching (hall : ∀ U ⊆ S, U.card ≤ (neighborsIn G X U).card) :
    ∃ f : S → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x) := by
  let N (s : S) := neighborsIn G X {s.val}
  have bound (U : Finset S) : U.card ≤ (U.biUnion N).card := by
    have sub : U.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.property
    have eq : neighborsIn G X (U.image Subtype.val) = U.biUnion N := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, y, hy, e⟩ := mem_within.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨u,hu,mem_within.mpr ⟨h,_,mem_singleton_self _,e⟩⟩
      intro hx
      obtain ⟨u,hu,he⟩ := mem_biUnion.mp hx
      obtain ⟨h,y,hy,e⟩ := mem_within.mp he
      rw [mem_singleton.mp hy] at e
      exact mem_within.mpr ⟨h,_,mem_image_of_mem _ hu,e⟩
    have h := hall _ sub
    rwa [eq, card_image_of_injective _ Subtype.val_injective] at h
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp bound
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨h,z,hz,e⟩ := mem_within.mp (he x)
  rw [mem_singleton.mp hz] at e
  exact ⟨h,e⟩

variable [Fintype V]

theorem cycles (hall : ∀ U ⊆ T, U.card ≤ (neighborsIn G T U).card) :
    ∃ (cs : List (Tour V)) (mate : V → V),
      (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
      (cs.flatMap Tour.nodes).toFinset ⊆ T ∧
      MatchingOn G (T \ (cs.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨f,hf,he⟩ := hall_matching hall
  let g (x : V) : V := if hx : x ∈ T then f ⟨x,hx⟩ else x
  have inj : Function.Injective g := by
    intro x y h
    unfold g at h
    by_cases hx : x ∈ T
    · rw [dif_pos hx] at h
      by_cases hy : y ∈ T
      · rw [dif_pos hy] at h
        exact congrArg Subtype.val (hf h)
      rw [dif_neg hy] at h
      exact (hy (h ▸ (he ⟨x,hx⟩).1)).elim
    rw [dif_neg hx] at h
    by_cases hy : y ∈ T
    · rw [dif_pos hy] at h
      exact (hx (h.symm ▸ (he ⟨y,hy⟩).1)).elim
    rwa [dif_neg hy] at h
  apply partition_on inj T
  · intro x hx
    unfold g
    rw [dif_pos hx]
    exact (he ⟨x,hx⟩).2
  intro x hx
  unfold g
  rw [dif_pos hx]
  exact (he ⟨x,hx⟩).1

/-- The full open neighborhood, including internal neighbors. -/
def neighbors (G : SimpleGraph V) (X : Finset V) := neighborsIn G univ X

omit [DecidableEq V] in
theorem mem_neighbors {x : V} : x ∈ neighbors G X ↔ ∃ y ∈ X, G.Adj y x := by
  simp only [neighbors,mem_within,mem_univ,true_and]

/-- A smallest set of maximum surplus. The comparisons use natural
addition to express inequalities of signed differences. -/
structure Optimum (G : SimpleGraph V) (X : Finset V) : Prop where
  maximal : ∀ U : Finset V, U.card + (neighbors G X).card ≤ X.card + (neighbors G U).card
  least : ∀ U : Finset V, X.card + (neighbors G U).card ≤ U.card + (neighbors G X).card →
    X.card ≤ U.card

omit [DecidableEq V] in
theorem exists_optimum (G : SimpleGraph V) : ∃ X, Optimum G X := by
  let score (U : Finset V) : ℤ := (U.card : ℤ) - (neighbors G U).card
  obtain ⟨Y,_,hY⟩ := exists_max_image (univ : Finset (Finset V)) score univ_nonempty
  let top := univ.filter fun U => score Y ≤ score U
  have htop : top.Nonempty := ⟨Y,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨X,hX,hsmall⟩ := exists_min_image top card htop
  have h := (mem_filter.mp hX).2
  refine ⟨X,?_,?_⟩
  · intro U
    have he := (hY U (mem_univ _)).trans h
    unfold score at he
    omega
  intro U hu
  refine hsmall U (mem_filter.mpr ⟨mem_univ _,h.trans ?_⟩)
  unfold score
  omega

namespace Optimum

/-- Internal neighbors can be deleted without decreasing the surplus. -/
theorem disjoint (h : Optimum G X) : Disjoint X (neighbors G X) := by
  let S := neighbors G X
  have sub : neighbors G (X \ S) ⊆ S \ X := by
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    obtain ⟨xX,xS⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨x,xX,e⟩,
      fun yX => xS (mem_neighbors.mpr ⟨y,yX,e.symm⟩)⟩
  have size : X.card ≤ (X \ S).card := by
    apply h.least
    change X.card + _ ≤ _ + S.card
    have h₁ := card_sdiff_add_card_inter X S
    have h₂ := card_sdiff_add_card_inter S X
    rw [inter_comm S X] at h₂
    have h₃ := card_le_card sub
    omega
  exact sdiff_eq_self_iff_disjoint.mp (eq_of_subset_of_card_le sdiff_subset size)

theorem independent (h : Optimum G X) : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y := by
  intro x hx y hy e
  exact disjoint_left.mp h.disjoint hy (mem_neighbors.mpr ⟨x,hx,e⟩)

theorem strict_hall (h : Optimum G X) (U : Finset V)
    (sub : U ⊆ neighbors G X) (ne : U.Nonempty) :
    U.card < (neighborsIn G X U).card := by
  let Y := neighborsIn G X U
  let S := neighbors G X
  have hY : Y ⊆ X := filter_subset _ _
  have hs : neighbors G (X \ Y) ⊆ S \ U := by
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    obtain ⟨xX,xY⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨x,xX,e⟩,
      fun yU => xY (mem_within.mpr ⟨xX,y,yU,e.symm⟩)⟩
  have hm := h.maximal (X \ Y)
  have hc := card_le_card hs
  have hc' := card_le_card hY
  have hu := card_le_card sub
  have hp := card_pos.mpr ne
  rw [card_sdiff_of_subset (show U ⊆ S from sub)] at hc
  change (X \ Y).card + S.card ≤ _ at hm
  change U.card ≤ S.card at hu
  change U.card < Y.card
  have eq := card_sdiff_of_subset hY
  by_contra! hlo
  have h' := h.least (X \ Y) (by change _ ≤ _ + S.card; omega)
  omega

theorem matching (h : Optimum G X) :
    ∃ f : neighbors G X → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x) := by
  apply hall_matching
  intro U hU
  by_cases ne : U.Nonempty
  · exact (h.strict_hall _ hU ne).le
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

/-- Outside X and its neighbors, any Hall violation would increase
the surplus after adjoining the violating set to X. -/
theorem outside_hall (h : Optimum G X) :
    let R := univ \ (X ∪ neighbors G X)
    ∀ U ⊆ R, U.card ≤ (neighborsIn G R U).card := by
  intro R U hU
  have hx (x) (hu : x ∈ U) := (mem_sdiff.mp (hU hu)).2
  have hd : Disjoint X U :=
    disjoint_left.mpr fun x xX xU => hx x xU (mem_union_left _ xX)
  have sub : neighbors G (X ∪ U) ⊆ neighbors G X ∪ neighborsIn G R U := by
    intro y hy
    obtain ⟨x,hx',e⟩ := mem_neighbors.mp hy
    rcases mem_union.mp hx' with xX|xU
    · exact mem_union_left _ (mem_neighbors.mpr ⟨x,xX,e⟩)
    by_cases n : y ∈ neighbors G X
    · exact mem_union_left _ n
    have ny : y ∉ X := fun yX =>
      hx x xU (mem_union_right _ (mem_neighbors.mpr ⟨y,yX,e.symm⟩))
    exact mem_union_right _ (mem_within.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,fun hu => (mem_union.mp hu).elim ny n⟩,x,xU,e⟩)
  have hm := h.maximal (X ∪ U)
  rw [card_union_of_disjoint hd] at hm
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem outside_partition (h : Optimum G X) :
    let R := univ \ (X ∪ neighbors G X)
    ∃ (cs : List (Tour V)) (mate : V → V),
      (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
      (cs.flatMap Tour.nodes).toFinset ⊆ R ∧
      MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate :=
  cycles h.outside_hall

end Optimum

/-- The initial partition for the surplus reduction. S is the open
neighborhood of X and R the complement of their union. -/
theorem initial_partition (G : SimpleGraph V) :
    ∃ X : Finset V,
      let S := neighbors G X
      let R := univ \ (X ∪ S)
      Optimum G X ∧ (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) ∧
      (∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card) ∧
      (∃ f : S → V, Function.Injective f ∧ ∀ x, f x ∈ X ∧ G.Adj x.val (f x)) ∧
      ∃ (cs : List (Tour V)) (mate : V → V),
        (∀ C ∈ cs, C.OddCycle G) ∧ (cs.flatMap Tour.nodes).Nodup ∧
        (cs.flatMap Tour.nodes).toFinset ⊆ R ∧
        MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨X,h⟩ := exists_optimum G
  exact ⟨X,h,h.independent,h.strict_hall,h.matching,h.outside_partition⟩

end Surplus

open Surplus

/-- At zero surplus the whole graph has a partition into edges and
odd cycles, hence the half-order bound. -/
theorem Represents.zero_surplus {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (hz : ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) →
      X.card ≤ (neighbors G X).card) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨X,h⟩ := exists_optimum G
  have emp : neighbors G ∅ = ∅ := by ext x; simp [mem_neighbors]
  have e : X = ∅ := by
    have hx := h.least ∅ (by simpa [emp] using hz X h.independent)
    simpa using hx
  subst X
  have p := h.outside_partition
  simp only [emp,union_empty,sdiff_empty] at p
  obtain ⟨cs,_,odd,unique,_,matching⟩ := p
  exact hw.edges_and_odd_cycles hn cs odd unique matching

end
end OMA.S_wp_representation_c2

/- KitaevForest -/
/-!
# Growing an alternating forest in the surplus reduction

The roots are the unmatched vertices on the independent side. A growth
step uses one new label to connect an old vertex to the label's partner.
Strict Hall guarantees a step until all labels have been used.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {R A B X S : Finset V} {x y s : V}

/-- A forest on A grown from roots R using the labels in B. -/
inductive Grown (G : SimpleGraph V) (R : Finset V) : Finset V → Finset V → Prop
  | roots : Grown G R R ∅
  | branch {A B : Finset V} {x y s : V} (prev : Grown G R A B)
      (old : x ∈ A) (fresh : y ∉ A) (unused : s ∉ B)
      (left : G.Adj x s) (right : G.Adj s y) :
      Grown G R (insert y A) (insert s B)

theorem Grown.size (h : Grown G R A B) : A.card = R.card + B.card := by
  induction h with
  | roots => simp
  | branch _ _ hy hs _ _ ih =>
    rw [card_insert_of_notMem hy,card_insert_of_notMem hs,ih,Nat.add_assoc]

/-- A nonempty set of unused labels must have a neighbor already reached. -/
private theorem bridge
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    (a : A ⊆ X) (b : B ⊆ S) (size : X.card + B.card = A.card + S.card)
    (ne : (S \ B).Nonempty) :
    ∃ s ∈ S \ B, ∃ x ∈ A, G.Adj x s := by
  by_contra fail
  have sub : neighborsIn G X (S \ B) ⊆ X \ A := by
    intro x hx
    obtain ⟨hx,s,hs,e⟩ := mem_within.mp hx
    exact mem_sdiff.mpr ⟨hx,fun xa => fail ⟨s,hs,x,xa,e.symm⟩⟩
  have h := (strict _ sdiff_subset ne).trans_le (card_le_card sub)
  rw [card_sdiff_of_subset b,card_sdiff_of_subset a] at h
  omega

private theorem grow {A B : Finset V}
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    {f : S → V} (inj : Function.Injective f) (edges : ∀ t, f t ∈ X ∧ G.Adj t.val (f t))
    (start : Grown G R A B) (a : A ⊆ X) (b : B ⊆ S)
    (size : X.card + B.card = A.card + S.card)
    (fresh : ∀ t : S, t.val ∉ B → f t ∉ A) :
    Grown G R X S := by
  by_cases ne : (S \ B).Nonempty
  · obtain ⟨s,hs,x,hx,e⟩ := bridge strict a b size ne
    obtain ⟨inS,outB⟩ := mem_sdiff.mp hs
    let t : S := ⟨s,inS⟩
    have outA := fresh t outB
    have step := start.branch hx outA outB e (edges t).2
    refine grow strict inj edges step (insert_subset (edges t).1 a)
      (insert_subset inS b) ?_ ?_
    · rw [card_insert_of_notMem outA,card_insert_of_notMem outB]
      omega
    intro u hu hy
    rcases mem_insert.mp hy with h|h
    · exact hu (mem_insert.mpr (.inl (congrArg Subtype.val (inj h))))
    exact fresh u (fun h' => hu (mem_insert_of_mem h')) h
  have eq : B = S := Subset.antisymm b fun u hu => by
    by_contra hn
    exact ne ⟨u,mem_sdiff.mpr ⟨hu,hn⟩⟩
  subst B
  have eq' : A = X := eq_of_subset_of_card_le a (by omega)
  rwa [eq'] at start
termination_by S.card - B.card
decreasing_by
  rw [card_insert_of_notMem outB]
  have hcard := card_le_card (insert_subset inS b)
  rw [card_insert_of_notMem outB] at hcard
  omega

/-- The forest exists for every matching that saturates S. Its roots
are exactly the vertices omitted by that matching. -/
theorem forest_of_matching
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    {f : S → V} (inj : Function.Injective f) (edges : ∀ t, f t ∈ X ∧ G.Adj t.val (f t)) :
    Grown G (X \ univ.image f) X S := by
  have sub : univ.image f ⊆ X := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact (edges t).1
  refine grow strict inj edges .roots sdiff_subset (empty_subset _) ?_ ?_
  · have h := card_le_card sub
    rw [card_sdiff_of_subset sub,card_empty,card_image_of_injective _ inj,
      card_univ,Fintype.card_coe]
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
    omega
  exact fun t _ h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ t))

variable [Fintype V]

theorem Optimum.forest (h : Optimum G X) :
    ∃ R, Grown G R X (neighbors G X) ∧ X.card = R.card + (neighbors G X).card := by
  obtain ⟨_,inj,edges⟩ := h.matching
  have h' := forest_of_matching h.strict_hall inj edges
  exact ⟨_,h',h'.size⟩

theorem Optimum.tree (h : Optimum G X) (one : X.card = (neighbors G X).card + 1) :
    ∃ r, Grown G {r} X (neighbors G X) := by
  obtain ⟨R,t,size⟩ := h.forest
  obtain ⟨r,hr⟩ := card_eq_one.mp (show R.card = 1 by omega)
  exact ⟨r,hr ▸ t⟩

omit [Fintype V]

variable {D : Costs V} {a : V} {d : ℤ}

/-- A path with 2k+1 vertices and cost k+d before the closing step.
The remaining vertices can be paired along graph edges. -/
def Route (G : SimpleGraph V) (D : Costs V) (A : Finset V) (x y : V) (d : ℤ) : Prop :=
  ∃ (vs : List V) (k : ℕ), (x :: vs).Nodup ∧ (x :: vs).toFinset ⊆ A ∧
    y ∈ x :: vs ∧ (x = y → vs = []) ∧ vs.length = 2*k ∧
    (∀ z, G.Adj y z → List.IsChain G.Adj ((x :: vs) ++ [z])) ∧
    (∀ z, (D.cost x z vs : ℤ) = k + d + D.c z y) ∧
    ∃ f, MatchingOn G (A \ (x :: vs).toFinset) f

namespace Route

private theorem single (hx : x ∈ A) (rest : ∃ f, MatchingOn G (A \ {x}) f) :
    Route G D A x x 0 := by
  refine ⟨[],0,by simp,by simp [hx],by simp,fun _ => rfl,rfl,?_,?_,by simpa using rest⟩
  · intro z e
    exact List.isChain_cons_cons.mpr ⟨e,.singleton _⟩
  intro z
  simp [Costs.cost]

private theorem off_path (h : Route G D A x a d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj s y) :
    Route G D (insert y (insert s A)) x a d := by
  obtain ⟨vs,k,hn,sub,ha,hx,len,path,price,rest⟩ := h
  refine ⟨vs,k,hn,sub.trans ((subset_insert _ _).trans (subset_insert _ _)),ha,hx,
    len,path,price,?_⟩
  have hd : Disjoint ({s,y} : Finset V) (A \ (x :: vs).toFinset) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hvA := (mem_sdiff.mp hv').1
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hs hvA
    exact hy hvA
  have eq : insert y (insert s A) \ (x :: vs).toFinset =
      {s,y} ∪ (A \ (x :: vs).toFinset) := by
    ext v
    have h := @sub v
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    grind
  rw [eq]
  exact MatchingOn.join hd (MatchingOn.pair e) rest

private theorem new_single (h : Route G D A a a d) (ha : a ∈ A)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) y y 0 := by
  obtain ⟨vs,_,_,_,_,hx,_,_,_,rest⟩ := h
  simp only [hx rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq] at rest
  have hd : Disjoint ({a,s} : Finset V) (A \ {a}) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact (mem_sdiff.mp hv').2 (mem_singleton_self _)
    exact hs (mem_sdiff.mp hv').1
  have eq : insert y (insert s A) \ {y} = {a,s} ∪ (A \ {a}) := by
    have ne := e'.ne
    ext v
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    grind
  apply single (mem_insert_self _ _)
  rw [eq]
  exact MatchingOn.join hd (MatchingOn.pair e) rest

private theorem remainder (A P : Finset V) (hs : s ∉ A) (hy : y ∉ A) :
    insert y (insert s A) \ insert y (insert s P) = A \ P := by
  ext v
  simp only [mem_sdiff,mem_insert]
  grind

omit [DecidableEq V] in
private theorem cost_append (D : Costs V) (x s y z : V) (vs : List V) :
    D.cost x z (vs ++ [s,y]) = D.cost x s vs + D.c y s + D.c z y := by
  induction vs generalizing x with
  | nil => simp [Costs.cost,add_assoc]
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem extend (h : Route G D A x a d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) x y (d + D.c s a + D.c y s - 1) := by
  obtain ⟨vs,k,hn,sub,_,_,len,path,price,rest⟩ := h
  have fresh (v) (hv : v ∉ A) : v ∉ x :: vs :=
    fun he => hv (sub (List.mem_toFinset.mpr he))
  have eq : (x :: (vs ++ [s,y])).toFinset = insert y (insert s (x :: vs).toFinset) := by
    ext v
    simp [or_left_comm]
  refine ⟨vs ++ [s,y],k+1,?_,?_,by simp,?_,?_,?_,?_,?_⟩
  · change ((x :: vs) ++ [s,y]).Nodup
    refine List.nodup_append'.mpr ⟨hn,by simp [e'.ne],?_⟩
    intro v hv hv'
    rcases List.mem_cons.mp hv' with rfl|hv'
    · exact fresh _ hs hv
    exact fresh _ hy ((List.mem_singleton.mp hv') ▸ hv)
  · rw [eq]
    exact insert_subset_insert _ (insert_subset_insert _ sub)
  · intro he
    exact (hy (he ▸ sub (List.mem_toFinset.mpr List.mem_cons_self))).elim
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · intro z ez
    change List.IsChain G.Adj (((x :: vs) ++ [s,y]) ++ [z])
    rw [List.append_assoc]
    exact List.isChain_append_cons_cons.mpr
      ⟨path _ e,e',List.isChain_cons_cons.mpr ⟨ez,.singleton _⟩⟩
  · intro z
    rw [cost_append]
    have h := price s
    omega
  rw [eq]
  rw [remainder _ _ hs hy]
  exact rest

private theorem prepend (h : Route G D A a x d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) y x (d + D.c s y + D.c a s - 1) := by
  obtain ⟨vs,k,hn,sub,hx,_,len,path,price,rest⟩ := h
  have fresh (v) (hv : v ∉ A) : v ∉ a :: vs :=
    fun he => hv (sub (List.mem_toFinset.mpr he))
  refine ⟨s :: a :: vs,k+1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun he => (List.mem_cons.mp he).elim e'.ne.symm (fresh _ hy),
      List.nodup_cons.mpr ⟨fresh _ hs,hn⟩⟩
  · rw [List.toFinset_cons,List.toFinset_cons]
    exact insert_subset_insert _ (insert_subset_insert _ sub)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  · exact fun he => (hy (he.symm ▸ sub (List.mem_toFinset.mpr hx))).elim
  · simp only [List.length_cons]
    omega
  · intro z ez
    exact List.isChain_cons_cons.mpr
      ⟨e'.symm,List.isChain_cons_cons.mpr ⟨e.symm,path _ ez⟩⟩
  · intro z
    simp only [Costs.cost]
    have h := price z
    omega
  rw [List.toFinset_cons,List.toFinset_cons]
  rw [remainder _ _ hs hy]
  exact rest

end Route

/-- Give the root potential zero and determine each new potential from
the two graph edges of the branch. This simultaneously constructs the
path and a matching off it for every ordered pair of tree vertices. -/
theorem Grown.routes {r : V} (D : SemiTransitive G)
    (h : Grown G {r} X S) (disj : Disjoint X S) :
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, Route G D.costs (X ∪ S) x y (g x - g y) := by
  induction h with
  | roots =>
    refine ⟨fun _ => 0,?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy,sub_self,union_empty]
    exact Route.single (mem_singleton_self _) ⟨id,by simp [MatchingOn]⟩
  | @branch A B a y s _ ha hy hs left right ih =>
    have sep : Disjoint A B := disj.mono (subset_insert _ _) (subset_insert _ _)
    have sy : y ∉ A ∪ B := fun h => (mem_union.mp h).elim hy
      (fun h' => disjoint_left.mp disj (mem_insert_self _ _) (mem_insert_of_mem h'))
    have ss : s ∉ A ∪ B := fun h => (mem_union.mp h).elim
      (fun h' => disjoint_right.mp disj (mem_insert_self _ _) (mem_insert_of_mem h')) hs
    obtain ⟨g,paths⟩ := ih sep
    let g' (v) := if v = y then g a + 1 - D.costs.c s a - D.costs.c y s else g v
    have old (x) (h : x ∈ A) : g' x = g x :=
      if_neg (show x ≠ y from fun e => hy (e ▸ h))
    have new : g' y = g a + 1 - D.costs.c s a - D.costs.c y s := if_pos rfl
    have seteq : insert y A ∪ insert s B = insert y (insert s (A ∪ B)) := by
      ext v
      simp only [mem_union,mem_insert]
      tauto
    rw [seteq]
    refine ⟨g',?_⟩
    intro u hu0 v hv0
    rcases mem_insert.mp hu0 with rfl|hu
    · rcases mem_insert.mp hv0 with rfl|hv
      · rw [sub_self]
        exact (paths a ha a ha).new_single (mem_union_left _ ha) ss sy left right
      have he := (D.pair_iff a s left.ne).mpr left
      have he' := (D.pair_iff s _ right.ne).mpr right
      rw [new,old _ hv]
      have step := (paths a ha v hv).prepend ss sy left right
      convert step using 1
      omega
    rcases mem_insert.mp hv0 with rfl|hv
    · rw [old _ hu,new]
      have step := (paths u hu a ha).extend ss sy left right
      convert step using 1
      omega
    rw [old _ hu,old _ hv]
    exact (paths u hu v hv).off_path ss sy right

/-- Either a path closes to a good odd tour, leaving a matching, or
the potentials normalize all mutual costs on X to one. -/
theorem Grown.outcomes {r : V} (D : SemiTransitive G)
    (h : Grown G {r} X S) (disj : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) :
    (∃ (T : Tour V) (k : ℕ), Tour.Good D.costs T k ∧ T.nodes.toFinset ⊆ X ∪ S ∧
      ∃ f, MatchingOn G ((X ∪ S) \ T.nodes.toFinset) f) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  obtain ⟨g,paths⟩ := h.routes D disj
  by_cases cheap : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (D.costs.c x y : ℤ) ≤ g y - g x
  · obtain ⟨x,hx,y,hy,ne,low⟩ := cheap
    obtain ⟨vs,k,hn,sub,last,_,len,_,price,rest⟩ := paths x hx y hy
    have hp : 0 < k := by
      by_contra! hk
      have he := List.length_eq_zero_iff.mp (show vs.length = 0 by omega)
      rw [he] at last
      exact ne (List.mem_singleton.mp last).symm
    refine .inl ⟨⟨x,vs⟩,k,⟨hn,?_,hp,?_⟩,sub,rest⟩
    · change (x :: vs).length = 2*k+1
      rw [List.length_cons,len]
    change D.costs.cost x x vs ≤ k
    have p := price x
    omega
  refine .inr ⟨g,?_⟩
  intro x hx y hy ne
  have hxy : g y - g x < (D.costs.c x y : ℤ) :=
    lt_of_not_ge fun he => cheap ⟨x,hx,y,hy,ne,he⟩
  have hyx : g x - g y < (D.costs.c y x : ℤ) :=
    lt_of_not_ge fun he => cheap ⟨y,hy,x,hx,ne.symm,he⟩
  have eq : D.costs.c x y + D.costs.c y x = 2 :=
    (D.costs.pair x y ne).resolve_left (fun he => ind x hx y hy ((D.pair_iff x y ne).mp he))
  omega

theorem Optimum.one [Fintype V] (D : SemiTransitive G)
    (h : Optimum G X) (one : X.card = (neighbors G X).card + 1) :
    (∃ (T : Tour V) (k : ℕ), Tour.Good D.costs T k ∧ T.nodes.toFinset ⊆ X ∪ neighbors G X ∧
      ∃ f, MatchingOn G ((X ∪ neighbors G X) \ T.nodes.toFinset) f) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  obtain ⟨_,tree⟩ := h.tree one
  exact tree.outcomes D h.disjoint h.independent

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevTreeTour -/
/-!
# Finishing the good-tour outcome of an alternating tree

One additional good tour can be combined with a partition into edges and
odd graph cycles. The tour's closing step need not be a graph edge.
-/

namespace OMA.S_wp_representation_c2
open Finset Obstruction
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D : SemiTransitive G} {T : Tour V} {k : ℕ} {xs : List V}

omit [DecidableEq V] in
/-- Add a good tour before reducing the odd graph cycles. -/
theorem Tour.Good.reduce (h : Tour.Good D.costs T k) (cs : List (Tour V))
    (odd : ∀ C ∈ cs, C.OddCycle G) (unique : (T.nodes ++ cs.flatMap Tour.nodes).Nodup) :
    Tour.Reduced D.costs (T.nodes ++ cs.flatMap Tour.nodes) := by
  by_cases empty : cs = []
  · subst cs
    exact .inl ⟨T,k,h,by simp⟩
  rcases Tour.reduce_cycles D cs empty odd (List.nodup_append'.mp unique).2.1 with
    ⟨S,a,hs,p⟩|⟨S,U,a,b,hs,hu,p⟩
  · exact .inr ⟨T,S,k,a,h,hs,(List.Perm.refl _).append p⟩
  have perm : (T.nodes ++ S.nodes ++ U.nodes).Perm (T.nodes ++ cs.flatMap Tour.nodes) := by
    rw [List.append_assoc]
    exact (List.Perm.refl _).append p
  obtain ⟨W,hw,hg⟩ := Tour.triple_good h hs hu (perm.nodup_iff.mpr unique)
  exact .inl ⟨W,_,hg,hw.trans perm⟩

variable [Fintype V] {mate : V → V}

/-- Finish either possible result of the triple joins. With two tours
the matching on the remaining vertices implies that the order is even. -/
theorem Tour.Reduced.word (h : Tour.Reduced D.costs xs) (hn : 4 ≤ Fintype.card V)
    (unique : xs.Nodup) (matching : MatchingOn G (univ \ xs.toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases h with ⟨U,a,hu,p⟩|⟨U,W,a,b,hu,hw,p⟩
  · have cand : Candidate G mate D.costs U a := by
      refine ⟨?_,hu,?_⟩
      · intro x y hne
        rw [Link,add_comm]
        exact D.pair_iff x y hne
      rwa [List.toFinset_eq_of_perm _ _ p]
    exact cand.word D hn
  have lu : 2 ≤ U.nodes.length := by rw [hu.size]; have := hu.positive; omega
  have lw : 2 ≤ W.nodes.length := by rw [hw.size]; have := hw.positive; omega
  obtain ⟨Z,hz,price⟩ := Tour.pair_rule D.costs U W lu lw hw.unique
  have perm := hz.trans p
  have len := p.length_eq
  rw [List.length_append,hu.size,hw.size] at len
  have size : xs.toFinset.card = 2*(a+b+1) := by
    rw [List.toFinset_card_of_nodup unique]
    omega
  have balance : D.Balanced xs.toFinset := by
    refine ⟨Z.root,Z.tail,a+b+1,?_,size,?_,?_⟩
    · intro x
      rw [List.mem_toFinset]
      exact perm.mem_iff.symm
    · have hlen := perm.length_eq
      rw [Tour.nodes,List.length_cons] at hlen
      omega
    change Z.price D.costs ≤ a+b+1
    have := hu.cheap
    have := hw.cheap
    omega
  have eq := union_sdiff_of_subset (subset_univ xs.toFinset)
  have budget : (xs.toFinset ∪ (univ \ xs.toFinset)).card ≤ 2*(Fintype.card V / 2) := by
    obtain ⟨m,hm⟩ := matching.even
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at hm
    have sub := card_le_univ xs.toFinset
    rw [eq,card_univ]
    omega
  obtain ⟨out,word⟩ := balance.finish matching
    (disjoint_left.mpr fun _ hx hr => (mem_sdiff.mp hr).2 hx)
    (by rw [eq]; simp [SemiTransitive.Closed]) (by omega) budget
  rw [eq] at word
  have hc := fun x => word.copies x (mem_univ x)
  refine ⟨out,hc,fun x => List.count_pos_iff.mp (by rw [hc]; omega),fun x y hne => ?_⟩
  rw [← alternates_iff hne,word.adj x (mem_univ x) y (mem_univ y) hne]

/-- A good tour and a matching in A, with a partition into odd cycles
and edges on its complement, give the half-order bound. -/
theorem Tour.Good.word {A : Finset V} {f : V → V}
    (h : Tour.Good D.costs T k) (hn : 4 ≤ Fintype.card V)
    (inside : T.nodes.toFinset ⊆ A) (paired : MatchingOn G (A \ T.nodes.toFinset) f)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (outside : (cs.flatMap Tour.nodes).toFinset ⊆ univ \ A)
    (rest : MatchingOn G ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  have all : (T.nodes ++ cs.flatMap Tour.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨h.unique,unique,?_⟩
    intro x hx hx'
    exact (mem_sdiff.mp (outside (List.mem_toFinset.mpr hx'))).2 (inside (List.mem_toFinset.mpr hx))
  have hd : Disjoint (A \ T.nodes.toFinset) ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) :=
    disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (mem_sdiff.mp hx).1
  obtain ⟨m,hm⟩ := MatchingOn.join hd ⟨f,paired⟩ ⟨mate,rest⟩
  refine (h.reduce cs odd all).word hn all (mate := m) ?_
  have eq : univ \ (T.nodes ++ cs.flatMap Tour.nodes).toFinset =
      (A \ T.nodes.toFinset) ∪ ((univ \ A) \ (cs.flatMap Tour.nodes).toFinset) := by
    rw [List.toFinset_append]
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∈ A := fun hx => inside hx
    have h₂ : x ∈ (cs.flatMap Tour.nodes).toFinset → x ∉ A := fun hx =>
      (mem_sdiff.mp (outside hx)).2
    simp only [mem_sdiff,mem_union,mem_univ]
    tauto
  rwa [eq]

namespace Surplus

/-- In the surplus-one case, only the simultaneous-source outcome of
the tree argument remains after the good-tour construction. -/
theorem Optimum.one_reduction {X : Finset V} (h : Optimum G X)
    (one : X.card = (neighbors G X).card + 1) (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  rcases h.one D one with ⟨_,_,good,inside,_,paired⟩|potentials
  · obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
    exact .inl (good.word hn inside paired cs odd unique sub rest)
  exact .inr potentials

/-- The potential shift preserves the entire graph and all tour prices.
The independent letters become sources in the zero-cost order. -/
structure SourceMatrix (G : SimpleGraph V) (A : Finset V) (D E : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (E.c x y + E.c y x = 1 ↔ G.Adj x y)
  tours : ∀ U : Tour V, U.price E = U.price D
  incoming : ∀ a ∈ A, ∀ y, a ≠ y → 1 ≤ E.c a y
  outgoing : ∀ a ∈ A, ∀ y, G.Adj a y → E.c y a = 0
  between : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E.c b a = 1

omit [DecidableEq V] [Fintype V] in
/-- A legal change of origin preserves pair sums and every closed tour. -/
theorem shift_matrix (D : Costs V) (h : V → ℤ)
    (legal : ∀ x y, 0 ≤ (D.c x y : ℤ) - h y + h x) :
    ∃ E : Costs V, (∀ x y, (E.c x y : ℤ) = (D.c x y : ℤ) - h y + h x) ∧
      (∀ x y, E.c x y + E.c y x = D.c x y + D.c y x) ∧
      ∀ U : Tour V, U.price E = U.price D := by
  let c (x y) := ((D.c x y : ℤ) - h y + h x).toNat
  have cost (x y) : (c x y : ℤ) = (D.c x y : ℤ) - h y + h x := by
    exact Int.toNat_of_nonneg (legal x y)
  have pair (x y) : c x y + c y x = D.c x y + D.c y x := by
    have := cost x y
    have := cost y x
    omega
  let E : Costs V := {
    c := c
    diag := fun x => by have := cost x x; rw [D.diag] at this; omega
    tri := fun x y z => by
      have := cost x z
      have := cost x y
      have := cost y z
      have := D.tri x y z
      omega
    pair := fun x y hxy => by rw [pair]; exact D.pair x y hxy }
  refine ⟨E,cost,pair,?_⟩
  have walk (x z) (vs : List V) :
      (E.cost x z vs : ℤ) + h x = (D.cost x z vs : ℤ) + h z := by
    induction vs generalizing x with
    | nil =>
      change (c z x : ℤ) + h x = (D.c z x : ℤ) + h z
      rw [cost]
      omega
    | cons v vs ih =>
      change ((c v x + E.cost v z vs : ℕ) : ℤ) + h x =
        ((D.c v x + D.cost v z vs : ℕ) : ℤ) + h z
      have := cost v x
      have := ih v
      omega
  intro U
  have := walk U.root U.root U.tail
  unfold Tour.price
  omega

omit [DecidableEq V] [Fintype V] in
theorem source_shift {A : Finset V} (D : SemiTransitive G) (ne : A.Nonempty)
    (g : V → ℤ) (pot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (D.costs.c b a : ℤ) = 1 + g a - g b) :
    ∃ E : Costs V, SourceMatrix G A D.costs E := by
  choose p hp high using fun v =>
    A.exists_max_image (fun a => g a - (D.costs.c v a : ℤ)) ne
  let h (v) := g (p v) - (D.costs.c v (p v) : ℤ)
  have lower (v a) (ha : a ∈ A) : g a - (D.costs.c v a : ℤ) ≤ h v := high v a ha
  have fixed (a) (ha : a ∈ A) : h a = g a := by
    unfold h
    by_cases e : p a = a
    · rw [e,D.costs.diag]
      simp
    have hl := lower a a ha
    rw [D.costs.diag] at hl
    unfold h at hl
    have eq := pot _ (hp a) _ ha e
    omega
  have legal (x y) : 0 ≤ (D.costs.c x y : ℤ) - h y + h x := by
    have hy := lower x _ (hp y)
    have tr := D.costs.tri x y (p y)
    unfold h at hy ⊢
    omega
  obtain ⟨E,cost,pair,tours⟩ := shift_matrix D.costs h legal
  have incoming (a) (ha : a ∈ A) (v) (hv : a ≠ v) : 1 ≤ E.c a v := by
    have hc := cost a v
    rw [fixed _ ha] at hc
    unfold h at hc
    by_cases e : p v = a
    · rw [e] at hc
      have := D.costs.pair a v hv
      omega
    have := pot _ (hp v) _ ha e
    have := D.costs.tri a v (p v)
    omega
  refine ⟨E,?_,tours,incoming,?_,?_⟩
  · intro x y hxy
    rw [pair,D.pair_iff x y hxy]
  · intro a ha y e
    have := incoming a ha y e.ne
    have := (pair a y).trans ((D.pair_iff a y e.ne).mpr e)
    omega
  intro a ha b hb ne'
  have he := cost b a
  rw [fixed _ ha,fixed _ hb,pot a ha b hb ne'] at he
  omega

theorem Optimum.one_sources {X : Finset V} (h : Optimum G X)
    (one : X.card = (neighbors G X).card + 1) (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ E : Costs V, SourceMatrix G X D.costs E := by
  rcases h.one_reduction one D hn with word|⟨g,pot⟩
  · exact .inl word
  exact .inr (source_shift D (card_pos.mp (by omega)) g pot)

end Surplus
end
end OMA.S_wp_representation_c2

/- KitaevNormalize -/
/-!
# Normalization for the open-list proof of Kitaev's bound

After the independent letters become sources, a second shift ensures
that every other vertex has a zero-cost step to their neighborhood.
Rebuild the rows and columns of the sources using the downward closures
of their neighborhoods. This leaves tour prices on the complement fixed.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D E K : Costs V} {A : Finset V} {a x y : V}

/-- In the zero-cost order, x is below some neighbor of a. -/
def Below (G : SimpleGraph V) (K : Costs V) (a x : V) : Prop :=
  ∃ w, G.Adj a w ∧ K.c w x = 0

private theorem below_of_adj (K : Costs V) (h : G.Adj a x) : Below G K a x :=
  ⟨x,h,K.diag x⟩

private theorem Below.down (h : Below G K a x) (e : K.c x y = 0) : Below G K a y := by
  obtain ⟨w,hw,z⟩ := h
  exact ⟨w,hw,by have := K.tri w x y; omega⟩

private def incoming (G : SimpleGraph V) (K : Costs V) (a x : V) : ℕ :=
  if Below G K a x then 1 else 2

private def outgoing (G : SimpleGraph V) (K : Costs V) (a x : V) : ℕ :=
  if G.Adj a x then 0 else if Below G K a x then 1 else 0

private theorem in_bounds (G : SimpleGraph V) (K : Costs V) (a x : V) :
    1 ≤ incoming G K a x ∧ incoming G K a x ≤ 2 := by
  unfold incoming
  split <;> decide

private theorem out_bound (G : SimpleGraph V) (K : Costs V) (a x : V) :
    outgoing G K a x ≤ 1 := by
  unfold outgoing
  split_ifs <;> decide

private theorem in_triangle (G : SimpleGraph V) (K : Costs V) (a x y : V) :
    incoming G K a y ≤ incoming G K a x + K.c x y := by
  by_cases hz : K.c x y = 0
  · by_cases b : Below G K a x
    · simp [incoming,b,b.down hz]
    have := in_bounds G K a y
    rw [show incoming G K a x = 2 from if_neg b]
    omega
  have := in_bounds G K a y
  have := in_bounds G K a x
  omega

/-- Properties needed only on the complement of A when restoring the
source rows. A zero-cost interval between two neighbors stays in the
neighborhood, and all pairs of neighbors have cost at most one. -/
private structure Restore (G : SimpleGraph V) (A : Finset V) (K : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (K.c x y + K.c y x = 1 ↔ G.Adj x y)
  independent : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b
  close : ∀ a ∈ A, ∀ u w, G.Adj a u → G.Adj a w → K.c w u ≤ 1
  interval : ∀ a ∈ A, ∀ v ∉ A, ∀ u w, G.Adj a u → G.Adj a w →
    K.c v u = 0 → K.c w v = 0 → G.Adj a v

namespace Restore

private theorem out_triangle (h : Restore G A K) (ha : a ∈ A) (hx : x ∉ A) (y : V) :
    outgoing G K a x ≤ K.c x y + outgoing G K a y := by
  by_cases hz : K.c x y = 0
  · by_cases hx' : G.Adj a x
    · simp [outgoing,hx']
    by_cases b : Below G K a x
    · have hy : ¬G.Adj a y := by
        obtain ⟨w,hw,zero⟩ := b
        exact fun e => hx' (h.interval a ha x hx y w e hw hz zero)
      simp [outgoing,hx',hy,b,b.down hz]
    simp [outgoing,hx',b]
  have := out_bound G K a x
  omega

private theorem through (h : Restore G A K) (ha : a ∈ A) (x y : V) :
    K.c x y ≤ outgoing G K a x + incoming G K a y := by
  by_cases ne : x = y
  · subst y
    rw [K.diag]
    exact Nat.zero_le _
  have pair := K.pair x y ne
  by_cases b : Below G K a y
  · have low := in_bounds G K a y
    by_cases e : G.Adj a x
    · obtain ⟨w,hw,hz⟩ := b
      have := h.close a ha w x hw e
      have := K.tri x w y
      omega
    by_cases bx : Below G K a x
    · rw [outgoing,if_neg e,if_pos bx]
      omega
    have hne : K.c y x ≠ 0 := fun hz => bx (b.down hz)
    omega
  rw [incoming,if_neg b]
  omega

private def entry (G : SimpleGraph V) (A : Finset V) (K : Costs V) (x y : V) : ℕ :=
  if x ∈ A then
    if y ∈ A then if x = y then 0 else 1 else incoming G K x y
  else if y ∈ A then outgoing G K y x else K.c x y

private theorem triangle (h : Restore G A K) (x y z : V) :
    entry G A K x z ≤ entry G A K x y + entry G A K y z := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp only [entry,hx,hy,hz,ite_true,ite_false]
  · split_ifs <;> grind
  · by_cases ne : x = y
    · subst y
      simp
    rw [if_neg ne]
    have := in_bounds G K x z
    have := in_bounds G K y z
    omega
  · have := in_bounds G K x y
    split <;> omega
  · exact in_triangle G K x y z
  · by_cases ne : y = z
    · subst z
      simp
    rw [if_neg ne]
    have := out_bound G K z x
    omega
  · exact h.through hy x z
  · exact h.out_triangle hz hx y
  exact K.tri x y z

private theorem pair (h : Restore G A K) (x y : V) (ne : x ≠ y) :
    entry G A K x y + entry G A K y x = if G.Adj x y then 1 else 2 := by
  have sym : G.Adj y x ↔ G.Adj x y := ⟨fun e => e.symm,fun e => e.symm⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [entry,hx,hy,ne,ne.symm,h.independent x hx y hy]
  · by_cases e : G.Adj x y
    · simp [entry,hx,hy,e,incoming,outgoing,below_of_adj K e]
    simp only [entry,hx,hy,e,ite_true,ite_false,incoming,outgoing]
    split <;> rfl
  · by_cases e : G.Adj x y
    · simp [entry,hx,hy,e,e.symm,incoming,outgoing,below_of_adj K e.symm]
    simp only [entry,hx,hy,sym,e,ite_true,ite_false,incoming,outgoing]
    split <;> rfl
  simp only [entry,hx,hy,ite_false]
  split
  · next e => exact (h.graph x y ne).mpr e
  next e => exact (K.pair x y ne).resolve_left (fun he => e ((h.graph x y ne).mp he))

private def matrix (h : Restore G A K) : Costs V where
  c := entry G A K
  diag x := by by_cases hx : x ∈ A <;> simp [entry,hx,K.diag]
  tri := h.triangle
  pair x y ne := by rw [h.pair x y ne]; split <;> simp

private theorem away (h : Restore G A K) (hx : x ∉ A) (hy : y ∉ A) :
    h.matrix.c x y = K.c x y := by
  simp [matrix,entry,hx,hy]

private theorem tour (h : Restore G A K) (T : Tour V) (sub : ∀ x ∈ T.nodes, x ∉ A) :
    T.price h.matrix = T.price K := by
  have walk (x z) (vs : List V) (hx : x ∉ A) (hz : z ∉ A) (hv : ∀ v ∈ vs, v ∉ A) :
      h.matrix.cost x z vs = K.cost x z vs := by
    induction vs generalizing x with
    | nil => exact h.away hz hx
    | cons v vs ih =>
      have nv := hv v List.mem_cons_self
      rw [Costs.cost,Costs.cost,h.away nv hx,ih _ nv (fun w hw => hv w (List.mem_cons_of_mem _ hw))]
  have nr := sub _ List.mem_cons_self
  exact walk T.root T.root T.tail nr nr fun v hv => sub v (List.mem_cons_of_mem _ hv)

end Restore

variable [Fintype V]

/-- The normalized costs have a zero-cost step to S from every vertex
outside A. The price of each tour outside A is unchanged. -/
structure Normalized (G : SimpleGraph V) (A : Finset V) (D F : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y)
  tours : ∀ T : Tour V, (∀ x ∈ T.nodes, x ∉ A) → T.price F = T.price D
  exit : ∀ x ∉ A, ∃ w ∈ neighbors G A, F.c w x = 0
  between : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → F.c b a = 1
  source : ∀ a ∈ A, ∀ x, G.Adj a x → F.c x a = 0
  adjusted : ∀ a ∈ A, ∀ x ∉ A, F.c a x = if Below G F a x then 1 else 2

private theorem restore_shift (h : SourceMatrix G A D E) (ne : (neighbors G A).Nonempty) :
    ∃ K : Costs V, Restore G A K ∧ (∀ U : Tour V, U.price K = U.price D) ∧
      ∀ v, ∃ w ∈ neighbors G A, K.c w v = 0 := by
  choose p hp low using fun v => (neighbors G A).exists_min_image (fun w => E.c w v) ne
  let m (v) := E.c (p v) v
  have zero (w) (hw : w ∈ neighbors G A) : m w = 0 := by
    have he : m w ≤ E.c w w := low w w hw
    rw [E.diag] at he
    omega
  have legal (x y) : 0 ≤ (E.c x y : ℤ) - (m y : ℤ) + (m x : ℤ) := by
    have hlow : m y ≤ E.c (p x) y := low y (p x) (hp x)
    have ht : E.c (p x) y ≤ m x + E.c x y := E.tri _ _ _
    omega
  obtain ⟨K,cost,pair,tours⟩ := shift_matrix E (fun v => m v) legal
  have eq (x y) : K.c x y + m y = E.c x y + m x := by
    have := cost x y
    omega
  have zw {a w} (ha : a ∈ A) (e : G.Adj a w) : m w = 0 :=
    zero w (mem_neighbors.mpr ⟨a,ha,e⟩)
  have neighbor {a w} (ha : a ∈ A) (e : G.Adj a w) : E.c a w = 1 := by
    have := (h.graph _ _ e.ne).mpr e
    have := h.outgoing _ ha _ e
    omega
  refine ⟨K,?_,fun U => (tours U).trans (h.tours U),?_⟩
  · constructor
    · intro x y hxy
      rw [pair,h.graph x y hxy]
    · intro a ha b hb e
      have := h.between a ha b hb e.ne
      have := h.outgoing a ha b e
      omega
    · intro a ha u w eu ew
      have := eq w u
      have := zw ha eu
      have := zw ha ew
      have := E.tri w a u
      have := h.outgoing a ha w ew
      have := neighbor ha eu
      omega
    intro a ha v hv u w eu ew uv vw
    have av : a ≠ v := fun e => hv (e ▸ ha)
    apply (h.graph a v av).mp
    have := eq v u
    have := eq w v
    have := zw ha eu
    have := h.outgoing a ha u eu
    have := neighbor ha ew
    have := E.tri v u a
    have := E.tri a w v
    have := h.incoming a ha v av
    omega
  intro v
  refine ⟨p v,hp v,?_⟩
  have he : K.c (p v) v + m v = m v + m (p v) := eq (p v) v
  have := zero _ (hp v)
  omega

theorem SourceMatrix.normalize (h : SourceMatrix G A D E) (ne : (neighbors G A).Nonempty) :
    ∃ F : Costs V, Normalized G A D F := by
  obtain ⟨K,r,tours,exit⟩ := restore_shift h ne
  have outside {x} (hx : x ∈ neighbors G A) : x ∉ A := by
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    exact fun h' => r.independent a ha x h' e
  refine ⟨r.matrix,?_,fun T sub => (r.tour T sub).trans (tours T),?_,?_,?_,?_⟩
  · intro x y hxy
    change Restore.entry G A K x y + Restore.entry G A K y x = 1 ↔ G.Adj x y
    rw [r.pair x y hxy]
    by_cases e : G.Adj x y <;> simp [e]
  · intro x hx
    obtain ⟨w,hw,hz⟩ := exit x
    exact ⟨w,hw,(r.away (outside hw) hx).trans hz⟩
  · intro a ha b hb ne'
    simp [Restore.matrix,Restore.entry,ha,hb,ne'.symm]
  · intro a ha x e
    have hx := outside (mem_neighbors.mpr ⟨a,ha,e⟩)
    simp [Restore.matrix,Restore.entry,ha,hx,Surplus.outgoing,e]
  intro a ha x hx
  have same : Below G r.matrix a x ↔ Below G K a x := by
    constructor
    · rintro ⟨w,e,hz⟩
      exact ⟨w,e,(r.away (outside (mem_neighbors.mpr ⟨a,ha,e⟩)) hx).symm.trans hz⟩
    rintro ⟨w,e,hz⟩
    exact ⟨w,e,(r.away (outside (mem_neighbors.mpr ⟨a,ha,e⟩)) hx).trans hz⟩
  simp only [same]
  simp [Restore.matrix,Restore.entry,ha,hx,Surplus.incoming]

/-- End the one-surplus reduction with the normalized matrix required
for the open-list word construction. -/
theorem Optimum.one_normalized [DecidableEq V] (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1) (ne : (neighbors G A).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ F : Costs V, Normalized G A D.costs F := by
  rcases h.one_sources one D hn with word|⟨_,hE⟩
  · exact .inl word
  exact .inr (hE.normalize ne)

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevOpenWord -/
/-!
# Realizing an open list as a representing word

At a full visit, a legal intermediate vector fixes the independent
letters whose neighbors all get full visits. The initial permutation of
independent letters is chosen after the rest of the walk is known.
-/

namespace OMA.S_wp_representation_c2.OpenList
open Finset Surplus Costs
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D F : Costs V} {A S : Finset V}
  {x y i : V} {h g : V → ℕ} {w r : List V} {k t : ℕ}

private def seed (A : Finset V) : List V → List V
  | [] => []
  | v :: vs => seed (A.erase v) vs ++ if v ∈ A then [v] else []

private theorem mem_seed : x ∈ seed A w ↔ x ∈ A ∧ x ∈ w := by
  induction w generalizing A with
  | nil => simp [seed]
  | cons v vs ih =>
    by_cases e : x = v
    · subst v
      by_cases hv : x ∈ A <;> simp [seed,hv,ih]
    by_cases hv : v ∈ A <;> simp [seed,hv,e,ih]

private theorem seed_unique (A : Finset V) (w : List V) : (seed A w).Nodup := by
  induction w generalizing A with
  | nil => simp [seed]
  | cons v vs ih =>
    by_cases hv : v ∈ A
    · rw [seed,if_pos hv,List.nodup_append']
      refine ⟨ih _,by simp,?_⟩
      intro z hz h
      exact (mem_erase.mp (mem_seed.mp hz).1).1 (List.mem_singleton.mp h)
    simpa [seed,hv] using ih (A.erase v)

private theorem seed_not_alt (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hw : x ∈ w) : ¬Alternates x y (seed A w ++ w) := by
  induction w generalizing A with
  | nil => exact (List.not_mem_nil hw).elim
  | cons v vs ih =>
    intro alt
    by_cases h₁ : x = v
    · subst v
      rw [seed,if_pos hx] at alt
      have bound := (alt (seed (A.erase x) vs) [x,x] vs (by simp)).1
      simp [hne] at bound
    by_cases h₂ : y = v
    · subst v
      rw [seed,if_pos hy] at alt
      have bound := (alt (seed (A.erase y) vs) [y,y] vs (by simp)).2
      simp [hne.symm] at bound
    let p (z : V) := decide (z ≠ v)
    have px : p x := by simp [p,h₁]
    have py : p y := by simp [p,h₂]
    apply ih (mem_erase.mpr ⟨h₁,hx⟩) (mem_erase.mpr ⟨h₂,hy⟩)
      ((List.mem_cons.mp hw).resolve_left h₁)
    rw [← alternates_filter p px py]
    have h := (alternates_filter p px py).mpr alt
    by_cases hv : v ∈ A <;> simpa [seed,p,hv] using h

private def start (A : Finset V) (x : V) : ℕ := if x ∈ A then 1 else 0

def Hit (h : V → ℕ) (w : List V) (g : V → ℕ) : Prop :=
  ∃ p q, w = p ++ q ∧ after h p = g

theorem Hit.left (hit : Hit h w g) (r : List V) : Hit h (w ++ r) g := by
  obtain ⟨p,q,rfl,e⟩ := hit
  exact ⟨p,q ++ r,List.append_assoc ..,e⟩

theorem Hit.right {b : V → ℕ} (hit : Hit g r b) (e : after h w = g) :
    Hit h (w ++ r) b := by
  obtain ⟨p,q,rfl,he⟩ := hit
  exact ⟨w ++ p,q,(List.append_assoc ..).symm,by rw [after_append,e,he]⟩

theorem Hit.end_of (e : after h w = g) : Hit h w g :=
  ⟨w,[],by simp,e⟩

theorem Hit.spread {b : V → ℕ} (p : Hit h w g) (q : Hit h w b)
    (alt : Alternates x y w) : g x + b y ≤ g y + b x + 1 := by
  obtain ⟨u,v,he,rfl⟩ := p
  obtain ⟨l,s,he',rfl⟩ := q
  rcases List.append_eq_append_iff.mp (he.symm.trans he') with ⟨j,rfl,_⟩ | ⟨j,rfl,_⟩
  · have := alt u j s he'
    simp only [after,List.count_append]
    omega
  have := alt l j v he
  simp only [after,List.count_append]
  omega

private def lastPoint (F : Costs V) (i : V) (t : ℕ) (v : V) : ℕ :=
  2 - F.c i v + t

private def stop (F : Costs V) (S : Finset V) (i : V) (t : ℕ) : V → ℕ :=
  if i ∈ S then lastPoint F i t else F.point i t

/-- The two endpoint vectors and the prescribed intermediate comparisons
at every full visit. -/
private def Seen (G : SimpleGraph V) (A S : Finset V) (F : Costs V) (h : V → ℕ) (w : List V) (i : V) : Prop :=
  ∃ t, Hit h w (F.point i t) ∧ (i ∈ S → Hit h w (lastPoint F i t) ∧
    ∃ b : V → ℕ, Hit h w b ∧ (∀ a ∈ A, (∀ j, G.Adj a j → j ∈ S) → b a = F.point i t a) ∧
      ∀ y ∉ S, y ∉ A → F.c i y = 0 → b y = 2+t)

private theorem Seen.lift (seen : Seen G A S F h w i)
    (extend : ∀ b, Hit h w b → Hit g r b) : Seen G A S F g r i := by
  obtain ⟨t,first,full⟩ := seen
  refine ⟨t,extend _ first,fun hi => ?_⟩
  obtain ⟨final,b,mid,fixed,moved⟩ := full hi
  exact ⟨extend _ final,b,extend _ mid,fixed,moved⟩

variable [Fintype V]

omit [DecidableEq V] in
private theorem in_pos (H : Normalized G A D F) (hx : x ∈ A) (hne : x ≠ y) :
    1 ≤ F.c x y := by
  by_cases hy : y ∈ A
  · rw [H.between y hy x hx hne.symm]
  rw [H.adjusted x hx y hy]
  split <;> decide

private theorem start_legal (H : Normalized G A D F) : F.Legal (start A) := by
  intro x y
  by_cases e : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hx : x ∈ A
  · have := in_pos H hx e
    rw [show start A x = 1 from if_pos hx]
    omega
  simp [start,hx]

private theorem seed_walk (H : Normalized G A D F) (cover : ∀ x ∈ A, x ∈ w) :
    F.Walk (fun _ => 0) (start A) (seed A w) := by
  constructor
  · funext x
    rw [after,zero_add,(seed_unique A w).count]
    by_cases hx : x ∈ A
    · simp [start,mem_seed,hx,cover x hx]
    simp [start,mem_seed,hx]
  intro p q he x y
  have unique := seed_unique A w
  rw [he] at unique
  by_cases e : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hp : x ∈ p
  · have hx := (mem_seed.mp (show x ∈ seed A w by rw [he]; exact List.mem_append_left q hp)).1
    have := in_pos H hx e
    have := List.nodup_iff_count_le_one.mp unique.of_append_left x
    simp only [after]
    omega
  simp [after,List.count_eq_zero_of_not_mem hp]

omit [Fintype V] [DecidableEq V] in
private theorem bound (F : Costs V) (x y : V) : F.c x y + F.c y x ≤ 2 := by
  by_cases e : x = y
  · simp [e,F.diag]
  have := F.pair x y e
  omega

omit [Fintype V] [DecidableEq V] in
private theorem last_legal (F : Costs V) (i : V) (t : ℕ) : F.Legal (lastPoint F i t) := by
  intro x y
  have := F.tri i x y
  unfold lastPoint
  omega

omit [DecidableEq V] in
/-- The largest legal vector below the prescribed coordinate caps. -/
private theorem envelope (F : Costs V) (cap : V → ℕ) :
    ∃ b, F.Legal b ∧ (∀ x, b x ≤ cap x) ∧
      ∀ x n, (∀ z, n ≤ cap z + F.c x z) → n ≤ b x := by
  have choose_min (x : V) : ∃ v, ∀ z, cap v + F.c x v ≤ cap z + F.c x z := by
    obtain ⟨v,_,hv⟩ := univ.exists_min_image (fun z => cap z + F.c x z) ⟨x,mem_univ x⟩
    exact ⟨v,fun z => hv z (mem_univ _)⟩
  choose p low using choose_min
  refine ⟨fun x => cap (p x) + F.c x (p x),?_,?_,fun x _ h => h (p x)⟩
  · intro x y
    dsimp only
    have := low x (p y)
    have := F.tri x y (p y)
    omega
  intro x
  simpa [F.diag] using low x x

private theorem midpoint (H : Normalized G A D F) (S : Finset V) (i : V) (t : ℕ) :
    ∃ b, F.Legal b ∧ (∀ x, F.point i t x ≤ b x) ∧ (∀ x, b x ≤ lastPoint F i t x) ∧
      (∀ a ∈ A, (∀ j, G.Adj a j → j ∈ S) → b a = F.point i t a) ∧
      ∀ y ∉ S, y ∉ A → F.c i y = 0 → b y = 2+t := by
  let cap (x : V) := if x ∈ A ∧ (∀ j, G.Adj x j → j ∈ S) then F.point i t x else lastPoint F i t x
  have range (x) : F.point i t x ≤ cap x ∧ cap x ≤ lastPoint F i t x := by
    have := bound F x i
    unfold cap point lastPoint
    split <;> omega
  obtain ⟨b,legal,upper,lower⟩ := envelope F cap
  have start_le (x) : F.point i t x ≤ b x := by
    apply lower
    intro z
    exact (F.legal_point i t x z).trans (Nat.add_le_add_right (range z).1 _)
  have end_ge (x) : b x ≤ lastPoint F i t x := (upper x).trans (range x).2
  refine ⟨b,legal,start_le,end_ge,?_,?_⟩
  · intro a ha keep
    exact ((upper a).trans_eq (if_pos ⟨ha,keep⟩)).antisymm (start_le a)
  intro y hy ny zero
  refine le_antisymm (by simpa [lastPoint,zero] using end_ge y) (lower y _ ?_)
  intro z
  by_cases hz : z ∈ A ∧ (∀ j, G.Adj z j → j ∈ S)
  · have ne : z ≠ y := fun e => ny (e ▸ hz.1)
    have no : ¬G.Adj z y := fun e => hy (hz.2 _ e)
    have eq := (F.pair z y ne).resolve_left (fun e => no ((H.graph z y ne).mp e))
    have := F.tri z i y
    simp only [cap,if_pos hz,point]
    omega
  have h := last_legal F i t y z
  simpa [cap,hz,lastPoint,zero] using h

private theorem visit (H : Normalized G A D F) (hh : F.Legal h)
    (head : ∀ x, h x ≤ F.point i t x) :
    ∃ w, F.Walk h (stop F S i t) w ∧ Seen G A S F h w i := by
  obtain ⟨p,hp⟩ := F.walk hh (F.legal_point i t) head
  by_cases hi : i ∈ S
  · obtain ⟨b,legal,low,high,fixed,moved⟩ := midpoint H S i t
    obtain ⟨q,hq⟩ := F.walk (F.legal_point i t) legal low
    obtain ⟨r,hr⟩ := F.walk legal (last_legal F i t) high
    have startMid := F.join hp hq
    have all := F.join startMid hr
    refine ⟨(p ++ q) ++ r,by simpa [stop,hi] using all,t,?_,fun _ => ?_⟩
    · exact ((Hit.end_of hp.1).left q).left r
    exact ⟨Hit.end_of all.1,b,(Hit.end_of startMid.1).left r,fixed,moved⟩
  exact ⟨p,by simpa [stop,hi] using hp,t,Hit.end_of hp.1,fun he => (hi he).elim⟩

private theorem next_le (H : Normalized G A D F) (t : ℕ) (hne : i ≠ y) (x : V) :
    stop F S i t x ≤ F.point y (t + step G S F i y) x := by
  by_cases hi : i ∈ S
  · have tri := F.tri i x y
    have pair := F.pair i y hne
    by_cases e : G.Adj i y
    · simp only [stop,if_pos hi,lastPoint,point,step,if_pos (And.intro hi e)]
      omega
    have he := pair.resolve_left (fun h => e ((H.graph i y hne).mp h))
    simp [stop,hi,lastPoint,point,step,e]
    omega
  have := F.tri x y i
  simp [stop,hi,point,step]
  omega

private theorem realize (H : Normalized G A D F) (hh : F.Legal h)
    (head : ∀ x, h x ≤ F.point i t x) (vs : List V) (unique : (i :: vs).Nodup)
    (budget : t + cost G S F i vs + 2 ≤ k) :
    ∃ w, F.Walk h (fun _ => k) w ∧ ∀ v ∈ i :: vs, Seen G A S F h w v := by
  induction vs generalizing i t h with
  | nil =>
    obtain ⟨p,hp,seen⟩ := visit (S := S) H hh head
    have le (x) : stop F S i t x ≤ k := by
      have := bound F x i
      rw [cost] at budget
      unfold stop
      split <;> simp only [lastPoint,point] <;> omega
    have legal := hp.2 p [] (by simp)
    rw [hp.1] at legal
    obtain ⟨q,hq⟩ := F.walk legal (g := fun _ => k) (by intro x y; exact Nat.le_add_right _ _) le
    refine ⟨p ++ q,F.join hp hq,?_⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact seen.lift (fun _ h' => h'.left q)
  | cons y ys ih =>
    obtain ⟨p,hp,seen⟩ := visit (S := S) H hh head
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp unique
    have hne : i ≠ y := fun e => ne (List.mem_cons.mpr (.inl e))
    have legal := hp.2 p [] (by simp)
    rw [hp.1] at legal
    rw [cost,← Nat.add_assoc] at budget
    obtain ⟨q,hq,later⟩ := ih legal (next_le H t hne) tail budget
    refine ⟨p ++ q,F.join hp hq,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv'
    · exact seen.lift (fun _ h' => h'.left q)
    exact (later v hv').lift (fun _ h' => h'.right hp.1)

private theorem cross (H : Normalized G A D F)
    (skip : ∀ y ∉ S, y ∉ A → ∀ a ∈ A, ¬G.Adj a y → ∀ j, G.Adj a j → j ∈ S)
     (hx : x ∈ A) (hy : y ∉ A)
    (seen : ∀ v ∉ A, Seen G A S F (fun _ => 0) w v)
    (alt : Alternates x y w) : G.Adj x y := by
  obtain ⟨t,first,full⟩ := seen y hy
  by_cases hs : y ∈ S
  · have he := first.spread (full hs).1 alt
    simp only [point,lastPoint,F.diag] at he
    have ne : x ≠ y := fun e => hy (e ▸ hx)
    have := bound F y x
    exact (H.graph _ _ ne).mp ((F.pair _ _ ne).resolve_right (by omega))
  by_contra no
  have keep := skip y hs hy x hx no
  by_cases b : Below G F x y
  · have e₁ : F.c x y = 1 := by rw [H.adjusted x hx y hy,if_pos b]
    obtain ⟨u,e,zero⟩ := b
    have hu : u ∉ A := fun hu => by
      have := H.between x hx u hu e.ne
      have := H.source x hx u e
      omega
    obtain ⟨t',_,full'⟩ := seen u hu
    obtain ⟨_,m,mid,fixed,moved⟩ := full' (keep _ e)
    have h := first.spread mid alt
    have e₂ := (H.graph _ _ e.ne).mpr e
    have := H.source _ hx _ e
    rw [fixed _ hx keep,moved _ hs hy zero] at h
    simp only [point,F.diag] at h
    omega
  have initial : Hit (fun _ => 0) w (fun _ => 0) := ⟨[],w,rfl,after_nil _⟩
  have h := first.spread initial alt
  have := H.adjusted x hx y hy
  rw [if_neg b] at this
  simp only [point,F.diag] at h
  omega

/-- An open list visiting all non-source letters realizes a uniform
representing word. A transition out of a neighborhood letter across a
graph edge costs one extra unit. The two end positions cost two in total. -/
theorem short_word (H : Normalized G A D F)
    (skip : ∀ y ∉ S, y ∉ A → ∀ a ∈ A, ¬G.Adj a y → ∀ j, G.Adj a j → j ∈ S)
    (u : V) (vs : List V)
    (unique : (u :: vs).Nodup) (cover : ∀ v, v ∈ u :: vs ↔ v ∉ A)
    (budget : cost G S F u vs + 2 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  have nu := (cover u).mp List.mem_cons_self
  have low (x) : start A x ≤ F.point u 0 x := by
    by_cases hx : x ∈ A
    · have ne : x ≠ u := fun h => nu (h ▸ hx)
      simpa [start,hx,point] using in_pos H hx ne
    simp [start,hx]
  obtain ⟨w,walk,seen⟩ := realize (S := S) H (start_legal H) low vs unique (k := k) (by omega)
  have present (x) (hx : x ∈ A) : x ∈ w := by
    have h := congrFun walk.1 x
    simp [after,start,hx] at h
    exact List.count_pos_iff.mp (by omega)
  have init := seed_walk H present
  let out := seed A w ++ w
  have hw : F.Walk (fun _ => 0) (fun _ => k) out := F.join init walk
  have targets (v) (hv : v ∉ A) : Seen G A S F (fun _ => 0) out v :=
    (seen v ((cover v).mpr hv)).lift (fun _ h' => h'.right init.1)
  have copies (x) : out.count x = k := by simpa [after] using congrFun hw.1 x
  refine ⟨out,copies,fun x => List.count_pos_iff.mp (by rw [copies]; omega),?_⟩
  intro x y ne
  rw [← alternates_iff ne]
  refine ⟨fun alt => ?_,fun edge => F.edge_alternates hw x y ((H.graph _ _ ne).mpr edge)⟩
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · exact (seed_not_alt hx hy ne (present x hx) alt).elim
    exact cross H skip hx hy targets alt
  by_cases hy : y ∈ A
  · exact (cross H skip hy hx targets (fun p q r h => (alt p q r h).symm)).symm
  have visits (v) (hv : v ∉ A) : F.Visits (fun _ => 0) out v := by
    obtain ⟨t,⟨p,q,e,eq⟩,_⟩ := targets _ hv
    exact ⟨p,q,t,e,eq⟩
  have he := F.visits_force (visits _ hx) (visits _ hy) alt
  exact (H.graph _ _ ne).mp ((F.pair _ _ ne).resolve_right (by omega))

theorem word (H : Normalized G A D F) (u : V) (vs : List V)
    (unique : (u :: vs).Nodup) (cover : ∀ v, v ∈ u :: vs ↔ v ∉ A)
    (budget : cost G (neighbors G A) F u vs + 2 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out :=
  short_word H (fun _ _ _ a ha _ _ e => mem_neighbors.mpr ⟨a,ha,e⟩) u vs unique cover budget

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevOpenExtend -/
/-! Extend a cut tour by all remaining neighbors and matched pairs.
The bound at a partial list only involves the number of letters of
each kind already included. -/

namespace OMA.S_wp_representation_c2.OpenList
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {S R : Finset V} {F : Costs V}
    {w : V} {xs ys : List V} {mate : V → V}

private theorem count_perm (S : Finset V) (h : xs.Perm ys) :
    countIn S xs = countIn S ys := by
  induction h with
  | nil => rfl
  | cons v _ ih => rw [countIn,countIn,ih]
  | swap => rw [countIn,countIn,countIn,countIn]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem initial (hw : w ∈ S) (hd : ∀ x ∈ xs, x ∉ S) :
    countIn S (xs ++ [w]) = 1 := by
  induction xs with
  | nil => simp [countIn,hw]
  | cons x xs ih =>
    rw [List.cons_append,countIn,if_neg (hd x (by simp)),zero_add]
    exact ih fun v hv => hd v (List.mem_cons_of_mem _ hv)

variable [DecidableEq V]

theorem fill_vertices (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (sub : R ⊆ S) (fresh : ∀ x ∈ R, x ∉ xs) (un : xs.Nodup)
    {r : ℕ} (hr : 1 ≤ r) (cost : price G S F xs + 2 ≤ r + countIn S xs) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ R ∨ x ∈ xs) ∧
      ys.length = xs.length + R.card ∧ countIn S ys = countIn S xs + R.card ∧
      price G S F ys + 2 ≤ r + countIn S ys := by
  induction R using Finset.induction_on with
  | empty => exact ⟨xs,un,by simp,by simp,by simp,cost⟩
  | @insert v R hv ih =>
    obtain ⟨ys,hy,mem,len,num,budget⟩ := ih ((subset_insert _ _).trans sub)
      (fun x hx => fresh x (mem_insert_of_mem hx))
    obtain ⟨zs,hz,small⟩ := insert_vertex graph v hr budget
    have no : v ∉ ys := fun h => ((mem v).mp h).elim hv (fresh v (mem_insert_self _ _))
    have hnum : countIn S zs = 1 + countIn S ys := by
      rw [count_perm S hz,countIn,if_pos (sub (mem_insert_self _ _))]
    rw [card_insert_of_notMem hv]
    refine ⟨zs,hz.nodup_iff.mpr (List.nodup_cons.mpr ⟨no,hy⟩),?_,?_,by omega,by omega⟩
    · intro x
      rw [hz.mem_iff,List.mem_cons,mem,mem_insert,or_assoc]
    · rw [hz.length_eq,List.length_cons]
      omega

private theorem remaining (h : MatchingOn G R mate) (v : V) (hv : v ∈ R) :
    MatchingOn G (R \ {v,mate v}) mate := by
  intro x hx
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hm,hi,he⟩ := h x hr
  refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,he⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (eq|eq)
  · exact hn (.inr (hi.symm.trans (congrArg mate eq)))
  · exact hn (.inl (hi.symm.trans ((congrArg mate eq).trans (h v hv).2.1)))

theorem fill_matching (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hs : 2 ≤ S.card) (hm : MatchingOn G R mate) (hr : ∀ x ∈ R, x ∉ S ∧ x ∉ xs)
    (un : xs.Nodup) {b : ℕ} (len : xs.length = S.card + b)
    (cost : price G S F xs + 2 ≤ S.card + (b+1)/2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ R) ∧
      price G S F ys + 2 ≤ S.card + (b+R.card+1)/2 := by
  induction R using Finset.strongInductionOn generalizing xs b with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨v,hv⟩ := he
      obtain ⟨hu,_,adj⟩ := hm v hv
      have sub : {v,mate v} ⊆ R := insert_subset hv (singleton_subset_iff.mpr hu)
      have card : ({v,mate v} : Finset V).card = 2 := by simp [adj.ne]
      obtain ⟨va,vx⟩ := hr v hv
      obtain ⟨ua,ux⟩ := hr (mate v) hu
      obtain ⟨zs,perm,budget⟩ := insert_matched (r:=S.card + (b+1)/2 - 2) graph
        va ua adj (xs:=xs) (by omega) (by omega)
      have hz : zs.Nodup := perm.nodup_iff.mpr (by simp [adj.ne,vx,ux,un])
      have lz : zs.length = S.card + (b+2) := by
        rw [perm.length_eq,List.length_cons,List.length_cons]
        omega
      have fresh (x : V) (hx : x ∈ R \ {v,mate v}) : x ∉ S ∧ x ∉ zs := by
        obtain ⟨hx,no⟩ := mem_sdiff.mp hx
        refine ⟨(hr x hx).1,?_⟩
        rw [perm.mem_iff]
        simp only [List.mem_cons,mem_insert,mem_singleton] at no ⊢
        exact fun h => h.elim (fun e => no (.inl e))
          (fun q => q.elim (fun e => no (.inr e)) (hr x hx).2)
      obtain ⟨ys,hy,mem,bd⟩ := ih _ (sdiff_ssubset sub ⟨v,mem_insert_self _ _⟩)
        (remaining hm v hv) fresh hz lz (by omega)
      have le := card_le_card sub
      rw [card_sdiff_of_subset sub] at bd
      refine ⟨ys,hy,?_,by omega⟩
      intro x
      rw [mem,perm.mem_iff,List.mem_cons,List.mem_cons,mem_sdiff,mem_insert,mem_singleton]
      have inR : x = v ∨ x = mate v → x ∈ R := fun h =>
        sub (by simpa only [mem_insert,mem_singleton] using h)
      tauto
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨xs,un,by simp,by simpa using cost⟩

theorem extend (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hs : 2 ≤ S.card) (hw : w ∈ S) (unique : xs.Nodup) (hd : ∀ x ∈ xs, x ∉ S)
    (hcost : price G S F (xs ++ [w]) + 1 ≤ (xs.length + 1) / 2)
    (hm : MatchingOn G R mate) (hr : ∀ x ∈ R, x ∉ S ∧ x ∉ xs) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ S ∨ x ∈ xs ∨ x ∈ R) ∧
      price G S F ys + 2 ≤ S.card + (xs.length + R.card + 1) / 2 := by
  have notin : w ∉ xs := fun h => hd w h hw
  have un : (xs ++ [w]).Nodup :=
    List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨notin,unique⟩)
  have fresh (x : V) (h : x ∈ S.erase w) : x ∉ xs ++ [w] := by
    obtain ⟨hn,hx⟩ := mem_erase.mp h
    simp [hn,show x ∉ xs from fun hh => hd x hh hx]
  have init := initial hw hd
  obtain ⟨ys,uy,mem,len,num,bd⟩ := fill_vertices (r:=(xs.length+1)/2) graph
    (erase_subset w S) fresh un (by omega) (by omega)
  have m (x : V) : x ∈ ys ↔ x ∈ S ∨ x ∈ xs := by
    rw [mem,mem_erase,List.mem_append,List.mem_singleton]
    by_cases eq : x = w
    · simp [eq,hw]
    · simp [eq]
  have rest (x : V) (hx : x ∈ R) : x ∉ S ∧ x ∉ ys :=
    ⟨(hr x hx).1,fun h => ((m x).mp h).elim (hr x hx).1 (hr x hx).2⟩
  rw [card_erase_of_mem hw] at len num
  rw [List.length_append,List.length_singleton] at len
  obtain ⟨zs,hz,hmem,hb⟩ := fill_matching graph hs hm rest uy
    (b:=xs.length) (by omega) (by omega)
  exact ⟨zs,hz,fun x => by rw [hmem,m,or_assoc],hb⟩

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevOpenCut -/
/-!
# Cutting a cheap tour and completing an open list

Remove a positive step of a tour outside the independent set and its
neighborhood. An exit into the neighborhood costs zero, preserving the
saving of one. The list extension then absorbs all remaining vertices.
-/

namespace OMA.S_wp_representation_c2.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {A S R : Finset V} {T : Tour V} {mate : V → V}

private theorem cost_concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem rotate (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂ := [x])

/-- Split a closed walk into a remaining search segment and a return
segment. Search the first segment for a positive step. -/
private theorem split_positive (F : Costs V) (u z : V) (vs ws : List V)
    (pos : 0 < F.cost u z vs) :
    ∃ x y xs, ((x :: xs) ++ [y]).Perm (u :: (vs ++ z :: ws)) ∧
      F.cost x y xs + 1 ≤ F.cost u z vs + F.cost z u ws := by
  induction vs generalizing u ws with
  | nil => exact ⟨z,u,ws,rotate u (z :: ws),by omega⟩
  | cons v vs ih =>
    rw [Costs.cost] at pos ⊢
    by_cases step : 0 < F.c v u
    · refine ⟨v,u,vs ++ z :: ws,rotate u (v :: (vs ++ z :: ws)),?_⟩
      rw [cost_concat]
      omega
    obtain ⟨x,y,xs,perm,le⟩ := ih v (ws ++ [u]) (by omega)
    rw [cost_concat F z u v ws [],Costs.cost] at le
    refine ⟨x,y,xs,perm.trans ?_,by omega⟩
    simpa only [List.cons_append,List.append_assoc] using rotate u (v :: (vs ++ z :: ws))

private theorem open_tour (F : Costs V) (T : Tour V) (pos : 0 < T.price F) :
    ∃ x y xs, ((x :: xs) ++ [y]).Perm T.nodes ∧ F.cost x y xs + 1 ≤ T.price F := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [Tour.price,Costs.cost,F.diag] at pos
  | cons v vs =>
    change 0 < F.c v u + F.cost v u vs at pos
    by_cases step : 0 < F.c v u
    · exact ⟨v,u,vs,rotate u (v :: vs),by
        change _ ≤ F.c v u + F.cost v u vs
        omega⟩
    obtain ⟨x,y,xs,perm,le⟩ := split_positive F v u vs [] (by omega)
    refine ⟨x,y,xs,perm.trans (rotate u (v :: vs)),?_⟩
    change _ ≤ F.c v u + F.cost v u vs
    rw [Costs.cost] at le
    omega

private theorem price_exit (G : SimpleGraph V) (S : Finset V) (F : Costs V)
    (x y w : V) (xs : List V) (out : ∀ v ∈ (x :: xs) ++ [y], v ∉ S)
    (zero : F.c w y = 0) :
    price G S F (((x :: xs) ++ [y]) ++ [w]) = F.cost x y xs := by
  induction xs generalizing x with
  | nil =>
    have hx := out x (by simp)
    have hy := out y (by simp)
    simp [price,cost,step,hx,hy,zero,Costs.cost]
  | cons v vs ih =>
    have hx := out x (by simp)
    have tail := ih v (fun u hu => out u (List.mem_cons_of_mem _ hu))
    change cost G S F v ((vs ++ [y]) ++ [w]) = F.cost v y vs at tail
    change step G S F x v + cost G S F v ((vs ++ [y]) ++ [w]) =
      F.c v x + F.cost v y vs
    rw [tail]
    simp [step,hx]

/-- Delete a positive step and append the zero-cost exit. -/
theorem cut (G : SimpleGraph V) (S : Finset V) (F : Costs V) (T : Tour V)
    (outside : ∀ x ∈ T.nodes, x ∉ S)
    (exit : ∀ x ∈ T.nodes, ∃ w ∈ S, F.c w x = 0) (pos : 0 < T.price F) :
    ∃ (xs : List V) (w : V), xs.Perm T.nodes ∧ w ∈ S ∧
      price G S F (xs ++ [w]) + 1 ≤ T.price F := by
  obtain ⟨x,y,xs,perm,le⟩ := open_tour F T pos
  obtain ⟨w,hw,z⟩ := exit y (perm.mem_iff.mp (by simp))
  refine ⟨_,w,perm,hw,?_⟩
  rwa [price_exit G S F x y w xs (fun v hv => outside v (perm.mem_iff.mp hv)) z]

/-- Join the one or two surviving good tours, keeping the half-price
budget on precisely their vertices. -/
private theorem cheap_reduced {xs : List V} (h : Tour.Reduced F xs) :
    ∃ U : Tour V, U.nodes.Perm xs ∧ 2 ≤ U.nodes.length ∧ 2*U.price F ≤ U.nodes.length := by
  rcases h with ⟨U,a,hu,p⟩|⟨U,W,a,b,hu,hw,p⟩
  · have := hu.positive
    have := hu.cheap
    have := hu.size
    exact ⟨U,p,by omega,by omega⟩
  have lu : 2 ≤ U.nodes.length := by rw [hu.size]; have := hu.positive; omega
  have lw : 2 ≤ W.nodes.length := by rw [hw.size]; have := hw.positive; omega
  obtain ⟨Z,hz,price⟩ := Tour.pair_rule F U W lu lw hw.unique
  have len := hz.length_eq
  rw [List.length_append,hu.size,hw.size] at len
  have := hu.cheap
  have := hw.cheap
  exact ⟨Z,hz.trans p,by omega,by omega⟩

variable [DecidableEq V]

theorem remove_pair (matching : MatchingOn G R mate) {x : V} (hx : x ∈ R) :
    MatchingOn G (R \ {x,mate x}) mate := by
  have inv := (matching x hx).2.1
  intro v hv
  obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
  obtain ⟨hm,hi,ha⟩ := matching v hv'
  refine ⟨mem_sdiff.mpr ⟨hm,?_⟩,hi,ha⟩
  simp only [mem_insert,mem_singleton] at hn ⊢
  rintro (h₁|h₂)
  · exact hn (.inr (hi.symm.trans (congrArg mate h₁)))
  exact hn (.inl (hi.symm.trans ((congrArg mate h₂).trans inv)))

/-- Seed the list with all odd cycles if any exist, and with a single
matching edge otherwise. -/
theorem initial_tour (D : SemiTransitive G) (ne : R.Nonempty)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (inside : (cs.flatMap Tour.nodes).toFinset ⊆ R)
    (matching : MatchingOn G (R \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ U : Tour V, U.nodes.Nodup ∧ 2 ≤ U.nodes.length ∧ U.nodes.toFinset ⊆ R ∧
      2*U.price D.costs ≤ U.nodes.length ∧ MatchingOn G (R \ U.nodes.toFinset) mate := by
  by_cases empty : cs = []
  · subst cs
    simp only [List.flatMap_nil,List.toFinset_nil,sdiff_empty] at matching
    obtain ⟨x,hx⟩ := ne
    obtain ⟨hy,_,e⟩ := matching x hx
    refine ⟨⟨x,[mate x]⟩,by simp [Tour.nodes,e.ne],by simp [Tour.nodes],?_,?_,?_⟩
    · simpa [Tour.nodes] using (insert_subset hx (singleton_subset_iff.mpr hy))
    · change 2*(D.costs.c (mate x) x + D.costs.c x (mate x)) ≤ 2
      rw [(D.pair_iff _ _ e.ne.symm).mpr e.symm]
    simpa [Tour.nodes] using remove_pair matching hx
  obtain ⟨U,p,len,price⟩ := cheap_reduced (Tour.reduce_cycles D cs empty odd unique)
  refine ⟨U,p.nodup_iff.mpr unique,len,?_,price,?_⟩
  · rwa [List.toFinset_eq_of_perm _ _ p]
  rwa [List.toFinset_eq_of_perm _ _ p]

variable [Fintype V]

omit [DecidableEq V] in
theorem separated (H : Normalized G A D.costs F) : Disjoint A (neighbors G A) := by
  refine disjoint_left.mpr fun x hx he => ?_
  obtain ⟨a,ha,e⟩ := mem_neighbors.mp he
  have := H.between a ha x hx e.ne
  have := H.source a ha x e
  omega

/-- The open-list bound with a nonempty complement. Only the lower
bound on the surplus, the normalized costs, and the complementary
partition are required. -/
theorem finish (H : Normalized G A D.costs F)
    (hs : 2 ≤ (neighbors G A).card) (surplus : (neighbors G A).card < A.card)
    (ne : (univ \ (A ∪ neighbors G A)).Nonempty)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (inside : (cs.flatMap Tour.nodes).toFinset ⊆ univ \ (A ∪ neighbors G A))
    (matching : MatchingOn G ((univ \ (A ∪ neighbors G A)) \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  let S := neighbors G A
  let L := univ \ (A ∪ S)
  have disj : Disjoint A S := separated H
  have part (x) (hx : x ∈ L) : x ∉ A ∧ x ∉ S := by
    have h := (mem_sdiff.mp hx).2
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs' => h (mem_union_right _ hs')⟩
  obtain ⟨U,un,size,sub,cheap,rest⟩ := initial_tour D ne cs odd unique inside matching
  have contained (x) (hx : x ∈ U.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  have pos := Tour.price_pos F U size un
  obtain ⟨xs,w,p,hw,bound⟩ := cut G S F U (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) pos
  rw [H.tours U (fun x hx => (contained x hx).1)] at bound
  have eq := List.toFinset_eq_of_perm _ _ p
  rw [← eq] at rest sub
  change xs.toFinset ⊆ L at sub
  have nodup := p.nodup_iff.mpr un
  have len := p.length_eq
  have hd (x) (hx : x ∈ xs) := (part x (sub (List.mem_toFinset.mpr hx))).2
  have hc : price G S F (xs ++ [w]) + 1 ≤ (xs.length + 1) / 2 := by omega
  have hr (x) (hx : x ∈ L \ xs.toFinset) : x ∉ S ∧ x ∉ xs := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    exact ⟨(part x hl).2,fun he => hn (List.mem_toFinset.mpr he)⟩
  obtain ⟨ys,uy,cover,budget⟩ := extend H.graph hs hw nodup hd hc rest hr
  have all (x) : x ∈ ys ↔ x ∉ A := by
    rw [cover]
    constructor
    · rintro (hx|hx|hx)
      · exact disjoint_right.mp disj hx
      · exact (part x (sub (List.mem_toFinset.mpr hx))).1
      exact (part x (mem_sdiff.mp hx).1).1
    intro ha
    by_cases h : x ∈ S
    · exact .inl h
    by_cases e : x ∈ xs
    · exact .inr (.inl e)
    exact .inr (.inr (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,fun he => (mem_union.mp he).elim ha h⟩,fun he => e (List.mem_toFinset.mp he)⟩))
  have total : A.card + S.card + L.card = Fintype.card V := by
    have hc' := card_le_univ (A ∪ S)
    rw [card_union_of_disjoint disj] at hc'
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint disj]
    omega
  have card : xs.length + (L \ xs.toFinset).card = L.card := by
    have le := card_le_card sub
    rw [List.toFinset_card_of_nodup nodup] at le
    change xs.length ≤ L.card at le
    rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nodup]
    omega
  change S.card < A.card at surplus
  change price G S F ys + 2 ≤ S.card + (xs.length + (L \ xs.toFinset).card + 1) / 2 at budget
  have ok : price G S F ys + 2 ≤ Fintype.card V / 2 := by omega
  cases ys with
  | nil => exact (List.not_mem_nil ((cover w).mpr (.inl hw))).elim
  | cons u vs => exact word H u vs uy all ok

end
end OMA.S_wp_representation_c2.OpenList

namespace OMA.S_wp_representation_c2.Surplus
open Finset

/-- At surplus one this settles the case of at least two neighbors
and a nonempty remainder, without a connectivity assumption. -/
theorem Optimum.one_open {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (h : Optimum G X) (one : X.card = (neighbors G X).card + 1)
    (hs : 2 ≤ (neighbors G X).card) (ne : (univ \ (X ∪ neighbors G X)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases h.one_normalized one (card_pos.mp (by omega)) D hn with word|⟨_,norm⟩
  · exact word
  obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
  exact OpenList.finish norm hs (by omega) ne cs odd unique sub rest

end OMA.S_wp_representation_c2.Surplus

/- KitaevEvenPartition -/
/-! A disjoint union of balanced even tours can be added to the
complement of an open list. This includes any matched pairs. -/

namespace OMA.S_wp_representation_c2
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {A R S : Finset V} {mate : V → V}

namespace SemiTransitive
variable [DecidableEq V]

inductive EvenCover (D : SemiTransitive G) : Finset V → Prop where
  | empty : EvenCover D ∅
  | balanced {R : Finset V} : D.Balanced R → EvenCover D R
  | join {P Q : Finset V} : Disjoint P Q → EvenCover D P → EvenCover D Q → EvenCover D (P ∪ Q)

theorem EvenCover.pair (D : SemiTransitive G) {x y : V} (adj : G.Adj x y) :
    D.EvenCover {x,y} := by
  refine .balanced ⟨x,[y],1,by simp,by simp [adj.ne],rfl,?_⟩
  rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ adj.ne).mpr adj]

theorem EvenCover.even (h : D.EvenCover R) : 2 * (R.card/2) = R.card := by
  induction h with
  | empty => simp
  | balanced h =>
    obtain ⟨_,_,_,_,hc,_,_⟩ := h
    omega
  | join dj _ _ ih₁ ih₂ =>
    rw [card_union_of_disjoint dj]
    omega


theorem EvenCover.matching (D : SemiTransitive G) (hm : MatchingOn G R mate) :
    D.EvenCover R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨hy,_,e⟩ := hm x hx
      have sub : {x,mate x} ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
      have hh := ih _ (sdiff_ssubset sub ⟨x,mem_insert_self _ _⟩) (OpenList.remove_pair hm hx)
      have h := join (show Disjoint {x,mate x} (R \ {x,mate x}) from
        disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp) (pair D e) hh
      rwa [union_sdiff_of_subset sub] at h
    rw [not_nonempty_iff_eq_empty.mp he]
    exact .empty

theorem Balanced.tour (h : D.Balanced R) :
    ∃ (T : Tour V) (m : ℕ), T.nodes.Nodup ∧ (∀ x, x ∈ T.nodes ↔ x ∈ R) ∧
      T.nodes.length = 2*m ∧ R.card = 2*m ∧ T.price D.costs ≤ m := by
  obtain ⟨u,vs,m,mem,hc,hl,cheap⟩ := h
  have eq : (u :: vs).toFinset = R := by ext x; rw [List.mem_toFinset,mem]
  refine ⟨⟨u,vs⟩,m,?_,fun x => (mem x).symm,hl,hc,cheap⟩
  change (u :: vs).Nodup
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (u :: vs).toFinset.card = (u :: vs).length
  rw [eq,hc,List.length_cons,hl]

end SemiTransitive

namespace OpenList
variable [Fintype V] [DecidableEq V]

theorem fill_even (H : Normalized G A D.costs F) (even : D.EvenCover R)
    (away : ∀ x ∈ R, x ∉ A ∧ x ∉ S) {xs : List V} (fresh : ∀ x ∈ R, x ∉ xs)
    (un : xs.Nodup) {r : ℕ} (bd : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ R) ∧
      ys.length = xs.length + R.card ∧ price G S F ys ≤ r + R.card/2 := by
  induction even generalizing xs r with
  | empty => exact ⟨xs,un,by simp,by simp,by simpa using bd⟩
  | @balanced R h =>
    obtain ⟨T,m,ut,mem,len,card,cheap⟩ := h.tour
    have ha (x) (hx : x ∈ T.nodes) := away x ((mem x).mp hx)
    have cost : T.price F ≤ m := by rw [H.tours T (fun x hx => (ha x hx).1)]; exact cheap
    obtain ⟨ys,p,small⟩ := insert_even H.graph T (fun x hx => (ha x hx).2) len cost xs bd size
    refine ⟨ys,p.nodup_iff.mpr (List.nodup_append'.mpr ⟨ut,un,?_⟩),?_,?_,by omega⟩
    · exact fun x hx => fresh x ((mem x).mp hx)
    · intro x
      rw [p.mem_iff,List.mem_append,mem,or_comm]
    rw [p.length_eq,List.length_append,len,card,add_comm]
  | @join P Q dj left _ ih₁ ih₂ =>
    obtain ⟨zs,uz,mz,lz,bz⟩ := ih₁ (fun x h => away x (mem_union_left _ h))
      (fun x h => fresh x (mem_union_left _ h)) un bd size
    have clean (x) (hx : x ∈ Q) : x ∉ zs :=
      fun h => ((mz x).mp h).elim (fresh x (mem_union_right _ hx)) (disjoint_right.mp dj hx)
    have ep := left.even
    obtain ⟨ys,uy,my,ly,by'⟩ := ih₂ (fun x h => away x (mem_union_right _ h)) clean
      uz bz (by omega)
    rw [card_union_of_disjoint dj]
    exact ⟨ys,uy,fun x => by rw [my,mz,mem_union,or_assoc],by omega,by omega⟩

end OpenList

end
end OMA.S_wp_representation_c2

/- KitaevTourAverage -/
/-! Averages of exchange costs with an equality case at any chosen cut.
The two sums charge each vertex once for its incoming and outgoing step. -/

namespace OMA.S_wp_representation_c2.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {F : Costs V} {T U : Tour V} {a b : V}

def Cut (F : Costs V) (T : Tour V) (a b : V) :=
  ∃ ys, ((a :: ys) ++ [b]).Perm T.nodes ∧ F.cost a b ys + F.c a b = T.price F

theorem any_cut (F : Costs V) (T : Tour V) (large : 2 ≤ T.nodes.length) :
    ∃ a b, Cut F T a b := by
  obtain ⟨a,b,vs,p,h,_⟩ := OpenList.weighted_cut F T (fun _ => 0) 0 0 large (by simp)
  exact ⟨a,b,vs,p,h⟩

private theorem concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem turn_list (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂:=[x])

def total (xs : List V) (f : V → ℕ) := (xs.map f).sum

theorem total_cons (x : V) (xs : List V) (f : V → ℕ) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_append (xs ys : List V) (f : V → ℕ) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_add (xs : List V) (f g : V → ℕ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons,ih]; omega

private theorem segment (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (u z : V) (vs ws : List V) (p : (u :: (vs ++ z :: ws)).Perm T.nodes)
    (eq : F.cost u z vs + F.cost z u ws = T.price F) :
    (vs.length+1)*r + L*F.cost u z vs ≤
      f z + g u + total vs f + total vs g := by
  induction vs generalizing u ws with
  | nil =>
    have h := rule z u ⟨ws,(turn_list u _).trans p,by rw [Costs.cost] at eq; omega⟩
    simpa [total,Costs.cost] using h
  | cons v vs ih =>
    rw [Costs.cost] at eq
    have h := rule v u ⟨vs ++ z :: ws,(turn_list u _).trans p,by rw [concat]; omega⟩
    have perm : (v :: (vs ++ z :: (ws ++ [u]))).Perm T.nodes := by
      apply List.Perm.trans _ p
      simpa only [List.cons_append,List.append_assoc] using turn_list u (v :: (vs ++ z :: ws))
    have lower := ih v (ws ++ [u]) perm (by rw [concat F z u v ws [],Costs.cost]; omega)
    rw [List.length_cons,Nat.add_mul,one_mul,Costs.cost,Nat.mul_add,total_cons,total_cons]
    omega

theorem average_at (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (ab : Cut F T a b) :
    T.nodes.length*r + L*T.price F + (f a + g b) ≤
      total T.nodes f + total T.nodes g + (r + L*F.c a b) := by
  obtain ⟨vs,p,eq⟩ := ab
  have lower := segment f g r L rule a b vs [] p eq
  have sz := p.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at sz
  have ef : total T.nodes f = total ((a :: vs) ++ [b]) f := (p.map f).sum_eq.symm
  have eg : total T.nodes g = total ((a :: vs) ++ [b]) g := (p.map g).sum_eq.symm
  rw [ef,eg,← sz,← eq,Nat.add_mul,one_mul,Nat.mul_add,total_append,total_append]
  simp only [total_cons,show total [] f = 0 from rfl,show total [] g = 0 from rfl]
  omega

theorem average (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (large : 2 ≤ T.nodes.length) :
    T.nodes.length*r + L*T.price F ≤ total T.nodes f + total T.nodes g := by
  obtain ⟨a,b,c⟩ := any_cut F T large
  have := average_at f g r L rule c
  have := rule a b c
  omega

theorem cross_bound (F : Costs V) (xs ys : List V) :
    total xs (fun x => total ys (F.c x)) + total xs (fun x => total ys (fun y => F.c y x)) ≤
      2*xs.length*ys.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have pair : total ys (F.c x) + total ys (fun y => F.c y x) ≤ 2*ys.length := by
      clear ih
      induction ys with
      | nil => simp [total]
      | cons y ys ih =>
        have : F.c x y + F.c y x ≤ 2 := by
          by_cases e : x = y
          · simp [e,F.diag]
          have := F.pair x y e
          omega
        rw [total_cons,total_cons,List.length_cons]
        omega
    rw [total_cons,total_cons,List.length_cons,Nat.mul_add,mul_one,Nat.add_mul]
    omega

theorem exact_cross (hs : T.nodes.length = 2*T.price F) (ht : U.nodes.length = 2*U.price F)
    (rule : ∀ a b, Cut F T a b → ∀ c d, Cut F U c d →
      F.c a b + F.c c d + 1 ≤ F.c c b + F.c a d)
    (ab : Cut F T a b) {c d : V} (cd : Cut F U c d) :
    F.c c b + F.c a d = F.c a b + F.c c d + 1 := by
  let f (x : V) := total U.nodes (F.c x)
  let g (x : V) := total U.nodes (fun y => F.c y x)
  let r := U.nodes.length + U.price F
  have big : 2 ≤ U.nodes.length := by
    obtain ⟨vs,p,_⟩ := cd
    rw [← p.length_eq,List.length_append,List.length_cons,List.length_singleton]
    omega
  have low (x y : V) (p : Cut F T x y) (u v : V) (q : Cut F U u v) :
      F.c x y + 1 + 1*F.c u v ≤ F.c u y + F.c x v := by
    have := rule x y p u v q
    omega
  have first (x y : V) (p : Cut F T x y) :
      r + U.nodes.length * F.c x y ≤ f x + g y := by
    have h := average (fun u => F.c u y) (F.c x) _ _ (low x y p) big
    rw [Nat.mul_add,mul_one,one_mul] at h
    unfold f g r
    omega
  have outer := average_at f g r U.nodes.length first ab
  have inner := average_at (fun u => F.c u b) (F.c a) _ _ (low a b ab) cd
  have upper : total T.nodes f + total T.nodes g ≤ 2*T.nodes.length*U.nodes.length :=
    cross_bound F _ _
  have eq : T.nodes.length*r + U.nodes.length*T.price F = 2*T.nodes.length*U.nodes.length := by
    unfold r
    rw [hs,ht]
    ring
  rw [eq] at outer
  rw [Nat.mul_add,mul_one,one_mul,one_mul] at inner
  have := rule a b ab c d cd
  unfold f g r at outer
  unfold f g at upper
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastSplice -/
/-!
# Exchange between two tours

A tour of odd order within its ceiling budget can absorb any balanced
even tour. Two even tours can either merge within their budget or
every pair of unit cuts fits in at least one direction.
-/

namespace OMA.S_wp_representation_c2.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {F : Costs V} {T U : Tour V} {a b c d : V}

private theorem split_cost (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

theorem Cut.join (ab : Cut F T a b) (cd : Cut F U c d) :
    ∃ W : Tour V, W.nodes.Perm (T.nodes ++ U.nodes) ∧
      W.price F + F.c a b + F.c c d = T.price F + U.price F + F.c c b + F.c a d := by
  obtain ⟨xs,p,e⟩ := ab
  obtain ⟨ys,q,f⟩ := cd
  refine ⟨⟨a,xs ++ b :: c :: (ys ++ [d])⟩,?_,?_⟩
  · simpa only [Tour.nodes,List.cons_append,List.append_assoc,List.nil_append] using p.append q
  change F.cost a a (xs ++ b :: c :: (ys ++ [d])) + _ + _ = _
  rw [split_cost,Costs.cost,split_cost F c d a ys [],Costs.cost]
  omega

def Merge (F : Costs V) (T U : Tour V) (r : ℕ) : Prop :=
  ∃ W : Tour V, W.nodes.Perm (T.nodes ++ U.nodes) ∧ W.price F ≤ r

theorem Merge.symm {r : ℕ} (h : Merge F T U r) : Merge F U T r := by
  obtain ⟨W,p,bd⟩ := h
  exact ⟨W,p.trans List.perm_append_comm,bd⟩

private theorem rule (h : ¬Merge F T U (T.price F + U.price F)) (a b : V) (ab : Cut F T a b)
    (c d : V) (cd : Cut F U c d) :
    F.c a b + F.c c d + 1 ≤ F.c c b + F.c a d := by
  obtain ⟨W,p,eq⟩ := ab.join cd
  by_contra! bad
  exact h ⟨W,p,by omega⟩

theorem merge_odd (hs : 2 ≤ T.nodes.length) (ht : 2 ≤ U.nodes.length)
    (un : U.nodes.Nodup) {m n : ℕ} (ls : T.nodes.length = 2*m+1) (lt : U.nodes.length = 2*n)
    (ps : T.price F ≤ m+1) (pt : U.price F ≤ n) : Merge F T U (m+1+n) := by
  by_cases slack : T.price F + U.price F < m+1+n
  · obtain ⟨W,p,cost⟩ := Tour.pair_rule F T U hs ht un
    exact ⟨W,p,by omega⟩
  have s : T.price F = m+1 := by omega
  have t : U.price F = n := by omega
  rw [← s,← t]
  by_contra no
  let f (x : V) := total U.nodes (F.c x)
  let g (x : V) := total U.nodes (fun y => F.c y x)
  have step (a b : V) (p : Cut F T a b) :
      U.nodes.length + U.price F + U.nodes.length * F.c a b ≤ f a + g b := by
    have h := average (F:=F) (T:=U) (fun u => F.c u b) (F.c a) (F.c a b + 1) 1
      (fun c d q => by have := rule no a b p c d q; omega) ht
    rw [Nat.mul_add,mul_one,one_mul] at h
    unfold f g
    omega
  have ub : total T.nodes f + total T.nodes g ≤ 2*T.nodes.length*U.nodes.length :=
    cross_bound F _ _
  have lower := (average f g _ _ step hs).trans ub
  rw [ls,lt,s,t] at lower
  have pos : 0 < n := by omega
  nlinarith only [lower,pos]

theorem unit_cross (hs : 2 ≤ T.nodes.length) (ht : 2 ≤ U.nodes.length)
    (un : U.nodes.Nodup) {m n : ℕ} (ls : T.nodes.length = 2*m) (lt : U.nodes.length = 2*n)
    (ps : T.price F ≤ m) (pt : U.price F ≤ n) (fail : ¬Merge F T U (m+n))
    (ab : Cut F T a b) (cd : Cut F U c d) (one : F.c a b = 1) (one' : F.c c d = 1) :
    F.c c b ≤ 1 ∨ F.c a d ≤ 1 := by
  have tight : m+n ≤ T.price F + U.price F := by
    obtain ⟨W,p,cost⟩ := Tour.pair_rule F T U hs ht un
    by_contra! bad
    exact fail ⟨W,p,by omega⟩
  have s : T.price F = m := by omega
  have t : U.price F = n := by omega
  rw [← s,← t] at fail
  have e := exact_cross (by omega) (by omega) (rule fail) ab cd
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastTours -/
/-! Choose an even tour decomposition with the fewest pieces. -/

namespace OMA.S_wp_representation_c2.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {R : Finset V} {T U : Tour V} {ts us : List (Tour V)}

structure Half (F : Costs V) (T : Tour V) : Prop where
  large : 2 ≤ T.nodes.length
  even : T.nodes.length = 2 * (T.nodes.length / 2)
  cheap : T.price F ≤ T.nodes.length / 2

def Separate (F : Costs V) (T U : Tour V) :=
  ¬Merge F T U (T.nodes.length / 2 + U.nodes.length / 2)

structure Family (F : Costs V) (R : Finset V) (ts : List (Tour V)) : Prop where
  tours : ∀ T ∈ ts, Half F T
  unique : (ts.flatMap Tour.nodes).Nodup
  cover : ∀ x, x ∈ ts.flatMap Tour.nodes ↔ x ∈ R

theorem Family.perm (h : Family F R ts) (p : us.Perm ts) : Family F R us := by
  have q := p.flatMap_right Tour.nodes
  exact ⟨fun t ht => h.tours t (p.mem_iff.mp ht),q.nodup_iff.mpr h.unique,
    fun x => q.mem_iff.trans (h.cover x)⟩

theorem Family.nodup (h : Family F R ts) (ht : T ∈ ts) : T.nodes.Nodup := by
  have h' := h.perm (List.perm_cons_erase ht).symm
  have u := h'.unique
  rw [List.flatMap_cons] at u
  exact (List.nodup_append'.mp u).1

theorem Family.card [DecidableEq V] (h : Family F R ts) :
    (ts.flatMap Tour.nodes).length = R.card := by
  have eq : (ts.flatMap Tour.nodes).toFinset = R := by ext x; rw [List.mem_toFinset,h.cover]
  rw [← eq,List.toFinset_card_of_nodup h.unique]

theorem family_of_even [DecidableEq V] (even : D.EvenCover R) :
    ∃ ts, Family D.costs R ts := by
  induction even with
  | empty => exact ⟨[],by constructor <;> simp⟩
  | @balanced R h =>
    obtain ⟨T,m,un,mem,len,_,cheap⟩ := h.tour
    have pos : 0 < T.nodes.length := by simp [Tour.nodes]
    refine ⟨[T],?_,by simpa using un,fun x => by simpa using mem x⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    constructor <;> omega
  | @join P Q dj _ _ ih jh =>
    obtain ⟨ts,t⟩ := ih
    obtain ⟨us,u⟩ := jh
    refine ⟨ts ++ us,?_,?_,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (t.tours a) (u.tours a)
    · rw [List.flatMap_append]
      exact List.nodup_append'.mpr ⟨t.unique,u.unique,
        fun x hx hy => disjoint_left.mp dj ((t.cover x).mp hx) ((u.cover x).mp hy)⟩
    intro x
    rw [List.flatMap_append,List.mem_append,t.cover,u.cover,mem_union]

theorem Family.combine (h : Family F R (T::U::ts)) (merge : ¬Separate F T U) :
    ∃ W, Family F R (W::ts) := by
  obtain ⟨W,p,cost⟩ := not_not.mp merge
  have ht := h.tours T (by simp)
  have hu := h.tours U (by simp)
  have len := p.length_eq
  rw [List.length_append] at len
  have even₁ := ht.even
  have even₂ := hu.even
  have large := ht.large
  have hw : Half F W := by constructor <;> omega
  have q : ((W::ts).flatMap Tour.nodes).Perm ((T::U::ts).flatMap Tour.nodes) := by
    simp only [List.flatMap_cons,← List.append_assoc]
    exact p.append_right _
  refine ⟨W,?_,q.nodup_iff.mpr h.unique,fun x => q.mem_iff.trans (h.cover x)⟩
  intro t a
  rcases List.mem_cons.mp a with rfl|a
  · exact hw
  exact h.tours t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a))

private theorem all_pairs {α : Type} {P : α → α → Prop} {l : List α}
    (h : ∀ a b r, (a :: b :: r).Perm l → P a b) : l.Pairwise P := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy => h x y _
      ((List.perm_cons_erase hy).symm.cons x),ih ?_⟩
    intro a b r p
    apply h a b (x::r)
    exact ((List.Perm.swap _ _ _).cons a).trans ((List.Perm.swap _ _ _).trans (p.cons x))

theorem Family.reduce (h : Family F R ts) :
    ∃ us, Family F R us ∧ us.Pairwise (Separate F) := by
  suffices ∀ n, ∀ vs : List (Tour V), vs.length = n → Family F R vs →
      ∃ us, Family F R us ∧ us.Pairwise (Separate F) from this _ ts rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro vs len fam
    by_cases ok : vs.Pairwise (Separate F)
    · exact ⟨vs,fam,ok⟩
    have bad : ¬∀ a b r, (a::b::r).Perm vs → Separate F a b := fun h => ok (all_pairs h)
    push Not at bad
    obtain ⟨a,b,r,p,no⟩ := bad
    obtain ⟨W,w⟩ := (fam.perm p).combine no
    have := p.length_eq
    simp only [List.length_cons] at this
    exact ih (r.length+1) (by omega) (W::r) rfl w

end
end OMA.S_wp_representation_c2.Last

/- KitaevExposure -/
/-!
# Exposing four independent letters

For a prescribed set J of letters, maximize the Hall deficit after J
is forbidden. The labels outside a maximizing set can be matched outside
its neighbors and J. This gives the two-root reduction directly. For the
three-unit drop, a smallest maximizer supplies the reversed tree.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {X Y S U J K : Finset V}

/-- The matching leaves every member of J exposed. -/
def Exposes (G : SimpleGraph V) (X S J : Finset V) : Prop :=
  ∃ f : S → V, Function.Injective f ∧ ∀ s, f s ∈ X \ J ∧ G.Adj s.val (f s)

namespace Exposure

def block (G : SimpleGraph V) (X J U : Finset V) :=
  J ∪ neighborsIn G X U

private theorem block_sub (hJ : J ⊆ X) : block G X J U ⊆ X :=
  union_subset hJ (filter_subset _ _)

private theorem restricted (G : SimpleGraph V) (X J U : Finset V) :
    neighborsIn G (X \ J) U = neighborsIn G X U \ J := by
  ext v
  simp only [mem_within,mem_sdiff]
  tauto

private theorem block_size (G : SimpleGraph V) (X J U : Finset V) :
    (block G X J U).card = J.card + (neighborsIn G (X \ J) U).card := by
  have eq : block G X J U = J ∪ neighborsIn G (X \ J) U := by
    rw [block,restricted]
    ext v
    simp only [mem_union,mem_sdiff]
    tauto
  rw [eq,restricted,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

private theorem test : Exposes G X S J ↔
    ∀ U ⊆ S, U.card + J.card ≤ (block G X J U).card := by
  constructor
  · rintro ⟨f,inj,edges⟩ U hU
    let g (u : U) := f ⟨u.val,hU u.property⟩
    have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun v : S => v.val) (inj h))
    have sub : univ.image g ⊆ neighborsIn G (X \ J) U := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      have e := edges ⟨u.val,hU u.property⟩
      exact mem_within.mpr ⟨e.1,u.val,u.property,e.2⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hc
    rw [block_size]
    omega
  intro hall
  apply hall_matching
  intro U hU
  specialize hall U hU
  rw [block_size] at hall
  omega

private structure Best (G : SimpleGraph V) (X S J U : Finset V) : Prop where
  sub : U ⊆ S
  optimal : ∀ W ⊆ S, W.card + (block G X J U).card ≤ U.card + (block G X J W).card
  least : ∀ W ⊆ S, U.card + (block G X J W).card ≤ W.card + (block G X J U).card →
    U.card ≤ W.card

private theorem exists_best (G : SimpleGraph V) (X S J : Finset V) :
    ∃ U, Best G X S J U := by
  let score (W : Finset V) : ℤ := (W.card : ℤ) - (block G X J W).card
  obtain ⟨W,hw,maximal⟩ := exists_max_image S.powerset score ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let top := S.powerset.filter fun Z => score W ≤ score Z
  have hn : top.Nonempty := ⟨W,mem_filter.mpr ⟨hw,le_rfl⟩⟩
  obtain ⟨U,hu,least⟩ := exists_min_image top card hn
  obtain ⟨sub,he⟩ := mem_filter.mp hu
  refine ⟨U,mem_powerset.mp sub,?_,?_⟩
  · intro Z hZ
    have h := (maximal Z (mem_powerset.mpr hZ)).trans he
    unfold score at h
    omega
  intro Z hZ h
  refine least Z (mem_filter.mpr ⟨mem_powerset.mpr hZ,he.trans ?_⟩)
  unfold score
  omega

private theorem Best.deficient (h : Best G X S J U) (no : ¬Exposes G X S J) :
    (block G X J U).card < U.card + J.card := by
  by_contra! ge
  apply no
  apply test.mpr
  intro W hW
  have := h.optimal W hW
  omega

private theorem Best.residual (h : Best G X S J U) :
    Exposes G X (S \ U) (block G X J U) := by
  apply hall_matching
  intro W sub
  have hd : Disjoint U W := disjoint_left.mpr fun _ hu hw => (mem_sdiff.mp (sub hw)).2 hu
  have eq : block G X J (U ∪ W) = block G X J U ∪ neighborsIn G (X \ block G X J U) W := by
    ext x
    rw [restricted]
    have split : (∃ v, (v ∈ U ∨ v ∈ W) ∧ G.Adj v x) ↔
        (∃ v ∈ U, G.Adj v x) ∨ (∃ v ∈ W, G.Adj v x) := by
      constructor
      · rintro ⟨v,hu|hw,e⟩
        · exact .inl ⟨v,hu,e⟩
        exact .inr ⟨v,hw,e⟩
      rintro (⟨v,hv,e⟩|⟨v,hv,e⟩)
      · exact ⟨v,.inl hv,e⟩
      exact ⟨v,.inr hv,e⟩
    simp only [block,mem_union,mem_sdiff,mem_within,split]
    have logic (p q r s : Prop) : (p ∨ q ∧ (r ∨ s)) ↔
        (p ∨ q ∧ r) ∨ (q ∧ s) ∧ ¬(p ∨ q ∧ r) := by tauto
    exact logic _ _ _ _
  have disj : Disjoint (block G X J U) (neighborsIn G (X \ block G X J U) W) :=
    disjoint_left.mpr fun _ hx he => (mem_sdiff.mp (mem_within.mp he).1).2 hx
  have hm := h.optimal _ (union_subset h.sub (sub.trans sdiff_subset))
  rw [eq,card_union_of_disjoint disj,card_union_of_disjoint hd] at hm
  omega

end Exposure

/-- Delete letters Y and labels U. Each deleted label has all its
old neighbors in Y, and the other labels still have a matching. -/
structure Removal (G : SimpleGraph V) (X S Y U : Finset V) : Prop where
  letters : Y ⊆ X
  labels : U ⊆ S
  covered : neighborsIn G X U ⊆ Y
  residual : Exposes G X (S \ U) Y

theorem Removal.neighborhood [Fintype V] (h : Removal G X S Y U)
    (eq : S = neighbors G X) : neighbors G (X \ Y) = S \ U := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hv
    obtain ⟨xx,xy⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨by rw [eq]; exact mem_neighbors.mpr ⟨x,xx,e⟩,?_⟩
    exact fun hu => xy (h.covered (mem_within.mpr ⟨xx,v,hu,e.symm⟩))
  intro hv
  obtain ⟨f,_,edges⟩ := h.residual
  have e := edges ⟨v,hv⟩
  exact mem_neighbors.mpr ⟨f ⟨v,hv⟩,e.1,e.2.symm⟩

theorem Removal.strict (h : Removal G X S Y U)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (W : Finset V) (hw : W ⊆ U) (ne : W.Nonempty) :
    W.card < (neighborsIn G Y W).card := by
  refine (hall W (hw.trans h.labels) ne).trans_le (card_le_card ?_)
  intro x hx
  obtain ⟨xx,v,hv,e⟩ := mem_within.mp hx
  exact mem_within.mpr ⟨h.covered (mem_within.mpr ⟨xx,v,hw hv,e⟩),v,hv,e⟩

namespace Exposure

private theorem grow_roots
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card) :
    ∃ R, Grown G R X S ∧ X.card = R.card + S.card := by
  obtain ⟨f,inj,edges⟩ := hall_matching (G := G) (X := X) (S := S) (by
    intro W hw
    by_cases ne : W.Nonempty
    · exact (hall W hw ne).le
    simp [not_nonempty_iff_eq_empty.mp ne])
  have h := forest_of_matching hall inj edges
  exact ⟨_,h,h.size⟩

private theorem add_spare (h : Exposes G X (S \ U) Y)
    (hy : Y ⊆ X) (hu : U ⊆ S) (d : S.card + 2 ≤ X.card)
    (small : Y.card = U.card + 1) :
    ∃ Z : Finset V, Y ⊆ Z ∧ Z ⊆ X ∧ Z.card = U.card + 2 ∧ Exposes G X (S \ U) Z := by
  obtain ⟨f,inj,edges⟩ := h
  let M := univ.image f
  have size : M.card = S.card - U.card := by
    unfold M
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_sdiff_of_subset hu]
  have spare : ∃ z ∈ X, z ∉ Y ∪ M := by
    by_contra! full
    have sub : X ⊆ Y ∪ M := full
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_le_card hu
    omega
  obtain ⟨z,hz,h⟩ := spare
  have fresh := fun (hy' : z ∈ Y) => h (mem_union_left _ hy')
  refine ⟨insert z Y,subset_insert _ _,insert_subset hz hy,by rw [card_insert_of_notMem fresh]; omega,
    f,inj,?_⟩
  intro t
  obtain ⟨ht,e⟩ := edges t
  obtain ⟨tx,ty⟩ := mem_sdiff.mp ht
  refine ⟨mem_sdiff.mpr ⟨tx,?_⟩,e⟩
  intro he
  have eq := (mem_insert.mp he).resolve_right ty
  exact h (mem_union_right _ (eq ▸ mem_image_of_mem f (mem_univ t)))

/-- If a triple cannot be exposed, remove a region containing the
triple with exactly two roots. -/
theorem two (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : J ⊆ X) (three : J.card = 3)
    (no : ¬Exposes G X S J) :
    ∃ Y U R : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧ Y.card = U.card + 2 ∧
      R.card = 2 ∧ Grown G R Y U := by
  obtain ⟨U,best⟩ := exists_best G X S J
  let B := block G X J U
  have jb : J ⊆ B := subset_union_left
  have nb : neighborsIn G X U ⊆ B := subset_union_right
  have bx : B ⊆ X := block_sub sub
  have upper : B.card < U.card + J.card := best.deficient no
  have ne : U.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,card_empty] at upper
    have := card_le_card jb
    omega
  have lower := (hall _ best.sub ne).trans_le (card_le_card nb)
  have region : ∃ Y : Finset V, B ⊆ Y ∧ Y ⊆ X ∧ Y.card = U.card + 2 ∧
      Exposes G X (S \ U) Y := by
    by_cases eq : B.card = U.card + 2
    · exact ⟨B,Subset.rfl,bx,eq,best.residual⟩
    exact add_spare best.residual bx best.sub d (show B.card = U.card + 1 by omega)
  obtain ⟨Y,by',yx,size,left⟩ := region
  have remove : Removal G X S Y U := ⟨yx,best.sub,nb.trans by',left⟩
  obtain ⟨R,tree,hR⟩ := grow_roots (remove.strict hall)
  exact ⟨Y,U,R,jb.trans by',remove,size,by omega,tree⟩

private theorem Best.reverse_hall (h : Best G X S K U) :
    ∀ W ⊆ block G X K U \ K, W.Nonempty → W.card < (neighborsIn G U W).card := by
  intro W sub ne
  let B := neighborsIn G U W
  let Y := block G X K U
  have wy : W ⊆ Y := sub.trans sdiff_subset
  have bu : B ⊆ U := filter_subset _ _
  have bn : B.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    obtain ⟨hy,nk⟩ := mem_sdiff.mp (sub hv)
    obtain ⟨_,u,hu,e⟩ := mem_within.mp ((mem_union.mp hy).resolve_left nk)
    exact ⟨u,mem_within.mpr ⟨hu,v,hv,e.symm⟩⟩
  have lost : block G X K (U \ B) ⊆ Y \ W := by
    intro x hx
    rcases mem_union.mp hx with hk|hx
    · exact mem_sdiff.mpr ⟨mem_union_left _ hk,fun hw => (mem_sdiff.mp (sub hw)).2 hk⟩
    obtain ⟨xx,u,hu,e⟩ := mem_within.mp hx
    obtain ⟨uu,no⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_within.mpr ⟨xx,u,uu,e⟩),
      fun hw => no (mem_within.mpr ⟨uu,x,hw,e.symm⟩)⟩
  have sz := card_le_card lost
  rw [card_sdiff_of_subset wy] at sz
  have hp := card_pos.mpr bn
  have := card_le_card bu
  have := card_le_card wy
  change W.card < B.card
  by_contra! small
  have hh := h.least (U \ B) (sdiff_subset.trans h.sub) (by
    change _ ≤ _ + Y.card
    rw [card_sdiff_of_subset bu]
    omega)
  rw [card_sdiff_of_subset bu] at hh
  omega

/-- When every triple can be exposed but the whole four-set cannot,
the removed labels form a tree whose own edge labels are Y minus K. -/
theorem three (sub : K ⊆ X) (four : K.card = 4)
    (every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J)
    (no : ¬Exposes G X S K) :
    ∃ Y U : Finset V, K ⊆ Y ∧ Y = neighborsIn G X U ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ ∃ r, Grown G {r} U (Y \ K) := by
  obtain ⟨U,best⟩ := exists_best G X S K
  let Y := block G X K U
  have ky : K ⊆ Y := subset_union_left
  have ny : neighborsIn G X U ⊆ Y := subset_union_right
  have upper : Y.card < U.card + K.card := best.deficient no
  have lower (v) (hv : v ∈ K) :
      U.card + 3 ≤ (block G X (K.erase v) U).card := by
    have size : (K.erase v).card = 3 := by rw [card_erase_of_mem hv,four]
    have h := test.mp (every _ (erase_subset _ _) size) U best.sub
    rwa [size] at h
  have inc (v) : block G X (K.erase v) U ⊆ Y :=
    union_subset ((erase_subset _ _).trans ky) ny
  have size : Y.card = U.card + 3 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
    have := (lower _ hv).trans (card_le_card (inc v))
    omega
  have eq : Y = neighborsIn G X U := by
    refine Subset.antisymm ?_ ny
    intro v hv
    by_contra bad
    have vk := (mem_union.mp hv).resolve_right bad
    have strict : block G X (K.erase v) U ⊂ Y := by
      refine ⟨inc v,fun h => ?_⟩
      exact (mem_erase.mp ((mem_union.mp (h hv)).resolve_right bad)).1 rfl
    have := card_lt_card strict
    have := lower v vk
    omega
  have rel : Removal G X S Y U := ⟨block_sub sub,best.sub,ny,best.residual⟩
  obtain ⟨R,tree,card⟩ := grow_roots best.reverse_hall
  change U.card = R.card + (Y \ K).card at card
  rw [card_sdiff_of_subset ky] at card
  have := card_le_card ky
  obtain ⟨r,hr⟩ := card_eq_one.mp (show R.card = 1 by omega)
  exact ⟨Y,U,ky,eq,rel,size,r,hr ▸ tree⟩

/-- The three alternatives for a four-set in the independent side.
The labels still to be processed retain a matching in each case. -/
theorem four (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : K ⊆ X) (size : K.card = 4) :
    Exposes G X S K ∨
    (∃ Y U : Finset V, K ⊆ Y ∧ Y = neighborsIn G X U ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ ∃ r, Grown G {r} U (Y \ K)) ∨
    (∃ J ⊆ K, J.card = 3 ∧ ∃ Y U R : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧
      Y.card = U.card + 2 ∧ R.card = 2 ∧ Grown G R Y U) := by
  by_cases all : Exposes G X S K
  · exact .inl all
  by_cases triples : ∀ J ⊆ K, J.card = 3 → Exposes G X S J
  · exact .inr (.inl (three sub size triples all))
  push Not at triples
  obtain ⟨J,hj,hc,no⟩ := triples
  exact .inr (.inr ⟨J,hj,hc,two hall d (hj.trans sub) hc no⟩)

end Exposure
end
end OMA.S_wp_representation_c2.Surplus

/- KitaevCrossMatching -/
/-!
# The residual matching of a tree path

Pair the vertices in the even tail of the path. The resulting matching,
together with the one outside the path, covers the tree except for its
starting letter. The two sides now have equal size, so if either side
is independent every matching edge meets that side.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {F : Costs V}
    {A B X S P Q R : Finset V} {f g : V → V} {r x y : V}

/-- Keep the edges incident to the designated independent letters. -/
def crossing (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ X ∨ y ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem crossing_le : crossing G X ≤ G := fun _ _ h => h.1

theorem crossing_mono (sub : X ⊆ S) : crossing G X ≤ crossing G S :=
  fun _ _ h => ⟨h.1,h.2.imp (fun hx => sub hx) (fun hx => sub hx)⟩

variable [DecidableEq V]

omit [DecidableEq V] in
theorem matching_mono {H : SimpleGraph V} (sub : G ≤ H) (m : MatchingOn G P f) :
    MatchingOn H P f := by
  intro v hv
  obtain ⟨a,b,c⟩ := m v hv
  exact ⟨a,b,sub c⟩

/-- An independent half of a matched set meets every matched pair. -/
theorem balanced_matching (m : MatchingOn G R f)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) (ar : A ⊆ R)
    (size : R.card ≤ 2*A.card) : MatchingOn (crossing G X) R f := by
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    exact (m x (ar hx)).2.1.symm.trans ((congrArg f eq).trans (m y (ar hy)).2.1)
  have sep : Disjoint A (A.image f) := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ind _ (ax hx) _ (ax hy) (m x (ar hx)).2.2
  have eq : A ∪ A.image f = R := by
    refine eq_of_subset_of_card_le (union_subset ar ?_) ?_
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (m x (ar hx)).1
    rw [card_union_of_disjoint sep,card_image_of_injOn inj]
    omega
  intro y hy
  obtain ⟨fy,inv,edge⟩ := m y hy
  refine ⟨fy,inv,edge,?_⟩
  rw [← eq] at hy
  rcases mem_union.mp hy with h|h
  · exact .inl (ax h)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [(m x (ar hx)).2.1]
  exact .inr (ax hx)

private theorem balanced_part (m : MatchingOn G P f) (n : MatchingOn G Q g)
    (hd : Disjoint P Q) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (ax : A ⊆ X) (ar : A ⊆ P ∪ Q) (size : (P ∪ Q).card ≤ 2*A.card) :
    MatchingOn (crossing G X) P f := by
  let h (v : V) := if v ∈ P then f v else g v
  have onP (v) (hv : v ∈ P) : h v = f v := if_pos hv
  have onQ (v) (hv : v ∈ Q) : h v = g v := if_neg (disjoint_right.mp hd hv)
  have both : MatchingOn G (P ∪ Q) h := by
    intro v hv
    rcases mem_union.mp hv with hp|hq
    · obtain ⟨a,b,c⟩ := m v hp
      rw [onP _ hp,onP _ a]
      exact ⟨mem_union_left _ a,b,c⟩
    obtain ⟨a,b,c⟩ := n v hq
    rw [onQ _ hq,onQ _ a]
    exact ⟨mem_union_right _ a,b,c⟩
  intro v hv
  refine ⟨(m v hv).1,(m v hv).2.1,?_⟩
  rw [← onP _ hv]
  exact (balanced_matching both ind ax ar size v (mem_union_left _ hv)).2.2

private theorem Grown.incident (tree : Grown G {r} A B) (hy : y ∈ A) :
    A = {y} ∨ ∃ z, G.Adj y z := by
  induction tree with
  | roots => exact .inl (by rw [mem_singleton.mp hy])
  | @branch A B a b t _ ha _ _ e f ih =>
    rcases mem_insert.mp hy with rfl|h
    · exact .inr ⟨t,f.symm⟩
    rcases ih h with eq|hit
    · rw [eq] at ha
      exact .inr ⟨t,mem_singleton.mp ha ▸ e⟩
    exact .inr hit

/-- The path data needed after growth, with a prescribed graph for
the residual matching and separate ambient costs. -/
def CrossRoute (H : SimpleGraph V) (F : Costs V) (P : Finset V) (x y : V) (d : ℤ) :=
  ∃ (vs : List V) (k : ℕ), (x :: vs).Nodup ∧ (x :: vs).toFinset ⊆ P ∧
    y ∈ x :: vs ∧ (x = y → vs = []) ∧ vs.length = 2*k ∧
    (∀ z, (F.cost x z vs : ℤ) = k + d + F.c z y) ∧
    ∃ f, MatchingOn H (P \ (x :: vs).toFinset) f

theorem Route.forget_chain {d : ℤ} (h : Route G F P x y d) : CrossRoute G F P x y d := by
  obtain ⟨vs,k,hn,sub,last,single,len,_,price,rest⟩ := h
  exact ⟨vs,k,hn,sub,last,single,len,price,rest⟩

theorem Grown.cross_routes (D : SemiTransitive G) (tree : Grown G {r} A B)
    (ab : Disjoint A B) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (side : A ⊆ X ∨ B ⊆ X) :
    ∃ g : V → ℤ, ∀ x ∈ A, ∀ y ∈ A,
      CrossRoute (crossing G X) D.costs (A ∪ B) x y (g x - g y) := by
  obtain ⟨g,paths⟩ := tree.routes D ab
  refine ⟨g,?_⟩
  intro x hx y hy
  obtain ⟨vs,k,hn,sub,last,single,len,path,price,f,rest⟩ := paths x hx y hy
  refine ⟨vs,k,hn,sub,last,single,len,price,f,?_⟩
  have chain : List.IsChain G.Adj vs := by
    rcases tree.incident hy with eq|⟨z,edge⟩
    · rw [eq] at hx
      rw [single (mem_singleton.mp hx)]
      exact .nil
    exact (path z edge).left_of_append.tail
  obtain ⟨m,tail⟩ := even_chain _ (List.nodup_cons.mp hn).2 chain ⟨k,by omega⟩
  let P := (A ∪ B) \ (x :: vs).toFinset
  have hd : Disjoint P vs.toFinset :=
    disjoint_left.mpr fun v hv h => (mem_sdiff.mp hv).2
      (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
  have eq : P ∪ vs.toFinset = A.erase x ∪ B := by
    have no : x ∉ vs.toFinset := fun h => (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp h)
    have xb : x ∉ B := disjoint_left.mp ab hx
    ext v
    by_cases e : v = x
    · simp [e,P,no,xb]
    have inside : v ∈ vs.toFinset → v ∈ A ∪ B := by
      intro h
      apply sub
      rw [List.toFinset_cons]
      exact mem_insert_of_mem h
    simp only [P,mem_union,mem_sdiff,List.toFinset_cons,mem_insert,mem_erase] at inside ⊢
    tauto
  have count : (A.erase x).card = B.card := by
    have := tree.size
    rw [card_singleton] at this
    rw [card_erase_of_mem hx]
    omega
  have size : (P ∪ vs.toFinset).card = 2*B.card := by
    rw [eq,card_union_of_disjoint (ab.mono_left (erase_subset _ _)),count]
    omega
  rcases side with ax|bx
  · exact balanced_part rest tail hd ind ((erase_subset _ _).trans ax)
      (by rw [eq]; exact subset_union_left) (by rw [size,count])
  exact balanced_part rest tail hd ind bx (by rw [eq]; exact subset_union_right) size.le

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevReverseTree -/
/-!
# The reversed tree in a three-unit reduction

The four letters have total tour cost two. Optimize the entry and exit
of a tree path separately at each letter. A neighbor bounds their sum
by one. Integrality then gives a step where the optimal path can be
inserted at no extra cost beyond the number of labels on the path.
-/

namespace OMA.S_wp_representation_c2.Surplus.Exposure
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G}
    {K X S U B : Finset V} {a b c d x y r : V}

private theorem path_cost (F : Costs V) (x a b c d : V) (xs : List V) :
    F.cost x a (xs ++ [b,c,d]) =
      F.cost x b xs + F.c c b + F.c d c + F.c a d := by
  induction xs generalizing x with
  | nil => simp [Costs.cost,add_assoc]
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- The removed vertices have a good tour and a matching of the rest. -/
def Covered (G : SimpleGraph V) (F : Costs V) (Z : Finset V) : Prop :=
  ∃ (T : Tour V) (k : ℕ), Tour.Good F T k ∧ T.nodes.toFinset ⊆ Z ∧
    ∃ f, MatchingOn G (Z \ T.nodes.toFinset) f

theorem Covered.mono {H : SimpleGraph V} {F : Costs V} {Z : Finset V}
    (h : Covered G F Z) (sub : G ≤ H) : Covered H F Z := by
  obtain ⟨T,k,good,inside,m,paired⟩ := h
  exact ⟨T,k,good,inside,m,matching_mono sub paired⟩

private theorem insert_path {F : Costs V} {g : V → ℤ}
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (hd : Disjoint K B) (sum : F.c b a + F.c c b + F.c d c + F.c a d = 2)
    (path : CrossRoute G F B x y (g x - g y))
    (low : (F.c x a : ℤ) + g x + ((F.c b y : ℤ) - g y) ≤ F.c b a) :
    Covered G F (K ∪ B) := by
  obtain ⟨xs,k,hn,sub,_,_,len,price,rest⟩ := path
  let T : Tour V := ⟨a,x :: (xs ++ [b,c,d])⟩
  have perm : T.nodes.Perm ([a,b,c,d] ++ (x :: xs)) :=
    (List.perm_append_comm (l₁ := x :: xs) (l₂ := [b,c,d])).cons a
  have distinct : T.nodes.Nodup := by
    apply perm.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨unique,hn,?_⟩
    intro v hv h
    have hk : v ∈ K := by rw [← key]; exact List.mem_toFinset.mpr hv
    exact disjoint_left.mp hd hk (sub (List.mem_toFinset.mpr h))
  have size : T.nodes.length = 2*(k+2)+1 := by
    rw [perm.length_eq,List.length_append]
    simp only [List.length_cons,List.length_nil,len]
    omega
  have cheap : T.price F ≤ k+2 := by
    change F.c x a + F.cost x a (xs ++ [b,c,d]) ≤ k+2
    rw [path_cost]
    have p := price b
    omega
  have eq : T.nodes.toFinset = K ∪ (x :: xs).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,key]
  refine ⟨T,k+2,⟨distinct,size,by omega,cheap⟩,?_,?_⟩
  · rw [eq]
    exact union_subset_union (Subset.rfl) sub
  have rem : (K ∪ B) \ T.nodes.toFinset = B \ (x :: xs).toFinset := by
    rw [eq]
    ext v
    have h : v ∈ B → v ∉ K := fun he => disjoint_right.mp hd he
    simp only [mem_sdiff,mem_union]
    tauto
  rwa [rem]

private theorem from_routes {H : SimpleGraph V} (D : SemiTransitive G)
    (routes : ∃ g : V → ℤ, ∀ x ∈ U, ∀ y ∈ U,
      CrossRoute H D.costs (U ∪ B) x y (g x - g y))
    (hd : Disjoint K (U ∪ B))
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (touch : ∀ i ∈ K, ∃ v ∈ U, G.Adj i v) :
    Covered H D.costs (K ∪ (U ∪ B)) := by
  obtain ⟨g,paths⟩ := routes
  have ne : U.Nonempty := by
    obtain ⟨v,hv,_⟩ := touch a (by rw [← key]; simp)
    exact ⟨v,hv⟩
  choose p hp first using fun i =>
    U.exists_min_image (fun v => (D.costs.c v i : ℤ) + g v) ne
  choose q hq last using fun i =>
    U.exists_min_image (fun v => (D.costs.c i v : ℤ) - g v) ne
  let L (i) := (D.costs.c (p i) i : ℤ) + g (p i)
  let R (i) := (D.costs.c i (q i) : ℤ) - g (q i)
  have bound (i) (hi : i ∈ K) : L i + R i ≤ 1 := by
    obtain ⟨v,hv,e⟩ := touch i hi
    have left : L i ≤ (D.costs.c v i : ℤ) + g v := first i v hv
    have right : R i ≤ (D.costs.c i v : ℤ) - g v := last i v hv
    have := (D.pair_iff i v e.ne).mpr e
    omega
  have pick (i j l m : V) (perm : [i,j,l,m].Perm [a,b,c,d])
      (total : D.costs.c j i + D.costs.c l j + D.costs.c m l + D.costs.c i m = 2)
      (le : L i + R j ≤ D.costs.c j i) : Covered H D.costs (K ∪ (U ∪ B)) :=
    insert_path (g := g) (perm.nodup_iff.mpr unique)
      ((List.toFinset_eq_of_perm _ _ perm).trans key) hd total
      (paths _ (hp i) _ (hq j)) le
  by_cases ab : L a + R b ≤ D.costs.c b a
  · exact pick a b c d (List.Perm.refl _) sum ab
  by_cases bc : L b + R c ≤ D.costs.c c b
  · exact pick b c d a (List.perm_append_comm (l₁ := [b,c,d]) (l₂ := [a])) (by omega) bc
  by_cases cd : L c + R d ≤ D.costs.c d c
  · exact pick c d a b (List.perm_append_comm (l₁ := [c,d]) (l₂ := [a,b])) (by omega) cd
  apply pick d a b c (List.perm_append_comm (l₁ := [d]) (l₂ := [a,b,c])) (by omega)
  have := bound a (by rw [← key]; simp)
  have := bound b (by rw [← key]; simp)
  have := bound c (by rw [← key]; simp)
  have := bound d (by rw [← key]; simp)
  omega

/-- Insert a path from a reversed tree. Its tree vertices need not
form an independent set. -/
theorem reversed (D : SemiTransitive G) (tree : Grown G {r} U B)
    (apart : Disjoint U B) (hd : Disjoint K (U ∪ B))
    (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (touch : ∀ i ∈ K, ∃ v ∈ U, G.Adj i v) :
    Covered G D.costs (K ∪ (U ∪ B)) := by
  obtain ⟨g,paths⟩ := tree.routes D apart
  exact from_routes D ⟨g,fun x hx y hy => (paths x hx y hy).forget_chain⟩
    hd unique key sum touch

/-- The full three-unit drop, including coverage of every removed
vertex and a matching on the retained side. -/
theorem three_drop (D : SemiTransitive G) (apart : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (sub : K ⊆ X) (unique : [a,b,c,d].Nodup) (key : [a,b,c,d].toFinset = K)
    (sum : D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2)
    (every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J)
    (no : ¬Exposes G X S K) :
    ∃ Y U : Finset V, K ⊆ Y ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ Covered (crossing G Y) D.costs (Y ∪ U) := by
  have size : K.card = 4 := by rw [← key,List.toFinset_card_of_nodup unique]; rfl
  obtain ⟨Y,U,ky,eq,rem,card,r,tree⟩ := three sub size every no
  have hd : Disjoint U Y := apart.symm.mono rem.labels rem.letters
  have sep : Disjoint K (U ∪ (Y \ K)) :=
    disjoint_union_right.mpr ⟨hd.symm.mono_left ky,
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h⟩
  have touch (i) (hi : i ∈ K) : ∃ v ∈ U, G.Adj i v := by
    have hy := ky hi
    rw [eq] at hy
    obtain ⟨_,v,hv,e⟩ := mem_within.mp hy
    exact ⟨v,hv,e.symm⟩
  have routes := tree.cross_routes (X := Y) D (hd.mono_right sdiff_subset)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) (.inr sdiff_subset)
  have cover := from_routes D routes sep unique key sum touch
  have union : K ∪ (U ∪ (Y \ K)) = Y ∪ U := by
    rw [union_comm U,← union_assoc,union_sdiff_of_subset ky]
  rw [union] at cover
  exact ⟨Y,U,ky,rem,card,cover⟩

end
end OMA.S_wp_representation_c2.Surplus.Exposure

/- KitaevLeaves -/
/-!
# The small-neighborhood cases of surplus one

With just one neighbor, postpone the final exit until every matching
edge has been inserted. With none, either set the isolate aside or
insert it into an odd tour using its rounding allowance.
-/

namespace OMA.S_wp_representation_c2
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {A R : Finset V} {x : V} {mate : V → V}

namespace OpenList

variable [Fintype V]

/-- On a list avoiding A and its neighborhood, no step carries a full
visit surcharge. The final step to the unique neighbor costs zero. -/
private theorem late_exit (H : Normalized G A D.costs F)
    (one : (neighbors G A).card = 1) {s : V} (hs : s ∈ neighbors G A)
    (xs : List V) (away : ∀ v ∈ xs, v ∉ A ∧ v ∉ neighbors G A) :
    price G (neighbors G A) F (xs ++ [s]) = price G A F xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨va,vn⟩ := away v List.mem_cons_self
    cases vs with
    | nil =>
      obtain ⟨w,hw,zero⟩ := H.exit v va
      have eq : w = s := by
        obtain ⟨u,hu⟩ := card_eq_one.mp one
        rw [hu,mem_singleton] at hw hs
        exact hw.trans hs.symm
      subst w
      simp [price,cost,step,vn,zero]
    | cons u us =>
      have tail := ih (fun a ha => away a (List.mem_cons_of_mem _ ha))
      change step G (neighbors G A) F v u + price G (neighbors G A) F ((u :: us) ++ [s]) =
        step G A F v u + price G A F (u :: us)
      rw [tail]
      simp [step,va,vn]

variable [DecidableEq V]

theorem single_neighbor (H : Normalized G A D.costs F)
    (one : (neighbors G A).card = 1) (two : A.card = 2)
    (ne : (univ \ (A ∪ neighbors G A)).Nonempty)
    (cs : List (Tour V)) (odd : ∀ C ∈ cs, C.OddCycle G)
    (unique : (cs.flatMap Tour.nodes).Nodup)
    (inside : (cs.flatMap Tour.nodes).toFinset ⊆ univ \ (A ∪ neighbors G A))
    (matching : MatchingOn G ((univ \ (A ∪ neighbors G A)) \ (cs.flatMap Tour.nodes).toFinset) mate) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  let S := neighbors G A
  let L := univ \ (A ∪ S)
  have disj : Disjoint A S := separated H
  have part (x) (hx : x ∈ L) : x ∉ A ∧ x ∉ S := by
    have h := (mem_sdiff.mp hx).2
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs => h (mem_union_right _ hs)⟩
  obtain ⟨U,un,size,sub,cheap,rest⟩ := initial_tour D ne cs odd unique inside matching
  have contained (x) (hx : x ∈ U.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  obtain ⟨xs,s,p,hs,bound⟩ := cut G S F U (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) (Tour.price_pos F U size un)
  have dist (x) (hx : x ∈ xs) := contained x (p.mem_iff.mp hx)
  change price G (neighbors G A) F (xs ++ [s]) + 1 ≤ U.price F at bound
  rw [late_exit H one hs xs dist,H.tours U (fun x hx => (contained x hx).1)] at bound
  have eq := List.toFinset_eq_of_perm _ _ p
  rw [← eq] at rest sub
  change xs.toFinset ⊆ L at sub
  change MatchingOn G (L \ xs.toFinset) mate at rest
  have nodup := p.nodup_iff.mpr un
  have len := p.length_eq
  have hr (x) (hx : x ∈ L \ xs.toFinset) : x ∉ A ∧ x ∉ xs := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    exact ⟨(part x hl).1,fun he => hn (List.mem_toFinset.mpr he)⟩
  -- A has size two and stays outside the list. Thus the insertion
  -- estimate applies with b = length - 2 and no surcharge anywhere.
  obtain ⟨ys,uy,cover,budget⟩ := fill_matching (S := A) (b := xs.length - 2)
    H.graph (by omega) rest hr nodup (by omega) (by omega)
  have all (x) : x ∈ ys ↔ x ∈ L := by
    rw [cover,mem_sdiff,List.mem_toFinset]
    have h : x ∈ xs → x ∈ L := fun hx => sub (List.mem_toFinset.mpr hx)
    tauto
  have away (x) (hx : x ∈ ys) := part x ((all x).mp hx)
  have exit := late_exit H one hs ys away
  have ns : s ∉ ys := fun h => (away s h).2 hs
  have more : (ys ++ [s]).Nodup := by
    refine List.nodup_append'.mpr ⟨uy,by simp,?_⟩
    intro x hx hx'
    exact ns ((List.mem_singleton.mp hx') ▸ hx)
  have cov (x) : x ∈ ys ++ [s] ↔ x ∉ A := by
    have eqS : S = {s} := by
      obtain ⟨u,hu⟩ := card_eq_one.mp one
      change neighbors G A = {s}
      change s ∈ neighbors G A at hs
      rw [hu,mem_singleton] at hs
      rwa [hs]
    rw [List.mem_append,all,List.mem_singleton]
    have ha := disjoint_right.mp disj hs
    unfold L
    rw [eqS]
    simp only [mem_sdiff,mem_univ,mem_union,mem_singleton,true_and]
    grind
  have total : L.card + 3 = Fintype.card V := by
    have h := card_le_univ (A ∪ S)
    change S.card = 1 at one
    rw [card_union_of_disjoint disj] at h
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint disj]
    omega
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup nodup] at le
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup nodup] at budget
  have final : price G (neighbors G A) F (ys ++ [s]) + 2 ≤ Fintype.card V / 2 := by
    rw [exit]
    omega
  generalize hy : ys ++ [s] = zs at more cov final
  cases zs with
  | nil => simp at hy
  | cons u vs => exact word H u vs more cov final

end OpenList

namespace Surplus

private theorem single_step {v a b : V}
    (bad : F.c b a + 2 ≤ F.c v a + F.c b v) :
    F.c b a + F.c v b ≤ F.c v a := by
  by_cases eq : v = b
  · subst v
    rw [F.diag,add_zero]
  have := F.pair v b eq
  omega

/-- A failed insertion at each step would force a drop of at least the
total cost in the directed distance to v. -/
private theorem no_single (F : Costs V) (u z v : V) (vs : List V)
    (bad : ¬ ∃ ys : List V, ys.length = vs.length + 1 ∧
      (∀ t, t ∈ ys ↔ t = v ∨ t ∈ vs) ∧ F.cost u z ys ≤ F.cost u z vs + 1) :
    F.cost u z vs + F.c v z ≤ F.c v u := by
  induction vs generalizing u with
  | nil =>
    apply single_step
    by_contra! h
    exact bad ⟨[v],rfl,by simp,by simp only [Costs.cost]; omega⟩
  | cons y ys ih =>
    have h : F.c y u + F.c v y ≤ F.c v u := by
      apply single_step
      by_contra! h
      exact bad ⟨v :: y :: ys,rfl,by simp,by simp only [Costs.cost]; omega⟩
    have tail := ih y (by
      rintro ⟨xs,len,mem,price⟩
      exact bad ⟨y :: xs,by simp [len],by simp only [List.mem_cons,mem]; tauto,
        by simp only [Costs.cost]; omega⟩)
    rw [Costs.cost]
    omega

/-- Any letter can be inserted into a positive closed tour for at
most one additional unit. -/
theorem insert_single (F : Costs V) (U : Tour V) (pos : 0 < U.price F) (v : V) :
    ∃ W : Tour V, W.nodes.length = U.nodes.length + 1 ∧
      (∀ t, t ∈ W.nodes ↔ t = v ∨ t ∈ U.nodes) ∧ W.price F ≤ U.price F + 1 := by
  by_contra bad
  have h := no_single F U.root U.root v U.tail (by
    rintro ⟨ys,len,mem,price⟩
    exact bad ⟨⟨U.root,ys⟩,by simp [Tour.nodes,len],
      by simp only [Tour.nodes,List.mem_cons,mem]; tauto,price⟩)
  unfold Tour.price at pos
  omega

variable [DecidableEq V] [Fintype V]

private theorem from_univ {w : List V} {k : ℕ} (hw : OnSet G univ k w) (hk : 0 < k) :
    (∀ v, w.count v = k) ∧ Represents G w := by
  have hc := fun v => hw.copies v (mem_univ _)
  refine ⟨hc,fun v => List.count_pos_iff.mp (by rw [hc]; exact hk),?_⟩
  intro u v hne
  rw [← alternates_iff hne,hw.adj u (mem_univ _) v (mem_univ _) hne]

private theorem isolate (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V)
    (isolated : ∀ y, ¬ G.Adj x y) (whole : R = univ \ {x})
    (U : Tour V) (un : U.nodes.Nodup) (size : 2 ≤ U.nodes.length)
    (sub : U.nodes.toFinset ⊆ R) (cheap : 2*U.price D.costs ≤ U.nodes.length)
    (rest : MatchingOn G (R \ U.nodes.toFinset) mate) :
    ∃ out : List V, (∀ y, out.count y = Fintype.card V / 2) ∧ Represents G out := by
  let P := U.nodes.toFinset
  let k := Fintype.card V / 2
  have hk : 2 ≤ k := by unfold k; omega
  have pc : P.card = U.nodes.length := List.toFinset_card_of_nodup un
  have le : P.card ≤ R.card := card_le_card sub
  have nx : x ∉ R := by simp [whole]
  have nx' : x ∉ P := fun he => nx (sub he)
  have count : R.card + 1 = Fintype.card V := by
    rw [whole,card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
    omega
  obtain ⟨m,hm⟩ := rest.even
  rw [card_sdiff_of_subset sub] at hm
  change R.card - P.card = m + m at hm
  change MatchingOn G (R \ P) mate at rest
  by_cases even : Even P.card
  · obtain ⟨r,hr⟩ := even
    have bal : D.Balanced P := by
      refine ⟨U.root,U.tail,r,fun _ => List.mem_toFinset,by omega,?_,?_⟩
      · change U.nodes.length = 2*r
        omega
      change U.price D.costs ≤ r
      omega
    have closed : SemiTransitive.Closed G R := by
      intro u _ v e
      rw [whole]
      exact mem_sdiff.mpr ⟨mem_univ _,fun hv =>
        isolated u ((mem_singleton.mp hv) ▸ e.symm)⟩
    have eq : P ∪ (R \ P) = R := union_sdiff_of_subset sub
    obtain ⟨w,hw⟩ := bal.finish rest (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
      (by rwa [eq]) hk (by rw [eq]; unfold k; omega)
    rw [eq] at hw
    obtain ⟨a,ha⟩ := D.pad (S := {x}) x [] (by simp) (k := k) (by simp [Costs.cost,D.costs.diag])
    have hd : Disjoint R {x} := disjoint_singleton_right.mpr nx
    have word := hw.concat ha hd closed hk
    rw [whole,sdiff_union_of_subset (subset_univ _)] at word
    exact ⟨_,from_univ word (by omega)⟩
  have odd : P.card = 2*(P.card/2)+1 := by
    have neq : P.card ≠ P.card/2 + P.card/2 := fun h => even ⟨_,h⟩
    omega
  obtain ⟨W,len,mem,price⟩ := insert_single D.costs U (Tour.price_pos D.costs U size un) x
  have bal : D.Balanced (insert x P) := by
    refine ⟨W.root,W.tail,P.card/2+1,?_,?_,?_,?_⟩
    · intro t
      change t ∈ insert x P ↔ t ∈ W.nodes
      rw [mem_insert,mem]
      simp [P]
    · rw [card_insert_of_notMem nx']
      omega
    · change W.nodes.length = _
      omega
    change W.price D.costs ≤ _
    omega
  have hd : Disjoint (insert x P) (R \ P) := by
    rw [disjoint_insert_left]
    exact ⟨fun h => nx (mem_sdiff.mp h).1,disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha⟩
  have eq : insert x P ∪ (R \ P) = univ := by
    rw [insert_union,union_sdiff_of_subset sub,whole,insert_sdiff_self_of_mem (mem_univ _)]
  obtain ⟨w,hw⟩ := bal.finish rest hd (by rw [eq]; simp [SemiTransitive.Closed]) hk
    (by rw [eq,card_univ]; unfold k; omega)
  rw [eq] at hw
  exact ⟨w,from_univ hw (by omega)⟩

/-- All surplus-one cases with a nonempty remainder. -/
theorem Optimum.one_nonempty (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1)
    (ne : (univ \ (A ∪ neighbors G A)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases large : 2 ≤ (neighbors G A).card
  · exact h.one_open one large ne D hn
  obtain ⟨cs,_,odd,unique,sub,rest⟩ := h.outside_partition
  by_cases has : (neighbors G A).Nonempty
  · rcases h.one_normalized one has D hn with word|⟨_,norm⟩
    · exact word
    have := card_pos.mpr has
    exact OpenList.single_neighbor norm (by omega) (by omega) ne cs odd unique sub rest
  have emp := not_nonempty_iff_eq_empty.mp has
  have size : A.card = 1 := by simpa [emp] using one
  obtain ⟨x,hx⟩ := card_eq_one.mp size
  have alone (y) (e : G.Adj x y) : False :=
    has ⟨y,mem_neighbors.mpr ⟨x,by simp [hx],e⟩⟩
  obtain ⟨U,un,len,inside,price,paired⟩ := OpenList.initial_tour D ne cs odd unique sub rest
  exact isolate D hn alone (by rw [emp,union_empty,hx]) U un len inside price paired

end Surplus
end
end OMA.S_wp_representation_c2

/- KitaevTwoTrees -/
/-!
# Two incompatible trees

A successful path in either tree supplies a good odd tour. Insert a
single letter of the other tree and match away from both paths.
Otherwise the potential equations hold within both trees. Unequal
adjusted costs across them give two steps to join a pair of paths.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {D : SemiTransitive G}
    {A B C E P Q R S X Y : Finset V} {g h : V → ℤ} {r s x y : V}

/-- Two roots give disjoint trees whose labels also partition the old
label set. -/
theorem Grown.split (tree : Grown G {r,s} X S) (ne : r ≠ s) :
    ∃ A B C E : Finset V, Grown G {r} A B ∧ Grown G {s} C E ∧
      Disjoint A C ∧ Disjoint B E ∧ X = A ∪ C ∧ S = B ∪ E := by
  induction tree with
  | roots => exact ⟨{r},∅,{s},∅,.roots,.roots,by simp [ne],by simp,by simp,by simp⟩
  | @branch X S a b t _ ha hb ht left right ih =>
    obtain ⟨A,B,C,E,first,last,ac,be,rfl,rfl⟩ := ih
    have nb : b ∉ A ∧ b ∉ C := by simpa using hb
    have nt : t ∉ B ∧ t ∉ E := by simpa using ht
    rcases mem_union.mp ha with h|h
    · refine ⟨insert b A,insert t B,C,E,first.branch h nb.1 nt.1 left right,last,
        disjoint_insert_left.mpr ⟨nb.2,ac⟩,disjoint_insert_left.mpr ⟨nt.2,be⟩,?_,?_⟩
      · rw [insert_union]
      rw [insert_union]
    refine ⟨A,B,insert b C,insert t E,first,last.branch h nb.2 nt.2 left right,
      disjoint_insert_right.mpr ⟨nb.1,ac⟩,disjoint_insert_right.mpr ⟨nt.1,be⟩,?_,?_⟩
    · rw [← insert_union_comm,insert_union]
    rw [← insert_union_comm,insert_union]

theorem Grown.roots_subset (tree : Grown G R X S) : R ⊆ X := by
  induction tree with
  | roots => exact Subset.rfl
  | branch _ _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

def Admissible (F : Costs V) (A : Finset V) : Prop :=
  ∃ g : V → ℤ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (F.c y x : ℤ) = 1 + g x - g y

/-- One balanced even tour and a matching cover the region. -/
def EvenCovered (D : SemiTransitive G) (R : Finset V) : Prop :=
  ∃ P ⊆ R, D.Balanced P ∧ ∃ f, MatchingOn G (R \ P) f

namespace TwoTrees

def Routes (G : SimpleGraph V) (F : Costs V) (A P : Finset V) (g : V → ℤ) :=
  ∀ x ∈ A, ∀ y ∈ A, CrossRoute G F P x y (g x - g y)

theorem glue {L W : Finset V} (hd : Disjoint P Q) (lp : L ⊆ P) (wq : W ⊆ Q)
    (first : ∃ f, MatchingOn G (P \ L) f) (last : ∃ f, MatchingOn G (Q \ W) f) :
    ∃ f, MatchingOn G ((P ∪ Q) \ (L ∪ W)) f := by
  have eq : (P ∪ Q) \ (L ∪ W) = (P \ L) ∪ (Q \ W) := by
    ext z
    have h₁ : z ∈ P → z ∉ W := fun hz hw => disjoint_left.mp hd hz (wq hw)
    have h₂ : z ∈ Q → z ∉ L := fun hz hl => disjoint_right.mp hd hz (lp hl)
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact MatchingOn.join (hd.mono sdiff_subset sdiff_subset) first last

theorem singleton_rest {F : Costs V} (paths : Routes G F A P g) (hx : x ∈ A) :
    ∃ f, MatchingOn G (P \ {x}) f := by
  obtain ⟨vs,_,_,_,_,hx',_,_,rest⟩ := paths x hx x hx
  simpa only [hx' rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq] using rest

private theorem with_single (hd : Disjoint P Q) (good : Covered G D.costs P)
    (hx : x ∈ Q) (rest : ∃ f, MatchingOn G (Q \ {x}) f) :
    EvenCovered D (P ∪ Q) := by
  obtain ⟨T,k,ht,hp,matchP⟩ := good
  have hq := singleton_subset_iff.mpr hx
  refine ⟨T.nodes.toFinset ∪ {x},union_subset_union hp hq,?_,glue hd hp hq matchP rest⟩
  have large : 2 ≤ T.nodes.length := by rw [ht.size]; have := ht.positive; omega
  obtain ⟨U,size,mem,price⟩ := insert_single D.costs T (Tour.price_pos _ T large ht.unique) x
  refine ⟨U.root,U.tail,k+1,?_,?_,?_,?_⟩
  · intro v
    change _ ↔ v ∈ U.nodes
    rw [mem_union,List.mem_toFinset,mem_singleton,mem,or_comm]
  · rw [card_union_of_disjoint (hd.mono hp hq),List.toFinset_card_of_nodup ht.unique,
      ht.size,card_singleton]
    omega
  · change U.nodes.length = _
    rw [size,ht.size]
    omega
  change U.price D.costs ≤ _
  have := ht.cheap
  omega

/-- If no path closes cheaply, these particular route potentials
satisfy the admissibility identity. -/
theorem internal (paths : Routes H D.costs A P g)
    (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) (bad : ¬Covered H D.costs P) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  have high (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : x ≠ y) :
      g y - g x < (D.costs.c x y : ℤ) := by
    by_contra! low
    obtain ⟨vs,k,hn,sub,last,_,len,price,rest⟩ := paths x hx y hy
    have hp : 0 < k := by
      by_contra! hk
      have he := List.length_eq_zero_iff.mp (show vs.length = 0 by omega)
      rw [he] at last
      exact ne (List.mem_singleton.mp last).symm
    apply bad
    refine ⟨⟨x,vs⟩,k,⟨hn,?_,hp,?_⟩,sub,rest⟩
    · change (x :: vs).length = _
      rw [List.length_cons,len]
    change D.costs.cost x x vs ≤ k
    have := price x
    omega
  intro x hx y hy ne
  have := high x hx y hy ne
  have := high y hy x hx ne.symm
  have := (D.costs.pair x y ne).resolve_left (fun eq => ind x hx y hy ((D.pair_iff x y ne).mp eq))
  omega

omit [DecidableEq V] in
private theorem concat_cost (F : Costs V) (x y : V) (vs ws : List V) :
    F.cost x x (vs ++ y :: ws) = F.cost x y vs + F.cost y x ws := by
  suffices aux : ∀ z, F.cost z x (vs ++ y :: ws) = F.cost z y vs + F.cost y x ws from aux x
  intro z
  induction vs generalizing z with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem join_paths {u v : V} (hd : Disjoint P Q)
    (left : CrossRoute G D.costs P x y (g x - g y)) (right : CrossRoute G D.costs Q u v (h u - h v))
    (cross : (D.costs.c u y : ℤ) + h u - g y + ((D.costs.c x v : ℤ) + g x - h v) ≤ 1) :
    EvenCovered D (P ∪ Q) := by
  obtain ⟨vs,k,hn,sub,_,_,len,price,rest⟩ := left
  obtain ⟨ws,l,hn',sub',_,_,len',price',rest'⟩ := right
  refine ⟨(x :: vs).toFinset ∪ (u :: ws).toFinset,union_subset_union sub sub',?_,
    glue hd sub sub' rest rest'⟩
  refine ⟨x,vs ++ u :: ws,k+l+1,?_,?_,?_,?_⟩
  · intro z
    rw [mem_union,List.mem_toFinset,List.mem_toFinset]
    exact List.mem_append.symm
  · rw [card_union_of_disjoint (hd.mono sub sub'),List.toFinset_card_of_nodup hn,
      List.toFinset_card_of_nodup hn',List.length_cons,List.length_cons]
    omega
  · rw [List.length_append,List.length_cons]
    omega
  rw [concat_cost]
  have := price u
  have := price' x
  omega

/-- The two adjusted crossing costs can be made to sum to at most
one, unless the two components share a potential function. -/
theorem cross_pair (D : SemiTransitive G)
    (one : Routes H D.costs A P g) (two : Routes H D.costs C Q h)
    (ap : A ⊆ P) (cq : C ⊆ Q) (hd : Disjoint P Q)
    (ar : r ∈ A) (cs : s ∈ C)
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C))
    (first : ¬Covered H D.costs P) (last : ¬Covered H D.costs Q) :
    ∃ x ∈ A, ∃ y ∈ C, ∃ u ∈ A, ∃ v ∈ C,
      (D.costs.c v u : ℤ) + h v - g u + ((D.costs.c x y : ℤ) + g x - h y) ≤ 1 := by
  have left := internal one (fun x hx y hy => ind x (mem_union_left _ hx) y (mem_union_left _ hy)) first
  have right := internal two (fun x hx y hy => ind x (mem_union_right _ hx) y (mem_union_right _ hy)) last
  have ac := hd.mono ap cq
  have pair (x) (hx : x ∈ A) (y) (hy : y ∈ C) :
      D.costs.c x y + D.costs.c y x = 2 := by
    have ne : x ≠ y := fun e => disjoint_left.mp ac hx (e.symm ▸ hy)
    exact (D.costs.pair x y ne).resolve_left (fun eq =>
      ind x (mem_union_left _ hx) y (mem_union_right _ hy) ((D.pair_iff x y ne).mp eq))
  let cross (x y : V) := (D.costs.c y x : ℤ) + h y - g x
  by_contra bad
  -- A strict comparison gives a pair of crossing steps. Thus, in the
  -- absence of such a pair, the adjusted costs must all agree.
  have compare (x) (hx : x ∈ A) (y) (hy : y ∈ C) (u) (hu : u ∈ A) (v) (hv : v ∈ C) :
      cross x y ≤ cross u v := by
    by_contra! lower
    apply bad
    refine ⟨x,hx,y,hy,u,hu,v,hv,?_⟩
    have := pair x hx y hy
    unfold cross at lower
    omega
  have constant (x) (hx : x ∈ A) (y) (hy : y ∈ C) :
      (D.costs.c y x : ℤ) + h y - g x = cross r s :=
    (compare x hx y hy r ar s cs).antisymm (compare r ar s cs x hx y hy)
  let t (x : V) := if x ∈ A then g x else h x + 1 - cross r s
  have onA (x) (hx : x ∈ A) : t x = g x := if_pos hx
  have onC (x) (hx : x ∈ C) : t x = h x + 1 - cross r s :=
    if_neg (disjoint_right.mp ac hx)
  apply fail
  refine ⟨t,?_⟩
  intro x hx y hy ne
  rcases mem_union.mp hx with ax|cx <;> rcases mem_union.mp hy with ay|cy
  · rw [onA _ ax,onA _ ay]
    exact left _ ax _ ay ne
  · rw [onA _ ax,onC _ cy]
    have := constant _ ax _ cy
    omega
  · rw [onC _ cx,onA _ ay]
    have := constant _ ay _ cx
    have := pair _ ay _ cx
    omega
  rw [onC _ cx,onC _ cy]
  have := right _ cx _ cy ne
  omega

private theorem incompatible (D : SemiTransitive G)
    (one : Routes G D.costs A P g) (two : Routes G D.costs C Q h)
    (ap : A ⊆ P) (cq : C ⊆ Q) (hd : Disjoint P Q)
    (ar : r ∈ A) (cs : s ∈ C)
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C)) : EvenCovered D (P ∪ Q) := by
  by_cases first : Covered G D.costs P
  · exact with_single hd first (cq cs) (singleton_rest two cs)
  by_cases last : Covered G D.costs Q
  · rw [union_comm]
    exact with_single hd.symm last (ap ar) (singleton_rest one ar)
  obtain ⟨x,hx,y,hy,u,hu,v,hv,cheap⟩ :=
    cross_pair D one two ap cq hd ar cs ind fail first last
  exact join_paths (g := g) (h := h) hd (one _ hx _ hu) (two _ hv _ hy) cheap

end TwoTrees

/-- Keep the matching incident to the designated independent side even
when only one of several trees yields the good tour. -/
theorem Grown.cross_outcomes (D : SemiTransitive G) (tree : Grown G {r} A B)
    (ab : Disjoint A B) (ax : A ⊆ X)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) :
    Covered (crossing G X) D.costs (A ∪ B) ∨ Admissible D.costs A := by
  obtain ⟨g,paths⟩ := tree.cross_routes D ab ind (.inl ax)
  by_cases can : Covered (crossing G X) D.costs (A ∪ B)
  · exact .inl can
  exact .inr ⟨g,TwoTrees.internal (g := g) paths
    (fun x hx y hy => ind _ (ax hx) _ (ax hy)) can⟩


/-- If the two components cannot share one system of source potentials,
the whole forest splits into a balanced even tour and a matching. -/
theorem Grown.two_trees (D : SemiTransitive G) (tree : Grown G R X S)
    (two : R.card = 2) (apart : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (fail : ¬Admissible D.costs X) : EvenCovered D (X ∪ S) := by
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  obtain ⟨A,B,C,E,first,last,ac,be,rfl,rfl⟩ := tree.split ne
  have ab : Disjoint A B := apart.mono subset_union_left subset_union_left
  have ce : Disjoint C E := apart.mono subset_union_right subset_union_right
  have disj : Disjoint (A ∪ B) (C ∪ E) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ac,?_⟩,
      disjoint_union_right.mpr ⟨?_,be⟩⟩
    · exact apart.mono subset_union_left subset_union_right
    exact apart.symm.mono subset_union_left subset_union_right
  obtain ⟨g,paths⟩ := first.routes D ab
  obtain ⟨h,paths'⟩ := last.routes D ce
  have ar := first.roots_subset (mem_singleton_self _)
  have cs := last.roots_subset (mem_singleton_self _)
  have eq : A ∪ C ∪ (B ∪ E) = A ∪ B ∪ (C ∪ E) := by
    ext v
    simp only [mem_union]
    tauto
  rw [eq]
  exact TwoTrees.incompatible (g := g) (h := h) D
    (fun x hx y hy => (paths x hx y hy).forget_chain)
    (fun x hx y hy => (paths' x hx y hy).forget_chain) subset_union_left
    subset_union_left disj ar cs ind fail

/-- The two-unit reduction retains a matching outside the region and
pays at most half the size of the region in tours. -/
theorem Exposure.two_drop {J : Finset V} (D : SemiTransitive G)
    (apart : Disjoint X S) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : J ⊆ X) (three : J.card = 3)
    (no : ¬Exposes G X S J) (fail : ¬Admissible D.costs J) :
    ∃ Y U : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧ Y.card = U.card + 2 ∧
      EvenCovered D (Y ∪ U) := by
  obtain ⟨Y,U,R,jy,rem,size,n,tree⟩ := Exposure.two hall d sub three no
  refine ⟨Y,U,jy,rem,size,tree.two_trees D n (apart.mono rem.letters rem.labels)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) ?_⟩
  rintro ⟨g,h⟩
  exact fail ⟨g,fun x hx y hy => h x (jy hx) y (jy hy)⟩

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevFourLetters -/
/-!
# Four letters in the surplus reduction

Two disjoint strict comparisons with no cross comparisons determine a
cost-two tour. Each of their four triples forbids simultaneous source
potentials. Hall's alternatives therefore give a drop of two, three or
four. Each conclusion records what is needed for restoration.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {a b c d : V}

/-- An induced two-plus-two in the strict reachability order. -/
structure TwoTwo (D : SemiTransitive G) (a b c d : V) : Prop where
  unique : [a,b,c,d].Nodup
  first : D.Reach a b
  second : D.Reach c d
  cross : ∀ x ∈ [a,b], ∀ y ∈ [c,d], ¬D.Reach x y ∧ ¬D.Reach y x

namespace TwoTwo

private theorem sides (h : TwoTwo D a b c d) :
    D.costs.c b a = 0 ∧ D.costs.c d c = 0 ∧
    ∀ x ∈ [a,b], ∀ y ∈ [c,d], D.costs.c x y = 1 ∧ D.costs.c y x = 1 := by
  refine ⟨if_pos h.first,if_pos h.second,?_⟩
  intro x hx y hy
  obtain ⟨xy,yx⟩ := h.cross x hx y hy
  simp [SemiTransitive.costs,SemiTransitive.entry,xy,yx]

theorem cost (h : TwoTwo D a b c d) :
    D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2 := by
  obtain ⟨ab,cd,side⟩ := h.sides
  rw [ab,cd,(side b (by simp) c (by simp)).2,(side a (by simp) d (by simp)).1]

variable [DecidableEq V] {J : Finset V}

theorem balanced (h : TwoTwo D a b c d) : D.Balanced [a,b,c,d].toFinset := by
  refine ⟨a,[b,c,d],2,fun _ => List.mem_toFinset,?_,rfl,?_⟩
  · rw [List.toFinset_card_of_nodup h.unique]
    rfl
  change D.costs.c b a + (D.costs.c c b + (D.costs.c d c + D.costs.c a d)) ≤ 2
  have := h.cost
  omega

/-- Exactly one of the two strict comparisons remains in each triple. -/
theorem triple (h : TwoTwo D a b c d) (sub : J ⊆ [a,b,c,d].toFinset)
    (three : J.card = 3) : ¬Admissible D.costs J := by
  rintro ⟨g,pot⟩
  obtain ⟨ab,cd,side⟩ := h.sides
  have unique := h.unique
  simp at unique
  have in4 (v) (hv : v ∈ J) : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa using sub hv
  have fill (x y z : V) (cover : ∀ v ∈ J, v = x ∨ v = y ∨ v = z) :
      x ∈ J ∧ y ∈ J ∧ z ∈ J := by
    have le : J ⊆ {x,y,z} := fun v hv => by simpa using cover v hv
    have eq := eq_of_subset_of_card_le le (by rw [three]; exact card_le_three)
    rw [eq]
    simp
  have ac := side a (by simp) c (by simp)
  have ad := side a (by simp) d (by simp)
  have bc := side b (by simp) c (by simp)
  have bd := side b (by simp) d (by simp)
  have impossible (x y z : V) (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
      (ne : x ≠ y) (xy : D.costs.c y x = 0) (xz : D.costs.c z x = 1)
      (yz : D.costs.c z y = 1) : False := by
    have nx : x ≠ z := by rintro rfl; rw [D.costs.diag] at xz; omega
    have ny : y ≠ z := by rintro rfl; rw [D.costs.diag] at yz; omega
    have := pot _ hx _ hy ne
    have := pot _ hx _ hz nx
    have := pot _ hy _ hz ny
    omega
  by_cases ha : a ∈ J
  · by_cases hb : b ∈ J
    · by_cases hc : c ∈ J
      · exact impossible a b c ha hb hc (by tauto) ab ac.2 bc.2
      obtain ⟨_,_,hd⟩ := fill a b d (by intro v hv; have := in4 v hv; grind)
      exact impossible a b d ha hb hd (by tauto) ab ad.2 bd.2
    obtain ⟨_,hc,hd⟩ := fill a c d (by intro v hv; have := in4 v hv; grind)
    exact impossible c d a hc hd ha (by tauto) cd ac.1 ad.1
  obtain ⟨hb,hc,hd⟩ := fill b c d (by intro v hv; have := in4 v hv; grind)
  exact impossible c d b hc hd hb (by tauto) cd bc.1 bd.1

end TwoTwo

variable [DecidableEq V] {X S Y U : Finset V}

/-- In addition to the partition into affordable tours, the two even
cases keep the original data for restoration in reverse order. -/
inductive Drop (D : SemiTransitive G) (Y U : Finset V) : Prop
  | two (size : Y.card = U.card + 2) (bad : ¬Admissible D.costs Y)
      (trees : ∃ R, R.card = 2 ∧ Grown G R Y U) (cover : EvenCovered D (Y ∪ U))
  | three (size : Y.card = U.card + 3) (cover : Covered (crossing G Y) D.costs (Y ∪ U))
  | four (empty : U = ∅) (letters : ∃ a b c d, TwoTwo D a b c d ∧ Y = [a,b,c,d].toFinset)
      (balanced : D.Balanced Y)

theorem Drop.bounds (h : Drop D Y U) :
    U.card + 2 ≤ Y.card ∧ Y.card ≤ U.card + 4 := by
  cases h with
  | two => omega
  | three => omega
  | four empty letters _ =>
    obtain ⟨a,b,c,d,order,eq⟩ := letters
    rw [eq,empty,List.toFinset_card_of_nodup order.unique]
    simp

theorem Drop.cover (h : Drop D Y U) :
    EvenCovered D (Y ∪ U) ∨ Covered G D.costs (Y ∪ U) := by
  cases h with
  | two _ _ _ even => exact .inl even
  | three _ odd => exact .inr (odd.mono crossing_le)
  | four empty _ balanced =>
    rw [empty,union_empty]
    exact .inl ⟨Y,Subset.rfl,balanced,id,by simp [MatchingOn]⟩

theorem Removal.remaining_size (h : Removal G X S Y U) :
    (S \ U).card ≤ (X \ Y).card := by
  obtain ⟨f,inj,edges⟩ := h.residual
  have sub : univ.image f ⊆ X \ Y := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    exact (edges s).1
  have := card_le_card sub
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at this

theorem Removal.decrease (h : Removal G X S Y U) (step : Drop D Y U) :
    (X \ Y).card - (S \ U).card + 2 ≤ X.card - S.card ∧
    X.card - S.card ≤ (X \ Y).card - (S \ U).card + 4 := by
  have := card_le_card h.labels
  have := card_le_card h.letters
  have := h.remaining_size
  have := step.bounds
  rw [card_sdiff_of_subset h.labels,card_sdiff_of_subset h.letters] at *
  omega

/-- The four-letter reduction. The new label set is S minus U, by
Removal.neighborhood when S is the neighborhood of X. -/
theorem TwoTwo.reduce (h : TwoTwo D a b c d) (sub : [a,b,c,d].toFinset ⊆ X)
    (apart : Disjoint X S) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (surplus : S.card + 2 ≤ X.card) :
    ∃ Y U, Removal G X S Y U ∧ Drop D Y U := by
  let K := [a,b,c,d].toFinset
  by_cases all : Exposes G X S K
  · refine ⟨K,∅,⟨sub,empty_subset _,?_,by simpa using all⟩,.four rfl ⟨a,b,c,d,h,rfl⟩ h.balanced⟩
    intro z hz
    obtain ⟨_,v,hv,_⟩ := mem_within.mp hz
    exact (notMem_empty v hv).elim
  by_cases every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J
  · obtain ⟨Y,U,_,rem,size,cover⟩ := three_drop D apart ind sub h.unique rfl h.cost every all
    exact ⟨Y,U,rem,.three size cover⟩
  push Not at every
  obtain ⟨J,hj,size,no⟩ := every
  obtain ⟨Y,U,R,jy,rem,n,roots,tree⟩ := Exposure.two hall surplus (hj.trans sub) size no
  have bad : ¬Admissible D.costs Y := by
    rintro ⟨g,eq⟩
    exact h.triple hj size ⟨g,fun x hx y hy => eq x (jy hx) y (jy hy)⟩
  have cover := tree.two_trees D roots (apart.mono rem.letters rem.labels)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) bad
  exact ⟨Y,U,rem,.two n bad ⟨R,roots,tree⟩ cover⟩

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevReduction -/
/-!
# Iterating the four-letter reduction

Trim a tight set whenever strict Hall fails. Otherwise use the four
letters as long as at least two letters are free and the induced order
pattern persists. Every deletion strictly reduces the independent set.
The resulting derivation retains the groups in their removal order.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D : SemiTransitive G} {X Y Z U S : Finset V}

private theorem pair_image {f : U → V} (inj : Function.Injective f)
    (edges : ∀ u : U, G.Adj u.val (f u)) (hd : Disjoint (univ.image f) U) :
    ∃ m, MatchingOn G (univ.image f ∪ U) m := by
  have choice (v : V) : ∃ x : V, ∀ u : U, f u = v → x = u.val := by
    by_cases h : ∃ u, f u = v
    · obtain ⟨u,rfl⟩ := h
      exact ⟨u.val,fun w he => congrArg Subtype.val (inj he.symm)⟩
    exact ⟨v,fun u he => (h ⟨u,he⟩).elim⟩
  choose g hg using choice
  let m (v : V) := if h : v ∈ U then f ⟨v,h⟩ else g v
  have img (u : U) : f u ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
  have forward (u : U) : m u.val = f u := by simp [m,u.property]
  have back (u : U) : m (f u) = u.val := by
    rw [show m (f u) = g (f u) from dif_neg (disjoint_left.mp hd (img u))]
    exact hg _ _ rfl
  refine ⟨m,?_⟩
  intro v hv
  rcases mem_union.mp hv with left|right
  · obtain ⟨u,_,rfl⟩ := mem_image.mp left
    rw [back,forward]
    exact ⟨mem_union_right _ u.property,rfl,(edges u).symm⟩
  let u : U := ⟨v,right⟩
  change m u.val ∈ _ ∧ m (m u.val) = u.val ∧ G.Adj u.val (m u.val)
  rw [forward,back]
  exact ⟨mem_union_left _ (img u),rfl,edges u⟩

variable [Fintype V]

/-- The independent set and its matching after some removals. -/
structure Stage (G : SimpleGraph V) (X : Finset V) : Prop where
  independent : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  matching : ∃ f : neighbors G X → V, Function.Injective f ∧
    ∀ s, f s ∈ X ∧ G.Adj s.val (f s)

theorem Optimum.stage (h : Optimum G X) : Stage G X :=
  ⟨h.independent,h.matching⟩

omit [DecidableEq V] in
theorem Stage.disjoint (h : Stage G X) : Disjoint X (neighbors G X) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  obtain ⟨v,hv,e⟩ := mem_neighbors.mp hs
  exact h.independent v hv x hx e

theorem Stage.remaining (h : Stage G X) (remove : Removal G X (neighbors G X) Y U) :
    Stage G (X \ Y) := by
  refine ⟨fun x hx y hy => h.independent x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,?_⟩
  rw [remove.neighborhood rfl]
  exact remove.residual

/-- The removed vertices in a trim are paired by the original matching. -/
structure Trim (G : SimpleGraph V) (Y U : Finset V) : Prop where
  nonempty : U.Nonempty
  size : Y.card = U.card
  paired : ∃ m, MatchingOn G (Y ∪ U) m

/-- A nonempty label set failing strict Hall can be trimmed at zero
surplus cost. Every available neighbor has to be used. -/
theorem Stage.trim (h : Stage G X) (hu : U ⊆ neighbors G X)
    (ne : U.Nonempty) (le : (neighborsIn G X U).card ≤ U.card) :
    ∃ Y, Removal G X (neighbors G X) Y U ∧ Trim G Y U := by
  obtain ⟨f,inj,edges⟩ := h.matching
  let g (u : U) := f ⟨u.val,hu u.property⟩
  have hi : Function.Injective g := fun _ _ e =>
    Subtype.ext (congrArg (fun s : neighbors G X => s.val) (inj e))
  let Y := univ.image g
  have size : Y.card = U.card := by
    unfold Y
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  have sub : Y ⊆ neighborsIn G X U := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    have e := edges ⟨u.val,hu u.property⟩
    exact mem_within.mpr ⟨e.1,_,u.property,e.2⟩
  have yx : Y ⊆ X := sub.trans (filter_subset _ _)
  have eq := eq_of_subset_of_card_le sub (le.trans_eq size.symm)
  have adj (u : U) : G.Adj u.val (g u) := (edges ⟨u.val,hu u.property⟩).2
  refine ⟨Y,⟨yx,hu,eq.ge,?_⟩,ne,size,pair_image hi adj (h.disjoint.mono yx hu)⟩
  let j (s : ↥(neighbors G X \ U)) : ↥(neighbors G X) := ⟨s.val,(mem_sdiff.mp s.property).1⟩
  refine ⟨f ∘ j,inj.comp (fun _ _ he => Subtype.ext (congrArg (fun t : neighbors G X => t.val) he)),?_⟩
  intro s
  refine ⟨mem_sdiff.mpr ⟨(edges (j s)).1,?_⟩,(edges (j s)).2⟩
  intro hs
  obtain ⟨u,_,he⟩ := mem_image.mp hs
  have hv : u.val = s.val := congrArg (fun t : neighbors G X => t.val) (inj he)
  exact (mem_sdiff.mp s.property).2 (hv ▸ u.property)

def NoTwoTwo (D : SemiTransitive G) (X : Finset V) : Prop :=
  ∀ a b c d, [a,b,c,d].toFinset ⊆ X → ¬TwoTwo D a b c d

structure Terminal (D : SemiTransitive G) (X : Finset V) : Prop extends Stage G X where
  strict : ∀ U ⊆ neighbors G X, U.Nonempty → U.card < (neighborsIn G X U).card
  stop : X.card ≤ (neighbors G X).card + 1 ∨ NoTwoTwo D X

/-- A derivation in removal order. Induction on this object processes
the deleted regions in reverse order. -/
inductive Run (D : SemiTransitive G) : Finset V → Finset V → Prop
  | done {X : Finset V} (final : Terminal D X) : Run D X X
  | step {X Y U Z : Finset V} (start : Stage G X) (remove : Removal G X (neighbors G X) Y U)
      (piece : Trim G Y U ∨ Drop D Y U) (tail : Run D (X \ Y) Z) : Run D X Z

theorem Run.terminal (r : Run D X Z) : Terminal D Z := by
  induction r with
  | done h => exact h
  | step _ _ _ _ ih => exact ih

theorem Run.subset (r : Run D X Z) : Z ⊆ X := by
  induction r with
  | done => exact Subset.rfl
  | step _ _ _ _ ih => exact ih.trans sdiff_subset

theorem Stage.reduce (D : SemiTransitive G) (h : Stage G X) :
    ∃ Z, Run D X Z := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have next {Y U : Finset V} (remove : Removal G X (neighbors G X) Y U)
        (piece : Trim G Y U ∨ Drop D Y U) : ∃ Z, Run D X Z := by
      have size : 0 < Y.card := by
        rcases piece with trim|drop
        · rw [trim.size]
          exact card_pos.mpr trim.nonempty
        have := drop.bounds
        omega
      obtain ⟨Z,tail⟩ := ih _ (sdiff_ssubset remove.letters (card_pos.mp size)) (h.remaining remove)
      exact ⟨Z,.step h remove piece tail⟩
    by_cases hall : ∀ U ⊆ neighbors G X, U.Nonempty → U.card < (neighborsIn G X U).card
    · by_cases stop : X.card ≤ (neighbors G X).card + 1 ∨ NoTwoTwo D X
      · exact ⟨X,.done ⟨h,hall,stop⟩⟩
      have large : (neighbors G X).card + 2 ≤ X.card := by omega
      have order : ¬NoTwoTwo D X := fun no => stop (.inr no)
      unfold NoTwoTwo at order
      push Not at order
      obtain ⟨a,b,c,d,sub,pattern⟩ := order
      obtain ⟨Y,U,rem,drop⟩ := pattern.reduce sub h.disjoint h.independent hall large
      exact next rem (.inr drop)
    push Not at hall
    obtain ⟨U,sub,ne,le⟩ := hall
    obtain ⟨Y,rem,trim⟩ := h.trim sub ne le
    exact next rem (.inl trim)

/-- The five possible outcomes after the deletions have stopped. -/
inductive Outcome (D : SemiTransitive G) (X : Finset V) : Prop
  | matched (size : X.card = (neighbors G X).card)
      (paired : ∃ m, MatchingOn G (X ∪ neighbors G X) m)
  | sources (lo : (neighbors G X).card + 1 ≤ X.card)
      (hi : X.card ≤ (neighbors G X).card + 2) (admissible : Admissible D.costs X)
  | odd (size : X.card = (neighbors G X).card + 1)
      (tour : Covered (crossing G X) D.costs (X ∪ neighbors G X))
  | even (size : X.card = (neighbors G X).card + 2)
      (trees : Drop D X (neighbors G X))
  | large (size : (neighbors G X).card + 3 ≤ X.card) (order : NoTwoTwo D X)

theorem Terminal.outcome (final : Terminal D X) : Outcome D X := by
  obtain ⟨f,inj,edges⟩ := final.matching
  let S := neighbors G X
  let R := X \ univ.image f
  have forest : Grown G R X S := forest_of_matching final.strict inj edges
  have size := forest.size
  have apart : Disjoint X S := final.toStage.disjoint
  by_cases zero : R.card = 0
  · have sub : univ.image f ⊆ X := by
      intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact (edges s).1
    have eq : univ.image f = X := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
      change X.card ≤ S.card
      omega
    apply Outcome.matched (show X.card = S.card by omega)
    have paired := pair_image inj (fun u => (edges u).2) (apart.mono_left sub)
    rwa [eq] at paired
  by_cases big : 3 ≤ R.card
  · have large : (neighbors G X).card + 3 ≤ X.card := by change S.card + 3 ≤ _; omega
    exact .large large (final.stop.resolve_left (by omega))
  by_cases admissible : Admissible D.costs X
  · exact .sources (show S.card + 1 ≤ _ by omega) (show X.card ≤ S.card + 2 by omega) admissible
  by_cases one : R.card = 1
  · obtain ⟨r,hr⟩ := card_eq_one.mp one
    rw [hr] at forest
    apply Outcome.odd (show X.card = S.card + 1 by omega)
    rcases forest.cross_outcomes D apart Subset.rfl final.independent with cover|potential
    · exact cover
    exact (admissible potential).elim
  have two : R.card = 2 := by omega
  have count : X.card = S.card + 2 := by omega
  exact .even count (.two count admissible ⟨R,two,forest⟩
    (forest.two_trees D two apart final.independent admissible))

theorem Run.smaller (run : Run D X Z) :
    neighbors G Z ⊆ neighbors G X ∧
      Z.card - (neighbors G Z).card ≤ X.card - (neighbors G X).card := by
  induction run with
  | done => exact ⟨Subset.rfl,le_rfl⟩
  | @step X Y U Z _ rem piece _ ih =>
    rw [rem.neighborhood rfl] at ih
    refine ⟨ih.1.trans sdiff_subset,ih.2.trans ?_⟩
    rcases piece with trim|drop
    · have := card_le_card rem.labels
      have := card_le_card rem.letters
      rw [card_sdiff_of_subset rem.letters,card_sdiff_of_subset rem.labels,trim.size]
      have := trim.size
      omega
    have := rem.decrease drop
    omega

/-- Start at a smallest maximum-surplus set, and retain a complete
derivation to one of the terminal cases. -/
theorem reduction (D : SemiTransitive G) :
    ∃ X Z, Optimum G X ∧ Run D X Z ∧ Outcome D Z := by
  obtain ⟨X,opt⟩ := exists_optimum G
  obtain ⟨Z,run⟩ := opt.stage.reduce D
  exact ⟨X,Z,opt,run,run.terminal.outcome⟩

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevLast -/
/-!
# Ordering a last-predecessor group

With no induced two-plus-two, strict predecessor sets of incomparable
letters are nested. Ordering by their sizes enforces every required
precedence, even when the corresponding neighborhoods intersect.
-/

namespace OMA.S_wp_representation_c2.Last
open Surplus Finset SemiTransitive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {a b x y z i j : V}

def before (D : SemiTransitive G) (X : Finset V) (x : V) :=
  X.filter fun z => D.Reach z x ∧ z ≠ x

def number (D : SemiTransitive G) (X : Finset V) (x : V) : ℕ :=
  (before D X x).card * Fintype.card V + (Fintype.equivFin V x).val

theorem number_lt (h : before D X x ⊂ before D X y) : number D X x < number D X y := by
  have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt (card_lt_card h))
  rw [Nat.succ_mul] at e
  have := (Fintype.equivFin V x).isLt
  unfold number
  omega

theorem unique (D : SemiTransitive G) (X : Finset V) : Function.Injective (number D X) := by
  intro x y he
  have eq : (before D X x).card = (before D X y).card := by
    by_contra h
    have hx := (Fintype.equivFin V x).isLt
    have hy := (Fintype.equivFin V y).isLt
    unfold number at he
    rcases lt_or_gt_of_ne h with lt|gt
    · have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at e
      omega
    have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at e
    omega
  unfold number at he
  rw [eq] at he
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel he))

theorem increasing (reach : D.Reach x y) (ne : x ≠ y) :
    number D univ x < number D univ y := by
  apply number_lt
  constructor
  · intro z hz
    obtain ⟨m,r,n⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,r.trans reach,fun e => ne (D.antisymm reach (e ▸ r))⟩
  intro bad
  exact (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ x,reach,ne⟩))).2.2 rfl

theorem weak (reach : D.Reach x y) : number D univ x ≤ number D univ y := by
  by_cases e : x = y
  · rw [e]
  exact (increasing reach e).le

omit [Fintype V] in
theorem mem_before : z ∈ before D X x ↔ z ∈ X ∧ D.Reach z x ∧ z ≠ x := mem_filter

variable [DecidableEq V] in

theorem nested (none : NoTwoTwo D X) (hx : x ∈ X) (hy : y ∈ X)
    (xy : ¬D.Reach x y) (yx : ¬D.Reach y x)
    (le : number D X x ≤ number D X y) : before D X x ⊆ before D X y := by
  intro a ha
  by_contra no
  have sub : ¬ before D X y ⊆ before D X x :=
    fun h => (not_lt.mpr le) (number_lt ⟨h,fun back => no (back ha)⟩)
  obtain ⟨b,hb,no'⟩ := not_subset.mp sub
  obtain ⟨ma,ax,nax⟩ := mem_before.mp ha
  obtain ⟨mb,by',nby⟩ := mem_before.mp hb
  have ay : ¬D.Reach a y := fun h => no (mem_before.mpr ⟨ma,h,fun e => yx (e ▸ ax)⟩)
  have bx : ¬D.Reach b x := fun h => no' (mem_before.mpr ⟨mb,h,fun e => xy (e ▸ by')⟩)
  have ab : a ≠ b := fun e => ay (e ▸ by')
  have nay : a ≠ y := fun e => ay (e ▸ Relation.ReflTransGen.refl)
  have nxb : x ≠ b := fun e => bx (e ▸ Relation.ReflTransGen.refl)
  have nxy : x ≠ y := fun e => xy (e ▸ Relation.ReflTransGen.refl)
  apply none a x b y
  · intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨by simp [nax,nby,ab,nay,nxb,nxy],ax,by',?_⟩
  intro u hu v hv
  simp at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact ⟨fun h => ay (h.trans by'),fun h => bx (h.trans ax)⟩
  · exact ⟨ay,fun h => yx (h.trans ax)⟩
  · exact ⟨fun h => xy (h.trans by'),bx⟩
  exact ⟨xy,yx⟩

def Source (D : SemiTransitive G) (x : V) := ∀ y, D.Reach y x → y = x

structure Group (D : SemiTransitive G) (X : Finset V) (i x : V) : Prop where
  mem : x ∈ X
  label : i ∈ neighbors G X
  reach : D.Reach i x
  last : ∀ j ∈ neighbors G X, D.Reach j x → number D univ j ≤ number D univ i

omit [Fintype V] in
theorem penultimate (h : D.Reach y x) (ne : y ≠ x) :
    ∃ j, D.Reach y j ∧ D.Reach j x ∧ G.Adj j x := by
  cases h with
  | refl => exact (ne rfl).elim
  | tail p e => exact ⟨_,p,.single e,D.adj.mpr (.inl e)⟩

theorem group_of (hx : x ∈ X) (h : ¬Source D x) : ∃ i, Group D X i x := by
  unfold Source at h
  push Not at h
  obtain ⟨y,hy,ne⟩ := h
  obtain ⟨j,_,r,e⟩ := penultimate hy ne
  let L := (neighbors G X).filter fun u => D.Reach u x
  have hj : j ∈ L := mem_filter.mpr ⟨mem_neighbors.mpr ⟨x,hx,e.symm⟩,r⟩
  obtain ⟨i,hi,max⟩ := L.exists_max_image (number D univ) ⟨j,hj⟩
  exact ⟨i,hx,(mem_filter.mp hi).1,(mem_filter.mp hi).2,
    fun v hv p => max v (mem_filter.mpr ⟨hv,p⟩)⟩

theorem Group.adj (h : Group D X i x) (disj : Disjoint X (neighbors G X)) : G.Adj i x := by
  have ne : i ≠ x := fun e => disjoint_left.mp disj h.mem (e ▸ h.label)
  obtain ⟨j,ij,jx,e⟩ := penultimate h.reach ne
  have le := h.last j (mem_neighbors.mpr ⟨x,h.mem,e.symm⟩) jx
  rwa [unique D univ (le.antisymm (weak ij))] at e

theorem Group.antichain (p : Group D X i x) (q : Group D X i y)
    (disj : Disjoint X (neighbors G X)) (ne : x ≠ y) : ¬D.Reach x y := by
  intro h
  obtain ⟨j,xj,jy,e⟩ := penultimate h ne
  have le := q.last j (mem_neighbors.mpr ⟨y,q.mem,e.symm⟩) jy
  have n : i ≠ x := fun he => disjoint_left.mp disj p.mem (he ▸ p.label)
  have := increasing p.reach n
  have := weak xj
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevEdgeWalk -/
/-! Interpolation using only the edge inequalities. Among the letters
still to be advanced choose one of smallest count, breaking ties by
a linear extension. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {h g b : V → ℕ}

def Legal (D : SemiTransitive G) (h : V → ℕ) : Prop :=
  ∀ x y, G.Adj x y → h x ≤ h y + D.costs.c x y

theorem of_legal (p : D.costs.Legal h) : Legal D h := fun x y _ => p x y

theorem max_legal (p : Legal D h) (q : Legal D g) : Legal D (fun x => max (h x) (g x)) := by
  intro x y e
  have := p x y e
  have := q x y e
  dsimp only
  omega

theorem constant (D : SemiTransitive G) (k : ℕ) : Legal D (fun _ => k) :=
  fun _ _ _ => Nat.le_add_right _ _

variable [DecidableEq V] {u v w : List V}

def Route (D : SemiTransitive G) (h g : V → ℕ) (w : List V) : Prop :=
  after h w = g ∧ ∀ p q, w = p ++ q → Legal D (after h p)

theorem Route.join (hu : Route D h g u) (hv : Route D g b v) : Route D h b (u ++ v) := by
  refine ⟨by rw [after_append,hu.1,hv.1],?_⟩
  intro p q he
  rcases List.append_eq_append_iff.mp he with ⟨s,rfl,_⟩ | ⟨s,hs,_⟩
  · rw [after_append,hu.1]
    exact hv.2 _ _ (by assumption)
  exact hu.2 _ _ hs

theorem Route.edge (p : Route D h g w) {x y : V} (e : G.Adj x y) : Alternates x y w := by
  intro a b c eq
  have l := p.2 a (b ++ c) (by rw [eq,List.append_assoc])
  have r := p.2 (a ++ b) c eq
  have := (D.pair_iff x y e.ne).mpr e
  have xy := l x y e
  have yx := l y x e.symm
  have uv := r x y e
  have vu := r y x e.symm
  simp only [after,List.count_append] at xy yx uv vu
  omega

variable [Fintype V]

private theorem move (p : Legal D h) (q : Legal D g) (some : ∃ x, h x < g x) :
    ∃ x, h x < g x ∧ Legal D (after h [x]) := by
  let U := univ.filter fun x => h x < g x
  obtain ⟨z,hz⟩ := some
  have pos : U.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨a,ha,small⟩ := U.exists_min_image h pos
  let W := U.filter fun x => h x = h a
  obtain ⟨x,hx,first⟩ := W.exists_min_image (number D univ) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hu,eq⟩ := mem_filter.mp hx
  have less := (mem_filter.mp hu).2
  refine ⟨x,less,?_⟩
  intro i j e
  have orig := p i j e
  by_cases he : x = i
  · subst i
    simp only [after,List.count_cons_self,List.count_cons_of_ne e.ne,List.count_nil,add_zero]
    by_contra! bad
    have limit := q x j e
    have hj : j ∈ U := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := small j hj
    have zero : D.costs.c x j = 0 := by omega
    have reach : D.Reach j x := by
      simp only [SemiTransitive.costs,SemiTransitive.entry] at zero
      split at zero
      · assumption
      split at zero <;> contradiction
    exact (not_lt.mpr (first j (mem_filter.mpr ⟨hj,by omega⟩))) (increasing reach e.ne.symm)
  simp only [after,List.count_cons_of_ne he,List.count_nil,add_zero]
  omega

theorem interpolate {h g : V → ℕ} (hh : Legal D h) (hg : Legal D g) (hle : ∀ x, h x ≤ g x) :
    ∃ w, Route D h g w := by
  by_cases hn : ∃ x, h x < g x
  · obtain ⟨x,hx,hstep⟩ := move hh hg hn
    have hm (y) : after h [x] y ≤ g y := by
      by_cases he : x = y
      · subst y
        simpa [after] using Nat.succ_le_of_lt hx
      simpa [after,List.count_cons_of_ne he] using hle y
    obtain ⟨w,hw⟩ := interpolate hstep hg hm
    refine ⟨[x] ++ w,Route.join (g:=after h [x]) ⟨rfl,?_⟩ hw⟩
    intro p q he
    cases p with
    | nil => simpa using hh
    | cons a p =>
      simp at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact hstep
  push Not at hn
  have he : h = g := funext fun x => (hle x).antisymm (hn x)
  subst g
  exact ⟨[],by simp [Route,hh]⟩
termination_by ∑ i, (g i - h i)
decreasing_by
  apply sum_lt_sum
  · intro i _
    unfold after
    omega
  refine ⟨x,mem_univ _,?_⟩
  simp [after]
  omega

/-- Interpolate a finite increasing sequence of legal vectors and
retain a witness for every intermediate vector. -/
theorem through (f : ℕ → V → ℕ) (legal : ∀ k, Legal D (f k))
    (mono : ∀ k x, f k x ≤ f (k+1) x) (n : ℕ) :
    ∃ w, Route D (f 0) (f n) w ∧ ∀ m ≤ n, Hit (f 0) w (f m) := by
  induction n with
  | zero =>
    refine ⟨[],by simp [Route,legal],?_⟩
    intro m hm
    rw [show m = 0 by omega]
    exact Hit.end_of (after_nil _)
  | succ n ih =>
    obtain ⟨w,hw,seen⟩ := ih
    obtain ⟨s,hs⟩ := interpolate (legal n) (legal _) (mono n)
    refine ⟨w ++ s,hw.join hs,fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact Hit.end_of (hw.join hs).1
    exact (seen m (by omega)).left s

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastRow -/
/-! The outside row may advance a letter of the independent set above
its first-visit count. Only its incident edges constrain the increase.
All rows are defined at level zero, before adding the common shift. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}
    {x y z i j u v : V}

theorem zero : D.costs.c x y = 0 ↔ D.Reach y x := by
  simp only [costs,entry]
  split_ifs <;> simp_all

theorem bound (D : SemiTransitive G) (x y : V) : D.costs.c x y + D.costs.c y x ≤ 2 := by
  by_cases e : x = y
  · simp [e,D.costs.diag]
  have := D.costs.pair x y e
  omega

theorem missing (D : SemiTransitive G) (n : x ≠ y) (h : ¬G.Adj x y) :
    D.costs.c x y + D.costs.c y x = 2 :=
  (D.costs.pair x y n).resolve_left fun e => h ((D.pair_iff x y n).mp e)

def high (D : SemiTransitive G) (i x : V) := 2 - D.costs.c i x

theorem high_legal (D : SemiTransitive G) (i : V) : Legal D (high D i) := by
  intro x y _
  have := D.costs.tri i x y
  unfold high
  omega

theorem high_next (h : ¬D.Reach j i) (x : V) : high D i x ≤ D.costs.c x j + 1 := by
  have p := mt zero.mp h
  have := D.costs.tri i x j
  unfold high
  omega

def level (p : V → ℕ) (t : ℕ) (x : V) := p x + t

theorem Legal.level {p : V → ℕ} (h : Legal D p) (t : ℕ) : Legal D (Last.level p t) := by
  intro x y e
  have := h x y e
  unfold Last.level
  omega

variable [Fintype V]

private def caps (D : SemiTransitive G) (u x : V) : Finset ℕ :=
  insert 2 ((univ.filter fun i => G.Adj x i).image fun i => D.costs.c i u + D.costs.c x i)

private theorem cap_two (D : SemiTransitive G) (u x : V) : 2 ∈ caps D u x :=
  mem_insert_self _ _

def row (D : SemiTransitive G) (X : Finset V) (u x : V) : ℕ :=
  if x ∈ X then (caps D u x).min' ⟨2,cap_two D u x⟩ else D.costs.c x u

theorem row_eq (D : SemiTransitive G) (hx : x ∉ X) (u : V) : row D X u x = D.costs.c x u :=
  if_neg hx

theorem row_bound (D : SemiTransitive G) (X : Finset V) (u x : V) : row D X u x ≤ 2 := by
  by_cases hx : x ∈ X
  · rw [row,if_pos hx]
    exact min'_le _ _ (cap_two D u x)
  rw [row_eq D hx]
  have := bound D x u
  omega

theorem row_edge (D : SemiTransitive G) (X : Finset V) (u : V) (e : G.Adj x i) :
    row D X u x ≤ D.costs.c i u + D.costs.c x i := by
  by_cases hx : x ∈ X
  · rw [row,if_pos hx]
    apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
  rw [row_eq D hx,add_comm]
  exact D.costs.tri x i u

theorem achieves (D : SemiTransitive G) (hx : x ∈ X) (u : V) :
    row D X u x = 2 ∨ ∃ i, G.Adj x i ∧ row D X u x = D.costs.c i u + D.costs.c x i := by
  have m : row D X u x ∈ caps D u x := by rw [row,if_pos hx]; exact min'_mem _ _
  rcases mem_insert.mp m with e|h
  · exact .inl e
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  exact .inr ⟨i,(mem_filter.mp hi).2,eq.symm⟩

theorem first_le (D : SemiTransitive G) (X : Finset V) (u x : V) :
    D.costs.c x u ≤ row D X u x := by
  by_cases hx : x ∈ X
  · rcases achieves D hx u with h|⟨i,_,e⟩
    · have := bound D x u
      omega
    rw [e,add_comm]
    exact D.costs.tri x i u
  exact (row_eq D hx u).ge

theorem row_legal (D : SemiTransitive G) (X : Finset V) (u : V) : Legal D (row D X u) := by
  intro x i e
  exact (row_edge D X u e).trans (Nat.add_le_add_right (first_le D X u i) _)

theorem row_next (D : SemiTransitive G) (X : Finset V) (u v x : V) :
    row D X u x ≤ row D X v x + D.costs.c v u := by
  by_cases hx : x ∈ X
  · rcases achieves D hx v with h|⟨i,e,eq⟩
    · have := row_bound D X u x
      omega
    have := D.costs.tri i v u
    have := row_edge D X u e
    omega
  rw [row_eq D hx,row_eq D hx]
  exact D.costs.tri x v u

theorem row_exit (nj : j ∉ X) (h : D.costs.c j u ≤ 1) (x : V) :
    row D X u x ≤ D.costs.c x j + 1 := by
  by_cases hx : x ∈ X
  · have := row_bound D X u x
    by_cases e : D.costs.c x j = 0
    · obtain ⟨i,p,q,a⟩ := penultimate (zero.mp e) (fun ne => nj (ne ▸ hx))
      have := D.costs.tri i j u
      have := zero.mpr p
      have := zero.mpr q
      have := row_edge D X u a.symm
      omega
    omega
  rw [row_eq D hx]
  have := D.costs.tri x j u
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevNoLinks -/
/-! An edge between two balanced tours would make their exchange
average strictly cheaper. Thus the pieces of a minimal partition
have no edges between them. -/

namespace OMA.S_wp_representation_c2.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {T U : Tour V}

private theorem saturate (l : List V) (f g : V → ℕ) (k : ℕ) (cap : ∀ x, f x + g x ≤ k) :
    total l f + total l g ≤ k * l.length ∧
    (k * l.length ≤ total l f + total l g → ∀ x ∈ l, f x + g x = k) := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total_cons,List.length_cons,Nat.mul_add,mul_one]
    have := cap x
    constructor
    · omega
    intro h y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    exact ih.2 (by omega) y m

theorem no_link (ht : Half D.costs T) (hu : Half D.costs U) (un : U.nodes.Nodup)
    (sep : Separate D.costs T U) (x : V) (hx : x ∈ T.nodes) (y : V) (hy : y ∈ U.nodes) :
    ¬G.Adj x y := by
  let F := D.costs
  have fail : ¬Merge F T U (T.nodes.length/2 + U.nodes.length/2) := sep
  have pt : T.price F ≤ T.nodes.length/2 := ht.cheap
  have pu : U.price F ≤ U.nodes.length/2 := hu.cheap
  have tight : T.nodes.length/2 + U.nodes.length/2 ≤ T.price F + U.price F := by
    obtain ⟨W,p,c⟩ := Tour.pair_rule F T U ht.large hu.large un
    by_contra! h
    exact fail ⟨W,p,by omega⟩
  have t := ht.even
  have u := hu.even
  have eqT : T.nodes.length = 2*T.price F := by omega
  have eqU : U.nodes.length = 2*U.price F := by omega
  let f (a : V) := total U.nodes (F.c a)
  let g (a : V) := total U.nodes (fun b => F.c b a)
  have row (a) := saturate U.nodes (F.c a) (fun b => F.c b a) 2 (bound D a)
  have step (a b : V) (p : Cut F T a b) :
      U.nodes.length + U.price F + U.nodes.length*F.c a b ≤ f a + g b := by
    have inner := average (T:=U) (F:=F) (fun c => F.c c b) (F.c a) (F.c a b+1) 1
      (fun c d q => by
        obtain ⟨W,w,price⟩ := p.join q
        by_contra! low
        exact fail ⟨W,w,by omega⟩) hu.large
    rw [Nat.mul_add,mul_one,one_mul] at inner
    unfold f g
    omega
  have total_le := average f g _ _ step ht.large
  have eq : T.nodes.length * (U.nodes.length + U.price F) + U.nodes.length*T.price F =
      2 * U.nodes.length * T.nodes.length := by
    rw [eqT,eqU]
    ring
  rw [eq] at total_le
  have at_x := (saturate T.nodes f g (2*U.nodes.length) (fun a => (row a).1)).2 total_le x hx
  have at_xy : D.costs.c x y + D.costs.c y x = 2 := (row x).2 at_x.ge y hy
  intro adj
  have := (D.pair_iff x y adj.ne).mpr adj
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevEvenWord -/
/-! Concatenate the words from mutually nonadjacent pieces. The graph
and the orientation remain fixed throughout. -/

namespace OMA.S_wp_representation_c2
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {R : Finset V} {k : ℕ} {w : List V}

theorem OnSet.represent (h : OnSet G univ k w) (hk : 0 < k) :
    (∀ x, w.count x = k) ∧ Represents G w := by
  have count := fun x => h.copies x (mem_univ x)
  refine ⟨count,fun x => List.count_pos_iff.mp (by rw [count]; exact hk),fun x y ne => ?_⟩
  rw [← alternates_iff ne,h.adj x (mem_univ x) y (mem_univ y) ne]

variable (hk : 2 ≤ k)
include hk

private theorem family_word (ts : List (Tour V)) (fam : Family D.costs R ts)
    (sep : ts.Pairwise (Separate D.costs)) (closed : SemiTransitive.Closed G R)
    (room : R.card ≤ 2*k) : ∃ w, OnSet G R k w := by
  induction ts generalizing R with
  | nil =>
    have e : R = ∅ := by
      ext x
      rw [← fam.cover]
      simp
    rw [e]
    exact ⟨[],by constructor <;> simp⟩
  | cons T ts ih =>
    let P := T.nodes.toFinset
    let Q := (ts.flatMap Tour.nodes).toFinset
    have eq : R = P ∪ Q := by
      ext x
      rw [← fam.cover,List.flatMap_cons,List.mem_append,mem_union]
      simp [P,Q]
    have un := fam.unique
    rw [List.flatMap_cons] at un
    obtain ⟨ut,us,dj⟩ := List.nodup_append'.mp un
    have distinct : Disjoint P Q := disjoint_left.mpr fun _ hx hy =>
      dj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have ht := fam.tours T List.mem_cons_self
    have rest : Family D.costs Q ts :=
      ⟨fun t m => fam.tours t (List.mem_cons_of_mem _ m),us,fun _ => List.mem_toFinset.symm⟩
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    have no (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : ¬G.Adj x y := by
      obtain ⟨U,m,b⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
      exact no_link ht (rest.tours U m) (rest.nodup m) (apart U m)
        x (List.mem_toFinset.mp hx) y b
    rw [eq] at closed room ⊢
    rw [card_union_of_disjoint distinct] at room
    have cp : SemiTransitive.Closed G P := fun x hx y adj =>
      (mem_union.mp (closed x (mem_union_left _ hx) y adj)).resolve_right fun hy => no x hx y hy adj
    have cq : SemiTransitive.Closed G Q := fun y hy x adj =>
      (mem_union.mp (closed y (mem_union_right _ hy) x adj)).resolve_left fun hx =>
        no x hx y hy adj.symm
    obtain ⟨b,hb⟩ := ih rest tail cq (by omega)
    have len : P.card = T.nodes.length := List.toFinset_card_of_nodup ut
    have price : T.price D.costs ≤ k := by have := ht.cheap; omega
    obtain ⟨a,ha⟩ := D.pad (S:=P) T.root T.tail (fun _ m => List.mem_toFinset.mp m) price
    exact ⟨_,ha.concat hb distinct cp hk⟩

theorem SemiTransitive.EvenCover.word (even : D.EvenCover R)
    (closed : SemiTransitive.Closed G R) (room : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  obtain ⟨_,f⟩ := family_of_even even
  obtain ⟨ts,h,sep⟩ := f.reduce
  exact family_word hk ts h sep closed room

end
end OMA.S_wp_representation_c2

/- KitaevLastVisit -/
/-!
# Prescribing the middle of a full visit

A tight edge is one for which advancing its first endpoint requires
advancing its second endpoint first. On the neighbors of a single
vertex, a path of two tight edges is itself a tight edge.
-/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}
    {i x y z : V}

def Tight (D : SemiTransitive G) (i x y : V) : Prop :=
  G.Adj x y ∧ D.costs.c x i = D.costs.c y i + D.costs.c x y

theorem Tight.trans (h : Tight D i x y) (p : Tight D i y z)
    (a : G.Adj x i) (b : G.Adj y i) (c : G.Adj z i) : Tight D i x z := by
  have e := h.2
  have f := p.2
  have ax := (D.pair_iff _ _ a.ne).mpr a
  have ay := (D.pair_iff _ _ b.ne).mpr b
  have az := (D.pair_iff _ _ c.ne).mpr c
  have xy := (D.pair_iff _ _ h.1.ne).mpr h.1
  have n : x ≠ z := by
    intro eq
    subst z
    omega
  refine ⟨?_,by have := D.costs.tri x z i; have := D.costs.tri x y z; omega⟩
  by_cases lo : D.costs.c x i = 0
  · have iz : D.Reach i z := zero.mp (by omega)
    have zx : D.Reach z x := zero.mp (by have := D.costs.tri x y z; omega)
    exact (D.clique a.symm iz zx .refl n.symm).symm
  by_cases hi : D.costs.c z i = 1
  · have xi : D.Reach x i := zero.mp (by omega)
    have zx : D.Reach z x := zero.mp (by have := D.costs.tri x y z; omega)
    exact (D.clique c .refl zx xi n.symm).symm
  have xi : D.Reach x i := zero.mp (by omega)
  have iz : D.Reach i z := zero.mp (by omega)
  by_cases mid : D.costs.c y i = 0
  · have zy : D.Reach z y := zero.mp (by omega)
    exact D.clique h.1 .refl (xi.trans iz) zy n
  have yx : D.Reach y x := zero.mp (by omega)
  exact D.clique p.1 yx (xi.trans iz) .refl n

def mid (D : SemiTransitive G) (i : V) (M : V → Prop) (x : V) :=
  if x = i then 1 else D.costs.c x i + if M x then 1 else 0

theorem mid_low (D : SemiTransitive G) (i : V) (M : V → Prop) (x : V) :
    D.costs.c x i ≤ mid D i M x := by
  by_cases e : x = i
  · simp [mid,e,D.costs.diag]
  simp [mid,e]

theorem mid_high {M : V → Prop} (moves : ∀ x, M x → G.Adj x i) (D : SemiTransitive G) (x : V) :
    mid D i M x ≤ high D i x := by
  by_cases e : x = i
  · simp [mid,e,D.costs.diag,high]
  rw [mid,if_neg e,high]
  by_cases h : M x
  · have := (D.pair_iff _ _ e).mpr (moves x h)
    rw [if_pos h]
    omega
  rw [if_neg h]
  have := bound D x i
  omega

theorem mid_legal {M : V → Prop} (moves : ∀ x, M x → G.Adj x i)
    (closed : ∀ x y, M x → G.Adj y i → Tight D i x y → M y) :
    Legal D (mid D i M) := by
  intro x y e
  have low := mid_low D i M y
  have hi := mid_high moves D x
  have step := D.costs.tri x y i
  by_cases hx : x = i
  · subst x
    rw [mid,if_pos rfl]
    have := (D.pair_iff _ _ e.ne).mpr e
    omega
  rw [mid,if_neg hx]
  by_cases hy : y = i
  · subst y
    rw [mid,if_pos rfl]
    split <;> omega
  by_cases hm : M x
  · rw [if_pos hm]
    by_cases adj : G.Adj y i
    · by_cases tight : D.costs.c x i = D.costs.c y i + D.costs.c x y
      · rw [mid,if_neg hy,if_pos (closed x y hm adj ⟨e,tight⟩)]
        omega
      omega
    have hh := high_legal D i x y e
    have hy' : high D i y = D.costs.c y i := by
      have := missing D hy adj
      unfold high
      omega
    rw [mid,if_neg hx,if_pos hm] at hi
    omega
  rw [if_neg hm]
  omega

variable [Fintype V]

def capacity (V : Type) [Fintype V] := Fintype.card V * Fintype.card V + Fintype.card V

theorem num_bound (D : SemiTransitive G) (X : Finset V) (x : V) :
    number D X x ≤ capacity V := by
  have := Nat.mul_le_mul_right (Fintype.card V) (card_le_univ (before D X x))
  have := (Fintype.equivFin V x).isLt
  unfold number capacity
  omega

def priority (D : SemiTransitive G) (X : Finset V) (i x : V) : ℕ :=
  if x ∈ X then if D.costs.c x i = 1 then 1 else 2 + (capacity V - number D X x)
  else 0

def marked (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :=
  G.Adj x i ∧ ∃ y ∉ neighbors G X, G.Adj y i ∧ priority D X i y < k ∧ (y = x ∨ Tight D i y x)

theorem marked_free (D : SemiTransitive G) (nx : x ∉ neighbors G X) (e : G.Adj x i) (k : ℕ) :
    marked D X i k x ↔ priority D X i x < k := by
  refine ⟨?_,fun h => ⟨e,x,nx,e,h,.inl rfl⟩⟩
  rintro ⟨_,y,ny,_,low,rfl|tight⟩
  · exact low
  have n : x ∉ X := fun h => ny (mem_neighbors.mpr ⟨x,h,tight.1.symm⟩)
  rw [priority,if_neg n]
  omega

def during (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :=
  mid D i (marked D X i k)

theorem during_legal (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :
    Legal D (during D X i k) := by
  refine mid_legal (fun _ h => h.1) ?_
  rintro x y ⟨e,z,nz,hz,low,h⟩ ey xy
  refine ⟨ey,z,nz,hz,low,.inr ?_⟩
  rcases h with rfl|t
  · exact xy
  exact t.trans xy hz e ey

theorem during_mono (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    during D X i k x ≤ during D X i (k+1) x := by
  have m : marked D X i k x → marked D X i (k+1) x := by
    rintro ⟨e,y,n,h,l,t⟩
    exact ⟨e,y,n,h,by omega,t⟩
  unfold during mid
  split_ifs <;> first | omega | tauto

theorem during_eq (D : SemiTransitive G) (nx : x ∉ neighbors G X) (e : G.Adj x i) (k : ℕ) :
    during D X i k x = D.costs.c x i + if priority D X i x < k then 1 else 0 := by
  simp only [during,mid,if_neg e.ne,marked_free D nx e]

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastMove -/
/-! After a full visit, take the coordinatewise maximum with the
upper rows of group members, in increasing predecessor order. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i j x y z : V} {k : ℕ}

def post (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :=
  max (high D i x) ((univ.filter fun y => Group D X i y ∧ number D X y < k).sup
    fun y => high D y x)

theorem post_zero (D : SemiTransitive G) (X : Finset V) (i : V) :
    post D X i 0 = high D i := by
  funext x
  simp [post]

theorem post_le {m : ℕ} (base : high D i x ≤ m)
    (each : ∀ y, Group D X i y → number D X y < k → high D y x ≤ m) :
    post D X i k x ≤ m := by
  refine max_le base (Finset.sup_le fun y hy => ?_)
  obtain ⟨_,h,e⟩ := mem_filter.mp hy
  exact each y h e

theorem low_post (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    high D i x ≤ post D X i k x := le_max_left _ _

theorem group_post (g : Group D X i y) (e : number D X y < k) (x : V) :
    high D y x ≤ post D X i k x := by
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f:=fun v => high D v x) (mem_filter.mpr ⟨mem_univ _,g,e⟩)

theorem post_legal (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :
    Legal D (post D X i k) := by
  intro x y e
  apply post_le
  · exact (high_legal D i x y e).trans (Nat.add_le_add_right (low_post D X i k y) _)
  exact fun z hz l => (high_legal D z x y e).trans (Nat.add_le_add_right (group_post hz l y) _)

theorem post_mono (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    post D X i k x ≤ post D X i (k+1) x :=
  post_le (low_post D X _ _ _) (fun _ h l => group_post h (by omega) _)

theorem post_bound (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    post D X i k x ≤ 2 :=
  post_le (Nat.sub_le _ _) (fun _ _ _ => Nat.sub_le _ _)

theorem post_self (h : Group D X i x) : post D X i (number D X x+1) x = 2 := by
  have a := group_post h (Nat.lt_succ_self _) x
  rw [high,D.costs.diag] at a
  exact (post_bound _ _ _ _ _).antisymm a

theorem post_next (hi : i ∈ neighbors G X) (nj : j ∉ X)
    (no : ∀ a ∈ neighbors G X, number D univ a ≤ number D univ i → ¬D.Reach j a)
    (k : ℕ) (x : V) : post D X i k x ≤ D.costs.c x j + 1 := by
  refine post_le (high_next (no i hi le_rfl) x) ?_
  intro y gy _
  apply high_next
  intro r
  obtain ⟨a,ja,ay,e⟩ := penultimate r (fun h => nj (h ▸ gy.mem))
  have ha := (mem_neighbors (X:=X)).mpr ⟨y,gy.mem,e.symm⟩
  exact no a ha (gy.last _ ha ay) ja

variable [DecidableEq V]

theorem post_other (none : NoTwoTwo D X) (disj : Disjoint X (neighbors G X))
    (gx : Group D X i x) (hz : z ∈ X) (no : ¬D.Reach z x)
    (early : Group D X i z → number D X x ≤ number D X z) :
    post D X i (number D X x+1) z ≤ 1 := by
  have pos (v : V) (h : ¬D.Reach z v) : high D v z ≤ 1 := by
    have := mt zero.mp h
    unfold high
    omega
  refine post_le (pos i (fun h => no (h.trans gx.reach))) ?_
  intro y gy low
  apply pos
  intro r
  by_cases eq : y = x
  · exact no (eq ▸ r)
  have ne : z ≠ y := by
    rintro rfl
    have le := early gy
    have := (unique D X).ne eq
    omega
  have less := nested none gy.mem gx.mem (gy.antichain gx disj eq)
    (gx.antichain gy disj (Ne.symm eq)) (by omega)
  exact no (mem_before.mp (less (mem_before.mpr ⟨hz,r,ne⟩))).2.1

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastRoute -/
/-! A visit with prescribed neighbor moves followed by the moves of
the last-predecessor group, keeping witnesses for all cuts. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X : Finset V} {i : V} {h g : V → ℕ} {w v : List V}

def Seen (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, Hit h w (D.costs.point i t) ∧ Hit h w (level (high D i) t) ∧
    (∀ k ≤ capacity V+3, Hit h w (level (during D X i k) t)) ∧
    (∀ k ≤ capacity V+1, Hit h w (level (post D X i k) t))

theorem Seen.lift (s : Seen D X h w i) (f : ∀ p, Hit h w p → Hit g v p) : Seen D X g v i := by
  obtain ⟨t,a,b,c,d⟩ := s
  exact ⟨t,f _ a,f _ b,fun k hk => f _ (c k hk),fun k hk => f _ (d k hk)⟩

theorem visit (D : SemiTransitive G) (X : Finset V) (i : V) (t : ℕ) :
    ∃ w, Route D (D.costs.point i t) (level (post D X i (capacity V+1)) t) w ∧
      Seen D X (D.costs.point i t) w i := by
  have low (x) : D.costs.point i t x ≤ level (during D X i 0) t x :=
    Nat.add_le_add_right (mid_low D i _ x) _
  obtain ⟨p,hp⟩ := interpolate (of_legal (D.costs.legal_point i t))
    ((during_legal D X i 0).level t) low
  obtain ⟨q,hq,inside⟩ := through (D:=D) (fun k => level (during D X i k) t)
    (fun k => (during_legal D X i k).level t)
    (fun k x => Nat.add_le_add_right (during_mono D X i k x) _) (capacity V+3)
  have upper (x) : level (during D X i (capacity V+3)) t x ≤ level (high D i) t x :=
    Nat.add_le_add_right (mid_high (M:=marked D X i _) (fun _ h => h.1) D x) _
  obtain ⟨r,hr⟩ := interpolate ((during_legal D X i _).level t) ((high_legal D i).level t) upper
  obtain ⟨s,hs,afterwards⟩ := through (D:=D) (fun k => level (post D X i k) t)
    (fun k => (post_legal D X i k).level t)
    (fun k x => Nat.add_le_add_right (post_mono D X i k x) _) (capacity V+1)
  rw [post_zero] at hs afterwards
  have before := (hp.join hq).join hr
  refine ⟨_,before.join hs,t,⟨[],_,(List.nil_append _).symm,after_nil _⟩,
    (Hit.end_of before.1).left s,?_,?_⟩
  · exact fun k hk => (((inside k hk).right hp.1).left r).left s
  exact fun k hk => (afterwards k hk).right before.1

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastPairs -/
/-! Nonalternation witnesses from the rows and the intermediate
vectors at full visits. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X : Finset V} {w : List V} {x y i : V}

def Outside (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, Hit h w (level (row D X i) t)

theorem Outside.lift {h g : V → ℕ} {v : List V} (s : Outside D X h w i)
    (f : ∀ p, Hit h w p → Hit g v p) : Outside D X g v i := by
  obtain ⟨t,a⟩ := s
  exact ⟨t,f _ a⟩

theorem Seen.adj (p : Seen D X (fun _ : V => (0 : ℕ)) w y) (ne : x ≠ y) (alt : Alternates x y w) :
    G.Adj x y := by
  obtain ⟨t,first,last,_⟩ := p
  have h := first.spread last alt
  simp only [point,level,high,D.costs.diag] at h
  have := bound D y x
  exact (D.pair_iff _ _ ne).mp ((D.costs.pair _ _ ne).resolve_right (by omega))

theorem outside_adj (p : Outside D X (fun _ : V => (0 : ℕ)) w x) (q : Outside D X (fun _ : V => (0 : ℕ)) w y)
    (nx : x ∉ X) (ny : y ∉ X) (ne : x ≠ y) (alt : Alternates x y w) : G.Adj x y := by
  obtain ⟨t,first⟩ := p
  obtain ⟨s,last⟩ := q
  have h := last.spread first alt
  simp only [level,row_eq D nx,row_eq D ny,D.costs.diag] at h
  exact (D.pair_iff _ _ ne).mp ((D.costs.pair _ _ ne).resolve_right (by omega))

omit [DecidableEq V] in
private theorem mid_absent (D : SemiTransitive G) (X : Finset V) (n : x ≠ i)
    (e : ¬G.Adj x i) (k : ℕ) : during D X i k x = D.costs.c x i := by
  have no : ¬marked D X i k x := fun h => e h.1
  simp [during,mid,n,no]

theorem outside_cross (disj : Disjoint X (neighbors G X))
    (visits : ∀ i ∈ neighbors G X, Seen D X (fun _ : V => (0 : ℕ)) w i)
    (hx : x ∈ X) (ny : y ∉ X) (hy : y ∉ neighbors G X)
    (q : Outside D X (fun _ : V => (0 : ℕ)) w y) (alt : Alternates x y w) : False := by
  obtain ⟨t,hit⟩ := q
  rcases achieves D hx y with eq|⟨i,e,eq⟩
  · have init : Hit (fun _ : V => (0 : ℕ)) w (fun _ : V => (0 : ℕ)) := ⟨[],w,rfl,after_nil _⟩
    have h := hit.spread init alt
    simp only [level,eq,row_eq D ny,D.costs.diag] at h
    omega
  have hi := (mem_neighbors (X:=X)).mpr ⟨x,hx,e⟩
  obtain ⟨s,_,_,inside,_⟩ := visits i hi
  have h := hit.spread (inside 1 (by omega)) alt
  have yi : y ≠ i := fun a => hy (a ▸ hi)
  have nx := disjoint_left.mp disj hx
  have ex : during D X i 1 x = D.costs.c x i := by
    rw [during_eq D nx e,priority,if_pos hx]
    split_ifs <;> omega
  have ey : during D X i 1 y + D.costs.c i y = 2 := by
    by_cases edge : G.Adj y i
    · have := (D.pair_iff _ _ yi).mpr edge
      rw [during_eq D hy edge,priority,if_neg ny,if_pos (by decide : 0 < 1)]
      omega
    rw [mid_absent D X yi edge]
    exact missing D yi edge
  simp only [level,eq,ex,row_eq D ny,D.costs.diag] at h
  omega

theorem comparable (disj : Disjoint X (neighbors G X))
    (visits : ∀ i ∈ neighbors G X, Seen D X (fun _ : V => (0 : ℕ)) w i)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) (r : D.Reach x y)
    (alt : Alternates x y w) : False := by
  obtain ⟨i,xi,iy,e⟩ := penultimate r ne
  have hi := (mem_neighbors (X:=X)).mpr ⟨y,hy,e.symm⟩
  have ni : x ≠ i := fun a => disjoint_left.mp disj hx (a ▸ hi)
  obtain ⟨s,_,_,inside,_⟩ := visits i hi
  have init : Hit (fun _ : V => (0 : ℕ)) w (fun _ : V => (0 : ℕ)) := ⟨[],w,rfl,after_nil _⟩
  have h := (inside 2 (by omega)).spread init alt
  have a := zero.mpr xi
  have b := zero.mpr iy
  have ex : during D X i 2 x = 2 := by
    by_cases edge : G.Adj x i
    · have := (D.pair_iff _ _ ni).mpr edge
      have l : D.costs.c x i = 1 := by omega
      rw [during_eq D (disjoint_left.mp disj hx) edge,priority,if_pos hx,if_pos l]
      simp [l]
    rw [mid_absent D X ni edge]
    have := missing D ni edge
    omega
  have ey : during D X i 2 y = 0 := by
    rw [during_eq D (disjoint_left.mp disj hy) e.symm,priority,if_pos hy,b]
    split_ifs <;> omega
  simp only [level,ex,ey] at h
  omega

theorem ahead (none : NoTwoTwo D X) (disj : Disjoint X (neighbors G X))
    (g : Group D X i x) (hy : y ∈ X) (no : ¬D.Reach y x)
    (seen : Seen D X (fun _ : V => (0 : ℕ)) w i) : ∃ b, Hit (fun _ : V => (0 : ℕ)) w b ∧ b y < b x := by
  obtain ⟨s,_,_,inside,afterwards⟩ := seen
  by_cases cond : Group D X i y → number D X x ≤ number D X y
  · have le := post_other none disj g hy no cond
    refine ⟨_,afterwards (number D X x + 1) (Nat.add_le_add_right (num_bound D X x) _),?_⟩
    simp only [level,post_self g]
    omega
  push Not at cond
  obtain ⟨p,lt⟩ := cond
  have small : priority D X i x < priority D X i y := by
    simp [priority,g.mem,hy,zero.mpr p.reach,zero.mpr g.reach]
    have := num_bound D X x
    omega
  have upper : priority D X i y ≤ capacity V+3 := by
    unfold priority
    split_ifs <;> omega
  refine ⟨_,inside _ upper,?_⟩
  simp only [level,during_eq D (disjoint_left.mp disj g.mem) (g.adj disj).symm,
    during_eq D (disjoint_left.mp disj hy) (p.adj disj).symm,if_pos small,
    if_neg (lt_irrefl _),zero.mpr p.reach,zero.mpr g.reach]
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevLastProof -/
/-! Start the word by advancing each independent source once. Choose
the order of these moves after the rest of the route is known. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X A : Finset V} {w : List V}

private theorem prefix_exists (cover : ∀ x ∈ A, x ∈ w) :
    ∃ p : List V, (∀ x, p.count x = if x ∈ A then 1 else 0) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Alternates x y (p ++ w) := by
  induction w generalizing A with
  | nil =>
    have no (x) : x ∉ A := fun h => List.not_mem_nil (cover x h)
    exact ⟨[],by simp [no],fun x hx => (no x hx).elim⟩
  | cons v vs ih =>
    have sub (x) (hx : x ∈ A.erase v) : x ∈ vs :=
      (List.mem_cons.mp (cover x (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    obtain ⟨p,cnt,fail⟩ := ih sub
    refine ⟨p ++ if v ∈ A then [v] else [],?_,?_⟩
    · intro x
      by_cases e : x = v
      · subst x
        by_cases h : v ∈ A <;> simp [cnt,h]
      by_cases h : v ∈ A <;> simp [cnt,h,e,Ne.symm e]
    intro x hx y hy ne alt
    by_cases xv : x = v
    · subst v
      have h := (alt p [x,x] vs (by simp [hx])).1
      simp [ne] at h
    by_cases yv : y = v
    · subst v
      have h := (alt p [y,y] vs (by simp [hy])).2
      simp [ne.symm] at h
    let f (z : V) := decide (z ≠ v)
    have fx : f x := by simp [f,xv]
    have fy : f y := by simp [f,yv]
    apply fail x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) ne
    rw [← alternates_filter f fx fy]
    have h := (alternates_filter f fx fy).mpr alt
    by_cases hv : v ∈ A <;> simpa [f,hv] using h

def initial (D : SemiTransitive G) (X : Finset V) (x : V) :=
  if x ∈ X ∧ Source D x then 1 else 0

omit [DecidableEq V] in
theorem source_cost {x y : V} (hx : Source D x) (ne : x ≠ y) :
    1 ≤ D.costs.c x y :=
  Nat.one_le_iff_ne_zero.mpr fun e => ne (hx y (zero.mp e)).symm

theorem initial_legal (D : SemiTransitive G) (X : Finset V) : Legal D (initial D X) := by
  intro x y e
  rw [initial]
  split
  · next h => have := source_cost h.2 e.ne; omega
  exact Nat.zero_le _

variable [Fintype V]

omit [Fintype V] in
theorem initial_le (D : SemiTransitive G) {i : V} (hi : i ∉ X) (x : V) :
    initial D X x ≤ D.costs.c x i := by
  rw [initial]
  split
  · next h => exact source_cost h.2 (fun e => hi (e ▸ h.1))
  exact Nat.zero_le _

omit [Fintype V] in
private theorem seed_route (D : SemiTransitive G) (X : Finset V) {p : List V}
    (cnt : ∀ x, p.count x = initial D X x) :
    Route D (fun _ => 0) (initial D X) p := by
  refine ⟨funext (fun x => by simp [after,cnt]),?_⟩
  intro s r h x y e
  have low := cnt x
  rw [h,List.count_append,initial] at low
  simp only [after,zero_add]
  split at low
  · next a => have := source_cost a.2 e.ne; omega
  omega

theorem finish (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    {k : ℕ} (large : 2 ≤ k)
    (walk : Route D (initial D X) (fun _ => k) w)
    (full : ∀ i ∈ neighbors G X, Seen D X (initial D X) w i)
    (part : ∀ i ∉ X, i ∉ neighbors G X → Outside D X (initial D X) w i) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  let A := X.filter (Source D)
  have cover (x) (hx : x ∈ A) : x ∈ w := by
    have h := congrFun walk.1 x
    have src := mem_filter.mp hx
    simp only [after,initial,if_pos src] at h
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨p,cnt,fail⟩ := prefix_exists cover
  have c (x) : p.count x = initial D X x := by simp [cnt,initial,A]
  have start := seed_route D X c
  have all := start.join walk
  let out := p ++ w
  let O : V → ℕ := fun _ => 0
  have seen (i) (hi : i ∈ neighbors G X) : Seen D X O out i :=
    (full i hi).lift (fun _ h => h.right start.1)
  have other (i) (n : i ∉ X) (hi : i ∉ neighbors G X) : Outside D X O out i :=
    (part i n hi).lift (fun _ h => h.right start.1)
  have copies (x : V) : out.count x = k := by simpa [after,out] using congrFun all.1 x
  have win (x y) (hx : x ∈ X) (hy : y ∈ X) (no : ¬D.Reach y x)
      (alt : Alternates x y out) : ∃ b, Hit O out b ∧ b y < b x := by
    by_cases s : Source D x
    · have ns : ¬Source D y := fun ny =>
        fail x (mem_filter.mpr ⟨hx,s⟩) y (mem_filter.mpr ⟨hy,ny⟩)
          (fun e => no (e ▸ Relation.ReflTransGen.refl)) alt
      exact ⟨initial D X,⟨p,w,rfl,start.1⟩,by simp [initial,hx,hy,s,ns]⟩
    obtain ⟨i,g⟩ := group_of hx s
    exact ahead none dj g hy no (seen i g.label)
  refine ⟨out,copies,fun x => List.count_pos_iff.mp (by rw [copies];omega),?_⟩
  intro x y ne
  rw [← alternates_iff ne]
  refine ⟨fun alt => ?_,fun e => all.edge e⟩
  have rev : Alternates y x out := fun a b c' e => (alt a b c' e).symm
  by_cases sx : x ∈ neighbors G X
  · exact ((seen x sx).adj ne.symm rev).symm
  by_cases sy : y ∈ neighbors G X
  · exact (seen y sy).adj ne alt
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · by_cases r : D.Reach x y
      · exact (comparable dj seen hx hy ne r alt).elim
      by_cases r' : D.Reach y x
      · exact (comparable dj seen hy hx ne.symm r' rev).elim
      obtain ⟨g,a,hg⟩ := win x y hx hy r' alt
      obtain ⟨f,b,hf⟩ := win y x hy hx r rev
      have := a.spread b alt
      omega
    exact (outside_cross dj seen hx hy sy (other y hy sy) alt).elim
  by_cases hy : y ∈ X
  · exact (outside_cross dj seen hy hx sx (other x hx sx) rev).elim
  exact outside_adj (other x hx sx) (other y hy sy) hx hy ne alt

end
end OMA.S_wp_representation_c2.Last

/- KitaevBlocks -/
/-! Treat a full group visit or one cut tour as a single block.
Each block carries an entry row, an exit row and a level increment. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}

structure Chunk (V : Type) where
  first : V
  rest : List V
  last : V

def Chunk.nodes (c : Chunk V) := (c.first :: c.rest) ++ [c.last]
def Chunk.weight (c : Chunk V) (D : SemiTransitive G) := D.costs.c c.first c.last
def Chunk.inside (c : Chunk V) (D : SemiTransitive G) := D.costs.cost c.first c.last c.rest
def Chunk.price (c : Chunk V) (D : SemiTransitive G) := c.inside D + c.weight D

inductive Block (V : Type)
  | full (i : V)
  | path (c : Chunk V)

namespace Block

def pay (D : SemiTransitive G) : Block V → ℕ
  | full _ => 1
  | path c => c.price D

def head : Block V → V
  | full i => i
  | path c => c.first

variable [Fintype V]

def Valid (D : SemiTransitive G) (X : Finset V) : Block V → Prop
  | full i => i ∈ neighbors G X
  | path c => 0 < c.weight D ∧ ∀ x ∈ c.nodes, x ∉ X ∧ x ∉ neighbors G X

def Fits (D : SemiTransitive G) (X : Finset V) : Block V → Block V → Prop
  | full i, b => ∀ a ∈ neighbors G X, number D univ a ≤ number D univ i → ¬D.Reach b.head a
  | path c, b => D.costs.c b.head c.last ≤ c.weight D

def entry (D : SemiTransitive G) (X : Finset V) (t : ℕ) : Block V → V → ℕ
  | full i => D.costs.point i t
  | path c => level (row D X c.first) t

def exit (D : SemiTransitive G) (X : Finset V) (t : ℕ) : Block V → V → ℕ
  | full i => level (post D X i (capacity V+1)) t
  | path c => level (row D X c.last) (t+c.inside D)

theorem valid_head (dj : Disjoint X (neighbors G X)) {b : Block V} (h : Valid D X b) :
    b.head ∉ X := by
  cases b with
  | full i => exact disjoint_right.mp dj h
  | path c => exact (h.2 c.first (by simp [Chunk.nodes])).1

theorem entry_legal (D : SemiTransitive G) (X : Finset V) (t : ℕ) (b : Block V) :
    Legal D (entry D X t b) := by
  cases b with
  | full i => exact of_legal (D.costs.legal_point i t)
  | path c => exact (row_legal D X c.first).level t

theorem entry_ge (D : SemiTransitive G) (X : Finset V) (t : ℕ) (b : Block V) (x : V) :
    D.costs.c x b.head + t ≤ entry D X t b x := by
  cases b with
  | full i => exact le_rfl
  | path c => exact Nat.add_le_add_right (first_le D X c.first x) t

theorem exit_bound {b : Block V} (h : Valid D X b) (t : ℕ) (x : V) :
    exit D X t b x ≤ t + pay D b + 1 := by
  cases b with
  | full i =>
    have := post_bound D X i (capacity V+1) x
    simp only [exit,level,pay]
    omega
  | path c =>
    have := row_bound D X c.last x
    have := h.1
    simp only [exit,level,pay,Chunk.price]
    omega

theorem link (dj : Disjoint X (neighbors G X)) {b c : Block V}
    (hb : Valid D X b) (hc : Valid D X c) (fit : Fits D X b c) (t : ℕ) (x : V) :
    exit D X t b x ≤ entry D X (t+pay D b) c x := by
  have n := valid_head dj hc
  cases b with
  | full i =>
    have h := post_next (D:=D) (X:=X) (i:=i) hb n fit (capacity V+1) x
    refine le_trans ?_ (entry_ge _ _ _ _ _)
    simp only [exit,level,pay]
    omega
  | path p =>
    change D.costs.c c.head p.last ≤ p.weight D at fit
    have pos : 0 < p.weight D := hb.1
    cases c with
    | full j =>
      change j ∉ X at n
      change D.costs.c j p.last ≤ p.weight D at fit
      have le : row D X p.last x ≤ D.costs.c x j + p.weight D := by
        by_cases e : p.weight D = 1
        · rw [e] at fit ⊢
          exact row_exit n fit x
        have := row_bound D X p.last x
        omega
      simp only [exit,level,pay,entry,point,Chunk.price]
      omega
    | path q =>
      change D.costs.c q.first p.last ≤ p.weight D at fit
      have := row_next D X p.last q.first x
      simp only [exit,level,pay,entry,Chunk.price]
      omega

end Block
end
end OMA.S_wp_representation_c2.Last

/- KitaevLastOrder -/
/-! Insert one vertex at a time to order any finite semicomplete digraph. -/

namespace OMA.S_wp_representation_c2.Last

variable {α : Type} {R : α → α → Prop}

private theorem insertAfter (a z : α) (l : List α) (az : R a z)
    (ok : (a :: l).IsChain R) (pair : ∀ x ∈ l, R z x ∨ R x z) :
    ∃ s : List α, s.Perm (z :: l) ∧ (a :: s).IsChain R := by
  induction l generalizing a with
  | nil => exact ⟨_, List.Perm.refl _, List.isChain_cons_cons.mpr ⟨az, by simp⟩⟩
  | cons b l ih =>
    obtain ⟨ab,tail⟩ := List.isChain_cons_cons.mp ok
    rcases pair b List.mem_cons_self with h|h
    · exact ⟨_, List.Perm.refl _, List.isChain_cons_cons.mpr
        ⟨az,List.isChain_cons_cons.mpr ⟨h,tail⟩⟩⟩
    obtain ⟨s,perm,adj⟩ := ih b h tail fun x hx => pair x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: s, (perm.cons b).trans (List.Perm.swap _ _ _),
      List.isChain_cons_cons.mpr ⟨ab,adj⟩⟩

theorem arrange (l : List α) (pair : l.Pairwise fun x y => R x y ∨ R y x) :
    ∃ s : List α, s.Perm l ∧ s.IsChain R := by
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, by simp⟩
  | cons z l ih =>
    obtain ⟨both,tail⟩ := List.pairwise_cons.mp pair
    obtain ⟨s,perm,adj⟩ := ih tail
    cases s with
    | nil => exact ⟨_, perm.cons z, by simp⟩
    | cons a s =>
      rcases both a (perm.mem_iff.mp List.mem_cons_self) with za|az
      · exact ⟨_, perm.cons z, List.isChain_cons_cons.mpr ⟨za,adj⟩⟩
      obtain ⟨t,p,c⟩ := insertAfter a z s az adj fun x hx =>
        both x (perm.mem_iff.mp (List.mem_cons_of_mem _ hx))
      exact ⟨_, ((p.cons a).trans (List.Perm.swap _ _ _)).trans (perm.cons z),c⟩

end OMA.S_wp_representation_c2.Last

/- KitaevBlockRoute -/
/-! Concatenate the full visits and the cut tours. The level at the
next entry is the sum of the preceding block costs. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i : V} {h g : V → ℕ} {w v : List V}

private theorem path (D : SemiTransitive G) (X : Finset V) (a b : V) (vs : List V) (t : ℕ) :
    ∃ w, Route D (level (row D X a) t) (level (row D X b) (t+D.costs.cost a b vs)) w ∧
      ∀ y ∈ (a :: vs) ++ [b], Outside D X (level (row D X a) t) w y := by
  induction vs generalizing a t with
  | nil =>
    obtain ⟨p,hp⟩ := interpolate ((row_legal D X a).level t)
      ((row_legal D X b).level (t+D.costs.c b a)) (by
        intro x
        have := row_next D X a b x
        unfold level
        omega)
    refine ⟨p,hp,?_⟩
    intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact ⟨t,[],p,rfl,after_nil _⟩
    exact ⟨_,Hit.end_of hp.1⟩
  | cons z vs ih =>
    obtain ⟨p,hp⟩ := interpolate ((row_legal D X a).level t)
      ((row_legal D X z).level (t+D.costs.c z a)) (by
        intro x
        have := row_next D X a z x
        unfold level
        omega)
    obtain ⟨q,hq,all⟩ := ih z (t+D.costs.c z a)
    rw [Costs.cost,← add_assoc]
    refine ⟨_,hp.join hq,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|h'
    · exact ⟨t,[],_,rfl,after_nil _⟩
    exact (all y h').lift (fun _ h => h.right hp.1)

namespace Block

def Covered (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) : Block V → Prop
  | full i => Seen D X h w i
  | path c => ∀ x ∈ c.nodes, Outside D X h w x

theorem Covered.lift {b : Block V} (p : Covered D X h w b)
    (f : ∀ u, Hit h w u → Hit g v u) : Covered D X g v b := by
  cases b with
  | full i => exact Seen.lift p f
  | path c => exact fun x hx => Outside.lift (p x hx) f

theorem run (D : SemiTransitive G) (X : Finset V) (b : Block V) (t : ℕ) :
    ∃ w, Route D (entry D X t b) (exit D X t b) w ∧ Covered D X (entry D X t b) w b := by
  cases b with
  | full i => exact visit D X i t
  | path c => exact Last.path D X c.first c.last c.rest t

def bill (D : SemiTransitive G) (bs : List (Block V)) := (bs.map (pay D)).sum

theorem assemble (dj : Disjoint X (neighbors G X)) (b : Block V) (bs : List (Block V))
    (ok : ∀ c ∈ b :: bs, Valid D X c) (fit : (b :: bs).IsChain (Fits D X))
    (t k : ℕ) (room : t + bill D (b::bs) + 1 ≤ k)
    (start : Legal D h) (le : ∀ x, h x ≤ entry D X t b x) :
    ∃ out, Route D h (fun _ => k) out ∧ ∀ c ∈ b :: bs, Covered D X h out c := by
  induction bs generalizing b h t with
  | nil =>
    obtain ⟨p,hp⟩ := interpolate start (entry_legal D X t b) le
    obtain ⟨q,hq,seen⟩ := run D X b t
    have endlegal := hq.2 q [] (by simp)
    rw [hq.1] at endlegal
    simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at room
    obtain ⟨r,hr⟩ := interpolate endlegal (constant D k)
      (fun x => (exit_bound (ok _ List.mem_cons_self) t x).trans room)
    refine ⟨_,(hp.join hq).join hr,fun c hc => ?_⟩
    rw [List.mem_singleton.mp hc]
    exact seen.lift (fun _ hit => (hit.right hp.1).left r)
  | cons c cs ih =>
    obtain ⟨p,hp⟩ := interpolate start (entry_legal D X t b) le
    obtain ⟨q,hq,seen⟩ := run D X b t
    have endlegal := hq.2 q [] (by simp)
    rw [hq.1] at endlegal
    have later (x) (hx : x ∈ c :: cs) := ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp fit
    have space : t + pay D b + bill D (c::cs) + 1 ≤ k := by
      change t + (pay D b + bill D (c::cs)) + 1 ≤ k at room
      omega
    obtain ⟨r,hr,rest⟩ := ih c later tail (t+pay D b) space endlegal
      (link dj (ok b List.mem_cons_self) (later c List.mem_cons_self) adj t)
    refine ⟨_,(hp.join hq).join hr,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact seen.lift (fun _ hit => (hit.right hp.1).left r)
    exact (rest x hx).lift (fun _ hit => hit.right (hp.join hq).1)

theorem word (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    (b : Block V) (bs : List (Block V)) (ok : ∀ c ∈ b :: bs, Valid D X c)
    (fit : (b :: bs).IsChain (Fits D X)) (inside : ∀ i ∈ neighbors G X, full i ∈ b :: bs)
    (outside : ∀ x ∉ X, x ∉ neighbors G X → ∃ c : Chunk V, path c ∈ b :: bs ∧ x ∈ c.nodes)
    (k : ℕ) (large : 2 ≤ k) (room : bill D (b::bs)+1 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  have n := valid_head dj (ok b List.mem_cons_self)
  obtain ⟨w,walk,all⟩ := assemble dj b bs ok fit 0 k (by omega) (initial_legal D X)
    (fun x => (initial_le D n x).trans (entry_ge D X 0 b x))
  refine finish none dj large walk (fun i hi => all _ (inside i hi)) ?_
  intro x hx h
  obtain ⟨c,hc,mem⟩ := outside x hx h
  exact (all _ hc : Covered D X (initial D X) w (path c)) x mem

end Block
end
end OMA.S_wp_representation_c2.Last

/- KitaevBlockOrder -/
/-! Put a cut just before the first full visit that it can precede.
Equal positions are ordered by the exchange rule on pairs of cuts. -/

namespace OMA.S_wp_representation_c2.Last.Block
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i : V} {p : Chunk V} {b c : Block V}

def options (D : SemiTransitive G) (X : Finset V) (p : Chunk V) : Finset ℕ :=
  insert (capacity V + 1) (((neighbors G X).filter fun i =>
    D.costs.c i p.last ≤ p.weight D).image (number D univ))

def slot (D : SemiTransitive G) (X : Finset V) (p : Chunk V) : ℕ :=
  (options D X p).min' (insert_nonempty _ _)

theorem slot_le (hi : i ∈ neighbors G X) (good : D.costs.c i p.last ≤ p.weight D) :
    slot D X p ≤ number D univ i :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,good⟩,rfl⟩))

theorem slot_mem (h : slot D X p < capacity V + 1) :
    ∃ i ∈ neighbors G X, D.costs.c i p.last ≤ p.weight D ∧ number D univ i = slot D X p := by
  have m : slot D X p ∈ options D X p := min'_mem _ _
  obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_insert.mp m).resolve_left h.ne)
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,e⟩

def key (D : SemiTransitive G) (X : Finset V) : Block V → ℕ
  | full i => 2 * number D univ i + 1
  | path p => 2 * slot D X p

theorem ceiling (D : SemiTransitive G) (X : Finset V) (b : Block V) :
    key D X b ≤ 2 * (capacity V + 1) := by
  cases b with
  | full i =>
    have := num_bound D univ i
    simp only [key]
    omega
  | path p =>
    have h : slot D X p ≤ capacity V + 1 := min'_le _ _ (mem_insert_self _ _)
    exact Nat.mul_le_mul_left 2 h

theorem at_full (e : key D X c = key D X (full i)) : c = full i := by
  cases c with
  | full j =>
    simp only [key] at e
    rw [unique D univ (show number D univ j = number D univ i by omega)]
  | path q =>
    simp only [key] at e
    omega

def Ready (D : SemiTransitive G) (X : Finset V) (b c : Block V) :=
  key D X b < key D X c ∨ key D X b = key D X c ∧ Fits D X b c

theorem Ready.le (h : Ready D X b c) : key D X b ≤ key D X c :=
  h.elim Nat.le_of_lt fun e => e.1.le

theorem adjacent (h : Ready D X b c)
    (gap : ∀ i ∈ neighbors G X, key D X (full i) ≤ key D X b ∨
      key D X c ≤ key D X (full i)) : Fits D X b c := by
  rcases h with lt|⟨_,fit⟩
  case inr => exact fit
  cases b with
  | full i =>
    intro a ha le reach
    cases c with
    | full j =>
      have r : number D univ j ≤ number D univ a := weak reach
      simp only [key] at lt
      omega
    | path q =>
      have r : D.costs.c a q.first = 0 := zero.mpr reach
      have ok := D.costs.tri a q.first q.last
      rw [r,zero_add] at ok
      have := slot_le (D:=D) (p:=q) ha ok
      simp only [key] at lt
      omega
  | path p =>
    have upper := ceiling D X c
    obtain ⟨j,hj,g,e⟩ := slot_mem (D:=D) (X:=X) (p:=p) (by
      simp only [key] at lt upper
      omega)
    have r := gap j hj
    have eq : key D X c = key D X (full j) := by
      simp only [key] at r lt ⊢
      omega
    rw [at_full eq]
    exact g

theorem first_le_all {bs : List (Block V)} (chain : (b::bs).IsChain (Ready D X))
    (hc : c ∈ b::bs) : key D X b ≤ key D X c := by
  induction bs generalizing b with
  | nil => rw [List.mem_singleton.mp hc]
  | cons a bs ih =>
    rcases List.mem_cons.mp hc with rfl|m
    · exact le_rfl
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp chain
    exact adj.le.trans (ih tail m)

theorem fit_chain {bs : List (Block V)} (chain : (b::bs).IsChain (Ready D X))
    (all : ∀ i ∈ neighbors G X,
      key D X (full i) ≤ key D X b ∨ full i ∈ b::bs) :
    (b::bs).IsChain (Fits D X) := by
  induction bs generalizing b with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp chain
    have step (i) (hi : i ∈ neighbors G X) :
        key D X (full i) ≤ key D X b ∨ full i ∈ c :: cs := by
      rcases all i hi with le|m
      · exact Or.inl le
      rcases List.mem_cons.mp m with e|h
      · exact Or.inl (le_of_eq (congrArg (key D X) e))
      exact Or.inr h
    exact List.isChain_cons_cons.mpr
      ⟨adjacent adj fun i hi => (step i hi).imp_right (first_le_all tail),
       ih tail fun i hi => (step i hi).imp_left fun le => le.trans adj.le⟩

end
end OMA.S_wp_representation_c2.Last.Block

/- KitaevLastFull -/
/-! Insert all cut tours into the visits to the open neighborhood. -/

namespace OMA.S_wp_representation_c2.Last
open Finset Surplus Block
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G}

def Compatible (D : SemiTransitive G) (p q : Chunk V) : Prop :=
  D.costs.c q.first p.last ≤ p.weight D ∨ D.costs.c p.first q.last ≤ q.weight D

structure Cuts (D : SemiTransitive G) (R : Finset V) (ps : List (Chunk V)) (r : ℕ) : Prop where
  positive : ∀ p ∈ ps, 0 < p.weight D
  cover : ∀ x, x ∈ R ↔ ∃ p ∈ ps, x ∈ p.nodes
  pairs : ps.Pairwise (Compatible D)
  bound : (ps.map fun p => p.price D).sum ≤ r

variable [Fintype V] {X : Finset V}

private theorem compare (D : SemiTransitive G) (X : Finset V) (b c : Block V)
    (eq : key D X b = key D X c → Fits D X b c ∨ Fits D X c b) :
    Ready D X b c ∨ Ready D X c b := by
  rcases lt_trichotomy (key D X b) (key D X c) with lt|e|gt
  · exact Or.inl (Or.inl lt)
  · exact (eq e).imp (fun h => Or.inr ⟨e,h⟩) fun h => Or.inr ⟨e.symm,h⟩
  exact Or.inr (Or.inl gt)

def visits (G : SimpleGraph V) (X : Finset V) (ps : List (Chunk V)) :=
  (neighbors G X).toList.map full ++ ps.map Block.path

theorem ordered (X : Finset V) {ps : List (Chunk V)} (pairs : ps.Pairwise (Compatible D)) :
    ∃ s : List (Block V), s.Perm (visits G X ps) ∧ s.IsChain (Ready D X) := by
  apply arrange
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · apply (neighbors G X).nodup_toList.imp
    intro i j ne
    apply compare
    intro e
    exact (ne (Block.full.inj (at_full e))).elim
  · exact pairs.imp fun {p q} h => compare _ _ _ _ (fun _ => h)
  intro b hb c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
  apply compare
  intro e
  simp only [key] at e
  omega

theorem bill_visits (D : SemiTransitive G) (X : Finset V) (ps : List (Chunk V)) :
    bill D (visits G X ps) = (neighbors G X).card + (ps.map fun p => p.price D).sum := by
  simp [bill,visits,List.map_map,Function.comp_def,pay]

variable [DecidableEq V]

theorem Cuts.word {ps : List (Chunk V)} {r k : ℕ}
    (cuts : Cuts D (univ \ (X ∪ neighbors G X)) ps r)
    (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X)) (pos : (neighbors G X).Nonempty)
    (large : 2 ≤ k) (room : (neighbors G X).card + r + 1 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨s,perm,chain⟩ := ordered X cuts.pairs
  have inside (i) (hi : i ∈ neighbors G X) : full i ∈ s :=
    perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩))
  cases s with
  | nil =>
    obtain ⟨i,hi⟩ := pos
    exact False.elim (List.not_mem_nil (inside i hi))
  | cons b bs =>
    refine Block.word none dj b bs ?_ (fit_chain chain fun i hi => Or.inr (inside i hi))
      inside ?_ k large ?_
    · intro c hc
      rcases List.mem_append.mp (perm.mem_iff.mp hc) with m|m
      · obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
        exact mem_toList.mp h
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      refine ⟨cuts.positive p h,fun x hx => ?_⟩
      have := (cuts.cover x).mpr ⟨p,h,hx⟩
      simpa using this
    · intro x hx hy
      obtain ⟨p,hp,h⟩ := (cuts.cover x).mp (by simp [hx,hy])
      exact ⟨p,perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)),h⟩
    have eq : bill D (b::bs) = bill D (visits G X ps) := (perm.map (pay D)).sum_eq
    rw [eq,bill_visits]
    exact (Nat.add_le_add_right (Nat.add_le_add_left cuts.bound _) _).trans room

end
end OMA.S_wp_representation_c2.Last

/- KitaevChunks -/
/-! Open a positive-cost step in every remaining tour. -/

namespace OMA.S_wp_representation_c2.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G}
    {R : Finset V} {T U : Tour V} {ts : List (Tour V)}

structure Opening (D : SemiTransitive G) (T : Tour V) (p : Chunk V) : Prop where
  perm : p.nodes.Perm T.nodes
  price : p.price D = T.price D.costs
  positive : 0 < p.weight D

theorem opening (D : SemiTransitive G) (T : Tour V) (size : 2 ≤ T.nodes.length)
    (uniq : T.nodes.Nodup) : ∃ p : Chunk V, Opening D T p := by
  obtain ⟨a,b,ys,perm,eq,le⟩ := OpenList.weighted_cut D.costs T (fun _ => 0)
    T.nodes.length 1 size (Nat.mul_le_mul_left _ (Tour.price_pos D.costs T size uniq))
  refine ⟨⟨a,ys,b⟩,perm,eq,?_⟩
  change 0 < D.costs.c a b
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at le

theorem Opening.cut {p : Chunk V} (h : Opening D T p) : Cut D.costs T p.first p.last :=
  ⟨p.rest,h.perm,h.price⟩

theorem Opening.pair {p q : Chunk V} (first : Opening D T p) (second : Opening D U q)
    (ht : Half D.costs T) (hu : Half D.costs U) (un : U.nodes.Nodup)
    (fail : Separate D.costs T U) : Compatible D p q := by
  have pos := first.positive
  have pos' := second.positive
  by_cases e : p.weight D = 1
  · by_cases f : q.weight D = 1
    · unfold Compatible
      rw [e,f]
      exact unit_cross ht.large hu.large un ht.even hu.even ht.cheap hu.cheap fail
        first.cut second.cut e f
    have := bound D p.first q.last
    exact Or.inr (by omega)
  have := bound D q.first p.last
  exact Or.inl (by omega)

private theorem total_cost (ts : List (Tour V)) (f : Tour V → Chunk V)
    (cost : ∀ t ∈ ts, 2 * (f t).price D ≤ t.nodes.length) :
    2 * ((ts.map f).map fun p => p.price D).sum ≤ (ts.flatMap Tour.nodes).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := cost t List.mem_cons_self
    have h := ih (fun u hu => cost u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    omega

variable [DecidableEq V]

theorem even_cuts (even : D.EvenCover R) : ∃ ps, Cuts D R ps (R.card / 2) := by
  obtain ⟨_,h⟩ := family_of_even even
  obtain ⟨us,fam,sep⟩ := h.reduce
  have pick (t : Tour V) : ∃ p, t ∈ us → Opening D t p := by
    by_cases m : t ∈ us
    · obtain ⟨p,hp⟩ := opening D t (fam.tours t m).large (fam.nodup m)
      exact ⟨p,fun _ => hp⟩
    exact ⟨⟨t.root,[],t.root⟩,fun h => (m h).elim⟩
  choose f hf using pick
  refine ⟨us.map f,?_,?_,List.pairwise_map.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact (hf t ht).positive
  · intro x
    rw [← fam.cover,List.mem_flatMap]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨f t,List.mem_map.mpr ⟨t,ht,rfl⟩,(hf t ht).perm.mem_iff.mpr hx⟩
    rintro ⟨p,hp,hx⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t,ht,(hf t ht).perm.mem_iff.mp hx⟩
  · exact sep.imp_of_mem fun {t u} ht hu no =>
      (hf t ht).pair (hf u hu) (fam.tours t ht) (fam.tours u hu) (fam.nodup hu) no
  have total := total_cost (D:=D) us f fun t ht => by
    rw [(hf t ht).price]
    have := (fam.tours t ht).cheap
    omega
  rw [fam.card] at total
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevPortions -/
/-! Pair good odd tours at a charge of one per exchange, leaving at most
one unpaired tour. Balanced tours need no extra cost. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {P Q R S : Finset V} {T U : Tour V} {m n : ℕ}

inductive Portions (D : SemiTransitive G) : Finset V → Prop
  | even {R : Finset V} (h : D.EvenCover R) : Portions D R
  | odd {T : Tour V} {m : ℕ} {R : Finset V} (good : Tour.Good D.costs T m)
      (dj : Disjoint T.nodes.toFinset R) (rest : D.EvenCover R) :
      Portions D (T.nodes.toFinset ∪ R)

theorem pair_balanced (a : Tour.Good D.costs T m) (b : Tour.Good D.costs U n)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset) :
    D.Balanced (T.nodes.toFinset ∪ U.nodes.toFinset) := by
  have ta := a.size
  have tb := b.size
  have := a.positive
  have := b.positive
  obtain ⟨W,perm,price⟩ := Tour.pair_rule D.costs T U (by omega) (by omega) b.unique
  refine ⟨W.root,W.tail,m+n+1,?_,?_,?_,?_⟩
  · intro x
    change _ ↔ x ∈ W.nodes
    rw [perm.mem_iff,List.mem_append,mem_union,List.mem_toFinset,List.mem_toFinset]
  · rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup a.unique,
      List.toFinset_card_of_nodup b.unique]
    omega
  · change W.nodes.length = _
    rw [perm.length_eq,List.length_append]
    omega
  change W.price D.costs ≤ _
  have := a.cheap
  have := b.cheap
  omega

theorem Portions.add (h : Portions D P) (dj : Disjoint P Q) (other : D.EvenCover Q) :
    Portions D (P ∪ Q) := by
  cases h with
  | even e => exact .even (.join dj e other)
  | odd good apart even =>
    obtain ⟨x,y⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .odd good (disjoint_union_right.mpr ⟨apart,x⟩) (.join y even other)

theorem Portions.join (h : Portions D P) (dj : Disjoint P Q) (k : Portions D Q) :
    Portions D (P ∪ Q) := by
  cases k with
  | even e => exact h.add dj e
  | @odd U n S b sep right =>
    cases h with
    | even e =>
      rw [union_comm]
      exact (Portions.odd b sep right).add dj.symm e
    | @odd T m R a apart left =>
      obtain ⟨x,y⟩ := disjoint_union_left.mp dj
      obtain ⟨tu,ts⟩ := disjoint_union_right.mp x
      obtain ⟨ru,rs⟩ := disjoint_union_right.mp y
      have cross : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (R ∪ S) :=
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨apart,ts⟩,
          disjoint_union_right.mpr ⟨ru.symm,sep⟩⟩
      rw [show T.nodes.toFinset ∪ R ∪ (U.nodes.toFinset ∪ S) =
        T.nodes.toFinset ∪ U.nodes.toFinset ∪ (R ∪ S) by ac_rfl]
      exact .even (.join cross (.balanced (pair_balanced a b tu)) (.join rs left right))

theorem Portions.covered (h : Covered G D.costs R) : Portions D R := by
  obtain ⟨T,m,good,sub,f,matchR⟩ := h
  have step := Portions.odd good (show Disjoint T.nodes.toFinset (R \ T.nodes.toFinset)
    from disjoint_left.mpr fun _ ht hr => (mem_sdiff.mp hr).2 ht)
    (SemiTransitive.EvenCover.matching D matchR)
  rwa [union_sdiff_of_subset sub] at step

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevLastOdd -/
/-! A single odd tour can absorb all balanced even tours while staying
within the ceiling of half the combined length. -/

namespace OMA.S_wp_representation_c2.Last
open Surplus Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {T : Tour V} {m : ℕ} {R : Finset V}

theorem absorb (ts : List (Tour V)) (hs : 2 ≤ T.nodes.length)
    (len : T.nodes.length = 2*m+1) (cost : T.price F ≤ m+1)
    (all : ∀ t ∈ ts, Half F t) (un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup) :
    ∃ W : Tour V, W.nodes.Perm (T.nodes ++ ts.flatMap Tour.nodes) ∧
      2 * W.price F ≤ W.nodes.length + 1 := by
  induction ts generalizing T m with
  | nil =>
    refine ⟨T,by simp,?_⟩
    omega
  | cons U ts ih =>
    have hu := all U List.mem_cons_self
    rw [List.flatMap_cons] at un ⊢
    have uniq := (List.nodup_append'.mp (List.nodup_append'.mp un).2.1).1
    obtain ⟨W,p,bd⟩ := merge_odd hs hu.large uniq len hu.even cost hu.cheap
    have q : (W.nodes ++ ts.flatMap Tour.nodes).Perm
        (T.nodes ++ (U.nodes ++ ts.flatMap Tour.nodes)) := by
      rw [← List.append_assoc]
      exact p.append_right _
    have l := p.length_eq
    rw [List.length_append] at l
    have le : W.nodes.length = 2 * (m + U.nodes.length/2) + 1 := by
      have := hu.even
      omega
    obtain ⟨Z,r,c⟩ := ih (T:=W) (by omega) le (by omega)
      (fun t ht => all t (List.mem_cons_of_mem _ ht)) (q.nodup_iff.mpr un)
    exact ⟨Z,r.trans q,c⟩

variable [DecidableEq V]

theorem odd_cuts (good : Tour.Good D.costs T m) (dj : Disjoint T.nodes.toFinset R)
    (even : D.EvenCover R) :
    ∃ ps, Cuts D (T.nodes.toFinset ∪ R) ps (((T.nodes.toFinset ∪ R).card + 1) / 2) := by
  obtain ⟨ts,fam⟩ := family_of_even even
  have size : 2 ≤ T.nodes.length := by have := good.positive; rw [good.size]; omega
  have un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup := List.nodup_append'.mpr
    ⟨good.unique,fam.unique,fun x hx hy =>
      disjoint_left.mp dj (List.mem_toFinset.mpr hx) ((fam.cover x).mp hy)⟩
  obtain ⟨W,p,le⟩ := absorb ts size good.size (Nat.le_succ_of_le good.cheap) fam.tours un
  have len := p.length_eq
  rw [List.length_append,fam.card] at len
  obtain ⟨c,cut⟩ := opening D W (by omega) (p.nodup_iff.mpr un)
  refine ⟨[c],?_,?_,by simp,?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact cut.positive
  · intro x
    simp only [mem_union,List.mem_toFinset,List.mem_singleton,exists_eq_left]
    rw [cut.perm.mem_iff,p.mem_iff,List.mem_append,fam.cover]
  rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup good.unique]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cut.price]
  omega

theorem cuts_of_portions (h : Portions D R) :
    ∃ ps, Cuts D R ps ((R.card + 1) / 2) := by
  cases h with
  | even even =>
    obtain ⟨ps,p⟩ := even_cuts even
    exact ⟨ps,{ p with bound := p.bound.trans (by omega) }⟩
  | odd good dj even => exact odd_cuts good dj even

variable [Fintype V] {X : Finset V}

theorem large_surplus (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    (pos : (neighbors G X).Nonempty) (gap : (neighbors G X).card + 3 ≤ X.card)
    (part : Portions D (univ \ (X ∪ neighbors G X))) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨ps,cuts⟩ := cuts_of_portions part
  have card := card_le_univ (X ∪ neighbors G X)
  rw [card_union_of_disjoint dj] at card
  have := card_pos.mpr pos
  apply cuts.word none dj pos (by omega)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint dj]
  omega

end
end OMA.S_wp_representation_c2.Last

/- KitaevEvenRemaining -/
/-! Realize a partition at the ceiling budget on any closed set.
This includes the complement of an arbitrary set of isolates. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {R X : Finset V} {k : ℕ}

theorem Portions.word (h : Portions D R) (hk : 2 ≤ k)
    (closed : SemiTransitive.Closed G R) (room : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  cases h with
  | even even => exact even.word hk closed room
  | @odd T m S good dj even =>
    obtain ⟨ts,fam⟩ := family_of_even even
    have un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup := List.nodup_append'.mpr
      ⟨good.unique,fam.unique,fun _ hx hy =>
        disjoint_left.mp dj (List.mem_toFinset.mpr hx) ((fam.cover _).mp hy)⟩
    have size : 2 ≤ T.nodes.length := by have := good.positive; rw [good.size]; omega
    obtain ⟨W,p,cost⟩ := absorb ts size good.size (Nat.le_succ_of_le good.cheap) fam.tours un
    have len := p.length_eq
    rw [List.length_append,fam.card] at len
    rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup good.unique] at room
    have price : W.price D.costs ≤ k := by omega
    apply D.pad W.root W.tail _ price
    intro x hx
    change x ∈ W.nodes
    rw [p.mem_iff,List.mem_append,fam.cover]
    simpa using hx

theorem Portions.full (h : Portions D univ) (hk : 2 ≤ k) (room : Fintype.card V ≤ 2*k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  obtain ⟨w,hw⟩ := h.word hk (by simp [SemiTransitive.Closed]) (by rwa [card_univ])
  exact ⟨w,hw.represent (by omega)⟩

private theorem isolates (D : SemiTransitive G) (hk : 2 ≤ k)
    (iso : ∀ x ∈ X, ∀ y, ¬G.Adj x y) : ∃ w, OnSet G X k w := by
  induction X using Finset.induction_on with
  | empty => exact ⟨[],by constructor <;> simp⟩
  | @insert x X nx ih =>
    obtain ⟨w,hw⟩ := ih fun y hy => iso y (mem_insert_of_mem hy)
    obtain ⟨p,hp⟩ := D.pad (S:={x}) (k:=k) x [] (by simp)
      (by simp [Costs.cost,D.costs.diag])
    have closed : SemiTransitive.Closed G {x} := by
      intro z hz y adj
      rw [mem_singleton.mp hz] at adj
      exact (iso x (mem_insert_self _ _) y adj).elim
    have sep : Disjoint ({x} : Finset V) X := by simpa using nx
    exact ⟨_,by simpa using hp.concat hw sep closed hk⟩

theorem no_neighbors (nil : neighbors G X = ∅)
    (part : Portions D (univ \ (X ∪ neighbors G X))) (hk : 2 ≤ k)
    (room : Fintype.card V ≤ 2*k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  rw [nil,union_empty] at part
  have iso : ∀ x ∈ X, ∀ y, ¬G.Adj x y := by
    intro x hx y adj
    have h : y ∈ neighbors G X := mem_neighbors.mpr ⟨x,hx,adj⟩
    rw [nil] at h
    exact notMem_empty _ h
  have closed : SemiTransitive.Closed G (univ \ X) := fun x _ y a =>
    mem_sdiff.mpr ⟨mem_univ _,fun hy => iso y hy x a.symm⟩
  obtain ⟨v,hv⟩ := part.word hk closed ((card_le_univ _).trans room)
  obtain ⟨u,hu⟩ := isolates D hk iso
  have sep : Disjoint X (univ \ X) := disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have all := hu.concat hv sep (fun x hx y a => (iso x hx y a).elim) hk
  rw [union_sdiff_of_subset (subset_univ _)] at all
  exact ⟨_,all.represent (by omega)⟩

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevCeiling -/
/-! Finish at even order after the four-letter reduction. With one
free letter, the outside has odd order and pays for its insertion. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X R : Finset V} {x : V} {k : ℕ}

omit [Fintype V] in
theorem Portions.extra (h : Portions D R) (odd : R.card % 2 = 1) (fresh : x ∉ R) :
    D.EvenCover (insert x R) := by
  cases h with
  | even e => have := e.even; omega
  | @odd T m S g dj e =>
    have big : 2 ≤ T.nodes.length := by have := g.positive; rw [g.size]; omega
    obtain ⟨W,len,mem,cost⟩ := insert_single D.costs T (Tour.price_pos _ T big g.unique) x
    rw [mem_union,not_or] at fresh
    have bal : D.Balanced (insert x T.nodes.toFinset) := by
      refine ⟨W.root,W.tail,m+1,?_,?_,?_,?_⟩
      · intro y
        change _ ↔ y ∈ W.nodes
        rw [mem_insert,List.mem_toFinset,mem]
      · rw [card_insert_of_notMem fresh.1,List.toFinset_card_of_nodup g.unique,g.size]
        omega
      · change W.nodes.length = _
        rw [len,g.size]
        omega
      change W.price D.costs ≤ _
      exact cost.trans (Nat.add_le_add_right g.cheap _)
    rw [← insert_union]
    exact .join (disjoint_insert_left.mpr ⟨fresh.2,dj⟩) (.balanced bal) e

theorem Terminal.pair_rest (h : Terminal D X) (one : X.card = (neighbors G X).card + 1) :
    ∃ x ∈ X, D.EvenCover ((X ∪ neighbors G X) \ {x}) := by
  obtain ⟨f,inj,edges⟩ := h.matching
  have forest := forest_of_matching h.strict inj edges
  have n := forest.size
  obtain ⟨r,eq⟩ := card_eq_one.mp (show (X \ univ.image f).card = 1 by omega)
  rw [eq] at forest
  obtain ⟨g,p⟩ := forest.routes D h.toStage.disjoint
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨vs,_,_,_,_,single,_,_,_,m,pairs⟩ := p x hx x hx
  refine ⟨x,hx,.matching D (mate:=m) ?_⟩
  simpa only [single rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq]
    using pairs

theorem Terminal.cover (h : Terminal D X) (small : X.card ≤ (neighbors G X).card + 1)
    (part : Portions D (univ \ (X ∪ neighbors G X))) (even : Fintype.card V = 2*k) :
    Portions D univ := by
  let A := X ∪ neighbors G X
  have size : A.card = X.card + (neighbors G X).card :=
    card_union_of_disjoint h.toStage.disjoint
  by_cases one : X.card = (neighbors G X).card + 1
  · obtain ⟨x,hx,rest⟩ := h.pair_rest one
    have ax : x ∈ A := mem_union_left _ hx
    have odd : (univ \ A).card % 2 = 1 := by
      have := card_le_univ A
      rw [card_sdiff_of_subset (subset_univ A),card_univ]
      omega
    have extra := part.extra odd (show x ∉ univ \ A from fun m => (mem_sdiff.mp m).2 ax)
    have eq : univ = A \ {x} ∪ insert x (univ \ A) := by
      ext z
      simp only [mem_univ,mem_sdiff,mem_singleton,mem_union,mem_insert]
      tauto
    rw [eq]
    refine .even (.join ?_ rest extra)
    refine disjoint_left.mpr fun z hz he => ?_
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp he with e|e
    · exact n (mem_singleton.mpr e)
    exact (mem_sdiff.mp e).2 m
  have paired : ∃ m, MatchingOn G A m := by
    cases h.outcome with
    | matched _ p => exact p
    | sources | odd | even | large => omega
  obtain ⟨_,m⟩ := paired
  have all := part.add (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
    (SemiTransitive.EvenCover.matching D m)
  rw [union_comm,union_sdiff_of_subset (subset_univ _)] at all
  exact all

theorem Terminal.even_word (h : Terminal D X) (part : Portions D (univ \ (X ∪ neighbors G X)))
    (even : Fintype.card V = 2*k) (large : 2 ≤ k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  by_cases small : X.card ≤ (neighbors G X).card + 1
  · exact (h.cover small part even).full large even.le
  by_cases pos : (neighbors G X).Nonempty
  · obtain ⟨ps,cuts⟩ := cuts_of_portions part
    apply cuts.word (h.stop.resolve_left small) h.toStage.disjoint pos large
    have card := card_le_univ (X ∪ neighbors G X)
    rw [card_union_of_disjoint h.toStage.disjoint] at card
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint h.toStage.disjoint]
    omega
  exact no_neighbors (not_nonempty_iff_eq_empty.mp pos) part large even.le

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevMarked -/
/-! Maintain a matching in the prescribed graph together with disjoint
good tours. Only the matching is restricted when the graph changes. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G H J : SimpleGraph V} {D : SemiTransitive G}
    {P Q R S : Finset V} {T U W : Tour V} {m n k : ℕ} {F : Costs V}

inductive Remainder (H : SimpleGraph V) (F : Costs V) : Finset V → Prop
  | matched {R : Finset V} (pairs : ∃ f, MatchingOn H R f) : Remainder H F R
  | add {T : Tour V} {m : ℕ} {R : Finset V} (good : Tour.Good F T m)
      (apart : Disjoint T.nodes.toFinset R) (rest : Remainder H F R) :
      Remainder H F (T.nodes.toFinset ∪ R)

theorem Remainder.of_covered (h : Covered H F R) : Remainder H F R := by
  obtain ⟨T,m,g,sub,matched⟩ := h
  have r := Remainder.add g (show Disjoint T.nodes.toFinset (R \ T.nodes.toFinset)
    from disjoint_left.mpr fun _ ht hr => (mem_sdiff.mp hr).2 ht) (.matched matched)
  rwa [union_sdiff_of_subset sub] at r

theorem Remainder.extend (h : Remainder H F P) (dj : Disjoint P Q)
    (pairs : ∃ f, MatchingOn H Q f) : Remainder H F (P ∪ Q) := by
  induction h with
  | matched p => exact .matched (MatchingOn.join dj p pairs)
  | add g sep _ ih =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .add g (disjoint_union_right.mpr ⟨sep,a⟩) (ih b)

theorem Remainder.join (h : Remainder H F P) (dj : Disjoint P Q)
    (other : Remainder H F Q) : Remainder H F (P ∪ Q) := by
  induction h with
  | matched pairs =>
    rw [union_comm]
    exact other.extend dj.symm pairs
  | add g sep _ ih =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .add g (disjoint_union_right.mpr ⟨sep,a⟩) (ih b)

theorem Remainder.restrict (h : Remainder H F R)
    (edges : ∀ x ∈ R, ∀ y ∈ R, H.Adj x y → J.Adj x y) : Remainder J F R := by
  induction h with
  | matched p =>
    obtain ⟨f,hf⟩ := p
    refine .matched ⟨f,fun x hx => ?_⟩
    obtain ⟨m,e,a⟩ := hf x hx
    exact ⟨m,e,edges x hx _ m a⟩
  | add g sep _ ih =>
    exact .add g sep (ih fun x hx y hy => edges x (mem_union_right _ hx) y (mem_union_right _ hy))

theorem Remainder.portions (h : Remainder H D.costs R) (sub : H ≤ G) : Portions D R := by
  induction h with
  | matched p =>
    obtain ⟨_,m⟩ := p
    exact .even (.matching D (matching_mono sub m))
  | @add T m R good dj _ ih =>
    have one : Portions D T.nodes.toFinset := by
      rw [← union_empty T.nodes.toFinset]
      exact .odd good (by simp) .empty
    exact one.join dj ih

theorem Remainder.cycles (D : SemiTransitive G) (H : SimpleGraph V) (ts : List (Tour V))
    (all : ∀ t ∈ ts, t.OddCycle G) (un : (ts.flatMap Tour.nodes).Nodup) :
    Remainder H D.costs (ts.flatMap Tour.nodes).toFinset := by
  induction ts with
  | nil =>
    rw [List.flatMap_nil,List.toFinset_nil]
    exact .matched ⟨id,by simp [MatchingOn]⟩
  | cons t ts ih =>
    obtain ⟨U,n,good,p⟩ := (all t List.mem_cons_self).orient D
    rw [List.flatMap_cons] at un ⊢
    obtain ⟨_,uniq,dj⟩ := List.nodup_append'.mp un
    have eq : t.nodes.toFinset = U.nodes.toFinset := by
      ext x
      rw [List.mem_toFinset,List.mem_toFinset,p.mem_iff]
    rw [List.toFinset_append,eq]
    refine .add good ?_ (ih (fun a h => all a (List.mem_cons_of_mem _ h)) uniq)
    exact disjoint_left.mpr fun x hx hy =>
      dj (p.mem_iff.mp (List.mem_toFinset.mp hx)) (List.mem_toFinset.mp hy)

private theorem close_one (g : Tour.Good F T m) (dj : Disjoint T.nodes.toFinset R)
    (p : ∃ f, MatchingOn H R f) : Covered H F (T.nodes.toFinset ∪ R) := by
  refine ⟨T,m,g,subset_union_left,?_⟩
  rwa [union_sdiff_cancel_left dj]

private theorem close_three (g : Tour.Good F T m) (a : Tour.Good F U n)
    (dj : Disjoint T.nodes.toFinset (U.nodes.toFinset ∪ R)) (sep : Disjoint U.nodes.toFinset R)
    (tail : Covered H F R) : Covered H F (T.nodes.toFinset ∪ (U.nodes.toFinset ∪ R)) := by
  obtain ⟨W,k,gW,sub,p⟩ := tail
  obtain ⟨tu,tr⟩ := disjoint_union_right.mp dj
  have first : (T.nodes ++ U.nodes).Nodup := List.nodup_append'.mpr
    ⟨g.unique,a.unique,fun x hx hy => disjoint_left.mp tu
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)⟩
  have apart := disjoint_union_left.mpr ⟨tr,sep⟩
  have all : (T.nodes ++ U.nodes ++ W.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨first,gW.unique,?_⟩
    intro x hx hy
    apply disjoint_left.mp apart _ (sub (List.mem_toFinset.mpr hy))
    rw [← List.toFinset_append,List.mem_toFinset]
    exact hx
  obtain ⟨Z,perm,gz⟩ := Tour.triple_good g a gW all
  have eq : Z.nodes.toFinset = T.nodes.toFinset ∪ U.nodes.toFinset ∪ W.nodes.toFinset := by
    ext x
    simp only [List.mem_toFinset,perm.mem_iff,List.mem_append,mem_union]
  rw [← union_assoc]
  refine ⟨Z,_,gz,?_,?_⟩
  · rw [eq]
    exact union_subset_union Subset.rfl sub
  have rest : (T.nodes.toFinset ∪ U.nodes.toFinset ∪ R) \ Z.nodes.toFinset = R \ W.nodes.toFinset := by
    rw [eq]
    ext x
    have z : x ∈ T.nodes.toFinset ∪ U.nodes.toFinset → x ∉ R := fun h => disjoint_left.mp apart h
    simp only [mem_sdiff,mem_union] at z ⊢
    tauto
  rwa [rest]

theorem Remainder.reduce (h : Remainder H F R) :
    Covered H F R ∨ (∃ f, MatchingOn H R f) ∨
      ∃ (T : Tour V) (m : ℕ) (P : Finset V), Tour.Good F T m ∧
        Disjoint T.nodes.toFinset P ∧ R = T.nodes.toFinset ∪ P ∧ Covered H F P := by
  induction h with
  | matched p => exact .inr (.inl p)
  | @add T m R g dj _ ih =>
    rcases ih with one|pairs|⟨U,n,P,a,sep,rfl,tail⟩
    · exact .inr (.inr ⟨T,m,R,g,dj,rfl,one⟩)
    · exact .inl (close_one g dj pairs)
    exact .inl (close_three g a dj sep tail)

theorem Remainder.odd (h : Remainder H F R) (odd : R.card % 2 = 1) : Covered H F R := by
  rcases h.reduce with one|⟨f,m⟩|⟨T,n,P,g,dj,rfl,U,k,a,sub,f,p⟩
  · exact one
  · obtain ⟨_,e⟩ := m.even
    omega
  obtain ⟨_,e⟩ := p.even
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup a.unique,a.size] at le
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup a.unique,a.size] at e
  rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup g.unique,g.size] at odd
  omega

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevSwitch -/
/-!
# Switching the endpoints of a tree label

Cut an edge whose label also meets the other tree. Either side of the
cut can be grafted onto that tree, using the same label. If both joins
and the original tree had potentials, normalizing them on neighbors
of the label would give potentials for the whole union.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {A B C E X S Y U : Finset V} {a b c r s t : V}

namespace Grown

private theorem cut (tree : Grown G {r} X S) (ht : t ∈ S) :
    ∃ u A B C E, Grown G {r} A B ∧ Grown G {u} C E ∧
      Disjoint A C ∧ Disjoint B E ∧ t ∉ B ∪ E ∧ X = A ∪ C ∧ S = insert t (B ∪ E) ∧
      (∃ a ∈ A, G.Adj a t) ∧ (∃ b ∈ C, G.Adj b t) := by
  induction tree with
  | roots => simp at ht
  | @branch X S x y l prev hx hy hl left right ih =>
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨y,X,S,{y},∅,prev,.roots,by simp [hy],by simp,by simpa,by simp,by simp,
        ⟨x,hx,left⟩,⟨y,mem_singleton_self _,right.symm⟩⟩
    obtain ⟨u,A,B,C,E,f,g,ac,be,nt,rfl,rfl,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := ih ht
    have fresh : y ∉ A ∧ y ∉ C := by simpa using hy
    have unused : l ≠ t ∧ l ∉ B ∧ l ∉ E := by simpa using hl
    rcases mem_union.mp hx with ax|cx
    · refine ⟨u,insert y A,insert l B,C,E,
        f.branch ax fresh.1 unused.2.1 left right,g,
        disjoint_insert_left.mpr ⟨fresh.2,ac⟩,disjoint_insert_left.mpr ⟨unused.2.2,be⟩,
        ?_,by rw [insert_union],?_,⟨a,mem_insert_of_mem ha,ea⟩,⟨b,hb,eb⟩⟩
      · rw [insert_union]
        exact fun h => (mem_insert.mp h).elim unused.1.symm nt
      rw [insert_union,insert_comm]
    refine ⟨u,A,B,insert y C,insert l E,f,
      g.branch cx fresh.2 unused.2.2 left right,
      disjoint_insert_right.mpr ⟨fresh.1,ac⟩,disjoint_insert_right.mpr ⟨unused.2.1,be⟩,
      ?_,?_,?_,⟨a,ha,ea⟩,⟨b,mem_insert_of_mem hb,eb⟩⟩
    · rw [← insert_union_comm,insert_union]
      exact fun h => (mem_insert.mp h).elim unused.1.symm nt
    · rw [← insert_union_comm,insert_union]
    rw [← insert_union_comm,insert_union,insert_comm]

private theorem graft (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ac : Disjoint A C) (be : Disjoint B E) (fresh : t ∉ B ∪ E)
    (ha : a ∈ A) (hc : c ∈ C) (left : G.Adj a t) (right : G.Adj c t) :
    Grown G {s} (A ∪ C) (insert t (B ∪ E)) := by
  induction first generalizing C E t a c with
  | roots =>
    rw [mem_singleton.mp ha] at left
    rw [singleton_union,empty_union]
    exact last.branch hc (disjoint_left.mp ac (mem_singleton_self _))
      (fun h => fresh (mem_union_right _ h)) right left.symm
  | @branch A B x y l _ hx hy hl e f ih =>
    obtain ⟨yc,ac'⟩ := disjoint_insert_left.mp ac
    obtain ⟨le,be'⟩ := disjoint_insert_left.mp be
    have nt : t ≠ l ∧ t ∉ B ∧ t ∉ E := by simpa using fresh
    rw [insert_union,insert_union,insert_comm]
    rcases mem_insert.mp ha with rfl|ha
    · have next := last.branch hc yc nt.2.2 right left.symm
      rw [← insert_union,insert_union_comm,← insert_union,insert_union_comm]
      exact ih next (disjoint_insert_right.mpr ⟨hy,ac'⟩)
        (disjoint_insert_right.mpr ⟨nt.2.1,be'⟩) (by simp [hl,nt.1.symm,le])
        hx (mem_insert_self _ _) e f.symm
    have joined := ih last ac' be' (by simp [nt]) ha hc left right
    exact joined.branch (mem_union_left _ hx) (by simp [hy,yc]) (by simp [nt.1.symm,hl,le]) e f

end Grown

namespace TwoTrees

private structure Anchored (D : SemiTransitive G) (t : V) (A : Finset V) (g : V → ℤ) : Prop where
  pot : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y
  fixed : ∀ x ∈ A, G.Adj x t → g x = D.costs.c t x

omit [DecidableEq V] in
private theorem anchored (pot : Admissible D.costs A) (ha : a ∈ A) (ea : G.Adj a t) :
    ∃ g, Anchored D t A g := by
  obtain ⟨f,hf⟩ := pot
  refine ⟨fun x => f x - f a + D.costs.c t a,?_,?_⟩
  · intro x hx y hy ne
    have := hf _ hx _ hy ne
    omega
  intro x hx ex
  by_cases ne : x = a
  · subst x
    omega
  have := (D.pair_iff x t ex.ne).mpr ex
  have := (D.pair_iff a t ea.ne).mpr ea
  have := D.costs.tri x t a
  have := D.costs.tri a t x
  have := hf x hx a ha ne
  have := hf a ha x hx (Ne.symm ne)
  omega

omit [DecidableEq V] in
private theorem Anchored.agree {f g : V → ℤ} (hf : Anchored D t A f)
    (hg : Anchored D t C g) (ha : a ∈ A) (hc : a ∈ C) (edge : G.Adj a t)
    (x : V) (hx : x ∈ A) (hy : x ∈ C) : f x = g x := by
  have := hf.fixed _ ha edge
  have := hg.fixed _ hc edge
  by_cases ne : x = a
  · subst x
    omega
  have := hf.pot _ hx _ ha ne
  have := hg.pot _ hy _ hc ne
  omega

private theorem combine (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (ea : G.Adj a t) (eb : G.Adj b t) (ec : G.Adj c t)
    (ab : Admissible D.costs (A ∪ B))
    (ac : Admissible D.costs (A ∪ C))
    (bc : Admissible D.costs (B ∪ C)) :
    Admissible D.costs (A ∪ B ∪ C) := by
  obtain ⟨f,hf⟩ := anchored ab (mem_union_left _ ha) ea
  obtain ⟨g,hg⟩ := anchored ac (mem_union_left _ ha) ea
  obtain ⟨h,hh⟩ := anchored bc (mem_union_left _ hb) eb
  let m (v : V) := if v ∈ A ∪ B then f v else g v
  have onAB (v) (hv : v ∈ A ∪ B) : m v = f v := if_pos hv
  have onAC (v) (hv : v ∈ A ∪ C) : m v = g v := by
    by_cases h : v ∈ A ∪ B
    · rw [onAB _ h]
      exact hf.agree hg (mem_union_left _ ha) (mem_union_left _ ha) ea v h hv
    exact if_neg h
  have onBC (v) (hv : v ∈ B ∪ C) : m v = h v := by
    by_cases he : v ∈ A ∪ B
    · rw [onAB _ he]
      exact hf.agree hh (mem_union_right _ hb) (mem_union_left _ hb) eb v he hv
    have sub : v ∈ A ∪ C := mem_union_right _ ((mem_union.mp hv).resolve_left
      (fun h => he (mem_union_right _ h)))
    rw [onAC _ sub]
    exact hg.agree hh (mem_union_right _ hc) (mem_union_right _ hc) ec v sub hv
  refine ⟨m,?_⟩
  intro x hx y hy ne
  have both : (x ∈ A ∪ B ∧ y ∈ A ∪ B) ∨ (x ∈ A ∪ C ∧ y ∈ A ∪ C) ∨
      (x ∈ B ∪ C ∧ y ∈ B ∪ C) := by
    simp only [mem_union] at hx hy ⊢
    tauto
  rcases both with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [onAB x h₁,onAB y h₂]
    exact hf.pot _ h₁ _ h₂ ne
  · rw [onAC x h₁,onAC y h₂]
    exact hg.pot _ h₁ _ h₂ ne
  rw [onBC x h₁,onBC y h₂]
  exact hh.pot _ h₁ _ h₂ ne


/-- One piece already has a good odd tour and a matching. The other
tree can be matched away from any one of its letters. -/
def Ready (D : SemiTransitive G) (X S : Finset V) : Prop :=
  ∃ r A B C E, Disjoint A C ∧ Disjoint B E ∧ X = A ∪ C ∧ S = B ∪ E ∧
    Covered (crossing G X) D.costs (A ∪ B) ∧ Grown G {r} C E

private theorem choose_left {J K : Finset V} {u : V}
    (first : Grown G {r} A B) (spare : Grown G {u} J K) (last : Grown G {s} C E)
    (apart : Disjoint (A ∪ J ∪ C) (insert t (B ∪ K) ∪ E))
    (ind : ∀ x ∈ A ∪ J ∪ C, ∀ y ∈ A ∪ J ∪ C, ¬G.Adj x y)
    (aj : Disjoint A J) (bk : Disjoint B K) (nt : t ∉ B ∪ K)
    (ac : Disjoint (A ∪ J) C) (be : Disjoint (insert t (B ∪ K)) E)
    (ha : a ∈ A) (hc : c ∈ C) (ea : G.Adj a t) (ec : G.Adj c t)
    (fail : ¬Admissible D.costs (A ∪ C)) :
    Ready D (A ∪ J ∪ C) (insert t (B ∪ K) ∪ E) := by
  obtain ⟨te,be'⟩ := disjoint_insert_left.mp be
  have tree := first.graft last (ac.mono_left subset_union_left)
    (be'.mono_left subset_union_left) (fun h => (mem_union.mp h).elim
      (fun hb => nt (mem_union_left _ hb)) te) ha hc ea ec
  have eq : A ∪ J ∪ C = A ∪ C ∪ J := by
    ext x
    simp only [mem_union]
    tauto
  have lab : insert t (B ∪ K) ∪ E = insert t (B ∪ E) ∪ K := by
    ext x
    simp only [mem_union,mem_insert]
    tauto
  rw [eq,lab] at apart
  rw [eq] at ind
  refine ⟨u,A ∪ C,insert t (B ∪ E),J,K,?_,?_,eq,lab,?_,spare⟩
  · exact disjoint_union_left.mpr ⟨aj,(ac.mono_left subset_union_right).symm⟩
  · exact disjoint_insert_left.mpr ⟨fun h => nt (mem_union_right _ h),
      disjoint_union_left.mpr ⟨bk,(be'.mono_left subset_union_right).symm⟩⟩
  rw [eq]
  exact (tree.cross_outcomes D (apart.mono subset_union_left subset_union_left)
    subset_union_left ind).resolve_right fail

/-- A label of the first tree meeting the second gives one good tour
with a matching in one component, possibly after switching a branch. -/
theorem switch (D : SemiTransitive G)
    (first : Grown G {r} X S) (last : Grown G {s} C E)
    (apart : Disjoint (X ∪ C) (S ∪ E))
    (ind : ∀ x ∈ X ∪ C, ∀ y ∈ X ∪ C, ¬G.Adj x y)
    (ac : Disjoint X C) (be : Disjoint S E)
    (fail : ¬Admissible D.costs (X ∪ C))
    (ht : t ∈ S) (hc : c ∈ C) (ec : G.Adj c t) :
    Ready D (X ∪ C) (S ∪ E) := by
  rcases first.cross_outcomes D (apart.mono subset_union_left subset_union_left)
      subset_union_left ind with good|pot
  · exact ⟨s,X,S,C,E,ac,be,rfl,rfl,good,last⟩
  obtain ⟨u,A,B,J,K,f,g,aj,bk,nt,rfl,rfl,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := first.cut ht
  by_cases h : Admissible D.costs (A ∪ C)
  · have bad : ¬Admissible D.costs (J ∪ C) := fun q =>
      fail (combine ha hb hc ea eb ec pot h q)
    rw [union_comm A J] at apart ind ac ⊢
    rw [union_comm B K] at apart be nt ⊢
    exact choose_left g f last apart ind aj.symm bk.symm nt ac be hb hc eb ec bad
  exact choose_left f g last apart ind aj bk nt ac be ha hc ea ec h

end TwoTrees
end
end OMA.S_wp_representation_c2.Surplus

/- KitaevRegrow -/
/-!
# Growth through matched labels in reverse removal order

Mark the independent letters in the current suffix. A matching may pair two exterior
vertices, but the mate of every neighbor of a marked letter is marked.
This rule persists as the current tree absorbs available matched pairs.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V}
    {X Y A B K R P Q : Finset V} {D : SemiTransitive G}

/-- Restrict the allowed matching edges. Edges outside the independent
set and its neighborhood remain available. -/
def available (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (∀ a ∈ X, G.Adj a x → y ∈ X) ∧ (∀ a ∈ X, G.Adj a y → x ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem available_le : available G X ≤ G := fun _ _ h => h.1

theorem crossing_available (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) :
    crossing G A ≤ available G X := by
  intro x y h
  refine ⟨h.1,?_,?_⟩
  · exact fun a ha e => ax (h.2.resolve_left fun hx => ind a ha x (ax hx) e)
  exact fun a ha e => ax (h.2.resolve_right fun hy => ind a ha y (ax hy) e)

/-- Work in a region containing the complete neighborhood of each
marked letter that is still in the region. -/
structure Region (G H : SimpleGraph V) (X Y : Finset V) : Prop where
  independent : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  closed : ∀ x ∈ X, x ∈ Y → ∀ y, G.Adj x y → y ∈ Y
  safe : H ≤ available G X
  cross : crossing G X ≤ H

variable [DecidableEq V]

theorem Grown.label (tree : Grown G R A B) {t : V} (ht : t ∈ B) :
    ∃ a ∈ A, G.Adj a t := by
  induction tree with
  | roots => simp at ht
  | branch _ ha _ _ edge _ ih =>
    rcases mem_insert.mp ht with rfl|h
    · exact ⟨_,mem_insert_of_mem ha,edge⟩
    obtain ⟨x,hx,e⟩ := ih h
    exact ⟨x,mem_insert_of_mem hx,e⟩

theorem Grown.apart (tree : Grown G R A B)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) : Disjoint X B := by
  refine disjoint_left.mpr fun t hx ht => ?_
  obtain ⟨a,ha,e⟩ := tree.label ht
  exact ind a (ax ha) t hx e

/-- Vertices in K are reserved for the existing tours. The forest and
the matching occupy the rest of the current region. -/
structure Active (G H : SimpleGraph V) (X Y K R A B : Finset V) : Prop where
  tree : Grown G R A B
  marked : A ⊆ X
  inside : A ∪ B ⊆ Y
  free : Disjoint K (A ∪ B)
  paired : ∃ f, MatchingOn H (Y \ (K ∪ (A ∪ B))) f

namespace Active

private theorem extend {a t : V} (h : Active G H X Y K R A B) (zone : Region G H X Y)
    (ha : a ∈ A) (edge : G.Adj a t) (outside : t ∉ K ∪ B) :
    ∃ b, b ∉ A ∧ Active G H X Y K R (insert b A) (insert t B) := by
  obtain ⟨m,matching⟩ := h.paired
  have marked := h.marked ha
  have ty := zone.closed a marked (h.inside (mem_union_left _ ha)) t edge
  have nx : t ∉ X := fun ht => zone.independent a marked t ht edge
  have nb : t ∉ B := fun ht => outside (mem_union_right _ ht)
  have nk : t ∉ K := fun ht => outside (mem_union_left _ ht)
  have ht : t ∈ Y \ (K ∪ (A ∪ B)) := by
    have na : t ∉ A := fun ht => nx (h.marked ht)
    simp [na,nb,nk,ty]
  obtain ⟨hb,_,e⟩ := matching t ht
  obtain ⟨by',free⟩ := mem_sdiff.mp hb
  have na : m t ∉ A := fun h => free (mem_union_right _ (mem_union_left _ h))
  have bx : m t ∈ X := (zone.safe e).2.1 a marked edge
  have eq : insert (m t) A ∪ insert t B = insert t (insert (m t) (A ∪ B)) := by
    ext v
    simp only [mem_union,mem_insert]
    tauto
  refine ⟨m t,na,h.tree.branch ha na nb edge (zone.safe e).1,insert_subset bx h.marked,?_,?_,m,?_⟩
  · rw [eq]
    exact insert_subset ty (insert_subset by' h.inside)
  · rw [eq]
    exact disjoint_insert_right.mpr ⟨nk,disjoint_insert_right.mpr
      ⟨fun h => free (mem_union_left _ h),h.free⟩⟩
  have rem : Y \ (K ∪ (insert (m t) A ∪ insert t B)) =
      (Y \ (K ∪ (A ∪ B))) \ {t,m t} := by
    rw [eq]
    ext v
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]
    tauto
  rw [rem]
  exact OpenList.remove_pair matching ht

/-- Continue the forest through matched labels until every neighbor
is a label of the extended forest or belongs to a specified tour. -/
theorem regrow (h : Active G H X Y K R A B) (zone : Region G H X Y) :
    ∃ P Q, A ⊆ P ∧ B ⊆ Q ∧ Active G H X Y K R P Q ∧
      ∀ a ∈ P, ∀ t, G.Adj a t → t ∈ K ∪ Q := by
  let ok (P : Finset V) := A ⊆ P ∧ ∃ Q, B ⊆ Q ∧ Active G H X Y K R P Q
  let sets := Y.powerset.filter ok
  have mem {P} (hp : ok P) : P ∈ sets := by
    obtain ⟨Q,_,active⟩ := hp.2
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_union_left.trans active.inside),hp⟩
  obtain ⟨P,hp,largest⟩ := sets.exists_max_image card
    ⟨A,mem ⟨Subset.rfl,B,Subset.rfl,h⟩⟩
  obtain ⟨ap,Q,bq,active⟩ := (mem_filter.mp hp).2
  refine ⟨P,Q,ap,bq,active,?_⟩
  intro a ha t edge
  by_contra outside
  obtain ⟨b,fresh,more⟩ := active.extend zone ha edge outside
  have le := largest (insert b P)
    (mem ⟨ap.trans (subset_insert _ _),_,bq.trans (subset_insert _ _),more⟩)
  rw [card_insert_of_notMem fresh] at le
  omega

end Active
end
end OMA.S_wp_representation_c2.Surplus

/- KitaevRestoreFour -/
/-!
# Restoring the four exposed letters

Use the first step on a directed path between the first two comparable
letters. If its endpoint is on the current tour, insert all four letters
immediately before it. Otherwise break its matching edge and leave the
other endpoint as the root of one more tree.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {D : SemiTransitive G}
    {X Y K : Finset V} {a b c d s : V}

private theorem before (F : Costs V) (u z : V) (vs : List V) (hs : s ∈ vs ++ [z])
    (free : F.c b s = 0) (price : F.c c b + F.c d c + F.c a d + F.c s a = 2) :
    ∃ ys, ys.Perm (vs ++ [a,b,c,d]) ∧ F.cost u z ys ≤ F.cost u z vs + 2 := by
  induction vs generalizing u with
  | nil =>
    have eq := List.mem_singleton.mp hs
    subst z
    refine ⟨[b,c,d,a],List.perm_append_comm (l₁ := [b,c,d]) (l₂ := [a]),?_⟩
    have := F.tri b s u
    simp only [Costs.cost]
    omega
  | cons v vs ih =>
    rw [List.cons_append] at hs
    rcases List.mem_cons.mp hs with eq|tail
    · subst s
      refine ⟨b :: c :: d :: a :: v :: vs,?_,?_⟩
      · apply List.perm_iff_count.mpr
        intro x
        simp only [List.count_cons,List.count_nil,List.count_append]
        omega
      have := F.tri b v u
      simp only [Costs.cost]
      omega
    obtain ⟨ys,p,h⟩ := ih v tail
    exact ⟨v :: ys,p.cons _,by simp only [Costs.cost]; omega⟩

variable [DecidableEq V]

/-- A pair of good tours, one tree and a matching of all other
available vertices. -/
def Double (D : SemiTransitive G) (H : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ (T U : Tour V) (p q : ℕ) (r : V) (A B : Finset V),
    Tour.Good D.costs T p ∧ Tour.Good D.costs U q ∧
    Disjoint T.nodes.toFinset U.nodes.toFinset ∧
    T.nodes.toFinset ∪ U.nodes.toFinset ⊆ Y ∧
    Active G H X Y (T.nodes.toFinset ∪ U.nodes.toFinset) {r} A B

theorem TwoTwo.restore (h : TwoTwo D a b c d)
    (key : [a,b,c,d].toFinset = K) (marked : K ⊆ X) (inside : K ⊆ Y)
    (zone : Region G H X Y) (done : Covered H D.costs (Y \ K)) :
    Covered H D.costs Y ∨ Double D H X Y := by
  obtain ⟨T,k,good,sub,m,paired⟩ := done
  have ak : a ∈ K := by rw [← key]; simp
  have ax := marked ak
  have ne : a ≠ b := fun e => (List.nodup_cons.mp h.unique).1 (by simp [e])
  obtain ⟨s,arc,reach⟩ := h.first.cases_head.resolve_left ne
  have edge := D.adj.mpr (.inl arc)
  have sy := zone.closed a ax (inside ak) s edge
  have sx : s ∉ X := fun hs => zone.independent a ax s hs edge
  have sk : s ∉ K := fun hs => sx (marked hs)
  have ty : T.nodes.toFinset ⊆ Y := sub.trans sdiff_subset
  have tk : Disjoint T.nodes.toFinset K :=
    disjoint_left.mpr fun _ ht => (mem_sdiff.mp (sub ht)).2
  have sa : D.costs.c s a = 0 := if_pos (Relation.ReflTransGen.single arc)
  have bs : D.costs.c b s = 0 := if_pos reach
  have ba : D.costs.c b a = 0 := if_pos h.first
  have price := h.cost
  by_cases st : s ∈ T.nodes.toFinset
  · have hit : s ∈ T.tail ++ [T.root] :=
      List.perm_append_comm.mem_iff.mpr (List.mem_toFinset.mp st)
    obtain ⟨ys,perm,bound⟩ := before (a := a) (c := c) (d := d)
      D.costs T.root T.root T.tail hit bs (by omega)
    let W : Tour V := ⟨T.root,ys⟩
    have pw : W.nodes.Perm (T.nodes ++ [a,b,c,d]) := perm.cons _
    have unique : W.nodes.Nodup := by
      refine pw.nodup_iff.mpr (List.nodup_append'.mpr ⟨good.unique,h.unique,?_⟩)
      intro v hv hv'
      exact disjoint_left.mp tk (List.mem_toFinset.mpr hv) (key ▸ List.mem_toFinset.mpr hv')
    have eq : W.nodes.toFinset = T.nodes.toFinset ∪ K := by
      rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,key]
    have cost : W.price D.costs ≤ k + 2 := bound.trans (Nat.add_le_add_right good.cheap 2)
    refine .inl ⟨W,k+2,⟨unique,?_,by omega,cost⟩,by rw [eq]; exact union_subset ty inside,m,?_⟩
    · rw [pw.length_eq,List.length_append,good.size]
      simp only [List.length_cons,List.length_nil]
      omega
    have rest : Y \ W.nodes.toFinset = (Y \ K) \ T.nodes.toFinset := by
      rw [eq]
      ext z
      simp only [mem_sdiff,mem_union]
      tauto
    rw [rest]
    exact paired
  have hs := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sy,sk⟩,st⟩
  obtain ⟨hm,_,e⟩ := paired s hs
  have mx : m s ∈ X := (zone.safe e).2.1 a ax edge
  obtain ⟨hm',mt⟩ := mem_sdiff.mp hm
  obtain ⟨my,mk⟩ := mem_sdiff.mp hm'
  let U : Tour V := ⟨a,[s,b,c,d]⟩
  have eq : U.nodes.toFinset = insert s K := by
    rw [← key]
    ext x
    simp only [List.mem_toFinset,mem_insert,U,Tour.nodes,List.mem_cons,List.not_mem_nil]
    tauto
  have unique : U.nodes.Nodup := by
    have hn := h.unique
    rw [← key] at sk
    simp [U,Tour.nodes] at sk hn ⊢
    grind
  have cheap : U.price D.costs ≤ 2 := by
    simp only [U,Tour.price,Costs.cost]
    omega
  refine .inr ⟨T,U,k,2,m s,{m s},∅,good,⟨unique,rfl,by omega,cheap⟩,?_,?_,
    .roots,singleton_subset_iff.mpr mx,?_,?_,m,?_⟩
  · rw [eq]
    exact disjoint_insert_right.mpr ⟨st,tk⟩
  · rw [eq]
    exact union_subset ty (insert_subset sy inside)
  · rw [union_empty]
    exact singleton_subset_iff.mpr my
  · rw [union_empty,eq]
    simp [mt,mk,e.ne.symm]
  have rest : Y \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ ({m s} ∪ ∅)) =
      ((Y \ K) \ T.nodes.toFinset) \ {s,m s} := by
    rw [union_empty,eq]
    ext z
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    tauto
  rw [rest]
  exact OpenList.remove_pair paired hs

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevContact -/
/-!
# Contacts of two good odd tours with one tree

Each failed cut gives a lower bound for the cost of a connection.
Consecutive costs on a tour then sum to at most one. The one pair
summing to zero accounts for every neighbor of the tree, and two
such contacts on different tours would allow a free exchange.
-/

namespace OMA.S_wp_representation_c2.Surplus.Contact
open Finset Obstruction
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype I] [Fintype J] {F : Costs V} {p q : ℕ}
    {C : Frame F I p} {E : Frame F J q} {w : V → ℕ} {i : I} {j : J}

def step (C : Frame F I p) (i : I) := F.c (C.u (C.next i)) (C.u i)

/-- No affordable insertion into either tour, no exchange through a
tree path in either direction, and no free exchange of two steps. -/
structure Refusal (C : Frame F I p) (E : Frame F J q) (w : V → ℕ) : Prop where
  positive : 0 < p
  positive' : 0 < q
  cap : ∀ v, w v ≤ 2
  high : ∀ i, step C i < w (C.u i)
  high' : ∀ j, step E j < w (E.u j)
  first : ∀ i j, step C i + step E j + 2 ≤ w (C.u i) + F.c (C.u (C.next i)) (E.u j)
  last : ∀ i j, step C i + step E j + 2 ≤ w (E.u j) + F.c (E.u (E.next j)) (C.u i)
  exchange : ∀ i j, step C i + step E j <
    F.c (C.u (C.next i)) (E.u j) + F.c (E.u (E.next j)) (C.u i)

namespace Refusal

theorem flip (h : Refusal C E w) : Refusal E C w := by
  refine ⟨h.positive',h.positive,h.cap,h.high',h.high,?_,?_,?_⟩
  · intro j i
    have := h.last i j
    omega
  · intro j i
    have := h.first i j
    omega
  intro j i
  have := h.exchange i j
  omega

private theorem small (h : Refusal C E w) (i) : step C i ≤ 1 := by
  have := h.high i
  have := h.cap (C.u i)
  omega

private theorem one (h : Refusal C E w) : ∃ i, step C i = 1 := by
  by_contra! bad
  have zero (i) (_ : i ∈ univ) : step C i = 0 := by
    have := h.small i
    have := bad i
    omega
  exact h.positive.ne' (C.price.symm.trans (sum_eq_zero zero))

private theorem reverse_zero {a b : V} (large : 2 ≤ F.c a b) : F.c b a = 0 := by
  by_cases e : a = b
  · rw [e,F.diag]
  have := F.pair a b e
  omega

private theorem zero (h : Refusal C E w)
    (low : w (C.u i) ≤ step C i + 1) (unit : step E j = 1) :
    F.c (E.u j) (C.u (C.next i)) = 0 := by
  apply reverse_zero
  have := h.first i j
  omega

private theorem next_zero (h : Refusal C E w)
    (low : w (C.u i) ≤ step C i + 1) : step C (C.next i) = 0 := by
  obtain ⟨j,hj⟩ := h.flip.one
  by_contra nonzero
  have unit : step C (C.next i) = 1 := by have := h.small (C.next i); omega
  have direct := h.flip.zero (i := j) (by have := h.cap (E.u j); omega) unit
  have high := h.first i j
  have bound := F.tri (C.u (C.next i)) (E.u (E.next j)) (E.u j)
  rw [hj] at high
  unfold step at hj
  omega

private theorem small_sum (h : Refusal C E w) (i) :
    step C i + step C (C.next i) ≤ 1 := by
  by_cases unit : step C i = 1
  · have := h.next_zero (i := i) (by have := h.cap (C.u i); omega)
    omega
  have := h.small i
  have := h.small (C.next i)
  omega

private theorem gap (h : Refusal C E w) :
    ∃! i, step C i + step C (C.next i) = 0 := by
  let f (i) := step C i + step C (C.next i)
  have price : (∑ i, step C i) = p := C.price
  have count : (∑ i, f i) = p+p := by
    unfold f
    rw [sum_add_distrib,Equiv.sum_comp C.next (step C),price]
  have eq : (∑ i, if f i = 0 then (1:ℕ) else 0) + (∑ i, f i) = Fintype.card I := by
    rw [← sum_add_distrib]
    have each (i) : (if f i = 0 then (1:ℕ) else 0) + f i = 1 := by
      have le : f i ≤ 1 := h.small_sum i
      split <;> omega
    simp [each]
  rw [sum_boole,C.order] at eq
  simp only [Nat.cast_id] at eq
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (univ.filter fun i => f i = 0).card = 1 by omega)
  have he (j) : f j = 0 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun i => f i = 0) ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i,(he i).mpr rfl,fun j hj => (he j).mp hj⟩

private theorem contact_gap (h : Refusal C E w) (hi : w (C.u i) ≤ 1) :
    step C i + step C (C.next i) = 0 := by
  have := h.high i
  have := h.next_zero (i := i) (by omega)
  omega

theorem same (h : Refusal C E w) {l : I} (hi : w (C.u i) ≤ 1) (hl : w (C.u l) ≤ 1) :
    i = l := h.gap.unique (h.contact_gap hi) (h.contact_gap hl)

private theorem after_gap (h : Refusal C E w) (hi : w (C.u i) ≤ 1) :
    step C (C.next (C.next i)) = 1 := by
  have gap := h.contact_gap hi
  have := h.small (C.next (C.next i))
  by_contra bad
  exact C.moves i (h.gap.unique (by omega) gap)

theorem apart (h : Refusal C E w) (hi : w (C.u i) ≤ 1) (hj : w (E.u j) ≤ 1) : False := by
  have := h.zero (i := i) (by omega) (h.flip.after_gap hj)
  have := h.flip.zero (i := j) (by omega) (h.after_gap hi)
  have := h.exchange (C.next i) (E.next j)
  omega

end Refusal
end
end OMA.S_wp_representation_c2.Surplus.Contact

/- KitaevSplice -/
/-!
# Two odd tours and one labeled tree

Change the origin of the ambient costs to make a connection through a
tree path affordable from every vertex. Test a single cut, a direct
exchange and an exchange through such a path. A failure leaves at most
one vertex on the two tours with a neighbor in the tree.
-/

namespace OMA.S_wp_representation_c2.Surplus.Contact
open Finset Exposure Obstruction
open scoped Classical
noncomputable section

variable {V I J : Type} {F : Costs V} {H G : SimpleGraph V} {D : SemiTransitive G}
  {P A B X : Finset V} {T U W : Tour V} {p q : ℕ} {w : V → ℕ} {r : V}

private theorem append_cost (F : Costs V) (u z v : V) (xs ys : List V) :
    F.cost u z (xs ++ v :: ys) = F.cost u v xs + F.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- For every pair of exterior endpoints, a connecting path of 2k+1
vertices costs at most k plus the entrance charge. -/
private def Paths (H : SimpleGraph V) (F : Costs V) (P : Finset V) (w : V → ℕ) :=
  ∀ u v, ∃ (a : V) (xs : List V) (k : ℕ), (a :: xs).Nodup ∧
    (a :: xs).toFinset ⊆ P ∧ xs.length = 2*k ∧ F.c a u + F.cost a v xs ≤ k + w u ∧
      ∃ f, MatchingOn H (P \ (a :: xs).toFinset) f

private structure Trial (H : SimpleGraph V) (F : Costs V) (P : Finset V) (w : V → ℕ)
    (T U : Tour V) (p q : ℕ) : Prop where
  good : Tour.Good F T p
  other : Tour.Good F U q
  disjoint : Disjoint T.nodes.toFinset U.nodes.toFinset
  outside : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) P
  single : ∃ a ∈ P, ∃ f, MatchingOn H (P \ {a}) f
  paths : Paths H F P w
  cap : ∀ v, w v ≤ 2
  bad : ¬Covered H F ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ P)

namespace Trial

variable (h : Trial H F P w T U p q)

private theorem flip (h : Trial H F P w T U p q) : Trial H F P w U T q p := by
  refine ⟨h.other,h.good,h.disjoint.symm,?_,h.single,h.paths,h.cap,?_⟩
  · rw [union_comm]; exact h.outside
  rw [union_comm U.nodes.toFinset]
  exact h.bad

include h

private theorem large : 2 ≤ T.nodes.length := by
  have := h.good.size
  have := h.good.positive
  omega

private theorem cardinal :
    (T.nodes.toFinset ∪ U.nodes.toFinset).card = 2*(p+q+1) := by
  rw [card_union_of_disjoint h.disjoint,List.toFinset_card_of_nodup h.good.unique,
    List.toFinset_card_of_nodup h.other.unique,h.good.size,h.other.size]
  omega

private theorem finish {R : Finset V} {k : ℕ}
    (sub : R ⊆ P) (len : R.card = 2*k+1) (rest : ∃ f, MatchingOn H (P \ R) f)
    (eq : W.nodes.toFinset = (T.nodes.toFinset ∪ U.nodes.toFinset) ∪ R)
    (size : W.nodes.length = 2*(p+q+k+1)+1) (price : W.price F ≤ p+q+k+1) : False := by
  have unique : W.nodes.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (W.nodes : Multiset V))).mp
    change W.nodes.toFinset.card = W.nodes.length
    rw [eq,card_union_of_disjoint (h.outside.mono_right sub),h.cardinal,len,size]
    omega
  apply h.bad
  refine ⟨W,p+q+k+1,⟨unique,size,by omega,price⟩,?_,?_⟩
  · rw [eq]; exact union_subset_union Subset.rfl sub
  rw [eq]
  exact TwoTrees.glue h.outside Subset.rfl sub
    (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) rest

private theorem extra (perm : W.nodes.Perm (T.nodes ++ U.nodes)) (price : W.price F ≤ p+q) :
    False := by
  obtain ⟨a,ha,rest⟩ := h.single
  have unique : W.nodes.Nodup := by
    apply perm.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨h.good.unique,h.other.unique,?_⟩
    intro x hx hy
    exact disjoint_left.mp h.disjoint (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have len := perm.length_eq
  rw [List.length_append,h.good.size,h.other.size] at len
  obtain ⟨L,size,mem,cheap⟩ := insert_single F W (Tour.price_pos _ W (by omega) unique) a
  refine h.finish (W := L) (k := 0) (singleton_subset_iff.mpr ha) (card_singleton a) rest
    ?_ (by omega) (by omega)
  ext x
  rw [List.mem_toFinset,mem,perm.mem_iff,List.mem_append,mem_union,mem_union,
    List.mem_toFinset,List.mem_toFinset,mem_singleton,or_comm]

private theorem full : T.price F = p := by
  have := h.good.cheap
  by_contra bad
  obtain ⟨W,perm,price⟩ := Tour.pair_rule F T U h.large h.flip.large h.other.unique
  have := h.other.cheap
  exact h.extra perm (by omega)

variable [Fintype I] [Fintype J] {C : Frame F I p} {E : Frame F J q}

private theorem high (ct : Indexed T C) (i : I) : step C i < w (C.u i) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨a,xs,k,hn,sub,len,cheap,rest⟩ := h.paths u v
  let L : Tour V := ⟨u,a :: (xs ++ v :: vs)⟩
  have pl : L.nodes.Perm (T.nodes ++ (a :: xs)) :=
    ((List.perm_append_comm (l₁ := a :: xs) (l₂ := v :: vs)).cons u).trans
      (perm.append (List.Perm.refl _))
  have lenL := pl.length_eq
  rw [List.length_append,h.good.size,List.length_cons,len] at lenL
  have bound : L.price F ≤ p + k := by
    change F.c a u + F.cost a u (xs ++ v :: vs) ≤ p+k
    rw [append_cost]
    change F.c v u + F.cost v u vs = p at price
    change w u ≤ F.c v u at low
    omega
  obtain ⟨W,pw,b⟩ := Tour.pair_rule F L U (by omega) h.flip.large h.other.unique
  have := h.other.cheap
  refine h.finish (W := W) (k := k) sub ?_ rest ?_ ?_ (by omega)
  · rw [List.toFinset_card_of_nodup hn,List.length_cons,len]
  · rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,
      List.toFinset_eq_of_perm _ _ pl,List.toFinset_append]
    exact union_right_comm _ _ _
  rw [pw.length_eq,List.length_append,h.other.size]
  omega

private theorem exchange (ct : Indexed T C) (eu : Indexed U E) (i : I) (j : J) :
    step C i + step E j <
      F.c (C.u (C.next i)) (E.u j) + F.c (E.u (E.next j)) (C.u i) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  let a := E.u j
  let b := E.u (E.next j)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨ws,perm',price'⟩ := eu.cut j
  let W : Tour V := ⟨u,b :: (ws ++ a :: v :: vs)⟩
  apply h.extra (W := W)
  · refine List.Perm.trans ?_ (perm.append perm')
    apply List.perm_iff_count.mpr
    intro x
    simp only [W,Tour.nodes,u,v,a,b,List.count_append,List.count_cons]
    omega
  change F.c b u + F.cost b u (ws ++ a :: v :: vs) ≤ p+q
  rw [append_cost,Costs.cost]
  change F.c v u + F.cost v u vs = p at price
  change F.c b a + F.cost b a ws = q at price'
  change F.c v a + F.c b u ≤ F.c v u + F.c b a at low
  omega

private theorem first (ct : Indexed T C) (eu : Indexed U E) (i : I) (j : J) :
    step C i + step E j + 2 ≤ w (C.u i) + F.c (C.u (C.next i)) (E.u j) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  let a := E.u j
  let b := E.u (E.next j)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨ws,perm',price'⟩ := eu.cut j
  obtain ⟨x,xs,k,hn,sub,len,cheap,rest⟩ := h.paths u b
  let W : Tour V := ⟨u,x :: (xs ++ b :: (ws ++ a :: v :: vs))⟩
  have pw : W.nodes.Perm ((T.nodes ++ U.nodes) ++ (x :: xs)) := by
    refine List.Perm.trans ?_ ((perm.append perm').append (List.Perm.refl _))
    apply List.perm_iff_count.mpr
    intro z
    simp only [W,Tour.nodes,u,v,a,b,List.count_append,List.count_cons]
    omega
  refine h.finish (W := W) (k := k) sub ?_ rest ?_ ?_ ?_
  · rw [List.toFinset_card_of_nodup hn,List.length_cons,len]
  · rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,List.toFinset_append]
  · rw [pw.length_eq,List.length_append,List.length_append,h.good.size,h.other.size,
      List.length_cons,len]
    omega
  change F.c x u + F.cost x u (xs ++ b :: (ws ++ a :: v :: vs)) ≤ p+q+k+1
  rw [append_cost,append_cost,Costs.cost]
  change F.c v u + F.cost v u vs = p at price
  change F.c b a + F.cost b a ws = q at price'
  change w u + F.c v a < F.c v u + F.c b a + 2 at low
  omega

omit [Fintype I] [Fintype J] in
private theorem unique {x y : V} (hx : x ∈ T.nodes ∨ x ∈ U.nodes)
    (hy : y ∈ T.nodes ∨ y ∈ U.nodes) (lx : w x ≤ 1) (ly : w y ≤ 1) : x = y := by
  obtain ⟨I,inst,C,ct⟩ := indexed_tour h.good h.full
  obtain ⟨J,inst',E,eu⟩ := indexed_tour h.other h.flip.full
  have no : Refusal C E w := by
    refine ⟨h.good.positive,h.other.positive,h.cap,h.high ct,h.flip.high eu,
      h.first ct eu,?_,h.exchange ct eu⟩
    intro i j
    have := h.flip.first eu ct j i
    omega
  have locate (v) (hv : v ∈ T.nodes ∨ v ∈ U.nodes) :
      (∃ i, C.u i = v) ∨ (∃ j, E.u j = v) := by
    rcases hv with hv|hv
    · have hv' := List.mem_toFinset.mpr hv
      rw [← ct.vertices] at hv'
      obtain ⟨i,_,eq⟩ := mem_image.mp hv'
      exact .inl ⟨i,eq⟩
    have hv' := List.mem_toFinset.mpr hv
    rw [← eu.vertices] at hv'
    obtain ⟨j,_,eq⟩ := mem_image.mp hv'
    exact .inr ⟨j,eq⟩
  rcases locate x hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases locate y hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrArg C.u (no.same lx ly)
  · exact (no.apart lx ly).elim
  · exact (no.apart ly lx).elim
  exact congrArg E.u (no.flip.same lx ly)

end Trial

omit [DecidableEq V] in
private theorem shifted_walk (F E : Costs V) (h : V → ℤ)
    (cost : ∀ x y, (E.c x y : ℤ) = (F.c x y : ℤ) - h y + h x)
    (a v : V) (xs : List V) :
    (E.cost a v xs : ℤ) + h a = (F.cost a v xs : ℤ) + h v := by
  induction xs generalizing a with
  | nil =>
    simp only [Costs.cost,cost]
    omega
  | cons b xs ih =>
    have := cost b a
    have := ih b
    simp only [Costs.cost]
    omega

def charge (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  if ∃ a ∈ A, G.Adj v a then 1 else 2

private theorem normalize {g : V → ℤ} (D : SemiTransitive G)
    (paths : TwoTrees.Routes H D.costs A P g) (ne : A.Nonempty) :
    ∃ F : Costs V, (∀ T : Tour V, T.price F = T.price D.costs) ∧
      Paths H F P (charge G A) := by
  choose b hb high using fun v =>
    A.exists_max_image (fun a => g a - (D.costs.c v a : ℤ)) ne
  let h (v) := g (b v) - (D.costs.c v (b v) : ℤ)
  have lower (v a) (ha : a ∈ A) : g a - (D.costs.c v a : ℤ) ≤ h v := high v a ha
  have legal (x y) : 0 ≤ (D.costs.c x y : ℤ) - h y + h x := by
    have hy := lower x _ (hb y)
    have tr := D.costs.tri x y (b y)
    unfold h at hy ⊢
    omega
  obtain ⟨F,cost,_,tours⟩ := shift_matrix D.costs h legal
  refine ⟨F,tours,?_⟩
  intro u v
  have entrance : ∃ a ∈ A, D.costs.c a u + D.costs.c u a ≤ charge G A u := by
    unfold charge
    split
    · next hit =>
        obtain ⟨a,ha,e⟩ := hit
        exact ⟨a,ha,((D.pair_iff a u e.symm.ne).mpr e.symm).le⟩
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,?_⟩
    by_cases eq : a = u
    · simp [eq,D.costs.diag]
    have := D.costs.pair a u eq
    omega
  obtain ⟨a,ha,bound⟩ := entrance
  obtain ⟨xs,k,hn,sub,_,_,len,price,rest⟩ := paths a ha (b v) (hb v)
  refine ⟨a,xs,k,hn,sub,len,?_,rest⟩
  have := cost a u
  have := shifted_walk D.costs F h cost a v xs
  have := price v
  have := lower u a ha
  have eq : h v = g (b v) - (D.costs.c v (b v) : ℤ) := rfl
  omega

/-- Either a path of the tree and the two tours combine into a good
tour with a matching of the rest, or all contacts with the independent
letters are concentrated at one vertex of the two tours. -/
theorem two_tours (D : SemiTransitive G)
    (tree : Grown G {r} A B) (ab : Disjoint A B)
    (ax : A ⊆ X) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (disjoint : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (outside : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ B)) :
    Covered (crossing G X) D.costs ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B)) ∨
    ∀ x ∈ T.nodes ++ U.nodes, ∀ y ∈ T.nodes ++ U.nodes,
      (∃ a ∈ A, G.Adj x a) → (∃ a ∈ A, G.Adj y a) → x = y := by
  obtain ⟨g,paths⟩ := tree.cross_routes D ab ind (.inl ax)
  have hr := tree.roots_subset (mem_singleton_self r)
  obtain ⟨F,tours,gate⟩ := normalize (g := g) D paths ⟨r,hr⟩
  by_cases done : Covered (crossing G X) D.costs
      ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))
  · exact .inl done
  have trial : Trial (crossing G X) F (A ∪ B) (charge G A) T U p q := by
    refine ⟨⟨good.unique,good.size,good.positive,by rw [tours]; exact good.cheap⟩,
      ⟨other.unique,other.size,other.positive,by rw [tours]; exact other.cheap⟩,
      disjoint,outside,⟨r,mem_union_left _ hr,TwoTrees.singleton_rest (g := g) paths hr⟩,
      gate,?_,?_⟩
    · intro v
      unfold charge
      split <;> omega
    rintro ⟨W,k,hw,sub,rest⟩
    exact done ⟨W,k,⟨hw.unique,hw.size,hw.positive,by rw [← tours]; exact hw.cheap⟩,sub,rest⟩
  right
  intro x hx y hy hit hit'
  exact trial.unique (List.mem_append.mp hx) (List.mem_append.mp hy)
    (by rw [charge,if_pos hit]) (by rw [charge,if_pos hit'])

end
end OMA.S_wp_representation_c2.Surplus.Contact

/- KitaevOmission -/
/-!
# Omitting an independent set

One seed tour may use an allowance e in the numerator of its budget.
The remaining balanced even tours preserve this allowance. For e = 0
three neighbors suffice, and for e = 1 two suffice.
-/

namespace OMA.S_wp_representation_c2.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {A S : Finset V} {e : ℕ}

private theorem neighbors_first (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    {w : V} (hw : w ∈ S) {xs : List V} (un : xs.Nodup)
    (out : ∀ x ∈ xs, x ∉ S) (bd : price G S F (xs ++ [w]) + 1 ≤ (xs.length+e)/2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ S) ∧
      ys.length = xs.length+S.card ∧ price G S F ys + 2 ≤ S.card + (xs.length+e)/2 := by
  have nw : w ∉ xs := fun h => out w h hw
  have un' : (xs ++ [w]).Nodup :=
    List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨nw,un⟩)
  have fresh (x) (hx : x ∈ S.erase w) : x ∉ xs ++ [w] := by
    obtain ⟨n,h⟩ := mem_erase.mp hx
    simp [n,show x ∉ xs from fun hz => out x hz h]
  have init : countIn S (xs ++ [w]) = 1 := by
    clear bd un un' nw fresh
    induction xs with
    | nil => simp [countIn,hw]
    | cons x xs ih =>
      rw [List.cons_append,countIn,if_neg (out x List.mem_cons_self),zero_add]
      exact ih (fun y hy => out y (List.mem_cons_of_mem _ hy))
  obtain ⟨ys,hy,mem,len,num,small⟩ := fill_vertices (r:=(xs.length+e)/2) graph
    (erase_subset w S) fresh un' (by omega) (by omega)
  have := card_pos.mpr (show S.Nonempty from ⟨w,hw⟩)
  rw [card_erase_of_mem hw] at len num
  rw [List.length_append,List.length_singleton] at len
  refine ⟨ys,hy,?_,by omega,by omega⟩
  intro x
  rw [mem,mem_erase,List.mem_append,List.mem_singleton]
  by_cases eq : x = w
  · simp [eq,hw]
  simp [eq,or_comm]

variable [Fintype V]

theorem omit_even (H : Normalized G A D.costs F)
    (hs : 2 ≤ (neighbors G A).card) (wide : 3 ≤ (neighbors G A).card+e)
    (paid : (neighbors G A).card+e ≤ A.card) (T : Tour V)
    (un : T.nodes.Nodup) (size : 2 ≤ T.nodes.length)
    (sub : T.nodes.toFinset ⊆ univ \ (A ∪ neighbors G A))
    (cheap : T.price D.costs ≤ (T.nodes.length+e)/2)
    (rest : D.EvenCover ((univ \ (A ∪ neighbors G A)) \ T.nodes.toFinset)) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  let S := neighbors G A
  let L := univ \ (A ∪ S)
  let R := L \ T.nodes.toFinset
  have disj : Disjoint A S := separated H
  have part (x) (hx : x ∈ L) : x ∉ A ∧ x ∉ S := by
    have h := (mem_sdiff.mp hx).2
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs' => h (mem_union_right _ hs')⟩
  have contained (x) (hx : x ∈ T.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  obtain ⟨xs,w,p,hw,bd⟩ := cut G S F T (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) (Tour.price_pos F T size un)
  rw [H.tours T (fun x hx => (contained x hx).1)] at bd
  have cover (x) (hx : x ∈ xs) := contained x (p.mem_iff.mp hx)
  have len := p.length_eq
  obtain ⟨ys,uy,mem,ly,cost⟩ := neighbors_first (e:=e) H.graph hw (p.nodup_iff.mpr un)
    (fun x hx => (cover x hx).2) (by omega)
  have fresh (x) (hx : x ∈ R) : x ∉ ys := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact fun h => ((mem x).mp h).elim
      (fun h' => hn (List.mem_toFinset.mpr (p.mem_iff.mp h'))) (part x hx).2
  change 2 ≤ S.card at hs
  change 3 ≤ S.card+e at wide
  change S.card+e ≤ A.card at paid
  obtain ⟨zs,uz,all,lz,price'⟩ := fill_even (R:=R) (S:=S)
    (r:=S.card+(xs.length+e)/2-2) H rest (fun x hx => part x (mem_sdiff.mp hx).1)
    fresh uy (by omega) (by omega)
  have iff' (x) : x ∈ zs ↔ x ∉ A := by
    rw [all,mem]
    constructor
    · rintro ((hx|hx)|hx)
      · exact (cover x hx).1
      · exact disjoint_right.mp disj hx
      exact (part x (mem_sdiff.mp hx).1).1
    intro ha
    by_cases hx : x ∈ xs
    · exact .inl (.inl hx)
    by_cases h : x ∈ S
    · exact .inl (.inr h)
    exact .inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun he =>
      (mem_union.mp he).elim ha h⟩,fun he => hx (p.mem_iff.mpr (List.mem_toFinset.mp he))⟩)
  have total : zs.length = Fintype.card V - A.card := by
    have eq : zs.toFinset = univ \ A := by ext x; simp [iff']
    rw [← List.toFinset_card_of_nodup uz,eq,card_sdiff_of_subset (subset_univ _),card_univ]
  have le := card_le_univ A
  have ok : price G S F zs + 2 ≤ Fintype.card V / 2 := by omega
  cases zs with
  | nil => exact (List.not_mem_nil ((iff' w).mpr (disjoint_right.mp disj hw))).elim
  | cons x vs => exact word H x vs uz iff' ok

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevRestoreOne -/
/-!
# One tree left between two good tours

Grow through the remaining matched pairs. A successful path gives a
third tour. Otherwise try the two-tour insertion. Its only obstruction
leaves zero or one contact with the tree, so the omission bound applies.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {A B X Y P K R : Finset V} {T U : Tour V} {p q : ℕ} {v r : V}

private theorem shorten (F : Costs V) (u z : V) (vs : List V) :
    F.cost u v vs ≤ F.cost u z vs + F.c v z := by
  induction vs generalizing u with
  | nil => rw [Costs.cost,Costs.cost,add_comm]; exact F.tri _ _ _
  | cons a vs ih =>
    have := ih a
    simp only [Costs.cost]
    omega

private theorem delete_step (F : Costs V) (u z : V) (vs : List V) (hv : v ∈ vs) :
    ∃ ws, (v :: ws).Perm vs ∧ F.cost u z ws ≤ F.cost u z vs := by
  induction vs generalizing u with
  | nil => exact (List.not_mem_nil hv).elim
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with eq|h
    · subst v
      refine ⟨vs,List.Perm.refl _,?_⟩
      cases vs with
      | nil =>
        simp only [Costs.cost]
        rw [add_comm]
        exact F.tri _ _ _
      | cons b bs =>
        have := F.tri b a u
        simp only [Costs.cost]
        omega
    obtain ⟨ws,p,hp⟩ := ih a h
    exact ⟨a :: ws,(List.Perm.swap _ _ _).trans (p.cons _),by simp only [Costs.cost]; omega⟩

variable [DecidableEq V]

private theorem delete_vertex (good : Tour.Good D.costs T p) (hv : v ∈ T.nodes.toFinset) :
    D.Balanced (T.nodes.toFinset.erase v) := by
  have hp := good.positive
  have cut : ∃ (a : V) (xs : List V), (v :: a :: xs).Perm T.nodes ∧
      D.costs.cost a a xs ≤ T.price D.costs := by
    obtain ⟨u,vs⟩ := T
    change v ∈ (u :: vs).toFinset at hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with eq|h
    · subst v
      cases vs with
      | nil =>
        have := good.size
        simp only [Tour.nodes,List.length_cons,List.length_nil] at this
        omega
      | cons x xs =>
        refine ⟨x,xs,List.Perm.refl _,?_⟩
        have := shorten (v := x) D.costs x u xs
        change D.costs.cost x x xs ≤ D.costs.c x u + D.costs.cost x u xs
        omega
    obtain ⟨xs,perm,price⟩ := delete_step D.costs u u vs h
    exact ⟨u,xs,(List.Perm.swap _ _ _).trans (perm.cons _),price⟩
  obtain ⟨a,xs,perm,price⟩ := cut
  refine ⟨a,xs,p,?_,?_,?_,price.trans good.cheap⟩
  · intro x
    have ne := (List.nodup_cons.mp (perm.nodup_iff.mpr good.unique)).1
    rw [mem_erase,List.mem_toFinset,← perm.mem_iff,List.mem_cons]
    exact ⟨fun h => h.2.resolve_left h.1,fun h => ⟨fun e => ne (e ▸ h),.inr h⟩⟩
  · rw [card_erase_of_mem hv,List.toFinset_card_of_nodup good.unique,good.size]
    omega
  have := perm.length_eq
  rw [List.length_cons,List.length_cons,good.size] at this
  omega

theorem extend_cover {f : V → V} (h : Covered H F P) (sub : P ⊆ Y)
    (rest : MatchingOn H (Y \ P) f) : Covered H F Y := by
  obtain ⟨T,p,good,inside,m,paired⟩ := h
  have eq : Y \ T.nodes.toFinset = (P \ T.nodes.toFinset) ∪ (Y \ P) := by
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∈ P := fun hx => inside hx
    have h₂ : x ∈ P → x ∈ Y := fun hx => sub hx
    simp only [mem_sdiff,mem_union]
    tauto
  refine ⟨T,p,good,inside.trans sub,?_⟩
  rw [eq]
  exact MatchingOn.join (disjoint_left.mpr fun _ hp hy =>
    (mem_sdiff.mp hy).2 (mem_sdiff.mp hp).1) ⟨m,paired⟩ ⟨f,rest⟩

theorem Active.close (zone : Region G H X Y) (h : Active G H X Y K R A B) (ky : K ⊆ Y)
    (cover : Covered (crossing G X) D.costs (K ∪ (A ∪ B))) :
    Covered H D.costs Y := by
  obtain ⟨f,rest⟩ := h.paired
  exact extend_cover (cover.mono zone.cross)
    (union_subset ky h.inside) rest

private theorem triple (good : Tour.Good F T p) (other : Tour.Good F U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (out : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) P)
    (cover : Covered H F P) :
    Covered H F ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ P) := by
  obtain ⟨S,k,hs,sub,m⟩ := cover
  have first : (T.nodes ++ U.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨good.unique,other.unique,?_⟩
    exact fun x hx hy => disjoint_left.mp dj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have second : (T.nodes ++ U.nodes ++ S.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨first,hs.unique,?_⟩
    intro x hx hy
    have := List.mem_toFinset.mpr hx
    rw [List.toFinset_append] at this
    exact disjoint_left.mp out this (sub (List.mem_toFinset.mpr hy))
  obtain ⟨W,perm,hw⟩ := Tour.triple_good good other hs second
  refine ⟨W,_,hw,?_,?_⟩
  · rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,List.toFinset_append]
    exact union_subset_union Subset.rfl sub
  rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,List.toFinset_append]
  exact TwoTrees.glue out Subset.rfl sub (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) m

variable [Fintype V]

def WithinBound (G : SimpleGraph V) : Prop :=
  ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out

theorem Active.even_rest (zone : Region G H X Y) (h : Active G H X Y K R A B) (ky : K ⊆ Y)
    (earlier : D.EvenCover (univ \ Y)) :
    D.EvenCover (univ \ (K ∪ (A ∪ B))) := by
  obtain ⟨f,rest⟩ := h.paired
  have sub := union_subset ky h.inside
  have eq : univ \ (K ∪ (A ∪ B)) = (univ \ Y) ∪ (Y \ (K ∪ (A ∪ B))) := by
    ext x
    have a : x ∈ K ∪ (A ∪ B) → x ∈ Y := fun hx => sub hx
    simp only [mem_sdiff,mem_union,mem_univ] at a ⊢
    tauto
  rw [eq]
  exact .join (disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).1)
    earlier (.matching D (matching_mono (zone.safe.trans available_le) rest))

theorem omit_partition {e : ℕ} (admissible : Admissible D.costs A)
    (ne : A.Nonempty) (hs : 2 ≤ (neighbors G A).card)
    (wide : 3 ≤ (neighbors G A).card + e) (paid : (neighbors G A).card + e ≤ A.card)
    (un : T.nodes.Nodup) (size : 2 ≤ T.nodes.length)
    (cheap : T.price D.costs ≤ (T.nodes.length + e)/2)
    (dj : Disjoint T.nodes.toFinset (A ∪ neighbors G A))
    (rest : D.EvenCover (univ \ (T.nodes.toFinset ∪ (A ∪ neighbors G A)))) :
    WithinBound G := by
  obtain ⟨g,pot⟩ := admissible
  obtain ⟨_,matrix⟩ := source_shift D ne g pot
  obtain ⟨_,normalized⟩ := matrix.normalize (card_pos.mp (by omega))
  refine OpenList.omit_even normalized hs wide paid T un size ?_ cheap ?_
  · exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dj hx⟩
  have eq : (univ \ (A ∪ neighbors G A)) \ T.nodes.toFinset =
      univ \ (T.nodes.toFinset ∪ (A ∪ neighbors G A)) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  rwa [eq]

omit [DecidableEq V] in
theorem degree_bound (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (ax : A ⊆ X) (ne : A.Nonempty) : 2 ≤ (neighbors G A).card := by
  obtain ⟨a,ha⟩ := ne
  refine (degree a (ax ha)).trans (card_le_card ?_)
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
  exact mem_neighbors.mpr ⟨x,(singleton_subset_iff.mpr ha) hx,e⟩

private theorem many (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (ax : A ⊆ X) (ne : A.Nonempty) (eq : A.card = (neighbors G A).card) :
    3 ≤ (neighbors G A).card := by
  by_contra! small
  have := degree_bound degree ax ne
  have same (a) (ha : a ∈ A) : neighbors G {a} = neighbors G A := by
    have := degree a (ax ha)
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    exact mem_neighbors.mpr ⟨x,(singleton_subset_iff.mpr ha) hx,e⟩
  obtain ⟨a,b,ab,key⟩ := card_eq_two.mp (show A.card = 2 by omega)
  have ha : a ∈ A := by simp [key]
  have hb : b ∈ A := by simp [key]
  exact twins _ (ax ha) _ (ax hb) ab ((same a ha).trans (same b hb).symm)

private theorem one_contact (admissible : Admissible D.costs A) (ne : A.Nonempty)
    (hs : 3 ≤ (neighbors G A).card) (eq : A.card = (neighbors G A).card)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (free : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ B))
    (rest : D.EvenCover (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))))
    (hv : v ∈ T.nodes.toFinset) (label : neighbors G A = insert v B) : WithinBound G := by
  have size := other.size
  have := other.positive
  have := other.cheap
  refine omit_partition (e := 0) admissible ne (by omega) (by omega) (by omega)
    other.unique (by omega) (by omega) ?_ ?_
  · rw [label]
    refine disjoint_left.mpr fun x hx hy => ?_
    have no := disjoint_left.mp free (mem_union_right _ hx)
    exact no ((mem_union.mp hy).elim (mem_union_left _) fun h =>
      mem_union_right _ ((mem_insert.mp h).resolve_left (fun e =>
        disjoint_right.mp dj hx (e.symm ▸ hv))))
  have parts : univ \ (U.nodes.toFinset ∪ (A ∪ neighbors G A)) =
      T.nodes.toFinset.erase v ∪ (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))) := by
    rw [label]
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∉ U.nodes.toFinset := fun hx => disjoint_left.mp dj hx
    have h₂ : x ∈ T.nodes.toFinset → x ∉ A ∪ B :=
      fun hx => disjoint_left.mp free (mem_union_left _ hx)
    have h₃ : x = v → x ∈ T.nodes.toFinset := fun e => e.symm ▸ hv
    simp only [mem_sdiff,mem_union,mem_insert,mem_erase,mem_univ] at h₂ ⊢
    tauto
  rw [parts]
  refine .join ?_ (.balanced (delete_vertex good hv)) rest
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2
    (mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2))

private theorem no_contact (admissible : Admissible D.costs A) (ne : A.Nonempty)
    (hs : 2 ≤ (neighbors G A).card) (eq : A.card = (neighbors G A).card + 1)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (free : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ neighbors G A))
    (rest : D.EvenCover (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ neighbors G A)))) :
    WithinBound G := by
  have lt := good.size
  have lu := other.size
  have := good.positive
  have := other.positive
  obtain ⟨W,perm,cost⟩ := Tour.pair_rule D.costs T U (by omega) (by omega) other.unique
  have unique : W.nodes.Nodup := by
    refine perm.nodup_iff.mpr (List.nodup_append'.mpr ⟨good.unique,other.unique,?_⟩)
    exact fun x hx hy => disjoint_left.mp dj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have len := perm.length_eq
  rw [List.length_append] at len
  have := good.cheap
  have := other.cheap
  refine omit_partition (e := 1) admissible ne hs (by omega) (by omega) unique
    (by omega) (by omega) ?_ ?_
  · rwa [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append]
  rwa [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append]

/-- Restore a single rooted tree with two tours. Either restoration
succeeds or omission settles the representation bound on the spot. -/
theorem Double.restore (h : Double D H X Y) (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y)) :
    Covered H D.costs Y ∨ WithinBound G := by
  obtain ⟨T,U,p,q,r,_,_,good,other,dj,ky,initial⟩ := h
  obtain ⟨A,B,_,_,active,closed⟩ := initial.regrow zone
  have ab := (active.tree.apart zone.independent active.marked).mono_left active.marked
  rcases active.tree.cross_outcomes D ab active.marked zone.independent with third|admissible
  · exact .inl (active.close zone ky (triple good other dj active.free third))
  rcases Contact.two_tours D active.tree ab active.marked zone.independent good other dj
      active.free with cover|unique
  · exact .inl (active.close zone ky cover)
  right
  have rest := active.even_rest zone ky earlier
  have ne : A.Nonempty := ⟨r,active.tree.roots_subset (mem_singleton_self r)⟩
  have size := active.tree.size
  rw [card_singleton,add_comm] at size
  have low : B ⊆ neighbors G A := fun _ hb => mem_neighbors.mpr (active.tree.label hb)
  have high (x) (hx : x ∈ neighbors G A) (out : x ∉ B) :
      x ∈ T.nodes ++ U.nodes ∧ ∃ a ∈ A, G.Adj x a := by
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    have hit := (mem_union.mp (closed a ha x e)).resolve_right out
    rw [← List.toFinset_append] at hit
    exact ⟨List.mem_toFinset.mp hit,a,ha,e.symm⟩
  by_cases equal : neighbors G A = B
  · rw [← equal] at rest
    have free := active.free
    rw [← equal] at free size
    exact no_contact admissible ne (degree_bound degree active.marked ne)
      size good other dj free rest
  obtain ⟨v,hv,nv⟩ := not_subset.mp (show ¬neighbors G A ⊆ B from
    fun sub => equal (Subset.antisymm sub low))
  obtain ⟨hit,contact⟩ := high v hv nv
  have label : neighbors G A = insert v B := by
    refine Subset.antisymm ?_ (insert_subset hv low)
    intro x hx
    by_cases inB : x ∈ B
    · exact mem_insert_of_mem inB
    obtain ⟨h₁,h₂⟩ := high x hx inB
    exact mem_insert.mpr (.inl (unique x h₁ v hit h₂ contact))
  have count : A.card = (neighbors G A).card := by rw [label,card_insert_of_notMem nv,size]
  have hs := many degree twins active.marked ne count
  rcases List.mem_append.mp hit with ht|hu
  · exact one_contact admissible ne hs count good other dj active.free rest
      (List.mem_toFinset.mpr ht) label
  have free := active.free
  rw [union_comm T.nodes.toFinset] at free rest
  exact one_contact admissible ne hs count other good dj.symm free rest
    (List.mem_toFinset.mpr hu) label

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevTwoAttachments -/
/-!
# Restoring two trees attached to an odd tour

Fix one attachment in each tree and two cheap crossing steps. Use a path
from each tree, in either order, between the two fixed letters. If every
insertion fails, summing both inequalities over the tour contradicts its
odd length. This also handles tours below their cost allowance.
-/

namespace OMA.S_wp_representation_c2.Surplus.TwoTrees
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {P Q A B C E : Finset V} {a b x y r s w z : V} {d e : ℤ} {t : ℕ}

private theorem append_cost (F : Costs V) (u z v : V) (xs ys : List V) :
    F.cost u z (xs ++ v :: ys) = F.cost u v xs + F.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- A list of 2k+2 vertices formed by joining two routes. -/
private def Joint (G : SimpleGraph V) (F : Costs V) (P : Finset V) (a b : V) (d : ℤ) :=
  ∃ (xs : List V) (k : ℕ), (a :: xs).Nodup ∧ (a :: xs).toFinset ⊆ P ∧
    xs.length = 2*k+1 ∧ (∀ z, (F.cost a z xs : ℤ) = k + d + F.c z b) ∧
      ∃ f, MatchingOn G (P \ (a :: xs).toFinset) f

private theorem join (sep : Disjoint P Q)
    (left : CrossRoute G F P a x d) (right : CrossRoute G F Q y b e) :
    Joint G F (P ∪ Q) a b (d + F.c y x + e) := by
  obtain ⟨xs,k,hn,hp,_,_,lx,cx,mp⟩ := left
  obtain ⟨ys,l,hm,hq,_,_,ly,cy,mq⟩ := right
  have eq : (a :: (xs ++ y :: ys)).toFinset =
      (a :: xs).toFinset ∪ (y :: ys).toFinset := by
    change ((a :: xs) ++ y :: ys).toFinset = _
    rw [List.toFinset_append]
  refine ⟨xs ++ y :: ys,k+l,?_,by rw [eq]; exact union_subset_union hp hq,?_,?_,?_⟩
  · change ((a :: xs) ++ y :: ys).Nodup
    apply List.nodup_append'.mpr
    refine ⟨hn,hm,?_⟩
    intro v hv hw
    exact disjoint_left.mp sep (hp (List.mem_toFinset.mpr hv)) (hq (List.mem_toFinset.mpr hw))
  · rw [List.length_append,List.length_cons]
    omega
  · intro v
    rw [append_cost]
    have := cx y
    have := cy v
    omega
  rw [eq]
  exact glue sep hp hq mp mq

private def Splice (G : SimpleGraph V) (F : Costs V) (P : Finset V)
    (t : ℕ) (u z : V) (vs : List V) :=
  ∃ (ys xs : List V) (k : ℕ), ys.Perm (vs ++ xs) ∧ xs.Nodup ∧ xs.toFinset ⊆ P ∧
    xs.length = 2*k+2 ∧ F.cost u z ys ≤ F.cost u z vs + k + 1 + t ∧
      ∃ f, MatchingOn G (P \ xs.toFinset) f

private theorem first_step {u v : V} {vs : List V}
    (pair : Joint G F P a b d)
    (low : (F.c a u : ℤ) + d + F.c v b ≤ (F.c v u : ℤ) + 1 + t) :
    Splice G F P t u v [] ∧ Splice G F P t u z (v :: vs) := by
  obtain ⟨xs,k,hn,hp,len,cost,rest⟩ := pair
  have size : (a :: xs).length = 2*k+2 := by rw [List.length_cons]; omega
  have := cost v
  constructor
  · refine ⟨a :: xs,a :: xs,k,List.Perm.refl _,hn,hp,size,?_,rest⟩
    simp only [Costs.cost]
    omega
  refine ⟨(a :: xs) ++ v :: vs,a :: xs,k,List.perm_append_comm,hn,hp,size,?_,rest⟩
  simp only [List.cons_append,Costs.cost,append_cost]
  omega

private theorem count_pair (D : SemiTransitive G) (hit : G.Adj w a) (v : V) :
    D.costs.c a v + D.costs.c v a + [v].count w ≤ 2 := by
  by_cases h : v = w
  · subst v
    rw [add_comm (D.costs.c a w), (D.pair_iff w a hit.ne).mpr hit]
    simp
  rw [List.count_cons_of_ne h]
  by_cases e : a = v
  · subst a
    simp [D.costs.diag]
  have := D.costs.pair a v e
  simp only [List.count_nil]
  omega

private theorem failed_step {u v i j : V}
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1)
    (left : (D.costs.c v u : ℤ) + 1 + t < (D.costs.c a u : ℤ) + d + D.costs.c v b)
    (right : (D.costs.c v u : ℤ) + 1 + t < (D.costs.c b u : ℤ) + e + D.costs.c v a) :
    2*D.costs.c v u + 2*t + [v].count i + [v].count j + D.costs.c a v + D.costs.c b v ≤
      1 + D.costs.c a u + D.costs.c b u := by
  have := count_pair D hit v
  have := count_pair D hit' v
  omega

private theorem failed {i j : V} (u z : V) (vs : List V)
    (left : Joint H D.costs P a b d) (right : Joint H D.costs P b a e)
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1)
    (bad : ¬Splice H D.costs P t u z vs) :
    2*D.costs.cost u z vs + 2*t + (vs ++ [z]).count i + (vs ++ [z]).count j +
      D.costs.c a z + D.costs.c b z ≤ vs.length + 1 + D.costs.c a u + D.costs.c b u := by
  induction vs generalizing u with
  | nil =>
    exact failed_step hit hit' cheap
      (lt_of_not_ge fun h => bad (first_step (z := z) (vs := []) left h).1)
      (lt_of_not_ge fun h => bad (first_step (z := z) (vs := []) right h).1)
  | cons v vs ih =>
    have step := failed_step (D := D) (u := u) (v := v) (t := t) hit hit' cheap
      (lt_of_not_ge fun h => bad (first_step left h).2)
      (lt_of_not_ge fun h => bad (first_step right h).2)
    have tail := ih v (by
      rintro ⟨ys,xs,k,perm,hn,hp,len,cost,rest⟩
      exact bad ⟨v :: ys,xs,k,perm.cons _,hn,hp,len,by simp only [Costs.cost]; omega,rest⟩)
    rw [Costs.cost,List.length_cons,List.cons_append,
      show v :: (vs ++ [z]) = [v] ++ (vs ++ [z]) from rfl]
    simp only [List.count_append] at tail ⊢
    omega

variable {T : Tour V} {p : ℕ}

/-- Telescoping leaves two units from the attachments, whereas an odd
tour has just one extra vertex beyond twice its allowance. -/
private theorem restore {i j : V} (good : Tour.Good D.costs T p)
    (sep : Disjoint T.nodes.toFinset P) (hi : i ∈ T.nodes) (hj : j ∈ T.nodes)
    (left : Joint H D.costs P a b d) (right : Joint H D.costs P b a e)
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1) :
    Covered H D.costs (T.nodes.toFinset ∪ P) := by
  let t := p - T.price D.costs
  have size := good.size
  have cost := good.cheap
  have can : Splice H D.costs P t T.root T.root T.tail := by
    by_contra bad
    have le := failed T.root T.root T.tail left right hit hit' cheap bad
    have rotate (v) (hv : v ∈ T.nodes) : 0 < (T.tail ++ [T.root]).count v :=
      List.count_pos_iff.mpr (List.perm_append_comm.mem_iff.mpr hv)
    have := rotate i hi
    have := rotate j hj
    unfold t Tour.price at le
    unfold Tour.price at cost
    rw [Tour.nodes,List.length_cons] at size
    omega
  obtain ⟨ys,xs,k,perm,hn,hp,len,price,rest⟩ := can
  let W : Tour V := ⟨T.root,ys⟩
  have hw : W.nodes.Perm (T.nodes ++ xs) := perm.cons _
  have unique : W.nodes.Nodup := by
    apply hw.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨good.unique,hn,?_⟩
    intro v hv hx
    exact disjoint_left.mp sep (List.mem_toFinset.mpr hv) (hp (List.mem_toFinset.mpr hx))
  have count : W.nodes.length = 2*(p+k+1)+1 := by
    rw [hw.length_eq,List.length_append,size,len]
    omega
  have bound : W.price D.costs ≤ p+k+1 := by
    change W.price D.costs ≤ T.price D.costs + k + 1 + t at price
    unfold t at price
    omega
  have union : W.nodes.toFinset = T.nodes.toFinset ∪ xs.toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hw,List.toFinset_append]
  refine ⟨W,p+k+1,⟨unique,count,by omega,bound⟩,?_,?_⟩
  · rw [union]
    exact union_subset_union Subset.rfl hp
  rw [union]
  exact glue sep Subset.rfl hp (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) rest

/-- Two disjoint trees of independent letters with incompatible source
potentials can be restored on one good tour when both have attachments
and neither tree already supplies a good tour and matching. -/
theorem attached (D : SemiTransitive G)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ab : Disjoint A B) (ce : Disjoint C E) (sep : Disjoint (A ∪ B) (C ∪ E))
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C))
    (bad : ¬Covered (crossing G (A ∪ C)) D.costs (A ∪ B)) (bad' : ¬Covered (crossing G (A ∪ C)) D.costs (C ∪ E))
    (good : Tour.Good D.costs T p)
    (outside : Disjoint T.nodes.toFinset ((A ∪ B) ∪ (C ∪ E)))
    (hit : ∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a)
    (hit' : ∃ j ∈ T.nodes, ∃ b ∈ C, G.Adj j b) :
    Covered (crossing G (A ∪ C)) D.costs (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E))) := by
  obtain ⟨i,hi,a,ha,edge⟩ := hit
  obtain ⟨j,hj,b,hb,edge'⟩ := hit'
  obtain ⟨g,one⟩ := first.cross_routes D ab ind (.inl subset_union_left)
  obtain ⟨h,two⟩ := last.cross_routes D ce ind (.inl subset_union_right)
  obtain ⟨x,hx,y,hy,u,hu,v,hv,cheap⟩ :=
    cross_pair (g := g) (h := h) D one two subset_union_left subset_union_left sep ha hb
      ind fail bad bad'
  have left := join sep (one a ha u hu) (two v hv b hb)
  have right := join sep.symm (two b hb y hy) (one x hx a ha)
  rw [union_comm (C ∪ E)] at right
  exact restore good outside hi hj left right edge edge' (by omega)

end
end OMA.S_wp_representation_c2.Surplus.TwoTrees

/- KitaevRestoreTwo -/
/-!
# Restoring a pair of trees

Grow both trees through the remaining matching. A successful path or
an edge switch leaves one tree and two tours. In the remaining case
either both trees meet the current tour, or one tree can be omitted.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} {D : SemiTransitive G}
    {T : Tour V} {p : ℕ} {r s : V} {X Y A B C E P Q R K : Finset V}

namespace TwoTrees

private theorem shuffle (A B C E : Finset V) :
    (A ∪ C) ∪ (B ∪ E) = (A ∪ B) ∪ (C ∪ E) := by
  ext x
  simp only [mem_union]
  tauto

private theorem separate (ab : Disjoint (A ∪ C) (B ∪ E))
    (ac : Disjoint A C) (be : Disjoint B E) : Disjoint (A ∪ B) (C ∪ E) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨ac,ab.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
    ⟨ab.symm.mono subset_union_left subset_union_right,be⟩⟩

private theorem partial_matching {K L : Finset V} {f g : V → V}
    (kp : K ⊆ P) (py : P ⊆ Y) (sep : Disjoint P L)
    (first : MatchingOn G (P \ K) f) (rest : MatchingOn G (Y \ (L ∪ P)) g) :
    ∃ m, MatchingOn G (Y \ (L ∪ K)) m := by
  have eq : Y \ (L ∪ K) = (P \ K) ∪ (Y \ (L ∪ P)) := by
    ext x
    have h₁ : x ∈ P → x ∉ L := fun hx => disjoint_left.mp sep hx
    have h₂ : x ∈ P → x ∈ Y := fun hx => py hx
    have h₃ : x ∈ K → x ∈ P := fun hx => kp hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact MatchingOn.join (disjoint_left.mpr fun _ hp hy =>
    (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp hp).1)) ⟨f,first⟩ ⟨g,rest⟩

theorem Ready.double (ready : Ready D P Q) (zone : Region G H X Y)
    (active : Active G H X Y T.nodes.toFinset R P Q)
    (ty : T.nodes.toFinset ⊆ Y) (good : Tour.Good D.costs T p) : Double D H X Y := by
  obtain ⟨r,A,B,C,E,ac,be,rfl,rfl,cover,tree⟩ := ready
  have ab := (active.tree.apart zone.independent active.marked).mono_left active.marked
  have sep := separate ab ac be
  have inside := active.inside
  have free := active.free
  obtain ⟨g,paired⟩ := active.paired
  rw [shuffle A B C E] at inside free paired
  obtain ⟨U,q,other,sub,f,first⟩ := cover.mono
    ((crossing_mono active.marked).trans zone.cross)
  have ty' : A ∪ B ⊆ Y := subset_union_left.trans inside
  refine ⟨T,U,p,q,r,C,E,good,other,free.mono_right (sub.trans subset_union_left),
    union_subset ty (sub.trans ty'),tree,subset_union_right.trans active.marked,
    subset_union_right.trans inside,disjoint_union_left.mpr
      ⟨free.mono_right subset_union_right,sep.mono_left sub⟩,?_⟩
  rw [union_right_comm]
  rw [union_comm (A ∪ B),← union_assoc] at paired
  exact partial_matching sub ty'
    (disjoint_union_right.mpr ⟨(free.mono_right subset_union_left).symm,sep⟩)
    first paired

variable [Fintype V]

private theorem omit_side (good : Tour.Good D.costs T p)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ce : Disjoint C E) (sep : Disjoint (A ∪ B) (C ∪ E))
    (admissible : Admissible D.costs A) (degree : 2 ≤ (neighbors G A).card)
    (free : Disjoint T.nodes.toFinset ((A ∪ B) ∪ (C ∪ E)))
    (labels : neighbors G A = B)
    (rest : D.EvenCover (univ \ (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E))))) :
    WithinBound G := by
  have ne : A.Nonempty := ⟨r,first.roots_subset (mem_singleton_self _)⟩
  have sc : s ∈ C := last.roots_subset (mem_singleton_self _)
  have sq : s ∈ C ∪ E := mem_union_left _ sc
  have sn := disjoint_right.mp (free.mono_right subset_union_right) sq
  obtain ⟨g,paths⟩ := last.routes D ce
  obtain ⟨f,matching⟩ := singleton_rest (g := g) (A := C) (P := C ∪ E)
    (F := D.costs) (fun x hx y hy => (paths x hx y hy).forget_chain) sc
  have large : 2 ≤ T.nodes.length := by
    rw [good.size]
    have := good.positive
    omega
  obtain ⟨U,len,mem,cost⟩ := insert_single D.costs T (Tour.price_pos _ _ large good.unique) s
  have eq : U.nodes.toFinset = insert s T.nodes.toFinset := by
    ext x
    rw [List.mem_toFinset,mem,mem_insert,List.mem_toFinset]
  have un : U.nodes.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (U.nodes : Multiset V))).mp
    change U.nodes.toFinset.card = U.nodes.length
    rw [eq,card_insert_of_notMem sn,List.toFinset_card_of_nodup good.unique,len]
  have paid : (neighbors G A).card + 1 ≤ A.card := by
    have := first.size
    rw [card_singleton] at this
    rw [labels]
    omega
  have := good.cheap
  have := good.size
  refine omit_partition (e := 1) admissible ne degree (by omega) paid
    un (by omega) (by omega) ?_ ?_
  · rw [eq,labels]
    exact disjoint_insert_left.mpr ⟨disjoint_right.mp sep sq,free.mono_right subset_union_left⟩
  have split : univ \ (U.nodes.toFinset ∪ (A ∪ neighbors G A)) =
      ((C ∪ E) \ {s}) ∪ (univ \ (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E)))) := by
    rw [eq,labels]
    ext x
    have h₁ : x ∈ C ∪ E → x ∉ A ∪ B := fun h => disjoint_right.mp sep h
    have h₂ : x ∈ C ∪ E → x ∉ T.nodes.toFinset :=
      fun h => disjoint_right.mp free (mem_union_right _ h)
    have h₃ : x = s → x ∈ C ∪ E := fun e => e.symm ▸ sq
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton,mem_univ] at h₁ h₂ h₃ ⊢
    grind
  rw [split]
  refine .join ?_ (.matching D matching) rest
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2
    (mem_union_right _ (mem_union_right _ (mem_sdiff.mp h).1))

private theorem labels_only (tree : Grown G {r} A B)
    (closed : ∀ x ∈ A ∪ C, ∀ y, G.Adj x y → y ∈ T.nodes.toFinset ∪ (B ∪ E))
    (cross : ∀ t ∈ E, ∀ x ∈ A, ¬G.Adj x t)
    (miss : ¬∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a) :
    neighbors G A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    rcases mem_union.mp (closed a (mem_union_left _ ha) x e) with ht|h
    · exact (miss ⟨x,List.mem_toFinset.mp ht,a,ha,e.symm⟩).elim
    exact (mem_union.mp h).resolve_right (fun he => cross _ he _ ha e)
  intro hb
  exact mem_neighbors.mpr (tree.label hb)

private theorem separated (D : SemiTransitive G) (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ac : Disjoint A C) (be : Disjoint B E)
    (active : Active G H X Y T.nodes.toFinset R (A ∪ C) (B ∪ E))
    (closed : ∀ x ∈ A ∪ C, ∀ y, G.Adj x y → y ∈ T.nodes.toFinset ∪ (B ∪ E))
    (fail : ¬Admissible D.costs (A ∪ C))
    (good : Tour.Good D.costs T p) (ty : T.nodes.toFinset ⊆ Y)
    (earlier : D.EvenCover (univ \ Y))
    (none : ¬Ready D (A ∪ C) (B ∪ E)) :
    Covered H D.costs Y ∨ WithinBound G := by
  have ax := active.marked
  have ind (x) (hx : x ∈ A ∪ C) (y) (hy : y ∈ A ∪ C) : ¬G.Adj x y :=
    zone.independent x (ax hx) y (ax hy)
  have apart := (active.tree.apart zone.independent ax).mono_left ax
  have ab := apart.mono subset_union_left subset_union_left
  have ce := apart.mono subset_union_right subset_union_right
  have sep := separate apart ac be
  have bad : ¬Covered (crossing G (A ∪ C)) D.costs (A ∪ B) :=
    fun cover => none ⟨s,A,B,C,E,ac,be,rfl,rfl,cover,last⟩
  have bad' : ¬Covered (crossing G (A ∪ C)) D.costs (C ∪ E) :=
    fun cover => none ⟨r,C,E,A,B,ac.symm,be.symm,union_comm _ _,union_comm _ _,cover,first⟩
  have free := active.free
  have rest := active.even_rest zone ty earlier
  rw [shuffle A B C E] at free rest
  by_cases hit : ∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a
  · by_cases hit' : ∃ i ∈ T.nodes, ∃ a ∈ C, G.Adj i a
    · left
      apply active.close zone ty
      rw [shuffle A B C E]
      exact (attached D first last ab ce sep ind fail bad bad' good free hit hit').mono
        (crossing_mono ax)
    have cross (t) (ht : t ∈ B) (x) (hx : x ∈ C) (e : G.Adj x t) :=
      none (switch D first last apart ind ac be fail ht hx e)
    have ad := (last.cross_outcomes D ce subset_union_right ind).resolve_left bad'
    have ne : C.Nonempty := ⟨s,last.roots_subset (mem_singleton_self _)⟩
    rw [union_comm A C,union_comm B E] at closed
    rw [union_comm (A ∪ B) (C ∪ E)] at free rest
    exact .inr (omit_side good last first ab sep.symm ad
      (degree_bound degree (subset_union_right.trans ax) ne) free
      (labels_only last closed cross hit') rest)
  have cross (t) (ht : t ∈ E) (x) (hx : x ∈ A) (e : G.Adj x t) : False := by
    rw [union_comm A C,union_comm B E] at apart none
    rw [union_comm A C] at ind fail
    exact none (switch D last first apart ind ac.symm be.symm fail ht hx e)
  have ad := (first.cross_outcomes D ab subset_union_left ind).resolve_left bad
  have ne : A.Nonempty := ⟨r,first.roots_subset (mem_singleton_self _)⟩
  exact .inr (omit_side good first last ce sep ad
    (degree_bound degree (subset_union_left.trans ax) ne) free
    (labels_only first closed cross hit) rest)

end TwoTrees

variable [Fintype V]

/-- Recover a good tour and a matching on the whole region, or prove
the desired word bound directly by omission. -/
theorem Active.restore_two (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y))
    (initial : Active G H X Y T.nodes.toFinset R A B) (two : R.card = 2)
    (fail : ¬Admissible D.costs A) (good : Tour.Good D.costs T p)
    (ty : T.nodes.toFinset ⊆ Y) :
    Covered H D.costs Y ∨ WithinBound G := by
  obtain ⟨P,Q,ap,_,active,closed⟩ := initial.regrow zone
  have bad : ¬Admissible D.costs P := by
    rintro ⟨g,h⟩
    exact fail ⟨g,fun x hx y hy => h x (ap hx) y (ap hy)⟩
  by_cases ready : TwoTrees.Ready D P Q
  · exact (ready.double zone active ty good).restore zone degree twins earlier
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  obtain ⟨J,K,C,E,first,last,ac,be,rfl,rfl⟩ := active.tree.split ne
  exact TwoTrees.separated D zone degree first last ac be active closed bad good ty earlier ready

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevRestoreAll -/
/-!
# Restoring all deferred even groups

Each step keeps the earlier groups separate. Their balanced tours
remain available for omission until their own turn to be restored.
-/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure Obstruction
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y A B W : Finset V}

/-- The original marked set X is fixed. The first index is the union
of the deferred groups. The second restricts matching edges in all
previously entered suffixes. -/
inductive Pending (D : SemiTransitive G) (X : Finset V) : Finset V → SimpleGraph V → Prop
  | empty : Pending D X ∅ G
  | step {W A B M : Finset V} {H : SimpleGraph V} (earlier : Pending D X W H) (sep : Disjoint W (A ∪ B))
      (zone : Region G (H ⊓ available G M) M (univ \ W)) (sub : M ⊆ X)
      (marked : A ⊆ M) (drop : Drop D A B)
      (even : A.card = B.card + 2 ∨ A.card = B.card + 4) :
      Pending D X (W ∪ (A ∪ B)) (H ⊓ available G M)

omit [Fintype V] in
theorem EvenCovered.even_cover (h : EvenCovered D Y) : D.EvenCover Y := by
  obtain ⟨P,py,tour,_,m⟩ := h
  have e := SemiTransitive.EvenCover.join
    (show Disjoint P (Y \ P) from disjoint_left.mpr fun _ hp hy => (mem_sdiff.mp hy).2 hp)
    (.balanced tour) (.matching D m)
  rwa [union_sdiff_of_subset py] at e

theorem Pending.even (pending : Pending D X W H) : D.EvenCover W := by
  induction pending with
  | empty => exact .empty
  | step _ sep _ _ _ drop even ih =>
    refine .join sep ih ?_
    cases drop with
    | two _ _ _ cover => exact cover.even_cover
    | three size => omega
    | four empty _ balanced =>
      rw [empty,union_empty]
      exact .balanced balanced

theorem Drop.restore (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y))
    (marked : A ⊆ X) (inside : A ∪ B ⊆ Y) (drop : Drop D A B)
    (even : A.card = B.card + 2 ∨ A.card = B.card + 4)
    (done : Covered H D.costs (Y \ (A ∪ B))) :
    Covered H D.costs Y ∨ WithinBound G := by
  cases drop with
  | three size => omega
  | four empty letters _ =>
    obtain ⟨a,b,c,d,pattern,eq⟩ := letters
    rw [empty,union_empty] at inside done
    rcases pattern.restore eq.symm marked inside zone done with cover|double
    · exact .inl cover
    exact double.restore zone degree twins earlier
  | two _ fail trees _ =>
    obtain ⟨R,two,tree⟩ := trees
    obtain ⟨T,p,good,sub,m,rest⟩ := done
    have active : Active G H X Y T.nodes.toFinset R A B := by
      refine ⟨tree,marked,inside,disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2,m,?_⟩
      have eq : Y \ (T.nodes.toFinset ∪ (A ∪ B)) = (Y \ (A ∪ B)) \ T.nodes.toFinset := by
        ext x
        simp only [mem_sdiff,mem_union]
        tauto
      rwa [eq]
    exact active.restore_two zone degree twins earlier two fail good (sub.trans sdiff_subset)

/-- An odd tour and a compatible matching on the undeferred vertices
suffice for the bound on the original graph. -/
theorem Pending.restore_all (pending : Pending D X W H) (hn : 4 ≤ Fintype.card V)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (done : Covered H D.costs (univ \ W)) : WithinBound G := by
  induction pending with
  | empty =>
    rw [sdiff_empty] at done
    obtain ⟨T,p,good,_,m,rest⟩ := done
    have cand : Candidate G m D.costs T p := by
      refine ⟨?_,good,rest⟩
      intro x y ne
      rw [Link,add_comm]
      exact D.pair_iff _ _ ne
    exact cand.word D hn
  | @step W A B M H earlier sep zone sub marked drop even ih =>
    have old : D.EvenCover (univ \ (univ \ W)) := by
      rw [sdiff_sdiff_self_left,univ_inter]
      exact earlier.even
    have inside : A ∪ B ⊆ univ \ W := fun _ hx =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp sep hx⟩
    have eq : univ \ (W ∪ (A ∪ B)) = (univ \ W) \ (A ∪ B) := by
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq] at done
    rcases drop.restore zone (fun a ha => degree a (sub ha))
        (fun a ha b hb => twins a (sub ha) b (sub hb)) old marked inside even done with ok|bound
    · exact ih (ok.mono inf_le_left)
    exact bound

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevFrontier -/
/-! At each step the outside vertices split into deferred groups and
the good tours with their residual matching. Constrain the matching
by one more neighborhood precisely when deferring an even group. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y W A B Z : Finset V}

def span (G : SimpleGraph V) (Y : Finset V) := Y ∪ neighbors G Y

structure Frontier (D : SemiTransitive G) (X Y W : Finset V) (H : SimpleGraph V) : Prop where
  earlier : Pending D X W H
  subset : Y ⊆ X
  sep : Disjoint W (span G Y)
  safe : H ≤ G
  cross : crossing G Y ≤ H
  rest : Remainder H D.costs ((univ \ W) \ span G Y)

theorem Optimum.start (opt : Optimum G X) (D : SemiTransitive G) : Frontier D X X ∅ G := by
  obtain ⟨ts,m,cyc,un,sub,paired⟩ := opt.outside_partition
  have initial := (Remainder.cycles D G ts cyc un).extend
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) ⟨m,paired⟩
  rw [union_sdiff_of_subset sub] at initial
  exact ⟨.empty,Subset.rfl,by simp,le_rfl,crossing_le,by rw [sdiff_empty]; exact initial⟩

theorem Frontier.portions (f : Frontier D X Y W H) : Portions D (univ \ span G Y) := by
  have split : univ \ span G Y = (univ \ W) \ span G Y ∪ W := by
    ext v
    have m : v ∈ W → v ∉ span G Y := fun hv => disjoint_left.mp f.sep hv
    simp only [mem_sdiff,mem_univ,mem_union]
    tauto
  rw [split]
  exact (f.rest.portions f.safe).add
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hy) f.earlier.even

theorem Frontier.zone (f : Frontier D X Y W H) (s : Stage G Y) :
    Region G (H ⊓ available G Y) Y (univ \ W) := by
  refine ⟨s.independent,?_,inf_le_right,le_inf f.cross (crossing_available s.independent Subset.rfl)⟩
  intro a ha _ v adj
  exact mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp f.sep
    (mem_union_right Y (mem_neighbors.mpr ⟨a,ha,adj⟩))⟩

theorem Frontier.tighten (f : Frontier D X Y W H) :
    Remainder (H ⊓ available G Y) D.costs ((univ \ W) \ span G Y) := by
  refine f.rest.restrict ?_
  intro a ha b hb e
  refine ⟨e,f.safe e,?_,?_⟩
  · exact fun x hx adj => ((mem_sdiff.mp ha).2
      (mem_union_right Y (mem_neighbors.mpr ⟨x,hx,adj⟩))).elim
  exact fun x hx adj => ((mem_sdiff.mp hb).2
    (mem_union_right Y (mem_neighbors.mpr ⟨x,hx,adj⟩))).elim

theorem Removal.split (rem : Removal G Y (neighbors G Y) A B) (s : Stage G Y) :
    span G (Y \ A) = span G Y \ (A ∪ B) := by
  unfold span
  rw [rem.neighborhood rfl]
  ext v
  have ma : v ∈ A → v ∈ Y := fun h => rem.letters h
  have mb : v ∈ B → v ∈ neighbors G Y := fun h => rem.labels h
  have no : v ∈ Y → v ∉ neighbors G Y := fun h => disjoint_left.mp s.disjoint h
  simp only [mem_union,mem_sdiff]
  tauto

theorem Frontier.keep (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (part : Remainder H D.costs (A ∪ B)) :
    Frontier D X (Y \ A) W H := by
  have sub : A ∪ B ⊆ span G Y := union_subset_union rem.letters rem.labels
  have sep := f.sep.mono_right sub
  refine ⟨f.earlier,sdiff_subset.trans f.subset,?_,f.safe,
    (crossing_mono sdiff_subset).trans f.cross,?_⟩
  · rw [rem.split s]
    exact f.sep.mono_right sdiff_subset
  have eq : (univ \ W) \ span G (Y \ A) = ((univ \ W) \ span G Y) ∪ (A ∪ B) := by
    rw [rem.split s]
    ext v
    have m : v ∈ A ∪ B → v ∉ W := fun h => disjoint_right.mp sep h
    simp only [mem_sdiff,mem_univ,mem_union] at m ⊢
    tauto
  rw [eq]
  exact f.rest.join (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (sub hy)) part

theorem Frontier.defer (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (d : Drop D A B)
    (even : A.card = B.card + 2 ∨ A.card = B.card + 4) :
    Frontier D X (Y \ A) (W ∪ (A ∪ B)) (H ⊓ available G Y) := by
  have sub : A ∪ B ⊆ span G Y := union_subset_union rem.letters rem.labels
  have pending := f.earlier.step (f.sep.mono_right sub) (f.zone s) f.subset rem.letters d even
  refine ⟨pending,sdiff_subset.trans f.subset,?_,inf_le_left.trans f.safe,
    (crossing_mono sdiff_subset).trans (f.zone s).cross,?_⟩
  · rw [rem.split s]
    exact disjoint_union_left.mpr ⟨f.sep.mono_right sdiff_subset,
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx⟩
  have eq : (univ \ (W ∪ (A ∪ B))) \ span G (Y \ A) = (univ \ W) \ span G Y := by
    rw [rem.split s]
    ext v
    have m : v ∈ A ∪ B → v ∈ span G Y := fun h => sub h
    simp only [mem_sdiff,mem_univ,mem_union] at m ⊢
    tauto
  rw [eq]
  exact f.tighten

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevPendingRun -/
/-! Follow the removal derivation forward. Only drops of two or four
enter the stack of groups to be restored in reverse order. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y W A B Z : Finset V}

theorem Frontier.matching (f : Frontier D X Y W H) (s : Stage G Y) (sub : A ⊆ Y)
    (size : A.card = B.card) (pairs : ∃ m, MatchingOn G (A ∪ B) m) :
    Remainder H D.costs (A ∪ B) := by
  obtain ⟨m,h⟩ := pairs
  have card := card_union_le A B
  exact .matched ⟨m,matching_mono f.cross (balanced_matching h s.independent sub
    subset_union_left (by omega))⟩

theorem Frontier.advance (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (part : Trim G A B ∨ Drop D A B) :
    ∃ W' H', Frontier D X (Y \ A) W' H' := by
  rcases part with trim|d
  · exact ⟨_,_,f.keep s rem (f.matching s rem.letters trim.size trim.paired)⟩
  by_cases three : A.card = B.card + 3
  · have cover : Covered (crossing G A) D.costs (A ∪ B) := by
      cases d with
      | two size => omega
      | three _ c => exact c
      | four empty letters _ =>
        obtain ⟨a,b,c,e,o,eq⟩ := letters
        rw [empty,eq,List.toFinset_card_of_nodup o.unique] at three
        simp at three
    have sub := (crossing_mono rem.letters).trans f.cross
    exact ⟨_,_,f.keep s rem (.of_covered (cover.mono sub))⟩
  have bounds := d.bounds
  exact ⟨_,_,f.defer s rem d (by omega)⟩

theorem Run.follow (run : Run D Y Z) (f : Frontier D X Y W H) :
    ∃ W' H', Frontier D X Z W' H' := by
  induction run generalizing W H with
  | done => exact ⟨_,_,f⟩
  | step s rem piece _ ih =>
    obtain ⟨_,_,next⟩ := f.advance s rem piece
    exact ih next

theorem Run.frontier (run : Run D X Z) (opt : Optimum G X) :
    ∃ W H, Frontier D X Z W H := run.follow (opt.start D)

theorem Pending.odd (pending : Pending D X W H) (odd : Fintype.card V % 2 = 1)
    (rest : Remainder H D.costs (univ \ W)) : Covered H D.costs (univ \ W) := by
  apply rest.odd
  have even := pending.even.even
  have le := card_le_univ W
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem Frontier.complete (f : Frontier D X Y W H)
    (part : Remainder H D.costs (span G Y)) : Remainder H D.costs (univ \ W) := by
  have sub : span G Y ⊆ univ \ W := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ x,disjoint_right.mp f.sep hx⟩
  have done := part.join (disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h) f.rest
  rwa [union_sdiff_of_subset sub] at done

theorem Frontier.last_two (f : Frontier D X Y W H) (s : Stage G Y)
    (size : Y.card = (neighbors G Y).card + 2) (d : Drop D Y (neighbors G Y)) :
    ∃ W' H', Pending D X W' H' ∧ Remainder H' D.costs (univ \ W') := by
  have p := f.earlier.step f.sep (f.zone s) f.subset Subset.rfl d (Or.inl size)
  refine ⟨_,_,p,?_⟩
  rw [show univ \ (W ∪ (Y ∪ neighbors G Y)) = (univ \ W) \ span G Y by
    ext x
    simp only [mem_sdiff,mem_union,span]
    tauto]
  exact f.tighten

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevEvenOrder -/
/-! At even order, the deferred pieces are used only for their
balanced covers. The restoration argument is reserved for odd order. -/

namespace OMA.S_wp_representation_c2
open Finset Surplus

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem SemiTransitive.even_bound (D : SemiTransitive G)
    (hn : 4 ≤ Fintype.card V) (even : Fintype.card V % 2 = 0) :
    WithinBound G := by
  obtain ⟨X,Y,opt,run,_⟩ := reduction D
  obtain ⟨W,H,f⟩ := run.frontier opt
  exact run.terminal.even_word f.portions (k:=Fintype.card V / 2) (by omega) (by omega)

theorem Represents.even_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (even : Fintype.card V % 2 = 0) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out :=
  hw.orientation.even_bound hn even

end OMA.S_wp_representation_c2

/- KitaevBipartiteOrder -/
/-!
# Ordering independent letters within bipartite rounds

Nonneighbors advance before the distinguished vertex and neighbors
afterwards. Within each block, larger neighborhoods advance first.
Reverse ties in one designated round.
-/

namespace OMA.S_wp_representation_c2.Bipartite
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {a b i j : V}

private def nbr (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)
private def gap (G : SimpleGraph V) (x : V) := Fintype.card V - (nbr G x).card
private def tie (j i x : V) :=
  let u := (Fintype.equivFin V x).val
  if i = j then Fintype.card V - u else u
private def rank (G : SimpleGraph V) (j i x : V) :=
  gap G x * (Fintype.card V + 1) + tie j i x

def width (V : Type) [Fintype V] := (Fintype.card V + 1) * (Fintype.card V + 1)

def turn (G : SimpleGraph V) (j i x : V) : ℕ :=
  rank G j i x + if G.Adj x i then width V + 1 else 0

private theorem tie_le (j i x : V) : tie j i x ≤ Fintype.card V := by
  have := (Fintype.equivFin V x).isLt
  simp only [tie]
  split <;> omega

private theorem rank_lt (G : SimpleGraph V) (j i x : V) : rank G j i x < width V := by
  have h := Nat.mul_le_mul_right (Fintype.card V + 1)
    (show gap G x + 1 ≤ Fintype.card V + 1 by unfold gap; omega)
  rw [Nat.add_mul,one_mul] at h
  have := tie_le j i x
  unfold rank width
  omega

theorem nonadjacent (j : V) (h : ¬G.Adj a i) : turn G j i a < width V := by
  simpa [turn,h] using rank_lt G j i a

theorem adjacent (j : V) (h : G.Adj a i) : width V < turn G j i a := by
  rw [turn,if_pos h]
  omega

theorem bound (G : SimpleGraph V) (j i a : V) : turn G j i a < 2*width V + 1 := by
  have := rank_lt G j i a
  unfold turn
  split <;> omega

private theorem larger (sub : nbr G b ⊂ nbr G a) (j i : V) :
    rank G j i a < rank G j i b := by
  have bound := card_le_univ (nbr G a)
  have lt := card_lt_card sub
  have diff : gap G a + 1 ≤ gap G b := by unfold gap; omega
  have h := Nat.mul_le_mul_right (Fintype.card V + 1) diff
  rw [Nat.add_mul,one_mul] at h
  have := tie_le j i a
  unfold rank
  omega

theorem earlier (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (has : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y)
    (hj : j ∉ A) (hi : i ∉ A) (ne : i ≠ j) (hb : b ∈ A) (ab : a ≠ b) :
    ∃ z ∉ A, turn G j z a < turn G j z b := by
  by_cases sub : nbr G b ⊆ nbr G a
  · by_cases eq : nbr G b = nbr G a
    · have same (z : V) : G.Adj b z ↔ G.Adj a z := by
        simpa [nbr] using (show z ∈ nbr G b ↔ z ∈ nbr G a by rw [eq])
      have diff : (Fintype.equivFin V a).val ≠ (Fintype.equivFin V b).val :=
        fun e => ab ((Fintype.equivFin V).injective (Fin.ext e))
      have ax := (Fintype.equivFin V a).isLt
      have bx := (Fintype.equivFin V b).isLt
      rcases lt_or_gt_of_ne diff with h|h
      · refine ⟨i,hi,?_⟩
        simp only [turn,rank,gap,eq,same,tie,if_neg ne]
        omega
      refine ⟨j,hj,?_⟩
      simp only [turn,rank,gap,eq,same,tie,ite_true]
      omega
    obtain ⟨z,hz,e⟩ := has b hb
    have ea : G.Adj a z := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,e⟩))).2
    exact ⟨z,hz,by simp only [turn,if_pos e,if_pos ea]
                   exact Nat.add_lt_add_right (larger (ssubset_of_subset_of_ne sub eq) j z) _⟩
  obtain ⟨z,hz,no⟩ := not_subset.mp sub
  have eb := (mem_filter.mp hz).2
  have ea : ¬G.Adj a z := fun e => no (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact ⟨z,fun h => ind b hb z h eb,(nonadjacent j ea).trans (adjacent j eb)⟩

end
end OMA.S_wp_representation_c2.Bipartite

/- KitaevBipartiteRoute -/
/-!
# A cyclic sequence of bipartite rounds

In a round based at i, start with i a unit behind the other letters.
Advance the nonneighbors in A, then i, then the neighbors in A, then i.
The transition to the next round takes care of the other outside letters.
-/

namespace OMA.S_wp_representation_c2.Bipartite
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {i j z x y : V}

structure Flat (G : SimpleGraph V) (A : Finset V) (D F : Costs V) : Prop extends Normalized G A D F where
  outside : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → F.c x y ≠ 0

omit [DecidableEq V] in
theorem Flat.independent (H : Flat G A D F) (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) :
    ¬ G.Adj a b := by
  intro e
  have := H.between a ha b hb e.ne
  have := H.source a ha b e
  omega

omit [DecidableEq V] in
private theorem Flat.missing (H : Flat G A D F) (hx : x ∈ A) (hi : i ∉ A)
    (e : ¬G.Adj x i) : F.c x i = 2 := by
  rw [H.adjusted x hx i hi]
  apply if_neg
  rintro ⟨w,hw,zero⟩
  have nw : w ∉ A := fun h => H.independent x hx w h hw
  exact H.outside w nw i hi (fun h => e (h ▸ hw)) zero

def state (G : SimpleGraph V) (A : Finset V) (j i : V) (t k : ℕ) (x : V) : ℕ :=
  if x ∈ A then if turn G j i x < k then t+2 else t+1
  else if x = i then if k ≤ width V then t else if k ≤ 2*width V+1 then t+1 else t+2
  else t+1

def base (i : V) (t : ℕ) (x : V) := if x = i then t else t+1

theorem first (G : SimpleGraph V) (j : V) (hi : i ∉ A) (t : ℕ) :
    state G A j i t 0 = base i t := by
  funext x
  by_cases e : x = i
  · simp [state,base,e,hi]
  simp [state,base,e]

private theorem ordered (G : SimpleGraph V) (A : Finset V) (j i : V) (t k : ℕ) (x : V) :
    state G A j i t k x ≤ state G A j i t (k+1) x := by
  unfold state
  split_ifs <;> omega

private theorem legal (H : Flat G A D F) (hi : i ∉ A) (j : V) (t k : ℕ) :
    F.Legal (state G A j i t k) := by
  intro x y
  by_cases ne : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · rw [H.between y hy x hx (Ne.symm ne)]
      simp only [state,if_pos hx,if_pos hy]
      split_ifs <;> omega
    have pos : 1 ≤ F.c x y := by rw [H.adjusted x hx y hy]; split <;> decide
    by_cases e : y = i
    · subst y
      simp only [state,if_pos hx,if_neg hi,ite_true]
      by_cases edge : G.Adj x i
      · have := adjacent j edge
        split_ifs <;> omega
      have := H.missing hx hi edge
      split_ifs <;> omega
    simp only [state,if_pos hx,if_neg hy,if_neg e]
    split <;> omega
  by_cases hy : y ∈ A
  · have := bound G j i y
    simp only [state,if_neg hx,if_pos hy]
    split_ifs <;> omega
  have := H.outside x hx y hy ne
  by_cases e : x = i
  · have n : y ≠ i := fun h => ne (e.trans h.symm)
    simp only [state,if_neg hx,if_neg hy,if_pos e,if_neg n]
    split_ifs <;> omega
  simp only [state,if_neg hx,if_neg hy,if_neg e]
  split_ifs <;> omega

private theorem cuts (H : Flat G A D F) (hi : i ∉ A) (j : V) (t k : ℕ) :
    ∃ w, F.Walk (base i t) (state G A j i t k) w ∧
      ∀ m ≤ k, Hit (base i t) w (state G A j i t m) := by
  induction k with
  | zero =>
    have hl := legal H hi j t 0
    rw [first G j hi] at hl
    refine ⟨[],by simp [Walk,first G j hi,hl],?_⟩
    intro m hm
    rw [show m = 0 by omega,first G j hi]
    exact Hit.end_of (after_nil _)
  | succ k ih =>
    obtain ⟨w,hw,seen⟩ := ih
    obtain ⟨s,hs⟩ := F.walk (legal H hi j t k) (legal H hi j t (k+1)) (ordered G A j i t k)
    refine ⟨w ++ s,F.join hw hs,fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact Hit.end_of (F.join hw hs).1
    exact (seen m (by omega)).left s

def Round (G : SimpleGraph V) (A : Finset V) (j : V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, ∀ k ≤ 2*width V+2, Hit h w (state G A j i t k)

theorem round (H : Flat G A D F) (hi : i ∉ A) (hz : z ∉ A) (ne : i ≠ z) (j : V) (t : ℕ) :
    ∃ w, F.Walk (base i t) (base z (t+1)) w ∧ Round G A j (base i t) w i := by
  obtain ⟨w,hw,seen⟩ := cuts H hi j t (2*width V+2)
  have hl := legal H hz j (t+1) 0
  rw [first G j hz] at hl
  have le (x : V) : state G A j i t (2*width V+2) x ≤ base z (t+1) x := by
    by_cases h : x = z
    · subst x
      simp [state,base,hz,ne.symm]
    simp only [state,base,if_neg h]
    split_ifs <;> omega
  obtain ⟨s,hs⟩ := F.walk (legal H hi j t _) hl le
  exact ⟨w ++ s,F.join hw hs,t,fun k h => (seen k h).left s⟩

end
end OMA.S_wp_representation_c2.Bipartite

/- KitaevAssignment -/
/-!
# A single short visit

Start from the comparable pair itself. The insertion average pays for
each additional full visit, so no linear extension is required.
-/

namespace OMA.S_wp_representation_c2.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {u v : V}

theorem comparable (H : Normalized G A D F) (hu : u ∉ A) (hv : v ∉ A)
    (ne : u ≠ v) (zero : F.c v u = 0) {k : ℕ} (budget : (univ \ A).card ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  let B := univ \ A
  let S := B.erase u
  have hbu : u ∈ B := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  have hvs : v ∈ S := mem_erase.mpr ⟨ne.symm,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
  have hus : u ∉ S := notMem_erase _ _
  have uniq : [u,v].Nodup := by simp [ne]
  have fresh (x : V) (hx : x ∈ S.erase v) : x ∉ [u,v] := by
    obtain ⟨nv,hx⟩ := mem_erase.mp hx
    simp [nv, (mem_erase.mp hx).1]
  have start : price G S F [u,v] = 0 := by simp [price,cost,step,hus,zero]
  have num : countIn S [u,v] = 1 := by simp [countIn,hus,hvs]
  obtain ⟨ys,uy,mem,_,card,small⟩ := fill_vertices (r:=1) H.graph
    (erase_subset v S) fresh uniq le_rfl (by omega)
  have cover (x : V) : x ∈ ys ↔ x ∉ A := by
    rw [mem,mem_erase,List.mem_cons,List.mem_singleton]
    by_cases e : x = u
    · simp [e,hu]
    by_cases e' : x = v
    · simp [e',hv]
    simp [S,B,e,e']
  have skip (y : V) (hy : y ∉ S) (ny : y ∉ A) (a : V) (ha : a ∈ A)
      (no : ¬G.Adj a y) (j : V) (e : G.Adj a j) : j ∈ S := by
    have eq : y = u := by
      by_contra h
      exact hy (mem_erase.mpr ⟨h,mem_sdiff.mpr ⟨mem_univ _,ny⟩⟩)
    have nj : j ∉ A := by
      intro hj
      have := H.between a ha j hj e.ne
      have := H.source a ha j e
      omega
    exact mem_erase.mpr ⟨fun h => no ((h.trans eq.symm) ▸ e),mem_sdiff.mpr ⟨mem_univ _,nj⟩⟩
  rw [card_erase_of_mem hvs,show S.card = B.card - 1 from card_erase_of_mem hbu] at card
  change B.card ≤ k at budget
  have large := card_pos.mpr (show S.Nonempty from ⟨v,hvs⟩)
  rw [show S.card = B.card - 1 from card_erase_of_mem hbu] at large
  have paid : price G S F ys + 2 ≤ k := by omega
  cases ys with
  | nil => exact (List.not_mem_nil ((cover u).mpr hu)).elim
  | cons x xs => exact short_word H skip x xs uy cover paid

end
end OMA.S_wp_representation_c2.OpenList

/- KitaevBipartite -/
/-! The empty remainder at surplus one, including the case in which
the normalized order has no comparable outside letters. -/

namespace OMA.S_wp_representation_c2.Bipartite
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {i j z x y : V}
    {h : V → ℕ} {w : List V}

private theorem chain (H : Flat G A D F) (j z : V) (hz : z ∉ A)
    (t : ℕ) (i : V) (xs : List V) (un : (i :: xs).Nodup)
    (outside : ∀ x ∈ i :: xs, x ∉ A) (last : z ∉ xs) (endpt : xs = [] → i ≠ z) :
    ∃ w, F.Walk (base i t) (base z (t + (i :: xs).length)) w ∧
      ∀ x ∈ i :: xs, Round G A j (base i t) w x := by
  induction xs generalizing i t with
  | nil =>
    obtain ⟨w,hw,r⟩ := round H (outside i List.mem_cons_self) hz (endpt rfl) j t
    exact ⟨w,hw,fun x hx => by rwa [List.mem_singleton.mp hx]⟩
  | cons v vs ih =>
    have out (x) (hx : x ∈ v :: vs) := outside x (List.mem_cons_of_mem _ hx)
    obtain ⟨nn,unique⟩ := List.nodup_cons.mp un
    have ne : i ≠ v := fun e => nn (List.mem_cons.mpr (.inl e))
    obtain ⟨w,hw,r⟩ := round H (outside i List.mem_cons_self) (out v List.mem_cons_self) ne j t
    obtain ⟨p,hp,rest⟩ := ih (t+1) v unique out
      (fun h => last (List.mem_cons_of_mem _ h)) (fun _ e => last (List.mem_cons.mpr (.inl e.symm)))
    have eq : t + (i :: v :: vs).length = t + 1 + (v :: vs).length := by simp; omega
    rw [eq]
    refine ⟨w ++ p,F.join hw hp,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · obtain ⟨s,seen⟩ := r
      exact ⟨s,fun k hk => (seen k hk).left p⟩
    obtain ⟨s,seen⟩ := rest x hx
    exact ⟨s,fun k hk => (seen k hk).right hw.1⟩

private theorem cross (hx : x ∈ A) (hy : y ∉ A) (visit : Round G A j h w y)
    (alt : Alternates x y w) : G.Adj x y := by
  by_contra no
  obtain ⟨s,seen⟩ := visit
  have e := (seen (width V) (by omega)).spread (seen _ le_rfl) alt
  have a := nonadjacent j no
  have b : turn G j y x < 2*width V+2 := by omega
  have c : ¬2*width V+2 ≤ width V := by omega
  have d : ¬2*width V+2 ≤ 2*width V+1 := by omega
  simp only [state,if_pos hx,if_neg hy,ite_true,if_pos a,if_pos b,
    if_neg c,if_neg d,le_refl] at e
  omega

private theorem separated (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y)
    (p : Round G A j h w x) (q : Round G A j h w y) (alt : Alternates x y w) : False := by
  obtain ⟨s,seen⟩ := p
  obtain ⟨u,other⟩ := q
  have e := (other 0 (by omega)).spread (seen 0 (by omega)) alt
  rw [first G j hy,first G j hx] at e
  simp only [base,if_neg ne,if_neg ne.symm,ite_true] at e
  omega

private theorem ahead (H : Flat G A D F) (has : ∀ a ∈ A, ∃ z ∉ A, G.Adj a z)
    (hj : j ∉ A) (hi : i ∉ A) (ne : i ≠ j)
    (all : ∀ v ∉ A, Round G A j h w v) (hx : x ∈ A) (hy : y ∈ A) (diff : x ≠ y) :
    ∃ g, Hit h w g ∧ g x = g y + 1 := by
  obtain ⟨z,hz,small⟩ := earlier H.independent has hj hi ne hy diff
  obtain ⟨s,seen⟩ := all z hz
  have b := bound G j z y
  refine ⟨_,seen (turn G j z y) (by omega),?_⟩
  simp [state,hx,hy,small]

theorem word (H : Flat G A D F) (has : ∀ a ∈ A, ∃ z ∉ A, G.Adj a z)
    (large : 2 ≤ (univ \ A).card) :
    ∃ out : List V, (∀ x, out.count x = (univ \ A).card) ∧ Represents G out := by
  let B := univ \ A
  obtain ⟨j,hj,i,hi,ne⟩ := one_lt_card.mp (show 1 < B.card from large)
  have nj := (mem_sdiff.mp hj).2
  have ni := (mem_sdiff.mp hi).2
  have mem (x : V) : x ∈ B.toList ↔ x ∉ A := by simp [B]
  have len : B.toList.length = B.card := length_toList _
  have unique := B.nodup_toList
  change 2 ≤ B.card at large
  generalize B.toList = xs at mem len unique
  cases xs with
  | nil => simp at len; omega
  | cons v vs =>
    have outside (x) := (mem x).mp
    have nv := outside v List.mem_cons_self
    have long : vs ≠ [] := by intro h; simp [h] at len; omega
    obtain ⟨w,walk,visits⟩ := chain H j v nv 0 v vs unique outside
      (List.nodup_cons.mp unique).1 (fun e => (long e).elim)
    have all (x) (hx : x ∉ A) := visits x ((mem x).mpr hx)
    have count (x : V) : w.count x = B.card := by
      have e := congrFun walk.1 x
      simp only [after,base,zero_add,len] at e
      split at e <;> omega
    refine ⟨w,count,fun x => List.count_pos_iff.mp (by rw [count]; omega),?_⟩
    intro x y diff
    rw [← alternates_iff diff]
    refine ⟨fun alt => ?_,fun e => F.edge_alternates walk x y ((H.graph x y diff).mpr e)⟩
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · obtain ⟨g,p,a⟩ := ahead H has nj ni ne.symm all hx hy diff
        obtain ⟨f,q,b⟩ := ahead H has nj ni ne.symm all hy hx diff.symm
        have := p.spread q alt
        omega
      exact cross hx hy (all y hy) alt
    by_cases hy : y ∈ A
    · exact (cross hy hx (all x hx) (fun l m r e => (alt l m r e).symm)).symm
    exact (separated hx hy diff (all x hx) (all y hy) alt).elim

end
end OMA.S_wp_representation_c2.Bipartite

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical

theorem Optimum.one_empty {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (h : Optimum G A) (one : A.card = (neighbors G A).card + 1)
    (empty : ¬(univ \ (A ∪ neighbors G A)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  have eq : univ \ A = neighbors G A := by
    ext x
    constructor
    · intro hx
      by_contra no
      exact empty ⟨x,mem_sdiff.mpr ⟨mem_univ _,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hx).2 no⟩⟩
    intro hx
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp h.disjoint hx⟩
  have num := card_sdiff_of_subset (subset_univ A)
  rw [eq,card_univ] at num
  have le := card_le_univ A
  have size : 2 ≤ (neighbors G A).card := by omega
  have ne := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) size)
  have half : (univ \ A).card = Fintype.card V / 2 := by rw [eq]; omega
  rcases h.one_normalized one ne D hn with word|⟨F,norm⟩
  · exact word
  by_cases flat : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → F.c x y ≠ 0
  · have sub : neighborsIn G A (neighbors G A) ⊆ A := filter_subset _ _
    have full : neighborsIn G A (neighbors G A) = A :=
      eq_of_subset_of_card_le sub (by have := h.strict_hall _ (Subset.refl _) ne; omega)
    have has (x) (hx : x ∈ A) : ∃ y ∉ A, G.Adj x y := by
      rw [← full] at hx
      obtain ⟨_,y,hy,e⟩ := mem_within.mp hx
      exact ⟨y,disjoint_right.mp h.disjoint hy,e.symm⟩
    rw [← half]
    exact Bipartite.word (D:=D.costs) (F:=F) ⟨norm,flat⟩ has (by rw [eq]; exact size)
  push Not at flat
  obtain ⟨x,hx,y,hy,ne',zero⟩ := flat
  exact OpenList.comparable norm hy hx ne'.symm zero half.le

end OMA.S_wp_representation_c2.Surplus

/- KitaevOne -/
/-! Kitaev's half-order bound when every independent set has surplus
at most one. The input word can have unequal multiplicities. -/

namespace OMA.S_wp_representation_c2
open Finset Surplus

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem Surplus.Optimum.one_word {A : Finset V} (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  by_cases ne : (univ \ (A ∪ neighbors G A)).Nonempty
  · exact h.one_nonempty one ne D hn
  exact h.one_empty one ne D hn

theorem Represents.one_surplus (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (small : ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) →
      X.card ≤ (neighbors G X).card + 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨X,h⟩ := exists_optimum G
  by_cases e : X.card = (neighbors G X).card + 1
  · exact h.one_word e hw.orientation hn
  apply hw.zero_surplus hn
  intro Y _
  have := small X h.independent
  have := h.maximal Y
  omega

end OMA.S_wp_representation_c2

/- KitaevAdmissible -/
/-! For an admissible set, start with any one of the remaining tours.
If no tour remains, odd order forces the original surplus to be one. -/

namespace OMA.S_wp_representation_c2.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {R P Q : Finset V}

private def Seed (D : SemiTransitive G) (R : Finset V) :=
  ∃ T : Tour V, T.nodes.Nodup ∧ 2 ≤ T.nodes.length ∧ T.price D.costs ≤ T.nodes.length / 2 ∧
    T.nodes.toFinset ⊆ R ∧ D.EvenCover (R \ T.nodes.toFinset)

private theorem Seed.more (h : Seed D P) (dj : Disjoint P Q) (even : D.EvenCover Q) :
    Seed D (P ∪ Q) := by
  obtain ⟨T,un,big,cost,sub,rest⟩ := h
  refine ⟨T,un,big,cost,sub.trans subset_union_left,?_⟩
  have eq : (P ∪ Q) \ T.nodes.toFinset = (P \ T.nodes.toFinset) ∪ Q := by
    ext x
    have a : x ∈ Q → x ∉ T.nodes.toFinset := fun hx ht => disjoint_left.mp dj (sub ht) hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact .join (dj.mono_left sdiff_subset) rest even

private theorem seed_of_even (even : D.EvenCover R) (ne : R.Nonempty) : Seed D R := by
  induction even with
  | empty => simp at ne
  | @balanced P h =>
    obtain ⟨T,m,un,mem,len,_,cost⟩ := h.tour
    have eq : T.nodes.toFinset = P := by ext x; rw [List.mem_toFinset,mem]
    have := card_pos.mpr ne
    rw [← eq,List.toFinset_card_of_nodup un] at this
    refine ⟨T,un,by omega,by omega,eq.subset,?_⟩
    rw [eq,sdiff_self]
    exact .empty
  | join dj left right ih jh =>
    rcases union_nonempty.mp ne with l|r
    · exact (ih l).more dj right
    rw [union_comm]
    exact (jh r).more dj.symm left

private theorem seed_of_portions (h : Portions D R) (ne : R.Nonempty) : Seed D R := by
  cases h with
  | even e => exact seed_of_even e ne
  | @odd T m S g dj rest =>
    have := g.positive
    have := g.size
    have := g.cheap
    refine ⟨T,g.unique,by omega,by omega,subset_union_left,?_⟩
    rwa [union_sdiff_cancel_left dj]

variable [Fintype V] {X Y : Finset V}

theorem admissible_finish (opt : Optimum G X) (run : Run D X Y)
    (hn : 4 ≤ Fintype.card V) (odd : Fintype.card V % 2 = 1)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (lo : (neighbors G Y).card + 1 ≤ Y.card) (hi : Y.card ≤ (neighbors G Y).card + 2)
    (ad : Admissible D.costs Y) (part : Portions D (univ \ (Y ∪ neighbors G Y))) :
    WithinBound G := by
  have ne := card_pos.mp (show 0 < Y.card by omega)
  have hs := degree_bound degree run.subset ne
  by_cases out : (univ \ (Y ∪ neighbors G Y)).Nonempty
  · obtain ⟨T,un,size,cost,inside,rest⟩ := seed_of_portions part out
    obtain ⟨g,pot⟩ := ad
    obtain ⟨_,matrix⟩ := source_shift D ne g pot
    obtain ⟨_,norm⟩ := matrix.normalize (card_pos.mp (by omega))
    exact OpenList.omit_even (e:=1) norm hs (by omega) lo T un size inside (by omega) rest
  have eq : Y ∪ neighbors G Y = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra h
    exact out ⟨v,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have same : Y = X := by
    refine Subset.antisymm run.subset ?_
    intro x hx
    have h : x ∈ Y ∪ neighbors G Y := eq.symm ▸ mem_univ x
    rcases mem_union.mp h with m|m
    · exact m
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp m
    exact (opt.independent a (run.subset ha) x hx e).elim
  have total := card_union_of_disjoint run.terminal.toStage.disjoint
  rw [eq,card_univ] at total
  have one : Y.card = (neighbors G Y).card + 1 := by omega
  rw [same] at one
  exact opt.one_word one D hn

end
end OMA.S_wp_representation_c2.Surplus

/- KitaevExtension -/
/-!
# Moving words to and from a vertex deletion

Filtering deletes one letter. An injective change of alphabet preserves
alternation. To extend a uniform word it then suffices to check the new
letter's count and its alternations with the old letters.
-/

namespace OMA.S_wp_representation_c2
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {S : Finset V} {x y : V} {w z : List V} {k : ℕ}

theorem alternates_map (f : V → W) (hf : Function.Injective f) :
    Alternates (f x) (f y) (w.map f) ↔ Alternates x y w := by
  constructor
  · intro h p q r eq
    have := h (p.map f) (q.map f) (r.map f) (by rw [eq,List.map_append,List.map_append])
    simpa only [List.count_map_of_injective q f hf] using this
  intro h p q r eq
  obtain ⟨pq,r',hw,hpq,_⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨p',q',hpq',_,hq⟩ := List.map_eq_append_iff.mp hpq
  rw [← hq,List.count_map_of_injective q' f hf,List.count_map_of_injective q' f hf]
  exact h p' q' r' (by rw [hw,hpq'])

theorem OnSet.extend (old : OnSet G S k w) (fresh : x ∉ S)
    (keep : z.filter (fun v => decide (v ≠ x)) = w) (copies : z.count x = k)
    (incident : ∀ y ∈ S, Alternates x y z ↔ G.Adj x y) :
    OnSet G (insert x S) k z := by
  let test := fun v => decide (v ≠ x)
  have yes (v) (hv : v ∈ S) : test v := decide_eq_true (fun e => fresh (e ▸ hv))
  constructor
  · intro v hv
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    apply old.inside
    rw [← keep]
    exact List.mem_filter.mpr ⟨hv,decide_eq_true eq⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact copies
    have hc := old.copies _ h
    change z.filter test = w at keep
    rwa [← keep,List.count_filter (yes v h)] at hc
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|huS
  · exact incident v ((mem_insert.mp hv).resolve_left ne.symm)
  rcases mem_insert.mp hv with eq|hvS
  · subst x
    have flip : Alternates u v z ↔ Alternates v u z :=
      ⟨fun h a b c e => (h a b c e).symm,fun h a b c e => (h a b c e).symm⟩
    rw [flip,G.adj_comm,incident u huS]
  change z.filter test = w at keep
  rw [← alternates_filter test (yes u huS) (yes v hvS),keep,old.adj u huS v hvS ne]

omit [DecidableEq V] in
private theorem first_occurrence (hy : y ∈ w) :
    ∃ p q, w = p ++ y :: q ∧ y ∉ p := by
  classical
  induction w with
  | nil => exact (List.not_mem_nil hy).elim
  | cons v vs ih =>
    by_cases eq : v = y
    · exact ⟨[],vs,by simp [eq],by simp⟩
    obtain ⟨p,q,h,notin⟩ := ih ((List.mem_cons.mp hy).resolve_left (Ne.symm eq))
    exact ⟨v :: p,q,by simp [h],by simp [notin,Ne.symm eq]⟩

theorem two_occurrences (hy : 2 ≤ w.count y) :
    ∃ p q r, w = p ++ y :: (q ++ y :: r) ∧ y ∉ p ∧ y ∉ q := by
  obtain ⟨p,t,rfl,np⟩ := first_occurrence (List.count_pos_iff.mp (by omega : 0 < w.count y))
  rw [List.count_append,List.count_eq_zero_of_not_mem np,List.count_cons_self] at hy
  obtain ⟨q,r,rfl,nq⟩ := first_occurrence (List.count_pos_iff.mp (by omega : 0 < t.count y))
  exact ⟨p,q,r,rfl,np,nq⟩


namespace CopyLetter

def beforeEach (x y : V) : List V → List V
  | [] => []
  | a :: vs => if a = y then x :: a :: beforeEach x y vs else a :: beforeEach x y vs

theorem keep (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).filter (fun a => decide (a ≠ x)) = w := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      rw [beforeEach,if_pos (rfl : y = y)]
      simp only [List.filter_cons,ih n]
      simp [ne.symm]
    rw [beforeEach,if_neg e]
    simp only [List.filter_cons,ih n]
    simp [fresh]

theorem count (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).count x = w.count y := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      simp [beforeEach,ne.symm,ih n]
    simp [beforeEach,e,fresh,ih n]

theorem remove_eq (nx : x ∉ w) : w.filter (fun a => decide (a ≠ x)) = w :=
  List.filter_eq_self.mpr fun _ h => decide_eq_true (fun eq => nx (eq ▸ h))

end CopyLetter

namespace Surplus

def deletion (G : SimpleGraph V) (x : V) : SimpleGraph {v : V // v ≠ x} where
  Adj u v := G.Adj u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def Deletions (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ x : V, ∃ w : List {v : V // v ≠ x}, (∀ z, w.count z = k) ∧ Represents (deletion G x) w

theorem Deletions.word [Fintype V] (h : Deletions G k) (x : V) :
    ∃ w, OnSet G (univ.erase x) k w := by
  obtain ⟨w,copies,rep⟩ := h x
  let f : {v : V // v ≠ x} → V := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  refine ⟨w.map f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact mem_erase.mpr ⟨v.property,mem_univ _⟩
  · intro y hy
    let z : {v : V // v ≠ x} := ⟨y,(mem_erase.mp hy).1⟩
    exact (List.count_map_of_injective w f inj z).trans (copies z)
  intro y hy z hz ne
  let a : {v : V // v ≠ x} := ⟨y,(mem_erase.mp hy).1⟩
  let b : {v : V // v ≠ x} := ⟨z,(mem_erase.mp hz).1⟩
  have ab : a ≠ b := fun e => ne (congrArg f e)
  exact (alternates_map (w := w) (x := a) (y := b) f inj).trans
    ((alternates_iff ab).trans (rep.edges a b ab))

end Surplus

theorem Represents.delete (hw : Represents G w) (x : V) :
    ∃ ys, Represents (Surplus.deletion G x) ys := by
  let p := fun v => decide (v ≠ x)
  let z := w.filter p
  have nz (a) (ha : a ∈ z) : a ≠ x := of_decide_eq_true (List.mem_filter.mp ha).2
  let ys := z.attachWith (· ≠ x) nz
  let f : {v : V // v ≠ x} → V := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  have eq : ys.map f = z := List.attachWith_map_subtype_val nz
  refine ⟨ys,?_,?_⟩
  · intro v
    have h : f v ∈ ys.map f := by
      rw [eq]
      exact List.mem_filter.mpr ⟨hw.covers _,decide_eq_true v.property⟩
    obtain ⟨u,hu,he⟩ := List.mem_map.mp h
    exact inj he ▸ hu
  intro u v ne
  rw [← alternates_iff ne,← alternates_map f inj,eq]
  exact (alternates_filter p (decide_eq_true u.property) (decide_eq_true v.property)).trans
    ((alternates_iff (inj.ne ne)).trans (hw.edges _ _ (inj.ne ne)))

end
end OMA.S_wp_representation_c2

/- KitaevTwin -/
/-!
# Restoring a nonadjacent twin

Replace each occurrence of the partner by a pair. Reverse the first
pair so the partners do not alternate. Erasing either one recovers the
old word up to a transposition of the alphabet.
-/

namespace OMA.S_wp_representation_c2
open Finset CopyLetter
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} {w : List V} {k : ℕ}

private theorem swapped (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).filter (fun a => decide (a ≠ y)) = w.map (Equiv.swap x y) := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      rw [beforeEach,if_pos (rfl : y = y)]
      simp only [List.filter_cons,ih n]
      simp [ne]
    rw [beforeEach,if_neg e]
    simp only [List.filter_cons,ih n]
    simp [e,Equiv.swap_apply_of_ne_of_ne fresh e]

private theorem unchanged (nx : x ∉ w) (ny : y ∉ w) : w.map (Equiv.swap x y) = w := by
  refine Eq.trans (List.map_congr_left ?_) (List.map_id w)
  exact fun a ha => Equiv.swap_apply_of_ne_of_ne (fun e => nx (e ▸ ha)) (fun e => ny (e ▸ ha))

theorem OnSet.twin (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S) (hy : y ∈ S)
    (twin : ∀ v ∈ S, G.Adj x v ↔ G.Adj y v) :
    ∃ z, OnSet G (insert x S) k z := by
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  obtain ⟨p,q,r,rfl,np,nq⟩ := two_occurrences (hk.trans_eq (old.copies y hy).symm)
  have px : x ∉ p := fun h => nx (old.inside x (by simp [h]))
  have qx : x ∉ q := fun h => nx (old.inside x (by simp [h]))
  have rx : x ∉ r := fun h => nx (old.inside x (by simp [h]))
  let z := p ++ y :: x :: (q ++ x :: y :: beforeEach x y r)
  refine ⟨z,old.extend nx ?_ ?_ ?_⟩
  · simp only [z,List.filter_append,List.filter_cons,remove_eq px,remove_eq qx,keep ne rx]
    simp [ne.symm]
  · have copies := old.copies y hy
    simp only [z,List.count_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
      List.count_eq_zero_of_not_mem px,List.count_eq_zero_of_not_mem qx,
      List.count_eq_zero_of_not_mem np,List.count_eq_zero_of_not_mem nq,count ne rx] at copies ⊢
    omega
  intro v hv
  rw [twin _ hv]
  by_cases e : v = y
  · subst v
    constructor
    · intro h
      have sep := ((alternates_iff ne).mp h).1
      exact (nq (sep (p ++ [y]) q (y :: beforeEach x y r) (by simp [z]))).elim
    exact fun e => (e.ne rfl).elim
  have vx : v ≠ x := fun h => nx (h ▸ hv)
  have eq : z.filter (fun a => decide (a ≠ y)) =
      (p ++ y :: (q ++ y :: r)).map (Equiv.swap x y) := by
    simp only [z,List.filter_append,List.filter_cons,remove_eq np,remove_eq nq,swapped ne rx,
      List.map_append,List.map_cons,unchanged px np,unchanged qx nq]
    simp [ne]
  have alt := alternates_map (w := p ++ y :: (q ++ y :: r))
    (x := y) (y := v) (Equiv.swap x y) (Equiv.swap x y).injective
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne vx e] at alt
  rw [← alternates_filter (fun a => decide (a ≠ y)) (decide_eq_true ne)
    (decide_eq_true e),eq,alt,old.adj y hy v hv (Ne.symm e)]

end
end OMA.S_wp_representation_c2

/- KitaevLeaf -/
/-!
# Restoring a leaf

Place copies on both sides of its neighbor's first occurrence and before
every occurrence after the second. The two-letter projection on the
leaf and its neighbor alternates. The first two copies witness failure
of alternation with every other letter.
-/

namespace OMA.S_wp_representation_c2
open Finset CopyLetter
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} {w : List V} {k : ℕ}

namespace CopyLetter

private def Prefix (x y : V) (w : List V) :=
  ∀ p q, w = p ++ q → p.count y ≤ p.count x ∧ p.count x ≤ p.count y + 1

private theorem Prefix.alternates (h : Prefix x y w) : Alternates x y w := by
  intro p q r hw
  have := h p (q ++ r) (by rw [← List.append_assoc]; exact hw)
  have h' := h (p ++ q) r hw
  rw [List.count_append,List.count_append] at h'
  omega

private theorem Prefix.pair (h : Prefix x y w) (ne : x ≠ y) : Prefix x y (x :: y :: w) := by
  intro p q hp
  cases p with
  | nil => simp
  | cons a p =>
    obtain ⟨ha,h₁⟩ := List.cons.inj hp
    subst a
    cases p with
    | nil => simp [ne]
    | cons b p =>
      obtain ⟨hb,h₂⟩ := List.cons.inj h₁
      subst b
      have := h p q h₂
      simp only [List.count_cons_self,List.count_cons_of_ne ne,List.count_cons_of_ne ne.symm]
      omega

private def both (x y a : V) := decide (a = x ∨ a = y)

private theorem project (ne : x ≠ y) (nx : x ∉ w) :
    Prefix x y ((beforeEach x y w).filter (both x y)) := by
  induction w with
  | nil =>
    intro p q h
    have := (List.append_eq_nil_iff.mp h.symm).1
    simp [this]
  | cons a vs ih =>
    have ax : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have next := ih (fun h => nx (List.mem_cons_of_mem _ h))
    by_cases e : a = y
    · subst a
      simpa [beforeEach,both] using next.pair ne
    simpa [beforeEach,both,e,ax] using next

private theorem skip_pair (nx : x ∉ w) (ny : y ∉ w) : w.filter (both x y) = [] := by
  refine List.filter_eq_nil_iff.mpr fun a ha => ?_
  simp only [both,decide_eq_true_eq]
  exact fun h => h.elim (fun e => nx (e ▸ ha)) (fun e => ny (e ▸ ha))

end CopyLetter

theorem OnSet.leaf (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S) (hy : y ∈ S)
    (leaf : ∀ v ∈ S, G.Adj x v ↔ v = y) :
    ∃ z, OnSet G (insert x S) k z := by
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  obtain ⟨p,q,r,rfl,np,nq⟩ := two_occurrences (hk.trans_eq (old.copies y hy).symm)
  have px : x ∉ p := fun h => nx (old.inside x (by simp [h]))
  have qx : x ∉ q := fun h => nx (old.inside x (by simp [h]))
  have rx : x ∉ r := fun h => nx (old.inside x (by simp [h]))
  let z := p ++ x :: y :: x :: (q ++ y :: beforeEach x y r)
  refine ⟨z,old.extend nx ?_ ?_ ?_⟩
  · simp only [z,List.filter_append,List.filter_cons,remove_eq px,remove_eq qx,keep ne rx]
    simp [ne.symm]
  · have copies := old.copies y hy
    simp only [z,List.count_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
      List.count_eq_zero_of_not_mem px,List.count_eq_zero_of_not_mem qx,
      List.count_eq_zero_of_not_mem np,List.count_eq_zero_of_not_mem nq,count ne rx] at copies ⊢
    omega
  intro v hv
  rw [leaf v hv]
  constructor
  · intro h
    have sep := ((alternates_iff (show x ≠ v from fun e => nx (e.symm ▸ hv))).mp h).1
    exact List.mem_singleton.mp (sep p [y] (q ++ y :: beforeEach x y r) rfl)
  intro eq
  subst y
  have h := ((CopyLetter.project ne rx).pair ne).pair ne
  apply (alternates_filter (both x v) (by simp [both]) (by simp [both])).mp
  have drop₁ := skip_pair px np
  have drop₂ := skip_pair qx nq
  have first : both x v x = true := by simp [both]
  have second : both x v v = true := by simp [both]
  simpa only [z,List.filter_append,List.filter_cons,first,second,ite_true,
    drop₁,drop₂,List.nil_append] using h.alternates

end
end OMA.S_wp_representation_c2

/- KitaevIsolated -/
/-!
# The degree and twin reduction for a marked independent set

The induction hypothesis on each deletion suffices to handle an isolate,
a leaf or a nonadjacent twin. Thus omission only needs to be applied
when there are enough distinct neighbors.
-/

namespace OMA.S_wp_representation_c2
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S X : Finset V} {w : List V} {k : ℕ}

theorem OnSet.isolated (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S)
    (isolated : ∀ y ∈ S, ¬G.Adj x y) :
    ∃ z, OnSet G (insert x S) k z := by
  have fresh : x ∉ w := fun hx => nx (old.inside _ hx)
  have copies : (List.replicate k x).count x = k := by simp
  refine ⟨List.replicate k x ++ w,old.extend nx ?_ ?_ ?_⟩
  · have drop : (List.replicate k x).filter (fun a => decide (a ≠ x)) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro a ha
      simp [(List.mem_replicate.mp ha).2]
    rw [List.filter_append,drop,List.nil_append,CopyLetter.remove_eq fresh]
  · rw [List.count_append,copies,List.count_eq_zero_of_not_mem fresh,add_zero]
  intro y hy
  constructor
  · intro h
    have none : y ∉ List.replicate k x := fun he => nx ((List.mem_replicate.mp he).2 ▸ hy)
    have bound := (h [] (List.replicate k x) w rfl).1
    rw [copies,List.count_eq_zero_of_not_mem none] at bound
    omega
  exact fun e => (isolated _ hy e).elim

namespace Surplus
variable [Fintype V]

private theorem finish_deletion (hn : 4 ≤ Fintype.card V)
    (done : ∃ z, OnSet G (insert x (univ.erase x)) (Fintype.card V / 2) z) :
    WithinBound G := by
  obtain ⟨z,word⟩ := done
  rw [insert_erase (mem_univ _)] at word
  have copies (v) := word.copies v (mem_univ v)
  refine ⟨z,copies,fun v => List.count_pos_iff.mp (by rw [copies]; omega),?_⟩
  intro y v ne
  rw [← alternates_iff ne,word.adj _ (mem_univ _) _ (mem_univ _) ne]

omit [DecidableEq V] in
private theorem neighbor_iff : y ∈ neighbors G {x} ↔ G.Adj x y := by
  simp [mem_neighbors]

theorem Deletions.reduce (hn : 4 ≤ Fintype.card V)
    (h : Deletions G (Fintype.card V / 2))
    (ind : ∀ a ∈ X, ∀ b ∈ X, ¬G.Adj a b) :
    WithinBound G ∨ ((∀ a ∈ X, 2 ≤ (neighbors G {a}).card) ∧
      ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b}) := by
  have hk : 2 ≤ Fintype.card V / 2 := by omega
  by_cases large : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card
  · by_cases distinct : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b}
    · exact .inr ⟨large,distinct⟩
    push Not at distinct
    obtain ⟨a,ha,b,hb',ne,eq⟩ := distinct
    have no := ind _ ha _ hb'
    obtain ⟨w,old⟩ := h.word a
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
    refine .inl (finish_deletion hn (old.twin hk (notMem_erase _ _) hb ?_))
    intro v _
    by_cases same : v = b
    · subst v; exact iff_of_false no (G.loopless.irrefl _)
    rw [← neighbor_iff,eq,neighbor_iff]
  push Not at large
  obtain ⟨a,_,small⟩ := large
  obtain ⟨w,old⟩ := h.word a
  left
  by_cases zero : (neighbors G {a}).card = 0
  · have empty := card_eq_zero.mp zero
    refine finish_deletion hn (old.isolated hk (notMem_erase _ _) ?_)
    intro y _
    rw [← neighbor_iff,empty]
    exact notMem_empty _
  obtain ⟨b,eq⟩ := card_eq_one.mp (show (neighbors G {a}).card = 1 by omega)
  have adj : G.Adj a b := neighbor_iff.mp (by rw [eq]; exact mem_singleton_self _)
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨adj.ne.symm,mem_univ _⟩
  refine finish_deletion hn (old.leaf hk (notMem_erase _ _) hb ?_)
  intro v _
  rw [← neighbor_iff,eq,mem_singleton]

end Surplus
end
end OMA.S_wp_representation_c2

/- KitaevSharp -/
/-! When the order is odd, deletions have even order and preserve the
desired multiplicity. Otherwise the matching and the single remaining
good tour give the input to reverse restoration. -/

namespace OMA.S_wp_representation_c2
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : List V}

theorem Represents.all_deletions (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (odd : Fintype.card V % 2 = 1) : Deletions G (Fintype.card V / 2) := by
  intro x
  have size : Fintype.card {v : V // v ≠ x} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v => v = x)]
    simp
  obtain ⟨_,rep⟩ := hw.delete x
  obtain ⟨out,copies,h⟩ := rep.even_order (by omega) (by omega)
  refine ⟨out,?_,h⟩
  intro z
  have eq : Fintype.card {v : V // v ≠ x} / 2 = Fintype.card V / 2 := by omega
  refine Eq.trans ?_ ((copies z).trans eq)
  simp only [List.count_eq_countP]
  refine congrArg (fun p => List.countP p out) ?_
  funext y
  change (y.val == z.val) = decide (y = z)
  exact Bool.eq_iff_iff.mpr (by simp [Subtype.ext_iff])

theorem Represents.odd_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (odd : Fintype.card V % 2 = 1) : WithinBound G := by
  let D := hw.orientation
  obtain ⟨X,Y,opt,run,result⟩ := reduction D
  rcases (hw.all_deletions hn odd).reduce hn opt.independent with done|⟨degree,twins⟩
  · exact done
  obtain ⟨W,H,f⟩ := run.frontier opt
  have finish (part : Remainder H D.costs (span G Y)) : WithinBound G :=
    f.earlier.restore_all hn degree twins (f.earlier.odd odd (f.complete part))
  cases result with
  | matched size pairs =>
    exact finish (f.matching run.terminal.toStage Subset.rfl size pairs)
  | sources lo hi ad => exact admissible_finish opt run hn odd degree lo hi ad f.portions
  | odd _ tour => exact finish (.of_covered (tour.mono f.cross))
  | even size drop =>
    obtain ⟨_,_,pending,part⟩ := f.last_two run.terminal.toStage size drop
    exact pending.restore_all hn degree twins (pending.odd odd part)
  | large size order =>
    have ne := card_pos.mp (show 0 < Y.card by omega)
    have deg := degree_bound degree run.subset ne
    exact Last.large_surplus order run.terminal.toStage.disjoint
      (card_pos.mp (by omega)) size f.portions

/-- Every represented graph on at least four vertices has a word
in which each letter occurs exactly half the order rounded down. -/
theorem Represents.half_order (hw : Represents G w) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with even|odd
  · exact hw.even_order hn even
  exact hw.odd_order hn odd

end
end OMA.S_wp_representation_c2

open OMA.S_wp_representation_c2

theorem OMA.solution : type_of% @OMA.S_wp_representation_c2.main := by
  rintro n hn G ⟨k, hk, w, count, edges⟩
  have hw : Represents G w := by
    refine ⟨fun x => List.count_pos_iff.mp (by rw [count]; exact hk), ?_⟩
    intro x y hxy
    exact (alternate_iff_separated w x y).symm.trans (edges x y hxy).symm
  obtain ⟨out, copies, rep⟩ := hw.half_order (by simpa only [Fintype.card_fin] using hn)
  refine ⟨n / 2, by omega, le_rfl, out, by simpa only [Fintype.card_fin] using copies, ?_⟩
  intro x y hxy
  exact (rep.edges x y hxy).symm.trans (alternate_iff_separated out x y).symm
