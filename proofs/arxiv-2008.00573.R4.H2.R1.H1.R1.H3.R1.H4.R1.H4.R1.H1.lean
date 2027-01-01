import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Many degree-two vertices in the mixed step

This removes all cases with four or more degree-two vertices and a vertex
of degree at least four, unless the marked vertex has degree three.

The two strips use square steps with fresh serials, two boundary states
and repeatable payments. The remaining placements apply spherical
insertions to smaller profiles, including a possible pendant.

Uses gp1's cycle and sphere arguments, gp4's flow construction and
the insertion and tile lemmas of xa1, gp4 and gp11. The marked
formulation is from #400782.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
open Finset
namespace Flux
open Finset
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

variable {V F : Type} (L : List (Rect V F))
abbrev Side := Fin L.length × Bool × Bool
def cell (a : Side L) : V × F := ((L.get a.1).1 a.2.1,(L.get a.1).2 a.2.2)
def present (x : V) (y : F) := ∃ a, cell L a = (x,y)
theorem splitList {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  have h : univ.val.map (f ∘ l.get) = (l.map f : Multiset ℕ) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ l.get) (List.finRange l.length) = l.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List ℕ => (a : Multiset ℕ)) u
  exact (congrArg Multiset.sum h).symm

structure Pairing (T : List (Rect V F)) where
  mate : Side T → Side T
  inv : Function.Involutive mate
  same : ∀ a, cell T (mate a) = cell T a
  up : Side T → Bool
  turn : ∀ a, up (mate a) = !up a

theorem evenCells [DecidableEq V] [DecidableEq F] {L : List (Rect V F)} (D : Pairing L) (x : V) (y : F) :
    Even (L.map fun r => wt r.1 x * wt r.2 y).sum := by
  let w : Side L → ℕ := fun a => if cell L a = (x,y) then 1 else 0
  have h : (L.map fun r => wt r.1 x * wt r.2 y).sum = ∑ a, w a := by
    rw [splitList,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,cell,Prod.mk.injEq,wt]
    by_cases u : (L.get i).1 false = x <;> by_cases v : (L.get i).1 true = x <;>
      by_cases a : (L.get i).2 false = y <;> by_cases b : (L.get i).2 true = y <;>
      simp only [u,v,a,b] <;> simp
  rw [h]
  let u : Side L → ℕ := fun a => if D.up a then w a else 0
  refine ⟨∑ a, u a, ?_⟩
  calc
    _ = ∑ a, (u (D.mate a) + u a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [u,w,D.turn,D.same]
      cases D.up a <;> simp
    _ = _ := by
      rw [sum_add_distrib]
      exact congrArg (· + ∑ a, u a) (Equiv.sum_comp (D.inv.toPerm _) u)

theorem pairing {α β : Type} [Fintype α] (f : α → β) (g : β → β)
    (inv : Function.Involutive g) (up : β → Bool) (flip : ∀ a, up (g a) = !up a)
    (counts : univ.val.map f = univ.val.map (g ∘ f)) :
    ∃ b : α → α, Function.Involutive b ∧ ∀ a, f (b a) = g (f a) := by
  classical
  have hh (k : β) : Fintype.card {a // f a = k} = Fintype.card {a // (g ∘ f) a = k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hc := congrArg (Multiset.count k) counts
    rw [Multiset.count_map,Multiset.count_map] at hc
    simp only [eq_comm (a := k)] at hc
    exact hc
  let e := Equiv.ofFiberEquiv (f := f) (g := g ∘ f)
    (fun k => Fintype.equivOfCardEq (hh k))
  have he (a : α) : g (f (e a)) = f a :=
    (Fintype.equivOfCardEq (hh (f a)) ⟨a,rfl⟩).property
  have hf (a : α) : f (e a) = g (f a) := by rw [← he a,inv]
  have hk (a : α) : f (e.symm a) = g (f a) := by
    simpa using (he (e.symm a)).symm
  let b (a : α) := if up (f a) then e a else e.symm a
  have hb (a : α) : f (b a) = g (f a) := by unfold b; split <;> first | exact hf a | exact hk a
  refine ⟨b,?_,hb⟩
  intro a
  have h : up (f (b a)) = !up (f a) := by rw [hb,flip]
  change (if up (f (b a)) then e (b a) else e.symm (b a)) = a
  rw [h]
  cases u : up (f a) <;> simp [b,u]

def bag {α β : Type} (t : List α) (f : α → Multiset β) : Multiset β :=
  (t.map f).sum
@[simp] theorem bag_append {α β : Type} (a b : List α) (f : α → Multiset β) :
    bag (a++b) f = bag a f + bag b f := by simp [bag]

theorem asSum {α β : Type} [Fintype α] (f : α → β) :
    univ.val.map f = ∑ a, ({f a} : Multiset β) := by
  change _ = (univ.val.map _).sum
  generalize (@univ α _).val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m h => simp [h]

theorem bagSum {α β : Type} (t : List α) (f : α → Multiset β) :
    bag t f = ∑ i, f (t.get i) := by
  have h : univ.val.map (f ∘ t.get) = (t.map f : Multiset (Multiset β)) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ t.get) (List.finRange t.length) = t.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List (Multiset β) => (a : Multiset (Multiset β))) u
  exact (congrArg Multiset.sum h).symm

structure Tile (V F : Type) where
  rect : Rect V F
  pin : Bool → Bool → ℕ × Bool

abbrev Key (V F : Type) := (V × F) × ℕ
abbrev Signed (V F : Type) := Key V F × Bool
def rev (s : Signed V F) : Signed V F := (s.1, !s.2)
@[simp] theorem revrev (s : Signed V F) : rev (rev s) = s := by simp [rev]
namespace Tile
variable (q : Tile V F)
def port (b c : Bool) : Signed V F :=
  (((q.rect.1 b,q.rect.2 c),(q.pin b c).1),(q.pin b c).2)
def ports : Multiset (Signed V F) := univ.val.map fun p : Bool × Bool => q.port p.1 p.2
def col (ink : Key V F → Bool) (b c : Bool) : Bool :=
  if (q.port b c).2 then ink (q.port b c).1 else !(ink (q.port b c).1)
def legal (ink : Key V F → Bool) : Prop :=
  (∀ b, q.col ink b true ≠ q.col ink b false) ∧ (∀ c, q.col ink true c ≠ q.col ink false c)
end Tile

variable (T : List (Tile V F))
def board := T.map Tile.rect
def ix : Fin (board T).length ≃ Fin T.length := finCongr (List.length_map ..)
def code (a : Side (board T)) := (T.get (ix T a.1)).port a.2.1 a.2.2
theorem code_cell (a : Side (board T)) : (code T a).1.1 = cell (board T) a := by
  have h : a.1.val < (T.map Tile.rect).length := a.1.isLt
  change _ = (((T.map Tile.rect)[a.1.val]'h).1 a.2.1,((T.map Tile.rect)[a.1.val]'h).2 a.2.2)
  rw [List.getElem_map]
  rfl
theorem accounting : univ.val.map (code T) = bag T Tile.ports := by
  rw [asSum,Fintype.sum_prod_type,bagSum,← Equiv.sum_comp (ix T)]
  apply sum_congr rfl
  intro i _
  rw [Tile.ports,asSum]
  rfl

def Shut : Prop :=
  (bag T Tile.ports).Nodup ∧ bag T Tile.ports = (bag T Tile.ports).map rev

theorem ink_exists (h : Shut T) (ho : ¬ O (board T)) :
    ∃ ink, ∀ q ∈ T, Tile.legal q ink := by
  classical
  rw [Shut,← accounting] at h
  have inj : Function.Injective (code T) :=
    fun a b => (Multiset.nodup_map_iff_inj_on univ.nodup).mp h.1 a (mem_univ _) b (mem_univ _)
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  have same (a) : cell (board T) (f a) = cell (board T) a := by
    rw [← code_cell,← code_cell,eq]; rfl
  have free (a) : f a ≠ a := by
    intro ha
    have := congrArg Prod.snd (eq a)
    rw [ha] at this
    simp [rev] at this
  have H : ∃ s : Side (board T) → Bool,
      (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
      (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, f a ≠ a → s (f a) ≠ s a := by
    by_contra he
    exact ho ⟨f,hf,same,he⟩
  obtain ⟨s,sr,sc,sf⟩ := H
  let ink := fun k : Key V F => decide (∃ a, code T a = (k,true) ∧ s a = true)
  have up (a) (ha : (code T a).2 = true) : ink (code T a).1 = s a := by
    apply Bool.eq_iff_iff.mpr
    simp only [ink,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,hs⟩
      have e : b = a := inj (hb.trans (Prod.ext rfl ha.symm))
      exact e ▸ hs
    · intro hs
      exact ⟨a,Prod.ext rfl ha,hs⟩
  have read (a) : (if (code T a).2 then ink (code T a).1 else !(ink (code T a).1)) = s a := by
    split
    · exact up _ ‹_›
    · have hfa : (code T (f a)).2 = true := by rw [eq]; simp_all only [rev,Bool.not_eq_true']
      have e := up (f a) hfa
      rw [eq] at e
      change ink (code T a).1 = _ at e
      rw [e]
      have := sf a (free a)
      cases u : s (f a) <;> cases v : s a <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_false,Bool.not_true]
  refine ⟨ink,?_⟩
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  let j := (ix T).symm i
  have e (b c : Bool) : (T.get i).col ink b c = s (j,b,c) := by
    have H := read (j,b,c)
    simp only [code,j,Equiv.apply_symm_apply] at H
    exact H
  constructor
  · intro b; rw [e,e]; exact sr j b false
  · intro c; rw [e,e]; exact sc j false c

theorem Shut.even [DecidableEq V] [DecidableEq F] (h : Shut T) (x : V) (y : F) :
    Even ((board T).map fun r => wt r.1 x * wt r.2 y).sum := by
  rw [Shut,← accounting] at h
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  apply evenCells (L := board T) ⟨f,hf,?_,fun a => (code T a).2,?_⟩
  · intro a; rw [← code_cell,← code_cell,eq]; rfl
  · intro a; rw [eq]; rfl
/- The direction on a side is the direction of the exposed edge, both before
   and after the move. It is opposite to traversal around a consumed side. -/
abbrev Edge (V F : Type) := Key V F × Bool
def Edge.flip (e : Edge V F) : Edge V F := (e.1,!e.2)
def paint (t : Bool) (z : Key V F → Bool) (e : Edge V F) : Bool :=
  if t && !e.2 then !(z e.1) else z e.1
namespace Tile
variable (q : Tile V F)
def edge (b c : Bool) : Edge V F :=
  ((q.port b c).1, (q.port b c).2 == (b == c))
def flat (w : Edge V F → Bool) := ∀ b c, w (q.edge b c) = w (q.edge false false)
theorem flat_of_legal {z : Key V F → Bool} (h : q.legal z) : q.flat (paint true z) := by
  have e (b c : Bool) :
      paint true z (q.edge b c) = if b = c then q.col z b c else !(q.col z b c) := by
    have aux (k : Key V F) (s b c : Bool) :
        paint true z (k,s == (b == c)) =
        if b = c then (if s then z k else !(z k)) else !(if s then z k else !(z k)) := by
      cases b <;> cases c <;> cases s <;> simp [paint]
    exact aux _ _ b c
  intro b c
  have u := h.1 false
  have v := h.2 false
  have d := h.1 true
  rw [e,e]
  cases b <;> cases c <;>
    cases a : q.col z false false <;> cases b : q.col z true false <;>
    cases c : q.col z false true <;> cases d' : q.col z true true <;> simp_all
end Tile

variable {A E : Type}
structure Live (A E : Type) where
  id : A
  due : ℕ
  l : E
  r : E
structure Birth (A E : Type) where
  id : A
  deg : ℕ
  root : E
structure Corner (A E : Type) where
  id : A
  l : E
  r : E
def Live.cost (w : E → Bool) (x : Live A E) := if w x.l || w x.r then x.due else 0
def Birth.cost (w : E → Bool) (x : Birth A E) := if w x.root then x.deg else 0
def Corner.cost (w : E → Bool) (x : Corner A E) := if w x.l then 1 else (0 : ℕ)
def Live.gap (w p : E → Bool) (x : Live A E) := if w x.l = w x.r then 0 else 2 * x.due + (p x.l).toNat
def Live.bill [DecidableEq A] (a : A) (x : Live A E) := if x.id = a then x.due else 0
def Birth.bill [DecidableEq A] (a : A) (x : Birth A E) := if x.id = a then x.deg else 0
def Corner.bill [DecidableEq A] (a : A) (x : Corner A E) := if x.id = a then 1 else (0 : ℕ)
def total {α : Type} (M : Multiset α) (f : α → ℕ) := (M.map f).sum
@[simp] theorem total_add {α : Type} (M N : Multiset α) (f : α → ℕ) :
    total (M + N) f = total M f + total N f := by simp [total]
@[simp] theorem total_single {α : Type} (x : α) (f : α → ℕ) :
    total ({x} : Multiset α) f = f x := by simp [total]
@[simp] theorem total_zero {α : Type} (f : α → ℕ) :
    total 0 f = 0 := by simp [total]

variable [DecidableEq A]
abbrev Front (A E : Type) := Multiset (Live A E)
abbrev Born (A E : Type) := Multiset (Birth A E)
abbrev Spent (A E : Type) := Multiset (Corner A E)
def Sync (C : Spent A E) (w : E → Bool) := ∀ x ∈ C, w x.l = w x.r
structure Funds (X Y : Front A E) (B : Born A E) (C : Spent A E) : Prop where
  pay : ∀ a, total Y (Live.bill a) + total C (Corner.bill a) =
    total X (Live.bill a) + total B (Birth.bill a)
  cost : ∀ w, Sync C w → total Y (Live.cost w) + total C (Corner.cost w) ≤
    total X (Live.cost w) + total B (Birth.cost w)
  gap : ∀ w p, Sync C w → total Y (Live.gap w p) ≤ total X (Live.gap w p)

namespace Funds
variable {X Y Z U : Front A E} {B D : Born A E} {C G : Spent A E}
theorem append (h : Funds X Y B C) (k : Funds Y Z D G) : Funds X Z (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    exact (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))).trans
      (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
theorem join (h : Funds X Y B C) (k : Funds Z U D G) :
    Funds (X+Z) (Y+U) (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    simp only [total_add]
    exact Nat.add_le_add (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
      (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx))))
theorem idle (X : Front A E) : Funds X X 0 0 := by constructor <;> simp
theorem frame (h : Funds X Y B C) (Z : Front A E) :
    Funds (X+Z) (Y+Z) B C := by simpa using h.join (idle Z)

variable (a : A) (r : ℕ) (u v s t : E)
theorem start : Funds 0 {⟨a,r,u,v⟩} {⟨a,r+1,u⟩} ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill,Birth.bill]; split <;> simp
  · intro w h; simp [Live.cost,Corner.cost,Birth.cost,h _ (Multiset.mem_singleton_self _)]; split <;> simp
  · intro w p h; simp [Live.gap,h _ (Multiset.mem_singleton_self _)]
theorem stop : Funds {⟨a,1,u,v⟩} 0 0 ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]
  · intro w h; simp [Live.cost,Corner.cost,h _ (Multiset.mem_singleton_self _)]
  · intro w p h; simp
theorem left : Funds {⟨a,r+1,u,v⟩} {⟨a,r,s,v⟩} 0 ({⟨a,u,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w v <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases h₁ : p s <;> cases h₂ : p u <;> simp [Live.gap,e,h₁,h₂] <;> split <;> omega
theorem right : Funds {⟨a,r+1,u,v⟩} {⟨a,r,u,s⟩} 0 ({⟨a,v,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w u <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    simp [Live.gap,e]; split <;> omega
end Funds
def census [Fintype A] (d : A → ℕ) (r : A → E) : Born A E :=
  univ.val.map fun a => ⟨a,d a,r a⟩
theorem total_trivial {α : Type} (m : Multiset α) (f : α → ℕ) :
    total m f = 0 ↔ ∀ x ∈ m, f x = 0 := by
  simp [total,Multiset.sum_eq_zero_iff]
theorem census_pay [Fintype A] (d : A → ℕ) (r : A → E) (i : A) :
    total (census d r) (Birth.bill i) = d i := by
  unfold total census
  rw [Multiset.map_map]
  change (∑ a, if a = i then d a else 0) = d i
  simp

def Live.mirror (f : E → E) (x : Live A E) : Live A E := ⟨x.id,x.due,f x.r,f x.l⟩
theorem total_mirror (X : Front A E) (f : E → E) (a : A) :
    total (X.map (Live.mirror f)) (Live.bill a) = total X (Live.bill a) := by
  unfold total
  rw [Multiset.map_map]
  rfl
omit [DecidableEq A] in
theorem total_mirror_cost (X : Front A E) (f : E → E) (w : E → Bool) (hf : ∀ e, w (f e) = w e) :
    total (X.map (Live.mirror f)) (Live.cost w) = total X (Live.cost w) := by
  unfold total
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  simp [Live.mirror,Live.cost,hf,Bool.or_comm]
theorem Funds.closing [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (i : A) :
    total C (Corner.bill i) = d i := by
  have e := h.pay i
  rw [total_mirror,census_pay] at e
  omega
theorem Funds.reject [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (w : E → Bool)
    (hf : ∀ e, w (f e) = w e) (hw : Sync C w) (hr : ∀ a, w (r a) = false) :
    ∀ x ∈ C, w x.l = false ∧ w x.r = false := by
  have e := h.cost w hw
  have ez : total (census d r) (Birth.cost w) = 0 := by
    rw [total_trivial]
    simp [census,Birth.cost,hr]
  rw [total_mirror_cost _ _ _ hf,ez] at e
  have e' : total C (Corner.cost w) = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e' x hx
  rw [← hw x hx]
  cases he : w x.l <;> simp [Corner.cost,he] at this ⊢

namespace Tile
variable (q : Tile V F)
def rowAt (b : Bool) : Corner V (Edge V F) := ⟨q.rect.1 b,q.edge b false,q.edge b true⟩
def colAt (c : Bool) : Corner F (Edge V F) := ⟨q.rect.2 c,q.edge false c,q.edge true c⟩
def rows : Spent V (Edge V F) := {q.rowAt false} + {q.rowAt true}
def cols : Spent F (Edge V F) := {q.colAt false} + {q.colAt true}
end Tile
theorem bag_mem {α β : Type} (l : List α) (f : α → Multiset β) (x : β) :
    x ∈ bag l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [bag]
  | cons a l h =>
    rw [show bag (a::l) f = f a + bag l f by simp [bag]]
    simp [h,or_and_right,exists_or]
theorem sync_rows {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ b, w (Tile.edge q b false) = w (Tile.edge q b true)) :
    Sync (bag T Tile.rows) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.rows] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem sync_cols {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ c, w (Tile.edge q false c) = w (Tile.edge q true c)) :
    Sync (bag T Tile.cols) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.cols] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem row_bill [DecidableEq V] (i : V) :
    total (bag T Tile.rows) (Corner.bill i) = ((board T).map fun q => wt q.1 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.rows = q.rows + bag T Tile.rows by simp [bag],total_add,ih]
    simp [Tile.rows,Tile.rowAt,total,Corner.bill,board,wt]
theorem col_bill [DecidableEq F] (i : F) :
    total (bag T Tile.cols) (Corner.bill i) = ((board T).map fun q => wt q.2 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.cols = q.cols + bag T Tile.cols by simp [bag],total_add,ih]
    simp [Tile.cols,Tile.colAt,total,Corner.bill,board,wt]
section book
def tint (z : V → F → Bool) (e : Edge V F) := z e.1.1.1 e.1.1.2
structure Book (X Y : Front A (Edge V F)) (B : Born A (Edge V F)) (C : Spent A (Edge V F)) : Prop where
  pay : ∀ a, total Y (Live.bill a) + total C (Corner.bill a) =
    total X (Live.bill a) + total B (Birth.bill a)
  cost : ∀ z : V → F → Bool, Sync C (tint z) →
    total Y (Live.cost (tint z)) + total C (Corner.cost (tint z)) ≤
    total X (Live.cost (tint z)) + total B (Birth.cost (tint z))

namespace Book
variable {X Y Z : Front A (Edge V F)} {B D : Born A (Edge V F)} {C G : Spent A (Edge V F)}
theorem append (h : Book X Y B C) (k : Book Y Z D G) : Book X Z (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
theorem ofFunds (h : Funds X Y B C) : Book X Y B C :=
  ⟨h.pay, fun z => h.cost (tint z)⟩
theorem closing [Fintype A] {d : A → ℕ} {r : A → Edge V F}
    (h : Book X (X.map (Live.mirror Edge.flip)) (census d r) C) (i : A) :
    total C (Corner.bill i) = d i := by
  have e := h.pay i
  rw [total_mirror,census_pay] at e
  omega
theorem reject [Fintype A] {d : A → ℕ} {r : A → Edge V F}
    (h : Book X (X.map (Live.mirror Edge.flip)) (census d r) C) (z : V → F → Bool)
    (hw : Sync C (tint z)) (hr : ∀ a, tint z (r a) = false) :
    ∀ x ∈ C, tint z x.l = false ∧ tint z x.r = false := by
  have e := h.cost z hw
  have ez : total (census d r) (Birth.cost (tint z)) = 0 := by
    rw [total_trivial]
    simp [census,Birth.cost,hr]
  rw [total_mirror_cost X Edge.flip (tint z) (fun _ => rfl),ez] at e
  have e' : total C (Corner.cost (tint z)) = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e' x hx
  rw [← hw x hx]
  cases he : tint z x.l <;> simp [Corner.cost,he] at this ⊢
end Book
end book
def Touch (i : V) (j : F) : Prop := ∃ q ∈ T, ∃ b c, q.rect.1 b = i ∧ q.rect.2 c = j
def Solid : Prop := ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∃ v, ∀ q ∈ T, ∀ b c, paint t z (Tile.edge q b c) = v
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Web (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Solid T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

namespace Web
variable {T} {d : V → ℕ} {u : F → ℕ} (H : Web T d u)
include H
theorem rowTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 b) (q.2 false) = z (q.1 b) (q.2 true)) :
    ∃ f : V → Bool, ∀ i j, Touch T i j → z i j = f i := by
  obtain ⟨X,r,hr,hx⟩ := H.rows
  let f := fun i => z i (r i).1.1.2
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.1
  have hw : Sync (bag T Tile.rows) w := by
    apply sync_rows
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 b) (q.rect.2 false) != _) = (z (q.rect.1 b) (q.rect.2 true) != _)
    rw [e]; rfl
  have he := hx.reject (fun i j => z i j != f i) hw (by intro a; simp [tint,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.rowAt b) ((bag_mem ..).mpr ⟨q,hq,by cases b <;> simp [Tile.rows]⟩)
  have : w (q.edge b c) = false := by cases c; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem colTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 false) (q.2 b) = z (q.1 true) (q.2 b)) :
    ∃ f : F → Bool, ∀ i j, Touch T i j → z i j = f j := by
  obtain ⟨X,r,hr,hx⟩ := H.cols
  let f := fun j => z (r j).1.1.1 j
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.2
  have hw : Sync (bag T Tile.cols) w := by
    apply sync_cols
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 false) (q.rect.2 b) != _) = (z (q.rect.1 true) (q.rect.2 b) != _)
    rw [e]; rfl
  have he := hx.reject (fun i j => z i j != f j) hw (by intro a; simp [tint,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.colAt c) ((bag_mem ..).mpr ⟨q,hq,by cases c <;> simp [Tile.cols]⟩)
  have : w (q.edge b c) = false := by cases b; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem valid : W (board T) (Touch T) ∧ O (board T) := by
  refine ⟨⟨Shut.even T H.shut,?_,?_,?_,?_⟩,?_⟩
  · intro r h b c
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨q,hq,b,c,rfl,rfl⟩
  · intro z hz i j k a b
    obtain ⟨_,h⟩ := H.rowTest z hz
    exact (h i j a).trans (h i k b).symm
  · intro z hz j i k a b
    obtain ⟨_,h⟩ := H.colTest z hz
    exact (h i j a).trans (h k j b).symm
  · intro z hz
    obtain ⟨_,v,h⟩ := H.solid false (fun k => z k.1.1 k.1.2)
      (fun q hq => hz q.rect (List.mem_map_of_mem hq))
    rintro _ _ _ _ ⟨p,hp,b,c,rfl,rfl⟩ ⟨q,hq,i,j,rfl,rfl⟩
    exact (h p hp b c).trans (h q hq i j).symm
  · by_contra ho
    obtain ⟨z,hz⟩ := ink_exists T H.shut ho
    exact Bool.noConfusion (H.solid true z (fun q hq => q.flat_of_legal (hz q hq))).1

theorem degree : (∀ i, ((board T).map fun q => wt q.1 i).sum = d i) ∧
    ∀ j, ((board T).map fun q => wt q.2 j).sum = u j := by
  obtain ⟨_,_,_,h⟩ := H.rows
  obtain ⟨_,_,_,k⟩ := H.cols
  exact ⟨fun i => (row_bill T i).symm.trans (h.closing i),
    fun j => (col_bill T j).symm.trans (k.closing j)⟩
theorem marked {i : V} {j : F} {I J : Multiset ℕ} (h : Touch T i j)
    (hi : univ.val.map d = d i ::ₘ I) (hj : univ.val.map u = u j ::ₘ J) :
    P (d i) (u j) I J := by
  obtain ⟨e,f⟩ := H.degree
  refine ⟨V,F,inferInstance,inferInstance,inferInstance,inferInstance,board T,Touch T,
    i,j,?_,?_,e i,f j,h,H.valid⟩
  · exact (congrArg (fun g : V → ℕ => univ.val.map g) (funext e)).trans hi
  · exact (congrArg (fun g : F → ℕ => univ.val.map g) (funext f)).trans hj
end Web
section seam
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
def Agree (X : Front A E) (w : E → Bool) := ∀ x ∈ X, w x.l = w x.r
def EvenTone (X : Front A E) (w : E → Bool) (b : Bool) :=
  ∀ x ∈ X, w x.l = b ∧ w x.r = b
def Separate (X : Front A (Edge V F)) :=
  ∀ x ∈ X, ∀ y ∈ X, x.l.1 ≠ y.r.1
def Rim (X : Front V (Edge V F)) (Y : Front F (Edge V F)) : Prop :=
  Separate X ∧ Separate Y ∧ X ≠ 0 ∧
  ∀ w, Agree X w → Agree Y w → ∃ b, EvenTone X w b

theorem mirror_agree (z : Key V F → Bool) (t : Bool) (x y : Edge V F) :
    paint t z (Edge.flip y) = paint t z (Edge.flip x) ↔ paint t z x = paint t z y := by
  cases t <;> cases a : x.2 <;> cases b : y.2 <;> cases c : z x.1 <;> cases d : z y.1 <;> simp [Edge.flip,paint,a,b,c,d]
theorem total_fun_add {α : Type} (m : Multiset α) (f g : α → ℕ) :
    total m (fun x => f x + g x) = total m f + total m g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [total,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega
theorem Funds.agree {X : Front A (Edge V F)} {B : Born A (Edge V F)} {C : Spent A (Edge V F)}
    (h : Funds X (X.map (Live.mirror Edge.flip)) B C) (hs : Separate X)
    (t : Bool) (z : Key V F → Bool) (hw : Sync C (paint t z)) : Agree X (paint t z) := by
  classical
  let w := paint t z
  let p : Edge V F → Bool := fun e => decide (∃ x ∈ X, e.1 = x.r.1)
  let diff := fun x : Live A (Edge V F) => if w x.l = w x.r then 0 else 1
  have eq : total (X.map (Live.mirror Edge.flip)) (Live.gap w p) =
      total X (Live.gap w p) + total X diff := by
    rw [← total_fun_add]
    simp only [total,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x hx
    have pl : p x.l = false := by
      simp only [p,decide_eq_false_iff_not]
      rintro ⟨y,hy,e⟩
      exact hs x hx y hy e
    have pr : p (Edge.flip x.r) = true := decide_eq_true ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,Live.mirror,Live.gap,pl,pr,diff,w,mirror_agree]
    split <;> simp
  have hh := h.gap w p hw
  have e : total X diff = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e x hx
  simpa [diff,w] using this

def Flood (T : List (Tile V F)) (X Y : Front V (Edge V F)) :=
  ∀ w, (∀ q ∈ T, Tile.flat q w) → ∀ b, EvenTone X w b →
    EvenTone Y w b ∧ ∀ q ∈ T, ∀ i j, w (q.edge i j) = b

theorem Flood.append {a b : List (Tile V F)} {X Y Z : Front V (Edge V F)}
    (h : Flood a X Y) (k : Flood b Y Z) : Flood (a++b) X Z := by
  intro w hw i hi
  obtain ⟨hy,ha⟩ := h w (fun q hq => hw _ (List.mem_append_left _ hq)) i hi
  obtain ⟨hz,hb⟩ := k w (fun q hq => hw _ (List.mem_append_right _ hq)) i hy
  exact ⟨hz,fun q hq => (List.mem_append.mp hq).elim (ha q) (hb q)⟩
theorem flood_one (q : Tile V F) (X Y : Front V (Edge V F))
    (touch : ∃ x ∈ X, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y w b) :
    Flood [q] X Y := by
  intro w hw b hb
  have eq := hw q (by simp)
  obtain ⟨x,hx,i,j,h⟩ := touch
  have hh : w (q.edge i j) = b := by
    rcases h with h|h
    · rw [h]; exact (hb x hx).1
    · rw [h]; exact (hb x hx).2
  have all (u v) := (eq u v).trans ((eq i j).symm.trans hh)
  exact ⟨cover w b hb all,by simpa using all⟩

omit [DecidableEq A] in
theorem funds_sync (w : Edge V F → Bool) (h : ∀ q ∈ T, Tile.flat q w) :
    Sync (bag T Tile.rows) w ∧ Sync (bag T Tile.cols) w :=
  ⟨sync_rows T (fun q hq i => (h q hq i false).trans (h q hq i true).symm),
   sync_cols T (fun q hq j => (h q hq false j).trans (h q hq true j).symm)⟩
end seam
omit [Fintype V] [Fintype F] in
theorem close_flat {X : Front V (Edge V F)} {Y : Front F (Edge V F)}
    {B : Born V (Edge V F)} {D : Born F (Edge V F)}
    (rim : Rim X Y)
    (hx : Funds X (X.map (Live.mirror Edge.flip)) B (bag T Tile.rows))
    (hy : Funds Y (Y.map (Live.mirror Edge.flip)) D (bag T Tile.cols))
    (go : Flood T X (X.map (Live.mirror Edge.flip))) : Solid T := by
  intro t z hz
  obtain ⟨hr,hc⟩ := funds_sync T _ hz
  obtain ⟨sx,sy,ne,chain⟩ := rim
  obtain ⟨b,hb⟩ := chain _ (hx.agree sx t z hr) (hy.agree sy t z hc)
  obtain ⟨hout,hall⟩ := go _ hz b hb
  refine ⟨?_,b,hall⟩
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
  have e := (hb _ hx).2.trans (hout _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)).1.symm
  cases t
  · rfl
  · cases p : x.r.2 <;> simp [Live.mirror,Edge.flip,paint,p] at e
section flow
omit [Fintype V] [Fintype F]
structure Boundary (V F : Type) where
  row : Front V (Edge V F)
  col : Front F (Edge V F)
  keys : Multiset (Key V F)
def Boundary.reflect (X : Boundary V F) : Boundary V F :=
  ⟨X.row.map (Live.mirror Edge.flip),X.col.map (Live.mirror Edge.flip),X.keys⟩
def Boundary.plus (X Z : Boundary V F) : Boundary V F :=
  ⟨X.row+Z.row,X.col+Z.col,X.keys+Z.keys⟩
def tag (b : Bool) (M : Multiset (Key V F)) : Multiset (Signed V F) := M.map (fun k => (k,b))
def pairs (M : Multiset (Key V F)) := tag true M + tag false M
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem tag_add (b : Bool) (M N : Multiset (Key V F)) :
    tag b (M+N) = tag b M + tag b N := by simp [tag]
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem pairs_add (M N : Multiset (Key V F)) : pairs (M+N) = pairs M + pairs N := by
  simp only [pairs,tag_add]; ac_rfl
omit [DecidableEq V] [DecidableEq F] in
theorem shut_pairs {R : Multiset (Key V F)} (h : R.Nodup)
    (e : bag T Tile.ports = pairs R) : Shut T := by
  rw [Shut,e]
  constructor
  · rw [pairs,Multiset.nodup_add]
    refine ⟨h.map (fun _ _ hh => congrArg Prod.fst hh),h.map (fun _ _ hh => congrArg Prod.fst hh),?_⟩
    rw [Multiset.disjoint_left]
    simp [tag]
  · unfold pairs tag
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,rev,Bool.not_true,Bool.not_false]
    exact add_comm _ _

structure Run (X Y : Boundary V F) (B : Born V (Edge V F)) (D : Born F (Edge V F))
    (R : Multiset (Key V F)) : Prop where
  rows : Funds X.row Y.row B (bag T Tile.rows)
  cols : Funds X.col Y.col D (bag T Tile.cols)
  balance : bag T Tile.ports + tag false Y.keys = pairs R + tag false X.keys
  spread : Flood T X.row Y.row

namespace Run
variable {T} {X Y Z : Boundary V F} {B B' : Born V (Edge V F)} {D D' : Born F (Edge V F)}
  {R R' : Multiset (Key V F)}
theorem idle (X : Boundary V F) : Run [] X X 0 0 0 := by
  refine ⟨by simpa [bag] using (Funds.idle X.row),by simpa [bag] using (Funds.idle X.col),
    by simp [bag,pairs,tag],?_⟩
  intro w _ b hb; exact ⟨hb,by simp⟩
theorem append {U : List (Tile V F)} (h : Run T X Y B D R) (k : Run U Y Z B' D' R') :
    Run (T++U) X Z (B+B') (D+D') (R+R') := by
  refine ⟨by rw [bag_append]; exact h.rows.append k.rows,
    by rw [bag_append]; exact h.cols.append k.cols,?_,h.spread.append k.spread⟩
  rw [bag_append,pairs_add,add_assoc,k.balance,add_comm (pairs R'),← add_assoc,h.balance]
  ac_rfl
theorem frame (h : Run T X Y B D R) (Z : Boundary V F) : Run T (X.plus Z) (Y.plus Z) B D R := by
  refine ⟨h.rows.frame _,h.cols.frame _,?_,?_⟩
  · simp only [Boundary.plus,tag_add,← add_assoc,h.balance]
  intro w hw b hb
  obtain ⟨hy,ht⟩ := h.spread w hw b (fun x hx => hb x (Multiset.mem_add.mpr (.inl hx)))
  refine ⟨?_,ht⟩
  intro x hx
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact hy x hx
  · exact hb x (Multiset.mem_add.mpr (.inr hx))
theorem one (q : Tile V F) (rx : Funds X.row Y.row B q.rows)
    (ry : Funds X.col Y.col D q.cols)
    (e : q.ports + tag false Y.keys = pairs R + tag false X.keys)
    (touch : ∃ x ∈ X.row, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X.row w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y.row w b) :
    Run [q] X Y B D R :=
  ⟨by simpa [bag] using rx,by simpa [bag] using ry,by simpa [bag] using e,
    flood_one q _ _ touch cover⟩

theorem closed (h : Run T X X.reflect B D R) (nd : R.Nodup) : Shut T :=
  shut_pairs T nd (add_right_cancel h.balance)
end Run
end flow
theorem Run.web {T : List (Tile V F)} {X : Boundary V F}
    {r : V → Edge V F} {s : F → Edge V F} {R : Multiset (Key V F)}
    {d : V → ℕ} {u : F → ℕ}
    (h : Run T X X.reflect (census d r) (census u s) R) (nd : R.Nodup)
    (rim : Rim X.row X.col) (hr : ∀ i, (r i).1.1.1 = i) (hs : ∀ j, (s j).1.1.2 = j) :
    Web T d u :=
  ⟨h.closed nd,close_flat T rim h.rows h.cols h.spread,⟨_,_,hr,Book.ofFunds h.rows⟩,⟨_,_,hs,Book.ofFunds h.cols⟩⟩
section localMoves
omit [Fintype V] [Fintype F]
theorem Funds.swapCorner {X Y : Front A E} {B : Born A E} {a : A} {u v : E}
    (h : Funds X Y B {⟨a,u,v⟩}) : Funds X Y B {⟨a,v,u⟩} := by
  constructor
  · intro i; simpa [Corner.bill] using h.pay i
  · intro w hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    simpa [Corner.cost,eq] using h.cost w (by simpa [Sync] using eq.symm)
  · intro w p hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    exact h.gap w p (by simpa [Sync] using eq.symm)

omit [DecidableEq V] [DecidableEq F] in
theorem Tile.unroll (q : Tile V F) :
    q.ports = {q.port false false} + {q.port true false} +
      {q.port true true} + {q.port false true} := by
  rw [Tile.ports,asSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

omit [DecidableEq V] [DecidableEq F] in
theorem single_tag (b : Bool) (x : Key V F) : tag b {x} = {(x,b)} := by simp [tag]

def square (x y : V) (i j : F) (s t u v : ℕ × Bool) : Tile V F :=
  ⟨(fun b => if b then y else x,fun b => if b then j else i),
    fun b c => if b then if c then u else t else if c then v else s⟩

def side (x : V) (i : F) (k : ℕ) (dir : Bool) : Edge V F := (((x,i),k),dir)
theorem Run.black1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,true) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩},{⟨j,n3+1,(side x j v true),e3⟩},{(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,e0,(side x j v true)⟩,by simp,false,true,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black2 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨j,1,(side x j v true),(side y j u false)⟩},{(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩},{(side x i s true).1} + {(side y i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,n2+1,(side y j u false),e2⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black3 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F)  :
    Run [square x y i j (s,true) (t,false) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,1,(side y j u false),(side y i t true)⟩},{⟨i,n1+1,(side y i t true),e1⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side y i t true).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩},{⟨i,n1,(side x i s true),e1⟩},{(side x i s true).1}⟩
      (0) (0) ({(side x i s true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.stop y (side y j u false) (side y i t true)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.left i n1 (side y i t true) e1 (side x i s true)).swapCorner.join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,1,(side y j u false),(side y i t true)⟩,by simp,true,false,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t true) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,1,(side y j u false),(side y i t true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.blackDigon (x : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Run [square x x i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+2,(side x j u false),(side x j v true)⟩},{⟨j,1,(side x j v true),(side x j u false)⟩},{(side x j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,(side x i t false),(side x i s true)⟩},{⟨i,n1,(side x i s true),(side x i t false)⟩},{(side x i s true).1} + {(side x i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side x i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! ((Funds.right x (n0+1) (side x j u false) (side x j v true) (side x i s true)).swapCorner.append (Funds.left x n0 (side x j u false) (side x i s true) (side x i t false)).swapCorner)
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side x i t false)).join (Funds.stop j (side x j v true) (side x j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+2,(side x j u false),(side x j v true)⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side x i t false) = b := hq true false
    have p2 : w (side x j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+2,(side x j u false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,true)]
      ⟨{⟨x,n0+1,(side x i s false),e0⟩},{⟨i,n1+1,e1,(side x i s false)⟩},{(side x i s false).1}⟩
      ⟨{⟨x,n0,(side x j v false),e0⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),(side x j v false)⟩},{(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨j,n3+1,(side y j u true)⟩}) ({(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.left x n0 (side x i s false) e0 (side x j v false)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.start j n3 (side y j u true) (side x j v false)).swapCorner
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,(side x i s false),e0⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v false) = b := hq false true
    have u0 := he ⟨x,n0+1,(side x i s false),e0⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.white2 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,n3+1,(side x j v true),e3⟩},{(side x i s false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white3 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,false) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side x i s false).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,e1,(side y i t false)⟩},{(side y i t false).1}⟩
      (0) (0) ({(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.whiteDigon (x y : V) (i : F) (s t u v : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Run [square x y i i (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x i v true)⟩},{⟨i,n1+2,(side x i v true),(side x i s false)⟩},{(side x i s false).1} + {(side x i v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y i u true)⟩},{⟨i,n1,(side y i u true),(side y i t false)⟩},{(side y i t false).1} + {(side y i u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y i u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x i v true)).join (Funds.start y n2 (side y i t false) (side y i u true))
  · simpa only [add_zero,zero_add] using! ((Funds.right i (n1+1) (side x i v true) (side x i s false) (side y i t false)).append (Funds.left i n1 (side x i v true) (side y i t false) (side y i u true)))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x i v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y i u true) = b := hq true true
    have p3 : w (side x i v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x i v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
end localMoves
namespace Band
section
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Gate (V F : Type) where
  x : V
  y : F
  s : ℕ
  t : ℕ
def Gate.cut (a : Gate V F) : Boundary V F :=
  ⟨{⟨a.x,2,side a.x a.y a.t false,side a.x a.y a.s true⟩},
    {⟨a.y,2,side a.x a.y a.s true,side a.x a.y a.t false⟩},
    {((a.x,a.y),a.s)} + {((a.x,a.y),a.t)}⟩
def Gate.swap (a : Gate V F) : Gate V F := ⟨a.x,a.y,a.t,a.s⟩
theorem Gate.swap_cut (a : Gate V F) : a.swap.cut.reflect = a.cut := by
  simp [Boundary.reflect,Gate.swap,Gate.cut,Live.mirror,Edge.flip,side]
  exact Multiset.cons_swap _ _ 0
theorem Gate.rim (a : Gate V F) (h : a.s ≠ a.t) : Rim a.swap.cut.row a.swap.cut.col := by
  refine ⟨by simp [Separate,Gate.swap,Gate.cut,side,h],by simp [Separate,Gate.swap,Gate.cut,side,Ne.symm h],
    by simp [Gate.swap,Gate.cut],?_⟩
  intro w hx _
  have e := hx _ (Multiset.mem_singleton_self _)
  exact ⟨_,fun x h => by obtain rfl := Multiset.mem_singleton.mp h; exact ⟨rfl,e.symm⟩⟩
def anchor (d : A → ℕ) (r : A → E) (i : A) : Birth A E := ⟨i,d i,r i⟩
abbrev Demand := Set (ℕ × ℕ)
def Covers (T : List (Tile V F)) (d : V → ℕ) (t : F → ℕ) (Q : Demand) :=
  ∀ p ∈ Q, ∃ i j, d i = p.1 ∧ t j = p.2 ∧ Touch T i j

theorem Covers.append {T U : List (Tile V F)} {d : V → ℕ} {t : F → ℕ} {Q W : Demand}
    (h : Covers T d t Q) (k : Covers U d t W) : Covers (T++U) d t (Q ∪ W) := by
  intro p hp
  rcases hp with hp|hp
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := h p hp
    exact ⟨i,j,e,f,q,List.mem_append_left _ hq,a,b,r,s⟩
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := k p hp
    exact ⟨i,j,e,f,q,List.mem_append_right _ hq,a,b,r,s⟩

def Chunk (I J : Multiset ℕ) (Q : Demand) :=
  ∀ {V F : Type} [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ lo : ℕ, ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Gate V F, y.s ≠ y.t ∧
    ∀ x : Gate V F, ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T x.cut y.cut (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q
end
theorem splitMap (d : A → ℕ) {m : Multiset A} {I J : Multiset ℕ} (eq : m.map d = I+J) :
    ∃ u w : Multiset A, m = u+w ∧ u.map d = I ∧ w.map d = J := by
  induction I using Multiset.induction_on generalizing m with
  | empty => exact ⟨0,m,by simp,by simp,by simpa using eq⟩
  | cons a I ih =>
    rw [Multiset.cons_add] at eq
    obtain ⟨b,hb,eb,eq'⟩ := (Multiset.map_eq_cons ..).mpr eq
    obtain ⟨u,w,eu,hu,hw⟩ := ih eq'
    exact ⟨b ::ₘ u,w,by rw [Multiset.cons_add,← eu,Multiset.cons_erase hb],by simp [hu,eb],hw⟩

theorem splice {m n : Multiset A} (h : Disjoint m n)
    (d : A → ℕ) (r s : A → E) (P : A → E → Prop)
    (hr : ∀ a ∈ m, P a (r a)) (hs : ∀ a ∈ n, P a (s a)) :
    ∃ w, (m+n).map (anchor d w) = m.map (anchor d r) + n.map (anchor d s) ∧
      ∀ a ∈ m+n, P a (w a) := by
  let w := fun a => if a ∈ m then r a else s a
  have aux (a) (ha : a ∈ n) : a ∉ m := fun hm => Multiset.disjoint_left.mp h hm ha
  refine ⟨w,?_,?_⟩
  · rw [Multiset.map_add]
    apply congrArg₂ (· + ·)
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,ha])
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,aux a ha])
  · intro a ha
    rcases Multiset.mem_add.mp ha with hm|hn
    · simpa [w,hm] using hr a hm
    · simpa [w,aux a hn] using hs a hn

namespace Chunk
variable {I J K L : Multiset ℕ} {Q W : Demand}
theorem append (h : Chunk I J Q) (k : Chunk K L W) :
    Chunk (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ d t M N hm hn ex ey lo
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨b,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,y,_,p⟩ := h d t a b ha hb ea eb lo
  obtain ⟨hi,mh,z,hz,q⟩ := k d t c e hc he ec ee mid
  refine ⟨hi,lm.trans mh,z,hz,?_⟩
  intro x
  obtain ⟨T,R,r,s,u,nd,bR,hr,hs,hT⟩ := p x
  obtain ⟨U,S,r',s',u',nd',bS,hr',hs',hU⟩ := q y
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem map_list (l : List ℕ) : univ.val.map l.get = (l : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  change ((List.map l.get (List.finRange l.length) : List ℕ) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem close {x y : ℕ} (h : Chunk (x ::ₘ I) (y ::ₘ J) Q) (hq : (x,y) ∈ Q) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (map_list _).trans (Multiset.coe_toList _)
  obtain ⟨_,_,a,ha,g⟩ := h d t univ.val univ.val univ.nodup univ.nodup ed et 0
  obtain ⟨T,R,r,s,run,nd,_,hr,hs,c⟩ := g a.swap
  rw [← a.swap_cut] at run
  have web : Web T d t := Run.web (r:=r) (s:=s) run nd (a.rim ha)
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  have ex : univ.val.map d = d i ::ₘ I := ed.trans (by rw [ei])
  have ey : univ.val.map t = t j ::ₘ J := et.trans (by rw [ej])
  exact ei ▸ ej ▸ web.marked touch ex ey
end Chunk
end Band
namespace Tape
omit [Fintype V] [Fintype F]
section slots
omit [DecidableEq V] [DecidableEq F]
abbrev Pin := ℕ × ℕ
structure Slot where
  white : Bool
  name : ℕ
  due : ℕ
  l : Pin
  r : Pin
  deriving DecidableEq
def Slot.flip (x : Slot) : Slot := ⟨x.white,x.name,x.due,x.r,x.l⟩
variable (v : ℕ → V) (f : ℕ → F)
def atom (x : Slot) : Boundary V F :=
  if x.white then
    ⟨0,{⟨f x.name,x.due,side (v x.l.1) (f x.name) x.l.2 true,
             side (v x.r.1) (f x.name) x.r.2 false⟩},{((v x.r.1,f x.name),x.r.2)}⟩
  else
    ⟨{⟨v x.name,x.due,side (v x.name) (f x.l.1) x.l.2 false,
             side (v x.name) (f x.r.1) x.r.2 true⟩},0,{((v x.name,f x.r.1),x.r.2)}⟩

def read : List Slot → Boundary V F
  | [] => ⟨0,0,0⟩
  | x::xs => (atom v f x).plus (read xs)
theorem plus_assoc (X Y Z : Boundary V F) :
    (X.plus Y).plus Z = X.plus (Y.plus Z) := by simp [Boundary.plus,add_assoc]
theorem plus_comm (X Y : Boundary V F) :
    X.plus Y = Y.plus X := by simp [Boundary.plus,add_comm]
theorem read_append (l m : List Slot) :
    read v f (l++m) = (read v f l).plus (read v f m) := by
  induction l with
  | nil => simp [read,Boundary.plus]
  | cons x l ih => simp [read,ih,plus_assoc]
theorem read_perm {l m : List Slot} (h : List.Perm l m) : read v f l = read v f m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [read,ih]
  | swap a b l =>
    simp only [read,← plus_assoc]
    rw [plus_comm (atom v f b)]
  | trans _ _ i j => exact i.trans j

structure New where
  white : Bool
  name : ℕ
  deg : ℕ
  p : Pin
  deriving DecidableEq
def vr (x : New) : Born V (Edge V F) :=
  if x.white then 0 else {⟨v x.name,x.deg,side (v x.name) (f x.p.1) x.p.2 false⟩}
def fr (x : New) : Born F (Edge V F) :=
  if x.white then {⟨f x.name,x.deg,side (v x.p.1) (f x.name) x.p.2 true⟩} else 0
abbrev Ticket := ℕ × ℕ × ℕ
def entry (x : Ticket) : Key V F := ((v x.1,f x.2.1),x.2.2)

end slots
variable (v : ℕ → V) (f : ℕ → F)
section
def Realize (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∃ T, Run T (read v f l) (read v f m) (bag b (vr v f)) (bag b (fr v f))
    ((r.map (entry v f) : List (Key V F)) : Multiset _)
theorem Realize.nil (l : List Slot) : Realize v f l l [] [] :=
  ⟨[],by simpa [bag] using Run.idle (read v f l)⟩
variable {v f} {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Realize.append (h : Realize v f l m b r) (k : Realize v f m n d s) :
    Realize v f l n (b++d) (r++s) := by
  obtain ⟨T,h⟩ := h
  obtain ⟨U,k⟩ := k
  exact ⟨T++U,by simpa only [bag_append,List.map_append,Multiset.coe_add] using h.append k⟩
theorem Realize.frame (h : Realize v f l m b r) (z : List Slot) :
    Realize v f (l++z) (m++z) b r := by
  obtain ⟨T,h⟩ := h
  exact ⟨T,by rw [read_append,read_append]; exact h.frame _⟩
theorem Realize.perm {l' m' : List Slot} (h : Realize v f l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Realize v f l' m' b r := by
  unfold Realize at *
  rwa [← read_perm v f i,← read_perm v f j]
end
theorem coe_push {α : Type} (a : α) (l : List α) :
    ((a::l : List α) : Multiset α) = {a} + (l : Multiset α) := by simp
theorem coe_empty {α : Type} : (([] : List α) : Multiset α) = 0 := rfl
theorem Realize.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩] [(x,i,s),(y,i,t),(y,j,u)] := by
  have h := (Run.black1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(y,i,t)] := by
  have h := (Run.black2 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩]
      [] [(x,i,s)] := by
  have h := (Run.black3 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 (side (v e1.1) (f i) e1.2 false)).frame ⟨0,0,{((v e1.1,f i),e1.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,false) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Realize v f [⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩]
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(x,i,t)] := by
  have h := (Run.blackDigon (v x) (f i) (f j) s t u w n0 n1)
  refine ⟨[square (v x) (v x) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩]
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩] [(y,i,t),(y,j,u),(x,j,w)] := by
  have h := (Run.white1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 true) n1 (side (v e1.1) (f i) e1.2 true) n2 n3).frame ⟨0,0,{((v x,f e0.1),e0.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,true)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,j,u)] := by
  have h := (Run.white2 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [] [(y,i,t)] := by
  have h := (Run.white3 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Realize v f [⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩]
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,i,u)] := by
  have h := (Run.whiteDigon (v x) (v y) (f i) s t u w n1 n2)
  refine ⟨[square (v x) (v y) (f i) (f i) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
section
omit [DecidableEq V] [DecidableEq F]
def Slot.rekey (σ : ℕ → ℕ) (a : Slot) : Slot :=
  ⟨a.white,a.name,a.due,(a.l.1,σ a.l.2),(a.r.1,σ a.r.2)⟩
def New.rekey (σ : ℕ → ℕ) (a : New) : New :=
  ⟨a.white,a.name,a.deg,(a.p.1,σ a.p.2)⟩
def reissue (σ : ℕ → ℕ) (a : Ticket) : Ticket := (a.1,a.2.1,σ a.2.2)
def Sound (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ),
    Realize v f (l.map (Slot.rekey σ)) (m.map (Slot.rekey σ)) (b.map (New.rekey σ)) (r.map (reissue σ))
variable {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Sound.nil (l : List Slot) : Sound l l [] [] :=
  fun _ _ [_] [_] _ _ _ => Realize.nil _ _ _
theorem Sound.append (h : Sound l m b r) (k : Sound m n d s) :
    Sound l n (b++d) (r++s) := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).append (k V F v f σ)
theorem Sound.frame (h : Sound l m b r) (z : List Slot) :
    Sound (l++z) (m++z) b r := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).frame _
theorem Sound.perm {l' m' : List Slot} (h : Sound l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Sound l' m' b r :=
  fun V F [_] [_] v f σ => (h V F v f σ).perm (i.map _) (j.map _)
end
abbrev Label := Bool × ℕ
abbrev Shift := Label → ℕ
def Slot.raiseBy (d : Shift) (s : Slot) : Slot :=
  ⟨s.white,s.name,d (s.white,s.name) + s.due,s.l,s.r⟩
def New.raiseBy (d : Shift) (b : New) : New :=
  ⟨b.white,b.name,d (b.white,b.name) + b.deg,b.p⟩
def CanRaise (l m : List Slot) (B : List New) (R : List Ticket) (closed : List Label) :=
  ∀ d : Shift, (∀ i ∈ closed, d i = 0) →
    Sound (l.map (Slot.raiseBy d)) (m.map (Slot.raiseBy d)) (B.map (New.raiseBy d)) R
structure Act where
  src : List Slot
  dst : List Slot
  add : List New
  emit : List Ticket
  legal : Sound src dst add emit
  done : List Label
  lift : CanRaise src dst add emit done
structure Result where
  dst : List Slot
  add : List New
  emit : List Ticket
  done : List Label
  deriving DecidableEq
def Act.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩], [(x,i,s),(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 n3 (e3.1,σ e3.2), [], by
     intro d _
     exact fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (d (false,y) + n2) (d (true,j) + n3) (e3.1,σ e3.2)⟩
def Act.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 (e2.1,σ e2.2), [(true,j)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (d (false,y) + n2) (e2.1,σ e2.2)⟩
def Act.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩],
      [], [(x,i,s)],
   fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2), [(true,j), (false,y)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     have kill1 := hd (false,y) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,kill0,kill1]
     exact fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (e1.1,σ e1.2)⟩
def Act.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ) : Act :=
  ⟨[⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩],
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(x,i,t)],
   fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) n0 n1, [(true,j)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (d (true,i) + n1)⟩
def Act.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩],
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩], [(y,i,t),(y,j,u),(x,j,w)],
   fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2) n2 n3, [], by
     intro d _
     exact fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (d (true,j) + n3)⟩
def Act.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 n3 (e3.1,σ e3.2), [(false,x)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (d (true,j) + n3) (e3.1,σ e3.2)⟩
def Act.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [], [(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 (e2.1,σ e2.2), [(false,x), (true,j)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     have kill1 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,kill0,kill1]
     exact fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (e2.1,σ e2.2)⟩
def Act.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩],
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,i,u)],
   fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) n1 n2, [(false,x)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (d (false,y) + n2)⟩
end Tape
omit [Fintype V] [Fintype F] in
theorem Run.touch {T : List (Tile V F)} {X : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X X.reflect B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hb : bag T Tile.ports = pairs R := add_right_cancel h.balance
  have hm : (k,true) ∈ bag T Tile.ports := by
    rw [hb]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))
  obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
  obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
  exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
omit [Fintype V] [Fintype F] in
theorem Run.open_touch {T : List (Tile V F)} {X Y : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X Y B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hm : (k,true) ∈ bag T Tile.ports + tag false Y.keys := by
    rw [h.balance]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))))
  rcases Multiset.mem_add.mp hm with hm|hm
  · obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
    obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
    exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
  · simp [tag] at hm
namespace Tape
open Band
omit [Fintype V] [Fintype F]
theorem allocate (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    (B : List New) (e : M.map d = (B.map New.deg : Multiset ℕ)) :
    ∃ g : A → New, M.map g = (B : Multiset New) ∧ ∀ a ∈ M, (g a).deg = d a := by
  induction B generalizing M with
  | nil =>
    have h := congrArg Multiset.card e
    simp at h
    subst M
    exact ⟨fun _ => ⟨false,0,0,(0,0)⟩,by simp,by simp⟩
  | cons x xs ih =>
    change M.map d = x.deg ::ₘ (xs.map New.deg : Multiset ℕ) at e
    obtain ⟨a,ha,ea,rest⟩ := (Multiset.map_eq_cons ..).mpr e
    obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.erase_cons_head] at rest
    obtain ⟨ne,nd⟩ := Multiset.nodup_cons.mp nd
    obtain ⟨f,ef,hf⟩ := ih nd rest
    let g := fun i => if i = a then x else f i
    have gl (i) (hi : i ∈ l) : g i = f i := by
      exact if_neg (by rintro rfl; contradiction)
    refine ⟨g,?_,?_⟩
    · rw [Multiset.map_cons,Multiset.map_congr (s:=l) rfl gl,ef]
      rw [show g a = x from if_pos rfl]; rfl
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · simp [g,ea]
      · rw [gl _ hi]; exact hf _ hi

theorem choose_names (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    {B : List New} (e : M.map d = (B.map New.deg : Multiset ℕ))
    (nz : B ≠ []) (uniq : (B.map New.name).Nodup) (pos : 0 ∉ B.map New.name) :
    ∃ (g : A → New) (v : ℕ → A), M.map g = (B : Multiset New) ∧
      ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ v (g i).name = i := by
  classical
  obtain ⟨g,hg,hd⟩ := allocate d nd B e
  have ne : M ≠ 0 := by
    intro h
    rw [h,Multiset.map_zero] at hg
    exact nz (by simpa using hg.symm)
  obtain ⟨a,_⟩ := Multiset.exists_mem_of_ne_zero ne
  let u := fun i => (g i).name
  have ec : M.map u = (B.map New.name : Multiset ℕ) := by
    change M.map u = (B : Multiset New).map New.name
    rw [← hg,Multiset.map_map]; rfl
  have hn : (M.map u).Nodup := by rw [ec]; exact Multiset.coe_nodup.mpr uniq
  have ni : 0 ∉ M.map u := by rw [ec]; exact pos
  have inv (j : ℕ) : ∃ b, ∀ i ∈ M, u i = j → b = i := by
    by_cases h : ∃ i ∈ M, u i = j
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun k hk ek => (Multiset.nodup_map_iff_inj_on nd).mp hn _ hi _ hk ek.symm⟩
    · exact ⟨a,fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  choose v hv using inv
  exact ⟨g,v,hg,fun i hi => ⟨hd _ hi,fun e => ni (Multiset.mem_map.mpr ⟨i,hi,e⟩),hv _ i hi rfl⟩⟩
section
omit [DecidableEq V] [DecidableEq F]
def blacks (B : List New) := B.filter fun b => !b.white
def whites (B : List New) := B.filter New.white
def numbers (R : List Ticket) := R.map fun e => e.2.2
def cc (x y s t : ℕ) : List Slot :=
  [⟨false,x,2,(y,t),(y,s)⟩,⟨true,y,2,(x,s),(x,t)⟩]
variable (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ)
theorem read_cc (x y s t : ℕ) :
    read v f ((cc x y s t).map (Slot.rekey σ)) =
      (Gate.mk (v x) (f y) (σ s) (σ t)).cut := by
  simp [read,cc,Slot.rekey,atom,Boundary.plus,Gate.cut]
def stampV (a : New) : Birth V (Edge V F) :=
  ⟨v a.name,a.deg,side (v a.name) (f a.p.1) (σ a.p.2) false⟩
def stampF (a : New) : Birth F (Edge V F) :=
  ⟨f a.name,a.deg,side (v a.p.1) (f a.name) (σ a.p.2) true⟩
theorem hereV (B : List New) :
    bag (B.map (New.rekey σ)) (vr v f) = (blacks B : Multiset New).map (stampV v f σ) := by
  induction B with
  | nil => simp [bag,blacks]
  | cons a l ih =>
    simp only [bag,blacks] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,vr,h,coe_push,stampV,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampV]
theorem hereF (B : List New) :
    bag (B.map (New.rekey σ)) (fr v f) = (whites B : Multiset New).map (stampF v f σ) := by
  induction B with
  | nil => simp [bag,whites]
  | cons a l ih =>
    simp only [bag,whites] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,fr,h,coe_push,stampF,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampF]
end
omit [DecidableEq A] in
theorem dispatch {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i)
    (p : New → E) (id : E → A) (hp : ∀ a, id (p a) = u a.name) :
    ∃ r : A → E, (l : Multiset New).map (fun a => Birth.mk (u a.name) a.deg (p a)) =
      M.map (anchor d r) ∧ ∀ i ∈ M, id (r i) = i := by
  refine ⟨p ∘ g,?_,fun i hi => (hp _).trans (he i hi).2⟩
  rw [← hg,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i hi
  simp only [Function.comp_apply,anchor,(he i hi).1,(he i hi).2]
omit [DecidableEq A] in
theorem lookup {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i) (a : New) (ha : a ∈ l) :
    d (u a.name) = a.deg := by
  have h : a ∈ M.map g := hg.symm ▸ (show a ∈ (l : Multiset New) from ha)
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  rw [(he i hi).2,(he i hi).1]
omit [DecidableEq A] in
theorem refill {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (he : ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ u (g i).name = i)
    (a : A) :
    ∀ i ∈ M, (g i).deg = d i ∧ (fun n => if n = 0 then a else u n) (g i).name = i :=
  fun i hi => ⟨(he i hi).1,by simp [(he i hi).2.1,(he i hi).2.2]⟩
section
omit [DecidableEq V] [DecidableEq F]
def rebase (lo s t i : ℕ) := if i = 0 then s else if i = 1 then t else lo + i

theorem issues (v : ℕ → V) (f : ℕ → F)
    (lo s t : ℕ) {R : List Ticket} (nd : (numbers R).Nodup) (nz : ∀ i ∈ numbers R, 2 ≤ i) :
    let S := (((R.map (reissue (rebase lo s t))).map (entry v f)) : Multiset (Key V F))
    S.Nodup ∧ ∀ k ∈ S, lo ≤ k.2 ∧ k.2 < lo + (numbers R).sum + 1 := by
  intro S
  have eq : S.map Prod.snd = ((numbers R).map (fun i => lo+i) : Multiset ℕ) := by
    change ((R.map (reissue (rebase lo s t))).map (entry v f) |>.map Prod.snd : Multiset ℕ) = _
    simp only [numbers,List.map_map]
    apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
    apply List.map_congr_left
    intro k hk
    have n := nz k.2.2 (List.mem_map.mpr ⟨k,hk,rfl⟩)
    simp [entry,reissue,rebase,show k.2.2 ≠ 0 by omega,show k.2.2 ≠ 1 by omega]
  constructor
  · apply Multiset.Nodup.of_map Prod.snd
    rw [eq]
    exact Multiset.coe_nodup.mpr (nd.map (fun _ _ h => Nat.add_left_cancel h))
  · intro k hk
    have := Multiset.mem_map.mpr (show ∃ a ∈ S, Prod.snd a = k.2 from ⟨k,hk,rfl⟩)
    rw [eq] at this
    obtain ⟨i,hi,e⟩ := List.mem_map.mp this
    have h : i ≤ (numbers R).sum := Multiset.le_sum_of_mem (show i ∈ (numbers R : Multiset ℕ) from hi)
    omega

def evidence (B : List New) (R : List Ticket) (p : ℕ × ℕ) :=
  ∃ a ∈ blacks B, ∃ b ∈ whites B, a.deg = p.1 ∧ b.deg = p.2 ∧
    ∃ e ∈ R, e.1 = a.name ∧ e.2.1 = b.name
end
def ready (B : List New) (R : List Ticket) :=
  blacks B ≠ [] ∧ whites B ≠ [] ∧
  ((blacks B).map New.name).Nodup ∧ 0 ∉ (blacks B).map New.name ∧
  ((whites B).map New.name).Nodup ∧ 0 ∉ (whites B).map New.name ∧
  (numbers R).Nodup ∧ ∀ i ∈ numbers R, 2 ≤ i

theorem realizeCC {B : List New} {R : List Ticket} {x y s t : ℕ} {Q : Demand}
    (h : Sound (cc 0 0 0 1) (cc x y s t) B R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : 2 ≤ s) (ht : 2 ≤ t) (st : s ≠ t)
    (valid : ready B R) (marks : ∀ p ∈ Q, evidence B R p) :
    Chunk ((blacks B).map New.deg : Multiset ℕ) ((whites B).map New.deg : Multiset ℕ) Q := by
  intro V F _ _ d u M N nm nn em en lo
  obtain ⟨b,w,bn,bp,wn,wp,rn,rp⟩ := valid
  obtain ⟨g,v,hg,eg⟩ := choose_names d nm em b bn bp
  obtain ⟨j,f,hj,ej⟩ := choose_names u nn en w wn wp
  let out : Gate V F := ⟨v x,f y,lo+s,lo+t⟩
  refine ⟨lo + (numbers R).sum + 1,by omega,out,fun eq => st (Nat.add_left_cancel eq),?_⟩
  intro a
  let V' := fun i => if i = 0 then a.x else v i
  let F' := fun i => if i = 0 then a.y else f i
  let σ := rebase lo a.s a.t
  obtain ⟨T,run⟩ := h V F V' F' σ
  rw [read_cc,read_cc,hereV,hereF] at run
  have ein : Gate.mk (V' 0) (F' 0) (σ 0) (σ 1) = a := rfl
  have eout : Gate.mk (V' x) (F' y) (σ s) (σ t) = out := by
    simp [V',F',hx,hy,σ,rebase,out,show s ≠ 0 by omega,show t ≠ 0 by omega,
      show s ≠ 1 by omega,show t ≠ 1 by omega]
  rw [ein,eout] at run
  have rv := refill eg a.x
  have sf := refill ej a.y
  obtain ⟨r,er,hr⟩ := dispatch (u:=V') hg rv (fun b => (stampV V' F' σ b).root)
    (fun e => e.1.1.1) (fun _ => rfl)
  obtain ⟨z,ez,hz⟩ := dispatch (u:=F') hj sf (fun b => (stampF V' F' σ b).root)
    (fun e => e.1.1.2) (fun _ => rfl)
  change (blacks B : Multiset New).map (stampV V' F' σ) = _ at er
  change (whites B : Multiset New).map (stampF V' F' σ) = _ at ez
  rw [er,ez] at run
  obtain ⟨nd,limit⟩ := issues V' F' lo a.s a.t rn rp
  refine ⟨T,_,r,z,run,nd,limit,hr,hz,?_⟩
  intro p hp
  obtain ⟨l,hl,m,hm,el,em',k,hk,kl,km⟩ := marks p hp
  refine ⟨V' l.name,F' m.name,(lookup (u:=V') hg rv l hl).trans el,(lookup (u:=F') hj sf m hm).trans em',?_⟩
  rw [← kl,← km]
  exact run.open_touch (k := entry V' F' (reissue σ k))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
def guess (n x y : ℕ) (a b : Slot) (rest : List Slot) : Option Act :=
  let s := 3*n
  let t := s+1
  let u := s+2
  if x ≠ 0 ∧ y ≠ 0 then
    if a.white then
      some (Act.white1 b.name a.name n n a.r.2 s t u (b.due-1) b.r (a.due-1) a.l (x-1) (y-1))
    else
      some (Act.black1 a.name n n b.name s t u a.r.2 (a.due-1) a.l (y-1) (x-1) (b.due-1) b.r)
  else if x = 0 ∧ y = 0 then
    match rest with
    | c::d::_ =>
      if a.white then
        some (Act.white3 b.name a.name d.name c.name a.r.2 s c.r.2 b.r.2
          (a.due-1) a.l (d.due-1) d.r)
      else
        some (Act.black3 a.name d.name c.name b.name s c.r.2 b.r.2 a.r.2
          (a.due-1) a.l (d.due-1) d.r)
    | _ => none
  else if a.white then
    match rest with
    | [] => some (Act.whiteDigon b.name a.name n a.r.2 s t b.r.2 (a.due-2) (x-1))
    | c::_ => some (Act.white2 b.name a.name n c.name a.r.2 s t b.r.2
        (a.due-1) a.l (x-1) (c.due-1) c.r)
  else
    match rest with
    | [] => some (Act.blackDigon a.name n b.name s t b.r.2 a.r.2 (a.due-2) (y-1))
    | c::_ => some (Act.black2 a.name n c.name b.name s t b.r.2 a.r.2
        (a.due-1) a.l (y-1) (c.due-1) c.r)

def decode (n i : ℕ) : List Slot → Option Act
  | a::b::l => guess n (i/32%32) (i/1024) a b l
  | _ => none
def normalize (l : List Slot) :=
  match l with
  | a::_ => if a.white then l.rotate 1 else l
  | [] => []
theorem normalize_perm (l : List Slot) : List.Perm (normalize l) l := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons a l =>
    simp only [normalize]
    split
    · exact List.rotate_perm _ _
    · exact List.Perm.refl _

def replay : ℕ → List Slot → List ℕ → Option Result
  | _, l, [] => some ⟨l,[],[],[]⟩
  | n, l, i :: tail =>
    let h := l.rotate (i%32)
    match decode n i h with
    | none => none
    | some q =>
      if h.take q.src.length = q.src then
        (replay (n+1) (normalize (q.dst ++ h.drop q.src.length)) tail).map fun k =>
          ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit,q.done ++ k.done⟩
      else none

theorem replay_sound {n : ℕ} {l : List Slot} {p : List ℕ} {a : Result}
    (h : replay n l p = some a) : Sound l a.dst a.add a.emit := by
  induction p generalizing n l a with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst a; exact Sound.nil _
  | cons i tail ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i q _
      split at h
      · rename_i he
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        have run : Sound (q.src ++ (l.rotate (i%32)).drop q.src.length)
            (q.dst ++ (l.rotate (i%32)).drop q.src.length) q.add q.emit := Sound.frame q.legal _
        have e := List.take_append_drop q.src.length (l.rotate (i%32))
        rw [he] at e
        rw [e] at run
        exact Sound.append (Sound.perm run (List.rotate_perm ..) (normalize_perm _).symm) (ih hb)
      · contradiction

def hits (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) :=
  ∀ p ∈ Q, evidence B R p
instance (B : List New) (R : List Ticket) : Decidable (ready B R) := by unfold ready; infer_instance
instance (B : List New) (R : List Ticket) (p : ℕ × ℕ) : Decidable (evidence B R p) := by
  unfold evidence; infer_instance
instance (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) : Decidable (hits Q B R) := by
  unfold hits; infer_instance
def accepts (I J : List ℕ) (Q : List (ℕ × ℕ)) (a : Result) :=
  match a.dst with
  | [b,c] =>
    let s := b.r.2
    let t := b.l.2
    decide (b.name ≠ 0 ∧ c.name ≠ 0 ∧ 2 ≤ s ∧ 2 ≤ t ∧ s ≠ t ∧
      [b,c] = cc b.name c.name s t ∧ ready a.add a.emit ∧
      (blacks a.add).map New.deg = I ∧ (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
  | _ => false
def check (I J : List ℕ) (Q : List (ℕ × ℕ)) (p : List ℕ) :=
  (replay 1 (cc 0 0 0 1) p).any (accepts I J Q)
theorem check_sound {I J : List ℕ} {Q : List (ℕ × ℕ)} (p : List ℕ)
    (h : check I J Q p = true) : Chunk I J {q | q ∈ Q} := by
  unfold check at h
  cases e : replay 1 (cc 0 0 0 1) p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change accepts I J Q a = true at h
    unfold accepts at h
    split at h
    · rename_i b c l
      obtain ⟨hb,hc,hs,ht,st,eq,hv,hi,hj,hm⟩ := of_decide_eq_true h
      rw [l,eq] at run
      rw [← hi,← hj]
      intro V F _ _ d t
      exact realizeCC (Q:={q | q ∈ Q}) run hb hc hs ht st hv hm d t
    · contradiction
theorem boost {n : ℕ} {l : List Slot} {p : List ℕ} {a : Result}
    (h : replay n l p = some a) : CanRaise l a.dst a.add a.emit a.done := by
  induction p generalizing n l a with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst a
    exact fun _ _ => Sound.nil _
  | cons i tail ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i q _
      split at h
      · rename_i he
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        intro d hd
        have qh := q.lift d (fun j hj => hd j (List.mem_append_left _ hj))
        have bh := ih hb d (fun j hj => hd j (List.mem_append_right _ hj))
        let z := (l.rotate (i%32)).drop q.src.length
        have run := qh.frame (z.map (Slot.raiseBy d))
        rw [← List.map_append,← List.map_append] at run
        have e : q.src ++ z = l.rotate (i%32) := by
          rw [← he]
          exact List.take_append_drop ..
        rw [e] at run
        simp only [List.map_append]
        exact Sound.append (Sound.perm run ((List.rotate_perm ..).map _)
          ((normalize_perm _).symm.map _)) bh
      · contradiction
structure Env (V F : Type) where
  v : ℕ → V
  f : ℕ → F
  tag : ℕ → ℕ
def Env.cut (a : Env V F) (l : List Slot) :=
  read a.v a.f (l.map (Slot.rekey a.tag))

abbrev Distinct (t : ℕ → ℕ) := ∀ i < 8, ∀ j < 8, t i = t j → i = j

def Span (l m : List Slot) (strong : Bool) (I J : Multiset ℕ) (Q : Demand) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ lo : ℕ, ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Env V F,
    ∀ a : Env V F, ∃ z : Env V F, (strong → z = y ∧ Distinct z.tag) ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T (a.cut l) (z.cut m) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q

namespace Span
variable {l m n : List Slot} {I J K L : Multiset ℕ} {Q W : Demand} {strong b : Bool}

theorem append (h : Span l m b I J Q) (k : Span m n strong K L W) :
    Span l n strong (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ _ _ d t M N hm hn ex ey lo
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,_,s1⟩ := h V F d t a p ha hb ea eb lo
  obtain ⟨hi,mh,z,s2⟩ := k V F d t c e hc he ec ee mid
  refine ⟨hi,lm.trans mh,z,?_⟩
  intro x
  obtain ⟨y,_,T,R,r,s,u,nd,bR,hr,hs,hT⟩ := s1 x
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',hU⟩ := s2 y
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨w,hw,T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem empty (l : List Slot) : Span l l false 0 0 ∅ := by
  intro V F _ _ v f d t M N _ _ ex ey lo
  have cm := congrArg Multiset.card ex
  have cn := congrArg Multiset.card ey
  simp at cm cn
  subst M N
  let i := Classical.choice v
  let j := Classical.choice f
  exact ⟨lo,le_rfl,⟨fun _ => i,fun _ => j,id⟩,fun x =>
    ⟨x,by simp,[],0,fun _ => side i j lo true,fun _ => side i j lo true,
      by simpa using Run.idle (x.cut l),by simp,by simp,by simp,by simp,by simp [Covers]⟩⟩

def Closing (l m : List Slot) :=
  ∀ {V F : Type} (z : Env V F), Distinct z.tag →
    ∃ a : Env V F, (a.cut l).reflect = z.cut m ∧ Rim (a.cut l).row (a.cut l).col

theorem finish {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m) :
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (T : List (Tile V F)) (d : V → ℕ) (u : F → ℕ),
      Web T d u ∧ univ.val.map d = x ::ₘ I ∧ univ.val.map u = y ::ₘ J ∧ Covers T d u Q := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have vx : Nonempty (Fin (x ::ₘ I).toList.length) := ⟨⟨0,by simp⟩⟩
  have fy : Nonempty (Fin (y ::ₘ J).toList.length) := ⟨⟨0,by simp⟩⟩
  obtain ⟨_,_,z,g⟩ := h _ _ d t univ.val univ.val univ.nodup univ.nodup ed et 0
  obtain ⟨w,hw,_⟩ := g z
  obtain ⟨rfl,inj⟩ := hw rfl
  obtain ⟨a,ea,rim⟩ := hc w inj
  obtain ⟨u,hu,T,R,r,s,run,nd,_,hr,hs,c⟩ := g a
  rw [(hu rfl).1,← ea] at run
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,T,d,t,
    Run.web (r:=r) (s:=s) run nd rim (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j)),ed,et,c⟩
end Span
namespace Span
variable {l m : List Slot} {I J : Multiset ℕ} {Q : Demand}
theorem marked {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m)
    (hq : (x,y) ∈ Q) : P x y I J := by
  obtain ⟨V,F,_,_,_,_,T,d,t,web,ed,et,c⟩ := h.finish hc
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  subst x y
  exact web.marked touch ed et

theorem uniform {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m)
    (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  obtain ⟨V,F,_,_,_,_,T,d,t,web,ed,et,_⟩ := h.finish hc
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (ed.symm ▸ Multiset.mem_cons_self x I :
    x ∈ univ.val.map d)
  have pos := web.degree.1 i
  have ex : ∃ q ∈ board T, ∃ b, q.1 b = i := by
    by_contra e
    have ze : ((board T).map fun q => wt q.1 i).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact show wt q.1 i = 0 by
        simp [wt,show q.1 false ≠ i from fun a => e ⟨q,hq,false,a⟩,
          show q.1 true ≠ i from fun a => e ⟨q,hq,true,a⟩]
    omega
  obtain ⟨q,hq,b,hb⟩ := ex
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  let j := p.rect.2 false
  have e : t j = y := by
    have hj : t j ∈ univ.val.map t := Multiset.mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [et] at hj
    exact (Multiset.mem_cons.mp hj).elim id (hy _)
  subst y
  exact web.marked ⟨p,hp,b,false,hb,rfl⟩ ed et
end Span
theorem reserve [Nonempty A] (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    {B : List New} (e : M.map d = (B.map New.deg : Multiset ℕ))
    (uniq : (B.map New.name).Nodup) (pos : ∀ i ∈ B.map New.name, 32 ≤ i) :
    ∃ (g : A → New) (v : ℕ → A), M.map g = (B : Multiset New) ∧
      ∀ i ∈ M, (g i).deg = d i ∧ 32 ≤ (g i).name ∧ v (g i).name = i := by
  classical
  obtain ⟨g,hg,hd⟩ := allocate d nd B e
  obtain ⟨a⟩ := ‹Nonempty A›
  let u := fun i => (g i).name
  have ec : M.map u = (B.map New.name : Multiset ℕ) := by
    change M.map u = (B : Multiset New).map New.name
    rw [← hg,Multiset.map_map]; rfl
  have hn : (M.map u).Nodup := by rw [ec]; exact Multiset.coe_nodup.mpr uniq
  have ni : ∀ i ∈ M.map u, 32 ≤ i := by rw [ec]; exact pos
  have inv (j : ℕ) : ∃ b, ∀ i ∈ M, u i = j → b = i := by
    by_cases h : ∃ i ∈ M, u i = j
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun k hk ek => (Multiset.nodup_map_iff_inj_on nd).mp hn _ hi _ hk ek.symm⟩
    · exact ⟨a,fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  choose v hv using inv
  exact ⟨g,v,hg,fun i hi => ⟨hd _ hi,ni _ (Multiset.mem_map.mpr ⟨i,hi,rfl⟩),hv _ i hi rfl⟩⟩
omit [DecidableEq V] [DecidableEq F] in
theorem batch (v : ℕ → V) (f : ℕ → F)
    (lo : ℕ) (σ : ℕ → ℕ) {R : List Ticket} (nd : (numbers R).Nodup) (nz : ∀ i ∈ numbers R, 32 ≤ i) :
    let S := (((R.map (reissue (fun i => if i < 32 then σ i else lo + i))).map (entry v f)) : Multiset (Key V F))
    S.Nodup ∧ ∀ k ∈ S, lo ≤ k.2 ∧ k.2 < lo + (numbers R).sum + 1 := by
  intro S
  have eq : S.map Prod.snd = ((numbers R).map (fun i => lo+i) : Multiset ℕ) := by
    change ((R.map (reissue (fun i => if i < 32 then σ i else lo + i))).map (entry v f) |>.map Prod.snd : Multiset ℕ) = _
    simp only [numbers,List.map_map]
    apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
    apply List.map_congr_left
    intro k hk
    have n := nz k.2.2 (List.mem_map.mpr ⟨k,hk,rfl⟩)
    simp [entry,reissue,show ¬k.2.2 < 32 by omega]
  constructor
  · apply Multiset.Nodup.of_map Prod.snd
    rw [eq]
    exact Multiset.coe_nodup.mpr (nd.map (fun _ _ h => Nat.add_left_cancel h))
  · intro k hk
    have := Multiset.mem_map.mpr (show ∃ a ∈ S, Prod.snd a = k.2 from ⟨k,hk,rfl⟩)
    rw [eq] at this
    obtain ⟨i,hi,e⟩ := List.mem_map.mp this
    have h : i ≤ (numbers R).sum := Multiset.le_sum_of_mem (show i ∈ (numbers R : Multiset ℕ) from hi)
    omega

section
omit [DecidableEq V] [DecidableEq F]
abbrev Change := Env ℕ ℕ
def Slot.sub (u : Change) (x : Slot) : Slot :=
  if x.white then
    ⟨true,u.f x.name,x.due,(u.v x.l.1,u.tag x.l.2),(u.v x.r.1,u.tag x.r.2)⟩
  else
    ⟨false,u.v x.name,x.due,(u.f x.l.1,u.tag x.l.2),(u.f x.r.1,u.tag x.r.2)⟩
def Env.comp (a : Env V F) (u : Change) : Env V F := ⟨a.v ∘ u.v,a.f ∘ u.f,a.tag ∘ u.tag⟩
theorem Env.sub (a : Env V F) (u : Change) (l : List Slot) :
    a.cut (l.map (Slot.sub u)) = (a.comp u).cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Env.cut at *
    cases e : x.white <;> simp only [List.map_cons,read,ih,Slot.sub,e,if_true,Bool.false_eq_true,if_false]
    all_goals congr 1; simp [atom,Slot.rekey,e,comp]

def Env.fill (a b : Env V F) : Env V F :=
  ⟨fun i => if i < 32 then a.v i else b.v i,fun i => if i < 32 then a.f i else b.f i,
    fun i => if i < 32 then a.tag i else b.tag i⟩

abbrev Below (x : Slot) := x.name < 32 ∧ x.l.1 < 32 ∧ x.l.2 < 32 ∧ x.r.1 < 32 ∧ x.r.2 < 32
abbrev Above (x : Slot) := 32 ≤ x.name ∧ 32 ≤ x.l.1 ∧ 32 ≤ x.l.2 ∧ 32 ≤ x.r.1 ∧ 32 ≤ x.r.2

theorem Env.below (a b : Env V F) {l : List Slot} (h : ∀ x ∈ l, Below x) :
    (a.fill b).cut l = a.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := h _ List.mem_cons_self
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases e : x.white <;> simp [atom,Slot.rekey,fill,e,hn,hl,hl',hr,hr']

theorem Env.above (a b : Env V F) {l : List Slot} (h : ∀ x ∈ l, Above x) :
    (a.fill b).cut l = b.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := h _ List.mem_cons_self
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases e : x.white <;> simp [atom,Slot.rekey,fill,e,not_lt_of_ge hn,not_lt_of_ge hl,not_lt_of_ge hl',
      not_lt_of_ge hr,not_lt_of_ge hr']
end
def ring2 (a b : ℕ) : List Slot :=
  [⟨false,0,a,(1,1),(1,0)⟩,⟨true,1,b,(0,0),(0,1)⟩]
def ring4 (a b c d : ℕ) : List Slot :=
  [⟨false,0,a,(3,3),(1,0)⟩,⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,⟨true,3,d,(2,2),(0,3)⟩]
theorem close2 (a b : ℕ) : Span.Closing (ring2 a b) (ring2 a b) := by
  intro V F z h
  let w : Env V F := ⟨z.v,z.f,fun i => z.tag (1-i)⟩
  have p : z.tag 0 ≠ z.tag 1 := fun e => Nat.zero_ne_one (h 0 (by decide) 1 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp [ring2,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,Edge.flip,side]
    exact Multiset.cons_swap _ _ 0
  · simp only [ring2,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub]
    refine ⟨by simp [Separate,side,p],by simp [Separate,side,Ne.symm p],by simp,?_⟩
    intro k hx _
    have e := hx _ (Multiset.mem_singleton_self _)
    exact ⟨_,fun x h => by obtain rfl := Multiset.mem_singleton.mp h; exact ⟨rfl,e.symm⟩⟩
theorem close4 (a b c d : ℕ) : Span.Closing (ring4 a b c d) (ring4 a d c b) := by
  intro V F z h
  let w : Env V F := ⟨z.v,fun i => z.f (4-i),fun i => z.tag (3-i)⟩
  have p : z.tag 0 ≠ z.tag 1 := fun e => Nat.zero_ne_one (h 0 (by decide) 1 (by decide) e)
  have q : z.tag 0 ≠ z.tag 3 := fun e => (by decide : (0:ℕ) ≠ 3) (h 0 (by decide) 3 (by decide) e)
  have r : z.tag 2 ≠ z.tag 1 := fun e => (by decide : (2:ℕ) ≠ 1) (h 2 (by decide) 1 (by decide) e)
  have s : z.tag 2 ≠ z.tag 3 := fun e => (by decide : (2:ℕ) ≠ 3) (h 2 (by decide) 3 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp only [ring4,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,
      zero_add,add_zero,Nat.reduceSub,Multiset.map_add,Multiset.map_singleton,Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [ring4,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p,q,r,s]
    · simp [Separate,side,Ne.symm p,Ne.symm q,Ne.symm r,Ne.symm s]
    · intro k hx hy
      simp [Agree] at hx hy
      obtain ⟨h₁,_⟩ := hx
      obtain ⟨h₃,h₄⟩ := hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x e
      rcases e with rfl|rfl
      · exact ⟨rfl,h₁.symm⟩
      · exact ⟨h₃.symm.trans h₁.symm,h₄⟩
abbrev Mask := List ℕ
def Fixed (p : Mask) (a b : Env V F) := ∀ i ∈ p,
  a.v i = b.v i ∧ a.f i = b.f i ∧ a.tag i = b.tag i
def Fit (p : Mask) (a : Env V F) (lo : ℕ) :=
  (∀ i ∈ p, a.tag i < lo) ∧ ∀ i ∈ p, ∀ j ∈ p, a.tag i = a.tag j → i = j

abbrev Own (p q : Mask) (u : Change) :=
  (∀ i ∈ q, (32 ≤ u.v i ∨ u.v i ∈ p) ∧ (32 ≤ u.f i ∨ u.f i ∈ p) ∧
    (32 ≤ u.tag i ∨ u.tag i ∈ p)) ∧ ∀ i ∈ q, ∀ j ∈ q, u.tag i = u.tag j → i = j

section
omit [DecidableEq V] [DecidableEq F]
theorem fixed_next {p q : Mask} {u : Change} {a c : Env V F}
    (b : Env V F) (h : Fixed p a c) (w : Own p q u) :
    Fixed q ((a.fill b).comp u) ((c.fill b).comp u) := by
  intro i hi
  obtain ⟨x,y,z⟩ := w.1 i hi
  simp only [Env.comp,Env.fill,Function.comp_apply]
  refine ⟨?_,?_,?_⟩
  · split
    · next k => exact (h _ (x.resolve_left (Nat.not_le.mpr k))).1
    · rfl
  · split
    · next k => exact (h _ (y.resolve_left (Nat.not_le.mpr k))).2.1
    · rfl
  · split
    · next k => exact (h _ (z.resolve_left (Nat.not_le.mpr k))).2.2
    · rfl

theorem fit_next {p q : Mask} {u : Change} {a : Env V F} {lo hi : ℕ}
    (b : Env V F) (g : ∀ i, b.tag i = lo+i) (h : Fit p a lo) (w : Own p q u)
    (limit : ∀ i ∈ q, lo + u.tag i < hi) :
    Fit q ((a.fill b).comp u) hi := by
  have old (i) (hi : i ∈ q) (k : u.tag i < 32) : u.tag i ∈ p :=
    (w.1 i hi).2.2.resolve_left (Nat.not_le.mpr k)
  simp only [Fit,Env.comp,Env.fill,Function.comp_apply,g]
  constructor
  · intro i hq
    split
    · next k => have := h.1 _ (old i hq k); have := limit i hq; omega
    · exact limit i hq
  · intro i hq j ht e
    apply w.2 _ hq _ ht
    split at e <;> split at e
    · next k l => exact h.2 _ (old i hq k) _ (old j ht l) e
    · next k _ => have := h.1 _ (old i hq k); omega
    · next _ l => have := h.1 _ (old j ht l); omega
    · omega
end
def Path (l m : List Slot) (p q : Mask) (I J : Multiset ℕ) (Q : Demand) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ (lo : ℕ) (a₀ : Env V F), Fit p a₀ lo → ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Env V F, Fit q y hi ∧
    ∀ a : Env V F, Fixed p a a₀ → ∃ z : Env V F, Fixed q z y ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T (a.cut l) (z.cut m) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q

namespace Path
variable {l m n : List Slot} {I J K L : Multiset ℕ} {Q W : Demand} {p₀ p₁ p₂ : Mask}

theorem append (h : Path l m p₀ p₁ I J Q) (k : Path m n p₁ p₂ K L W) :
    Path l n p₀ p₂ (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ _ _ d t M N hm hn ex ey lo a₀ hf₀
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,y₀,fy,s1⟩ := h V F d t a p ha hb ea eb lo a₀ hf₀
  obtain ⟨hi,mh,z,fz,s2⟩ := k V F d t c e hc he ec ee mid y₀ fy
  refine ⟨hi,lm.trans mh,z,fz,?_⟩
  intro x hx
  obtain ⟨y,hy,T,R,r,s,u,nd,bR,hr,hs,hT⟩ := s1 x hx
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',hU⟩ := s2 y hy
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨w,hw,T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem empty (l : List Slot) (p : Mask) : Path l l p p 0 0 ∅ := by
  intro V F _ _ v f d t M N _ _ ex ey lo a₀ hf₀
  have cm := congrArg Multiset.card ex
  have cn := congrArg Multiset.card ey
  simp at cm cn
  subst M N
  let i := Classical.choice v
  let j := Classical.choice f
  exact ⟨lo,le_rfl,a₀,hf₀,fun x hx =>
    ⟨x,hx,[],0,fun _ => side i j lo true,fun _ => side i j lo true,
      by simpa using Run.idle (x.cut l),by simp,by simp,by simp,by simp,by simp [Covers]⟩⟩

end Path
abbrev Clear (B : List New) (R : List Ticket) :=
  ((blacks B).map New.name).Nodup ∧ (∀ i ∈ (blacks B).map New.name, 32 ≤ i) ∧
  ((whites B).map New.name).Nodup ∧ (∀ i ∈ (whites B).map New.name, 32 ≤ i) ∧
  (numbers R).Nodup ∧ ∀ i ∈ numbers R, 32 ≤ i

theorem offer {l m : List Slot} {u : Change} {B : List New} {R : List Ticket}
    {Q : Demand} {p q : Mask}
    (h : Sound l (m.map (Slot.sub u)) B R)
    (hl : ∀ x ∈ l, Below x)
    (hm : Own p q u)
    (vld : Clear B R) (marks : ∀ p ∈ Q, evidence B R p) :
    Path l m p q ((blacks B).map New.deg : Multiset ℕ) ((whites B).map New.deg : Multiset ℕ) Q := by
  intro V F _ _ _ _ d t M N nm nn em en lo a₀ ha₀
  obtain ⟨bn,bp,wn,wp,rn,rp⟩ := vld
  obtain ⟨g,v,hg,eg⟩ := reserve d nm em bn bp
  obtain ⟨j,f,hj,ej⟩ := reserve t nn en wn wp
  let b : Env V F := ⟨v,f,fun i => lo+i⟩
  let hi := lo + (numbers R).sum + (q.map u.tag).sum + 1
  have bound : ∀ i ∈ q, lo + u.tag i < hi := by
    intro i hi'
    have hle : u.tag i ≤ (q.map u.tag).sum := Multiset.le_sum_of_mem
      (show u.tag i ∈ (q.map u.tag : Multiset ℕ) from List.mem_map.mpr ⟨i,hi',rfl⟩)
    unfold hi; omega
  refine ⟨hi,by unfold hi; omega,(a₀.fill b).comp u,fit_next b (fun _ => rfl) ha₀ hm bound,?_⟩
  intro a ha
  let c := a.fill b
  have out := c.sub u m
  obtain ⟨T,run⟩ := h V F c.v c.f c.tag
  have ein : c.cut l = a.cut l := Env.below a b hl
  unfold Env.cut at ein out
  rw [ein,out,hereV,hereF] at run
  have rv : ∀ i ∈ M, (g i).deg = d i ∧ c.v (g i).name = i := by
    intro i hi
    obtain ⟨he,hn,hv⟩ := eg i hi
    exact ⟨he,(if_neg (not_lt_of_ge hn)).trans hv⟩
  have sf : ∀ i ∈ N, (j i).deg = t i ∧ c.f (j i).name = i := by
    intro i hi
    obtain ⟨he,hn,hv⟩ := ej i hi
    exact ⟨he,(if_neg (not_lt_of_ge hn)).trans hv⟩
  obtain ⟨r,er,hr⟩ := dispatch (u:=c.v) hg rv (fun b => (stampV c.v c.f c.tag b).root)
    (fun e => e.1.1.1) (fun _ => rfl)
  obtain ⟨s,es,hs⟩ := dispatch (u:=c.f) hj sf (fun b => (stampF c.v c.f c.tag b).root)
    (fun e => e.1.1.2) (fun _ => rfl)
  change (blacks B : Multiset New).map (stampV c.v c.f c.tag) = _ at er
  change (whites B : Multiset New).map (stampF c.v c.f c.tag) = _ at es
  rw [er,es] at run
  obtain ⟨nd,limit⟩ := batch c.v c.f lo a.tag rn rp
  refine ⟨c.comp u,fixed_next b ha hm,T,_,r,s,run,nd,?_,hr,hs,?_⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := limit k hk
    unfold hi; omega
  intro p hp
  obtain ⟨l,hl,m,hm,el,em',k,hk,kl,km⟩ := marks p hp
  refine ⟨c.v l.name,c.f m.name,(lookup (u:=c.v) hg rv l hl).trans el,(lookup (u:=c.f) hj sf m hm).trans em',?_⟩
  rw [← kl,← km]
  exact run.open_touch (k := entry c.v c.f (reissue c.tag k))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
abbrev all8 := List.range 8
abbrev Inside (p : Mask) (x : Slot) :=
  x.name ∈ p ∧ x.l.1 ∈ p ∧ x.l.2 ∈ p ∧ x.r.1 ∈ p ∧ x.r.2 ∈ p
omit [DecidableEq V] [DecidableEq F] in
theorem Fixed.eq {p : Mask} {a b : Env V F} {l : List Slot}
    (h : Fixed p a b) (ok : ∀ x ∈ l, Inside p x) : a.cut l = b.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := ok _ List.mem_cons_self
    have e := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    unfold Env.cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases eq : x.white <;> simp [atom,Slot.rekey,eq,(h _ hn).1,(h _ hn).2.1,(h _ hl).1,
      (h _ hl).2.1,(h _ hl').2.2,(h _ hr).1,(h _ hr).2.1,(h _ hr').2.2]

theorem Path.harden {l m : List Slot} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m [] all8 I J Q) (ok : ∀ x ∈ m, Inside all8 x) :
    Span l m true I J Q := by
  intro V F _ _ v f d t M N hm hn ex ey lo
  let i := Classical.choice v
  let j := Classical.choice f
  let a₀ : Env V F := ⟨fun _ => i,fun _ => j,id⟩
  obtain ⟨hi,le,z,fz,s⟩ := h V F d t M N hm hn ex ey lo a₀ (by simp [Fit])
  refine ⟨hi,le,z,?_⟩
  intro a
  obtain ⟨b,hb,T,R,r,u,run,c⟩ := s a (by simp [Fixed])
  rw [hb.eq ok] at run
  exact ⟨z,fun _ => ⟨rfl,fun i hi j hj => fz.2 i (List.mem_range.mpr hi) j
    (List.mem_range.mpr hj)⟩,T,R,r,u,run,c⟩
def replacement (m t : List ℕ) : Change :=
  ⟨fun i => m.getD i 32,fun i => m.getD i 32,fun i => t.getD i (1000+i)⟩
def sufficient (m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (a : Result) :=
  decide (a.dst = m.map (Slot.sub u) ∧ Own p₀ p₁ u ∧
    Clear a.add a.emit ∧ (blacks a.add).map New.deg = I ∧
    (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
def frozen (l m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (p : List ℕ) :=
  decide (∀ x ∈ l, Below x) && (replay 32 l p).any (sufficient m p₀ p₁ u I J Q)
theorem frozen_sound {l m : List Slot} {p₀ p₁ : Mask} {I J : List ℕ} {Q : List (ℕ × ℕ)}
    (u : Change) (p : List ℕ) (h : frozen l m p₀ p₁ u I J Q p = true) :
    Path l m p₀ p₁ I J {q | q ∈ Q} := by
  obtain ⟨hl,h⟩ := Bool.and_eq_true_iff.mp h
  cases e : replay 32 l p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change sufficient m p₀ p₁ u I J Q a = true at h
    obtain ⟨eq,hm,hv,hi,hj,ht⟩ := of_decide_eq_true h
    rw [eq] at run
    rw [← hi,← hj]
    intro V F _ _ _ _ d t
    exact offer (u:=u) (Q:={q | q ∈ Q}) run (of_decide_eq_true hl) hm hv ht V F d t
theorem clear_raised {B : List New} {R : List Ticket} (d : Shift) (h : Clear B R) :
    Clear (B.map (New.raiseBy d)) R := by
  have e : (blacks (B.map (New.raiseBy d))).map New.name = (blacks B).map New.name ∧
      (whites (B.map (New.raiseBy d))).map New.name = (whites B).map New.name := by
    clear h
    induction B with
    | nil => exact ⟨rfl,rfl⟩
    | cons x B ih =>
      simp only [blacks,whites] at *
      cases eq : x.white <;> simp [New.raiseBy,eq,ih.1,ih.2]
  unfold Clear
  rw [e.1,e.2]
  exact h

def record (l : List Slot) (p : List ℕ) : Result :=
  (replay 32 l p).getD ⟨[],[],[],[]⟩
def inflate (x : Label) (n : ℕ) : Shift := fun y => if y = x then n else 0

theorem flex {l m : List Slot} {a b : Mask} {I J : List ℕ} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  let d := inflate x n
  have run := boost h d (fun y hy => by unfold d inflate; exact if_neg (show y ≠ x from fun ey => free (ey ▸ hy)))
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) run low own (clear_raised d valid) (by simp)
theorem Path.plus {l m r : List Slot} {a b c : Mask} {I J K L : Multiset ℕ}
    (h : Path l m a b I J ∅) (k : Path m r b c K L ∅) :
    Path l r a c (I+K) (J+L) ∅ := by
  simpa only [Set.empty_union] using h.append k

theorem Path.restrict {l m : List Slot} {a b c d : Mask} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m a b I J Q) (ha : a ⊆ c) (hb : d ⊆ b) :
    Path l m c d I J Q := by
  intro V F _ _ _ _ f g M N hm hn ex ey lo x hx
  obtain ⟨hi,ge,y,hy,k⟩ := h V F f g M N hm hn ex ey lo x
    ⟨fun i hi => hx.1 i (ha hi), fun i hi j hj => hx.2 i (ha hi) j (ha hj)⟩
  refine ⟨hi,ge,y,⟨fun i hi => hy.1 i (hb hi),fun i hi j hj => hy.2 i (hb hi) j (hb hj)⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,q⟩ := k z (fun i hi => hz i (ha hi))
  exact ⟨w,fun i hi => hw i (hb hi),q⟩

namespace Mixed
abbrev Bag := Multiset ℕ
def firm (x : Label) (B : List New) := B.filter fun u => (u.white,u.name) != x
theorem preserved (x : Label) (n : ℕ) (B : List New) {R : List Ticket} {q : ℕ × ℕ}
    (h : evidence (firm x B) R q) : evidence (B.map (New.raiseBy (inflate x n))) R q := by
  obtain ⟨a,ha,b,hb,w⟩ := h
  have stable (u : New) (h : u∈firm x B) : u∈B.map (New.raiseBy (inflate x n)) := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
    have e : (u.white,u.name) ≠ x := by simpa using h₂
    exact List.mem_map.mpr ⟨u,h₁,by simp [New.raiseBy,inflate,e]⟩
  exact ⟨a,List.mem_filter.mpr ⟨stable a (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩,
    b,List.mem_filter.mpr ⟨stable b (List.mem_filter.mp hb).1,(List.mem_filter.mp hb).2⟩,w⟩

theorem shiftHit {l m : List Slot} {a b : Mask} {I J : List ℕ} {Q : List (ℕ × ℕ)} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J)
    (c : hits Q (firm x (record L p).add) (record L p).emit) :
    Path l m a b I J {q | q ∈ Q} := by
  let d := inflate x n
  have run := boost h d (fun y hy => by unfold d inflate; exact if_neg (show y ≠ x from fun ey => free (ey ▸ hy)))
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) (Q:={q | q ∈ Q}) run low own (clear_raised d valid)
    (fun q hq => preserved x n _ (c q hq))

def Fare (n : ℕ) (I J : Bag) :=
  ∀ (r b : ℕ) (a : Mask), 1 ≤ b → b ≤ 3 → a = [0] ∨ a = all8 →
    Path (ring2 (n+r) b) (ring2 r b) a a I J ∅

theorem Fare.empty : Fare 0 0 0 := by
  intro r b a _ _ _
  rw [zero_add]
  exact Path.empty _ _

theorem Fare.add {n m : ℕ} {I J K L : Bag} (h : Fare n I J) (g : Fare m K L) :
    Fare (n+m) (I+K) (J+L) := by
  intro r b a l u k
  rw [Nat.add_assoc]
  exact (h (m+r) b a l u k).plus (g r b a l u k)


theorem fare6 : Fare 4 (Multiset.replicate 4 2) (Multiset.replicate 2 6) := by
  intro n b a l u k
  rw [Nat.add_comm 4 n]
  interval_cases b <;> rcases k with rfl|rfl
  · exact flex (l:=ring2 (n+4) 1) (m:=ring2 (n+0) 1) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 1) [6144, 6208, 65, 67, 67, 3]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 1) (m:=ring2 (n+0) 1) (a:=all8) (b:=all8)
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 1) [6144, 6208, 65, 67, 67, 3]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 2) (m:=ring2 (n+0) 2) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 2) [6208, 6208, 65, 1, 65, 3]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 2) (m:=ring2 (n+0) 2) (a:=all8) (b:=all8)
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 2) [6208, 6208, 65, 1, 65, 3]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 3) (m:=ring2 (n+0) 3) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 3) [6208, 6208, 65, 65, 5, 1]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 3) (m:=ring2 (n+0) 3) (a:=all8) (b:=all8)
      (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,0) n (ring2 4 3) [6208, 6208, 65, 65, 5, 1]
      (replacement [0, 33] [99, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem fare5 : Fare 4 (Multiset.replicate 3 2) (Multiset.replicate 2 5) := by
  intro n b a l u k
  rw [Nat.add_comm 4 n]
  interval_cases b <;> rcases k with rfl|rfl
  · exact flex (l:=ring2 (n+4) 1) (m:=ring2 (n+0) 1) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 1) [5120, 5184, 65, 67, 3]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 1) (m:=ring2 (n+0) 1) (a:=all8) (b:=all8)
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 1) [5120, 5184, 65, 67, 3]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 2) (m:=ring2 (n+0) 2) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 2) [5184, 5184, 65, 1, 1]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 2) (m:=ring2 (n+0) 2) (a:=all8) (b:=all8)
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 2) [5184, 5184, 65, 1, 1]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 3) (m:=ring2 (n+0) 3) (a:=[0]) (b:=[0])
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 3) [5184, 5184, 67, 5, 1]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact flex (l:=ring2 (n+4) 3) (m:=ring2 (n+0) 3) (a:=all8) (b:=all8)
      (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) n (ring2 4 3) [5184, 5184, 67, 5, 1]
      (replacement [0, 33] [99, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg0 : Path (ring2 (1) 3) (ring2 (1) 3) [] all8
    ([4, 2] : List ℕ) ([6] : List ℕ) {q | q ∈ ([(4,6)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,6)]) (l:=(ring2 (1) 3)) (m:=(ring2 (1) 3)) (a:=[]) (b:=all8)
    (I:=[4, 2]) (J:=[6]) (false,16) 0 (ring2 (1) 3) [129, 6144, 65]
    (replacement [34, 33] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg1 : Path (ring2 (1) 3) (ring2 (1) 4) [] all8
    ([4] : List ℕ) ([5] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (1) 3)) (m:=(ring2 (1) 4)) (a:=[]) (b:=all8)
    (I:=[4]) (J:=[5]) (false,16) 0 (ring2 (1) 3) [129, 5120]
    (replacement [32, 33] [99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg2 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+5) 3) [] all8
    ([4, n+6] : List ℕ) ([6] : List ℕ) {q | q ∈ ([(4,6)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,6)]) (l:=(ring2 (1) 3)) (m:=(ring2 (n+5) 3)) (a:=[]) (b:=all8)
    (I:=[4, n+6]) (J:=[6]) (false,34) n (ring2 (1) 3) [129, 6144, 193]
    (replacement [34, 33] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg3 : Path (ring2 (5) 3) (ring2 (1) 3) all8 all8
    ([2, 2, 2, 2] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 3)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, 2]) (J:=[6, 6]) (false,16) 0 (ring2 (5) 3) [6208, 65, 3, 6208, 65, 3]
    (replacement [0, 35] [105, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg4 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+5) 1) [] [0]
    ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 3)) (m:=(ring2 (n+5) 1)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring2 (1) 3) [193]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg5 : Path (ring2 (5) 1) (ring2 (1) 4) [0] all8
    ([2, 2, 2, 4] : List ℕ) ([6, 5, 6] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (5) 1)) (m:=(ring2 (1) 4)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, 4]) (J:=[6, 5, 6]) (false,16) 0 (ring2 (5) 1) [6144, 5184, 65, 67, 131, 6144, 1]
    (replacement [36, 37] [111, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg6 : Path (ring2 (5) 3) (ring2 (1) 4) all8 all8
    ([2, 2, 2] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 3)) (m:=(ring2 (1) 4)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2]) (J:=[5, 6]) (false,16) 0 (ring2 (5) 3) [5184, 65, 3, 6208, 1]
    (replacement [0, 35] [105, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg7 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+5) 2) [] all8
    ([4, n+6] : List ℕ) ([5] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (1) 3)) (m:=(ring2 (n+5) 2)) (a:=[]) (b:=all8)
    (I:=[4, n+6]) (J:=[5]) (false,34) n (ring2 (1) 3) [129, 5120, 193]
    (replacement [34, 33] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg8 : Path (ring2 (5) 2) (ring2 (1) 3) all8 all8
    ([2, 2, 2] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2]) (J:=[5, 6]) (false,16) 0 (ring2 (5) 2) [5184, 1, 6208, 65, 3]
    (replacement [0, 34] [102, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg9 : Path (ring2 (5) 3) (ring2 (1) 3) all8 all8
    ([2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 3)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2]) (J:=[5, 5]) (false,16) 0 (ring2 (5) 3) [5184, 65, 3, 5184, 1]
    (replacement [0, 35] [105, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg10 (n : ℕ) : Path (ring2 (1) 4) (ring2 (n+5) 2) [] [0]
    ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 4)) (m:=(ring2 (n+5) 2)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring2 (1) 4) [193]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg11 : Path (ring2 (5) 2) (ring2 (1) 3) [0] all8
    ([4, 2, 2, 2] : List ℕ) ([5, 5, 5] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (5) 2)) (m:=(ring2 (1) 3)) (a:=[0]) (b:=all8)
    (I:=[4, 2, 2, 2]) (J:=[5, 5, 5]) (false,16) 0 (ring2 (5) 2) [5248, 5122, 5184, 65, 69, 5, 1]
    (replacement [0, 32] [96, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg12 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+4) 3) [] all8
    ([4, n+5] : List ℕ) ([6] : List ℕ) {q | q ∈ ([(4,6)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,6)]) (l:=(ring2 (1) 3)) (m:=(ring2 (n+4) 3)) (a:=[]) (b:=all8)
    (I:=[4, n+5]) (J:=[6]) (false,34) n (ring2 (1) 3) [129, 6144, 161]
    (replacement [34, 33] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg13 (n : ℕ) : Path (ring2 (4) 3) (ring2 (n+5) 3) all8 all8
    ([2, 2, 2, n+7] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 3)) (m:=(ring2 (n+5) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, n+7]) (J:=[6, 6]) (false,36) n (ring2 (4) 3) [6208, 65, 3, 6208, 225, 0]
    (replacement [36, 35] [111, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg14 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+4) 1) [] [0]
    ([n+5] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 3)) (m:=(ring2 (n+4) 1)) (a:=[]) (b:=[0])
    (I:=[n+5]) (J:=[]) (false,32) n (ring2 (1) 3) [161]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg15 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+3) 2) [0] all8
    ([2, 2, 4, n+7, 2, 2, 2] : List ℕ) ([5, 6, 6, 6] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (4) 1)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 4, n+7, 2, 2, 2]) (J:=[5, 6, 6, 6]) (false,37) n (ring2 (4) 1) [5120, 6208, 65, 129, 1, 6368, 2, 6208, 65, 67, 3]
    (replacement [37, 39] [117, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg16 : Path (ring2 (3) 2) (ring2 (1) 4) all8 all8
    ([2] : List ℕ) ([6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 2)) (m:=(ring2 (1) 4)) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[6]) (false,16) 0 (ring2 (3) 2) [6208, 1]
    (replacement [0, 32] [96, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg17 (n : ℕ) : Path (ring2 (4) 3) (ring2 (n+3) 2) all8 all8
    ([2, 2, n+7, 2, 2, 2] : List ℕ) ([5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 3)) (m:=(ring2 (n+3) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7, 2, 2, 2]) (J:=[5, 6, 6]) (false,35) n (ring2 (4) 3) [5184, 65, 3, 6368, 2, 6208, 65, 67, 3]
    (replacement [35, 37] [111, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg18 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+4) 2) [] all8
    ([4, n+5] : List ℕ) ([5] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (1) 3)) (m:=(ring2 (n+4) 2)) (a:=[]) (b:=all8)
    (I:=[4, n+5]) (J:=[5]) (false,34) n (ring2 (1) 3) [129, 5120, 161]
    (replacement [34, 33] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg19 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+5) 3) all8 all8
    ([2, 2, n+7] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+5) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7]) (J:=[5, 6]) (false,35) n (ring2 (4) 2) [5184, 1, 6208, 225, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg20 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+4) 1) [] all8
    ([4, 2, n+5] : List ℕ) ([6] : List ℕ) {q | q ∈ ([(4,6)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,6)]) (l:=(ring2 (1) 3)) (m:=(ring2 (n+4) 1)) (a:=[]) (b:=all8)
    (I:=[4, 2, n+5]) (J:=[6]) (false,35) n (ring2 (1) 3) [129, 6144, 65, 161]
    (replacement [35, 33] [106, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg21 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+5) 2) all8 all8
    ([2, 2, n+7] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+5) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7]) (J:=[5, 6]) (false,35) n (ring2 (4) 1) [5120, 6208, 65, 225, 1]
    (replacement [35, 33] [106, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg22 (n : ℕ) : Path (ring2 (4) 3) (ring2 (n+5) 3) all8 all8
    ([2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 3)) (m:=(ring2 (n+5) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7]) (J:=[5, 5]) (false,35) n (ring2 (4) 3) [5184, 65, 3, 5344, 2]
    (replacement [35, 35] [108, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg23 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+5) 2) all8 all8
    ([2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+5) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7]) (J:=[5, 5]) (false,35) n (ring2 (4) 2) [5184, 1, 5184, 225, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg24 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+3) 1) [0] all8
    ([2, 4, n+7, 2, 2, 2] : List ℕ) ([5, 5, 5, 5] : List ℕ) {q | q ∈ ([(4,5)] : List (ℕ × ℕ))} := by
  exact shiftHit (Q:=[(4,5)]) (l:=(ring2 (4) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 4, n+7, 2, 2, 2]) (J:=[5, 5, 5, 5]) (false,35) n (ring2 (4) 1) [5120, 5184, 129, 225, 5122, 5184, 65, 67, 4, 0]
    (replacement [35, 36] [123, 109]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)

theorem leg25 : Path (ring2 (3) 1) (ring2 (1) 4) all8 all8
    ([] : List ℕ) ([5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 1)) (m:=(ring2 (1) 4)) (a:=all8) (b:=all8)
    (I:=[]) (J:=[5]) (false,16) 0 (ring2 (3) 1) [5120]
    (replacement [0, 32] [96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg26 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+5) 1) all8 all8
    ([2, 2, 2, n+7] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+5) 1)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, n+7]) (J:=[6, 6]) (false,36) n (ring2 (4) 1) [6144, 6208, 65, 65, 225, 0]
    (replacement [36, 33] [111, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg27 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 3) all8 all8
    ([2, 2, 2, n+6, 2] : List ℕ) ([6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, n+6, 2]) (J:=[6, 6, 6]) (false,36) n (ring2 (5) 1) [6144, 6208, 65, 67, 195, 6144, 65, 3]
    (replacement [36, 37] [111, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg28 : Path (ring2 (3) 3) (ring2 (1) 3) all8 all8
    ([2, 2] : List ℕ) ([6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 3)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2]) (J:=[6]) (false,16) 0 (ring2 (3) 3) [6208, 65, 3]
    (replacement [0, 32] [96, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg29 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+5) 2) all8 all8
    ([2, 2, 2, n+7] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+5) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, n+7]) (J:=[6, 6]) (false,36) n (ring2 (4) 2) [6208, 1, 6208, 65, 225, 1]
    (replacement [36, 34] [109, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg30 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 2) all8 all8
    ([2, 2, 2, n+6, 2, 2] : List ℕ) ([6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, 2, n+6, 2, 2]) (J:=[6, 6, 6]) (false,36) n (ring2 (5) 2) [6208, 1, 6208, 65, 195, 6144, 65, 67, 3]
    (replacement [36, 37] [111, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg31 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+4) 3) all8 all8
    ([2, 2, n+6] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+4) 3)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6]) (J:=[5, 6]) (false,35) n (ring2 (4) 2) [5184, 1, 6208, 193, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg32 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+5) 1) all8 all8
    ([2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+5) 1)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+7]) (J:=[5, 5]) (false,35) n (ring2 (4) 1) [5120, 5184, 65, 225, 1]
    (replacement [35, 33] [106, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg33 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 2) all8 all8
    ([2, 2, n+6, 2, 2] : List ℕ) ([5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6, 2, 2]) (J:=[5, 6, 6]) (false,35) n (ring2 (5) 1) [5120, 6208, 65, 195, 6144, 65, 67, 3]
    (replacement [35, 36] [108, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg34 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+4) 2) all8 all8
    ([2, 2, n+6] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+4) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6]) (J:=[5, 5]) (false,35) n (ring2 (4) 2) [5184, 1, 5184, 193, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg35 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+4) 1) all8 all8
    ([2, 2, n+6] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+4) 1)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6]) (J:=[5, 5]) (false,35) n (ring2 (4) 1) [5120, 5184, 65, 193, 1]
    (replacement [35, 33] [106, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg36 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 2) all8 all8
    ([2, 2, n+6, 2] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 2)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6, 2]) (J:=[5, 5, 5]) (false,35) n (ring2 (5) 1) [5120, 5184, 65, 195, 5120, 65, 3]
    (replacement [35, 36] [108, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg37 : Path (ring2 (3) 2) (ring2 (1) 3) all8 all8
    ([2] : List ℕ) ([5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 2)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[5]) (false,16) 0 (ring2 (3) 2) [5184, 1]
    (replacement [0, 32] [96, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg38 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 1) all8 all8
    ([2, 2, n+6, 2, 2] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 1)) (a:=all8) (b:=all8)
    (I:=[2, 2, n+6, 2, 2]) (J:=[5, 5, 5]) (false,35) n (ring2 (5) 2) [5184, 1, 5184, 193, 5120, 65, 67, 3]
    (replacement [35, 36] [108, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg39 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+3) 1) [] [0]
    ([n+4] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 3)) (m:=(ring2 (n+3) 1)) (a:=[]) (b:=[0])
    (I:=[n+4]) (J:=[]) (false,32) n (ring2 (1) 3) [129]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg40 : Path (ring2 (3) 1) (ring2 (1) 3) [0] all8
    ([2] : List ℕ) ([6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 1)) (m:=(ring2 (1) 3)) (a:=[0]) (b:=all8)
    (I:=[2]) (J:=[6]) (false,16) 0 (ring2 (3) 1) [6144, 65]
    (replacement [33, 32] [100, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg41 (n : ℕ) : Path (ring2 (1) 4) (ring2 (n+3) 2) [] [0]
    ([n+4] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 4)) (m:=(ring2 (n+3) 2)) (a:=[]) (b:=[0])
    (I:=[n+4]) (J:=[]) (false,32) n (ring2 (1) 4) [129]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg42 : Path (ring2 (3) 2) (ring2 (1) 4) [0] all8
    ([2] : List ℕ) ([6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 2)) (m:=(ring2 (1) 4)) (a:=[0]) (b:=all8)
    (I:=[2]) (J:=[6]) (false,16) 0 (ring2 (3) 2) [6208, 1]
    (replacement [0, 32] [96, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg43 : Path (ring2 (3) 1) (ring2 (1) 4) [0] all8
    ([] : List ℕ) ([5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 1)) (m:=(ring2 (1) 4)) (a:=[0]) (b:=all8)
    (I:=[]) (J:=[5]) (false,16) 0 (ring2 (3) 1) [5120]
    (replacement [0, 32] [96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg44 : Path (ring2 (3) 2) (ring2 (1) 3) [0] all8
    ([2] : List ℕ) ([5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 2)) (m:=(ring2 (1) 3)) (a:=[0]) (b:=all8)
    (I:=[2]) (J:=[5]) (false,16) 0 (ring2 (3) 2) [5184, 1]
    (replacement [0, 32] [96, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg45 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+3) 1) [0] all8
    ([2, 2, 2, n+5] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+5]) (J:=[6, 6]) (false,36) n (ring2 (4) 1) [6144, 6208, 65, 65, 161, 0]
    (replacement [36, 33] [111, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg46 : Path (ring2 (3) 1) (ring2 (1) 3) all8 all8
    ([2] : List ℕ) ([6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (3) 1)) (m:=(ring2 (1) 3)) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[6]) (false,16) 0 (ring2 (3) 1) [6144, 65]
    (replacement [33, 32] [100, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg47 (n : ℕ) : Path (ring2 (1) 4) (ring2 (n+4) 2) [] [0]
    ([n+5] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 4)) (m:=(ring2 (n+4) 2)) (a:=[]) (b:=[0])
    (I:=[n+5]) (J:=[]) (false,32) n (ring2 (1) 4) [161]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg48 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, 2, n+5] : List ℕ) ([6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+5]) (J:=[6, 6]) (false,36) n (ring2 (4) 2) [6208, 1, 6208, 65, 161, 1]
    (replacement [36, 34] [109, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg49 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+3) 2) [0] all8
    ([2, 2, n+5] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+5]) (J:=[5, 6]) (false,35) n (ring2 (4) 1) [5120, 6208, 65, 161, 1]
    (replacement [35, 33] [106, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg50 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+3) 3) [0] all8
    ([2, 2, n+5] : List ℕ) ([5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+3) 3)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+5]) (J:=[5, 6]) (false,35) n (ring2 (4) 2) [5184, 1, 6208, 161, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg51 (n : ℕ) : Path (ring2 (4) 1) (ring2 (n+3) 1) [0] all8
    ([2, 2, n+5] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+5]) (J:=[5, 5]) (false,35) n (ring2 (4) 1) [5120, 5184, 65, 161, 1]
    (replacement [35, 33] [106, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg52 (n : ℕ) : Path (ring2 (4) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, n+5] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (4) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+5]) (J:=[5, 5]) (false,35) n (ring2 (4) 2) [5184, 1, 5184, 161, 0]
    (replacement [35, 34] [108, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg53 (n : ℕ) : Path (ring2 (1) 3) (ring2 (n+6) 1) [] [0]
    ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 3)) (m:=(ring2 (n+6) 1)) (a:=[]) (b:=[0])
    (I:=[n+7]) (J:=[]) (false,32) n (ring2 (1) 3) [225]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg54 (n : ℕ) : Path (ring2 (6) 1) (ring2 (n+3) 1) [0] all8
    ([2, 2, 2, n+7, 2, 2, 2, 2] : List ℕ) ([6, 6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+7, 2, 2, 2, 2]) (J:=[6, 6, 6, 6]) (false,36) n (ring2 (6) 1) [6144, 6208, 65, 67, 227, 6144, 6208, 65, 69, 69, 5, 2]
    (replacement [36, 33] [129, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg55 (n : ℕ) : Path (ring2 (1) 4) (ring2 (n+6) 2) [] [0]
    ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (1) 4)) (m:=(ring2 (n+6) 2)) (a:=[]) (b:=[0])
    (I:=[n+7]) (J:=[]) (false,32) n (ring2 (1) 4) [225]
    (replacement [32, 1] [97, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg56 (n : ℕ) : Path (ring2 (6) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, 2, 2, n+7, 2, 2, 2] : List ℕ) ([6, 6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, 2, n+7, 2, 2, 2]) (J:=[6, 6, 6, 6]) (false,38) n (ring2 (6) 2) [6208, 1, 6208, 65, 67, 3, 6368, 2, 6208, 65, 67, 3]
    (replacement [38, 40] [120, 129]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg57 (n : ℕ) : Path (ring2 (6) 1) (ring2 (n+3) 2) [0] all8
    ([2, 2, 2, n+7, 2, 2, 2] : List ℕ) ([5, 6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 1)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+7, 2, 2, 2]) (J:=[5, 6, 6, 6]) (false,37) n (ring2 (6) 1) [5120, 6208, 65, 67, 3, 6368, 2, 6208, 65, 67, 3]
    (replacement [37, 39] [117, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg58 (n : ℕ) : Path (ring2 (6) 2) (ring2 (n+5) 3) [0] all8
    ([2, 2, 2, 2, n+7] : List ℕ) ([5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 2)) (m:=(ring2 (n+5) 3)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, 2, n+7]) (J:=[5, 6, 6]) (false,38) n (ring2 (6) 2) [5184, 1, 6208, 65, 3, 6208, 225, 0]
    (replacement [38, 37] [117, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg59 (n : ℕ) : Path (ring2 (6) 1) (ring2 (n+3) 1) [0] all8
    ([2, 2, n+7, 2, 2, 2, 2] : List ℕ) ([5, 5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+7, 2, 2, 2, 2]) (J:=[5, 5, 6, 6]) (false,35) n (ring2 (6) 1) [5120, 5184, 65, 227, 6144, 6208, 65, 69, 69, 5, 2]
    (replacement [35, 33] [126, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg60 (n : ℕ) : Path (ring2 (6) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, 2, n+7, 2, 2, 2] : List ℕ) ([5, 5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+7, 2, 2, 2]) (J:=[5, 5, 6, 6]) (false,37) n (ring2 (6) 2) [5184, 1, 5184, 65, 3, 6368, 2, 6208, 65, 67, 3]
    (replacement [37, 39] [117, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg61 (n : ℕ) : Path (ring2 (6) 2) (ring2 (n+5) 3) [0] all8
    ([2, 2, 2, n+7] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 2)) (m:=(ring2 (n+5) 3)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+7]) (J:=[5, 5, 5]) (false,37) n (ring2 (6) 2) [5184, 1, 5184, 65, 3, 5344, 2]
    (replacement [37, 37] [114, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg62 (n : ℕ) : Path (ring2 (6) 1) (ring2 (n+3) 1) [0] all8
    ([2, 2, n+7, 2, 2, 2] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (6) 1)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+7, 2, 2, 2]) (J:=[5, 5, 5, 5]) (false,35) n (ring2 (6) 1) [5120, 5184, 65, 227, 5120, 5184, 65, 69, 5, 2]
    (replacement [35, 33] [123, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg63 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 3) [0] all8
    ([2, 2, 2, n+6, 2] : List ℕ) ([6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 3)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+6, 2]) (J:=[6, 6, 6]) (false,36) n (ring2 (5) 1) [6144, 6208, 65, 67, 195, 6144, 65, 3]
    (replacement [36, 37] [111, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg64 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, 2, n+6, 2, 2] : List ℕ) ([6, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, 2, n+6, 2, 2]) (J:=[6, 6, 6]) (false,36) n (ring2 (5) 2) [6208, 1, 6208, 65, 195, 6144, 65, 67, 3]
    (replacement [36, 37] [111, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg65 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 2) [0] all8
    ([2, 2, n+6, 2, 2] : List ℕ) ([5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2, 2]) (J:=[5, 6, 6]) (false,35) n (ring2 (5) 1) [5120, 6208, 65, 195, 6144, 65, 67, 3]
    (replacement [35, 36] [108, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg66 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 1) [0] all8
    ([2, 2, n+6, 2, 2, 2] : List ℕ) ([5, 6, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2, 2, 2]) (J:=[5, 6, 6]) (false,35) n (ring2 (5) 2) [5184, 1, 6208, 193, 6144, 65, 67, 67, 3]
    (replacement [35, 36] [108, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg67 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 3) [0] all8
    ([2, 2, n+6, 2] : List ℕ) ([5, 5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 3)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2]) (J:=[5, 5, 6]) (false,35) n (ring2 (5) 1) [5120, 5184, 65, 195, 6144, 65, 3]
    (replacement [35, 36] [108, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg68 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 2) [0] all8
    ([2, 2, n+6, 2, 2] : List ℕ) ([5, 5, 6] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2, 2]) (J:=[5, 5, 6]) (false,35) n (ring2 (5) 2) [5184, 1, 5184, 193, 6144, 65, 67, 3]
    (replacement [35, 36] [108, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg69 (n : ℕ) : Path (ring2 (5) 1) (ring2 (n+3) 2) [0] all8
    ([2, 2, n+6, 2] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 1)) (m:=(ring2 (n+3) 2)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2]) (J:=[5, 5, 5]) (false,35) n (ring2 (5) 1) [5120, 5184, 65, 195, 5120, 65, 3]
    (replacement [35, 36] [108, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem leg70 (n : ℕ) : Path (ring2 (5) 2) (ring2 (n+3) 1) [0] all8
    ([2, 2, n+6, 2, 2] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact flex (l:=(ring2 (5) 2)) (m:=(ring2 (n+3) 1)) (a:=[0]) (b:=all8)
    (I:=[2, 2, n+6, 2, 2]) (J:=[5, 5, 5]) (false,35) n (ring2 (5) 2) [5184, 1, 5184, 193, 5120, 65, 67, 3]
    (replacement [35, 36] [108, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl


structure Tax where
  n : ℕ
  c : ℕ
  j : Bag
  due : Fare n (Multiset.replicate c 2) j

def Tax.zero : Tax := ⟨0,0,0,Fare.empty⟩
def Tax.five (a : Tax) : Tax := ⟨a.n+4,a.c+3,a.j+Multiset.replicate 2 5,
  by rw [Multiset.replicate_add]; exact a.due.add fare5⟩
def Tax.six (a : Tax) : Tax := ⟨a.n+4,a.c+4,a.j+Multiset.replicate 2 6,
  by rw [Multiset.replicate_add]; exact a.due.add fare6⟩

structure Coin where
  base : ℕ
  tax : Tax

def Coin.degree (a : Coin) := a.tax.n+a.base
def xt (S : Multiset Coin) := S.map Coin.degree
def yt (S : Multiset Coin) := (S.map fun a => a.tax.j).sum
def ct (S : Multiset Coin) := (S.map fun a => a.tax.c).sum
def weight (S : Multiset Coin) := (S.map fun a => a.base-2).sum

def coin (b : ℕ) (a : Tax) : Coin := ⟨b,a⟩

def tip (b : Bool) := ring2 1 (if b then 4 else 3)
def sent (q : ℕ) : Demand := {p | p ∈ ([(4,q)] : List (ℕ × ℕ))}
def Deal (p z : Bool) (S : Multiset Coin) (f g c : ℕ) (Q : Demand) :=
  Path (tip p) (tip z) [] all8 (Multiset.replicate (c+ct S) 2+xt S)
    (Multiset.replicate f 5 + Multiset.replicate g 6 + yt S) Q

theorem one (a : ℕ) (s : Bag) : a ::ₘ s = {a} + s := by simp
theorem coe_push (i : ℕ) (l : List ℕ) : ((i::l : List ℕ) : Bag) = {i}+(l:Bag) := by simp
theorem coe_empty : (([] : List ℕ) : Bag) = 0 := rfl


set_option maxHeartbeats 1400000 in
theorem deal0 : Deal false false (coin 4 Tax.zero ::ₘ 0)
    0 1 1 (sent 6) := by
  have h := leg0
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal1 : Deal false true (coin 4 Tax.zero ::ₘ 0)
    1 0 0 (sent 5) := by
  have h := leg1
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  exact h

set_option maxHeartbeats 1400000 in
theorem deal2 (a1 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    0 3 4 (sent 6) := by
  have h := (leg2 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal3 (a1 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    1 2 3 (sent 5) := by
  have h := (leg4 a1.n) |>.append (a1.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append leg5
  simp only [Set.union_empty,Set.empty_union] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal4 (a1 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    1 2 3 (sent 6) := by
  have h := (leg2 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg6
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal5 (a1 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    2 1 3 (sent 5) := by
  have h := (leg7 a1.n) |>.append (a1.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append leg8
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal6 (a1 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    2 1 3 (sent 6) := by
  have h := (leg2 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg9
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal7 (a1 : Tax) : Deal true false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ 0)
    3 0 3 (sent 5) := by
  have h := (leg10 a1.n) |>.append (a1.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append leg11
  simp only [Set.union_empty,Set.empty_union] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal8 (a1 a2 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    0 5 7 (sent 6) := by
  have h := (leg12 a1.n) |>.append (a1.due 4 3 all8 (by decide) (by decide) (by decide)) |>.append (leg13 a2.n) |>.append (a2.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal9 (a1 a2 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    1 4 6 (sent 5) := by
  have h := (leg14 a1.n) |>.append (a1.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg15 a2.n) |>.append (a2.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty,Set.empty_union] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal10 (a1 a2 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    1 4 6 (sent 6) := by
  have h := (leg12 a1.n) |>.append (a1.due 4 3 all8 (by decide) (by decide) (by decide)) |>.append (leg17 a2.n) |>.append (a2.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal11 (a1 a2 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    2 3 6 (sent 5) := by
  have h := (leg18 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg19 a2.n) |>.append (a2.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal12 (a1 a2 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    2 3 6 (sent 6) := by
  have h := (leg20 a1.n) |>.append (a1.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg21 a2.n) |>.append (a2.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append leg8
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal13 (a1 a2 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    3 2 5 (sent 5) := by
  have h := (leg18 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg19 a2.n) |>.append (a2.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg6
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal14 (a1 a2 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    3 2 5 (sent 6) := by
  have h := (leg12 a1.n) |>.append (a1.due 4 3 all8 (by decide) (by decide) (by decide)) |>.append (leg22 a2.n) |>.append (a2.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg6
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal15 (a1 a2 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    4 1 5 (sent 5) := by
  have h := (leg18 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg23 a2.n) |>.append (a2.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append leg8
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal16 (a1 a2 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    4 1 5 (sent 6) := by
  have h := (leg12 a1.n) |>.append (a1.due 4 3 all8 (by decide) (by decide) (by decide)) |>.append (leg22 a2.n) |>.append (a2.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg9
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal17 (a1 a2 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0)
    5 0 4 (sent 5) := by
  have h := (leg14 a1.n) |>.append (a1.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg24 a2.n) |>.append (a2.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty,Set.empty_union] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal18 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    0 7 10 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg26 a3.n) |>.append (a3.due 5 1 all8 (by decide) (by decide) (by decide)) |>.append (leg27 a1.n) |>.append (a1.due 3 3 all8 (by decide) (by decide) (by decide)) |>.append leg28
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal19 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    1 6 9 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg29 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append (leg30 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal20 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    1 6 9 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg21 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append (leg30 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal21 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    2 5 9 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg31 a1.n) |>.append (a1.due 4 3 all8 (by decide) (by decide) (by decide)) |>.append (leg13 a3.n) |>.append (a3.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal22 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    2 5 9 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg32 a3.n) |>.append (a3.due 5 1 all8 (by decide) (by decide) (by decide)) |>.append (leg27 a1.n) |>.append (a1.due 3 3 all8 (by decide) (by decide) (by decide)) |>.append leg28
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal23 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    3 4 8 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg23 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append (leg30 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal24 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    3 4 8 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg32 a3.n) |>.append (a3.due 5 1 all8 (by decide) (by decide) (by decide)) |>.append (leg33 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal25 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    4 3 8 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg34 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg19 a3.n) |>.append (a3.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal26 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    4 3 8 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg35 a1.n) |>.append (a1.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg21 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append leg8
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal27 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    5 2 7 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg34 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg19 a3.n) |>.append (a3.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg6
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal28 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    5 2 7 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg32 a3.n) |>.append (a3.due 5 1 all8 (by decide) (by decide) (by decide)) |>.append (leg36 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal29 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    6 1 7 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg34 a1.n) |>.append (a1.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg23 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append leg8
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal30 (a1 a2 a3 : Tax) : Deal false false (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    6 1 7 (sent 6) := by
  have h := (leg20 a2.n) |>.append (a2.due 4 1 all8 (by decide) (by decide) (by decide)) |>.append (leg32 a3.n) |>.append (a3.due 5 1 all8 (by decide) (by decide) (by decide)) |>.append (leg36 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg37
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal31 (a1 a2 a3 : Tax) : Deal false true (coin 4 Tax.zero ::ₘ coin 6 a1 ::ₘ coin 5 a2 ::ₘ coin 7 a3 ::ₘ 0)
    7 0 6 (sent 5) := by
  have h := (leg18 a2.n) |>.append (a2.due 4 2 all8 (by decide) (by decide) (by decide)) |>.append (leg23 a3.n) |>.append (a3.due 5 2 all8 (by decide) (by decide) (by decide)) |>.append (leg38 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Tax.zero,Nat.zero_add,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal32 (a0 : Tax) : Deal false false (coin 4 a0 ::ₘ 0)
    0 1 1 ∅ := by
  have h := (leg39 a0.n) |>.append (a0.due 3 1 [0] (by decide) (by decide) (by decide)) |>.append leg40
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal33 (a0 : Tax) : Deal true true (coin 4 a0 ::ₘ 0)
    0 1 1 ∅ := by
  have h := (leg41 a0.n) |>.append (a0.due 3 2 [0] (by decide) (by decide) (by decide)) |>.append leg42
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal34 (a0 : Tax) : Deal false true (coin 4 a0 ::ₘ 0)
    1 0 0 ∅ := by
  have h := (leg39 a0.n) |>.append (a0.due 3 1 [0] (by decide) (by decide) (by decide)) |>.append leg43
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal35 (a0 : Tax) : Deal true false (coin 4 a0 ::ₘ 0)
    1 0 1 ∅ := by
  have h := (leg41 a0.n) |>.append (a0.due 3 2 [0] (by decide) (by decide) (by decide)) |>.append leg44
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal36 (a0 a1 : Tax) : Deal false false (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    0 3 4 ∅ := by
  have h := (leg14 a0.n) |>.append (a0.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg45 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal37 (a0 a1 : Tax) : Deal true true (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    0 3 4 ∅ := by
  have h := (leg47 a0.n) |>.append (a0.due 4 2 [0] (by decide) (by decide) (by decide)) |>.append (leg48 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal38 (a0 a1 : Tax) : Deal false true (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    1 2 3 ∅ := by
  have h := (leg14 a0.n) |>.append (a0.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg49 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal39 (a0 a1 : Tax) : Deal true false (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    1 2 4 ∅ := by
  have h := (leg47 a0.n) |>.append (a0.due 4 2 [0] (by decide) (by decide) (by decide)) |>.append (leg50 a1.n) |>.append (a1.due 3 3 all8 (by decide) (by decide) (by decide)) |>.append leg28
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal40 (a0 a1 : Tax) : Deal false false (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    2 1 3 ∅ := by
  have h := (leg14 a0.n) |>.append (a0.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg51 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal41 (a0 a1 : Tax) : Deal true true (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    2 1 3 ∅ := by
  have h := (leg47 a0.n) |>.append (a0.due 4 2 [0] (by decide) (by decide) (by decide)) |>.append (leg52 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal42 (a0 a1 : Tax) : Deal false true (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    3 0 2 ∅ := by
  have h := (leg14 a0.n) |>.append (a0.due 4 1 [0] (by decide) (by decide) (by decide)) |>.append (leg51 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal43 (a0 a1 : Tax) : Deal true false (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0)
    3 0 3 ∅ := by
  have h := (leg47 a0.n) |>.append (a0.due 4 2 [0] (by decide) (by decide) (by decide)) |>.append (leg52 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg37
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal44 (a0 a1 : Tax) : Deal false false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    0 5 8 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg54 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal45 (a0 a1 : Tax) : Deal true true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    0 5 8 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg56 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal46 (a0 a1 : Tax) : Deal false true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    1 4 7 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg57 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal47 (a0 a1 : Tax) : Deal true false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    1 4 8 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg58 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal48 (a0 a1 : Tax) : Deal false false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    2 3 7 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg59 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal49 (a0 a1 : Tax) : Deal true true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    2 3 7 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg60 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal50 (a0 a1 : Tax) : Deal false true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    3 2 6 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg59 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal51 (a0 a1 : Tax) : Deal true false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    3 2 7 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg61 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg3
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal52 (a0 a1 : Tax) : Deal false false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    4 1 6 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg62 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal53 (a0 a1 : Tax) : Deal true true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    4 1 6 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg61 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg6
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal54 (a0 a1 : Tax) : Deal false true (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    5 0 5 ∅ := by
  have h := (leg53 a0.n) |>.append (a0.due 6 1 [0] (by decide) (by decide) (by decide)) |>.append (leg62 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal55 (a0 a1 : Tax) : Deal true false (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0)
    5 0 6 ∅ := by
  have h := (leg55 a0.n) |>.append (a0.due 6 2 [0] (by decide) (by decide) (by decide)) |>.append (leg61 a1.n) |>.append (a1.due 5 3 all8 (by decide) (by decide) (by decide)) |>.append leg9
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal56 (a0 a1 : Tax) : Deal false false (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    0 4 6 ∅ := by
  have h := (leg4 a0.n) |>.append (a0.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append (leg63 a1.n) |>.append (a1.due 3 3 all8 (by decide) (by decide) (by decide)) |>.append leg28
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal57 (a0 a1 : Tax) : Deal true true (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    0 4 6 ∅ := by
  have h := (leg10 a0.n) |>.append (a0.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append (leg64 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal58 (a0 a1 : Tax) : Deal false true (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    1 3 5 ∅ := by
  have h := (leg4 a0.n) |>.append (a0.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append (leg65 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal59 (a0 a1 : Tax) : Deal true false (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    1 3 6 ∅ := by
  have h := (leg10 a0.n) |>.append (a0.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append (leg66 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal60 (a0 a1 : Tax) : Deal false false (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    2 2 5 ∅ := by
  have h := (leg4 a0.n) |>.append (a0.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append (leg67 a1.n) |>.append (a1.due 3 3 all8 (by decide) (by decide) (by decide)) |>.append leg28
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal61 (a0 a1 : Tax) : Deal true true (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    2 2 5 ∅ := by
  have h := (leg10 a0.n) |>.append (a0.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append (leg68 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal62 (a0 a1 : Tax) : Deal false true (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    3 1 4 ∅ := by
  have h := (leg4 a0.n) |>.append (a0.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append (leg69 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg16
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal63 (a0 a1 : Tax) : Deal true false (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    3 1 5 ∅ := by
  have h := (leg10 a0.n) |>.append (a0.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append (leg70 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg46
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal64 (a0 a1 : Tax) : Deal false false (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    4 0 4 ∅ := by
  have h := (leg4 a0.n) |>.append (a0.due 5 1 [0] (by decide) (by decide) (by decide)) |>.append (leg69 a1.n) |>.append (a1.due 3 2 all8 (by decide) (by decide) (by decide)) |>.append leg37
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl

set_option maxHeartbeats 1400000 in
theorem deal65 (a0 a1 : Tax) : Deal true true (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0)
    4 0 4 ∅ := by
  have h := (leg10 a0.n) |>.append (a0.due 5 2 [0] (by decide) (by decide) (by decide)) |>.append (leg70 a1.n) |>.append (a1.due 3 1 all8 (by decide) (by decide) (by decide)) |>.append leg25
  simp only [Set.union_empty] at h
  unfold Deal
  simp only [xt,yt,ct,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    Coin.degree,coin,Nat.add_zero]
  convert h using 1 <;> first | rfl |
    simp only [Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,one,
      coe_push,coe_empty,zero_add,add_zero]; ac_rfl


def point (b : Bool) : ℕ := if b then 1 else 0
def root : Coin := coin 4 Tax.zero
def Play (S : Multiset Coin) (f g y : ℕ) :=
  ∃ p z c, 2*(c+S.card+1)+point z=3*f+4*g+point p ∧ Deal p z (root ::ₘ S) f g c (sent y)
def Free (S : Multiset Coin) (k : ℕ) :=
  ∀ p f g, f+g=k → ∃ z c, 2*(c+S.card)+point z=3*f+4*g+point p ∧ Deal p z S f g c ∅

def held (y f g : ℕ) := y=5 ∧ 0<f ∨ y=6 ∧ 0<g

theorem Deal.append {p z t : Bool} {a b : Multiset Coin} {f g c h i d : ℕ} {Q : Demand}
    (u : Deal p z a f g c Q) (v : Deal z t b h i d ∅) :
    Deal p t (a+b) (f+h) (g+i) (c+d) Q := by
  unfold Deal at u v ⊢
  have w := u.append (v.restrict (List.nil_subset _) (show all8 ⊆ all8 from fun _ h => h))
  rw [Set.union_empty] at w
  simp only [xt,ct,yt,Multiset.map_add,Multiset.sum_add,Multiset.replicate_add] at w ⊢
  convert w using 1 <;> ac_rfl

theorem Play.join {S R : Multiset Coin} {y f g u v : ℕ}
    (h : Play S f g y) (k : Free R (u+v)) : Play (R+S) (u+f) (v+g) y := by
  obtain ⟨p,z,c,hc,h⟩ := h
  obtain ⟨t,d,hd,w⟩ := k z u v rfl
  refine ⟨p,t,c+d,?_,?_⟩
  · rw [Multiset.card_add]; omega
  rw [add_comm R,add_comm u,add_comm v,← Multiset.cons_add]
  exact h.append w

def Basic (S : Multiset Coin) (k : ℕ) := ∀ f g y, f+g=k → held y f g → Play S f g y


theorem useE : Basic (0) 1 := by
  intro f g y e h
  have v : f ≤ 1 := by omega
  interval_cases f
  · have hg : g=1 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · omega
    · exact ⟨false,false,1,by simp [point],deal0⟩
  · have hg : g=0 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,0,by simp [point],deal1⟩
    · omega

theorem useEg (a0 : Tax) : Basic (coin 6 a0 ::ₘ 0) 3 := by
  intro f g y e h
  have v : f ≤ 3 := by omega
  interval_cases f
  · have hg : g=3 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · omega
    · exact ⟨false,false,4,by simp [point],deal2 a0⟩
  · have hg : g=2 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,3,by simp [point],deal3 a0⟩
    · exact ⟨false,true,3,by simp [point],deal4 a0⟩
  · have hg : g=1 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,3,by simp [point],deal5 a0⟩
    · exact ⟨false,false,3,by simp [point],deal6 a0⟩
  · have hg : g=0 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨true,false,3,by simp [point],deal7 a0⟩
    · omega

theorem useEfh (a0 a1 : Tax) : Basic (coin 5 a0 ::ₘ coin 7 a1 ::ₘ 0) 5 := by
  intro f g y e h
  have v : f ≤ 5 := by omega
  interval_cases f
  · have hg : g=5 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · omega
    · exact ⟨false,false,7,by simp [point],deal8 a0 a1⟩
  · have hg : g=4 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,6,by simp [point],deal9 a0 a1⟩
    · exact ⟨false,true,6,by simp [point],deal10 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,6,by simp [point],deal11 a0 a1⟩
    · exact ⟨false,false,6,by simp [point],deal12 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,5,by simp [point],deal13 a0 a1⟩
    · exact ⟨false,true,5,by simp [point],deal14 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,5,by simp [point],deal15 a0 a1⟩
    · exact ⟨false,false,5,by simp [point],deal16 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,4,by simp [point],deal17 a0 a1⟩
    · omega

theorem useEgfh (a0 a1 a2 : Tax) : Basic (coin 6 a0 ::ₘ coin 5 a1 ::ₘ coin 7 a2 ::ₘ 0) 7 := by
  intro f g y e h
  have v : f ≤ 7 := by omega
  interval_cases f
  · have hg : g=7 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · omega
    · exact ⟨false,false,10,by simp [point],deal18 a0 a1 a2⟩
  · have hg : g=6 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,9,by simp [point],deal19 a0 a1 a2⟩
    · exact ⟨false,true,9,by simp [point],deal20 a0 a1 a2⟩
  · have hg : g=5 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,9,by simp [point],deal21 a0 a1 a2⟩
    · exact ⟨false,false,9,by simp [point],deal22 a0 a1 a2⟩
  · have hg : g=4 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,8,by simp [point],deal23 a0 a1 a2⟩
    · exact ⟨false,true,8,by simp [point],deal24 a0 a1 a2⟩
  · have hg : g=3 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,8,by simp [point],deal25 a0 a1 a2⟩
    · exact ⟨false,false,8,by simp [point],deal26 a0 a1 a2⟩
  · have hg : g=2 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,7,by simp [point],deal27 a0 a1 a2⟩
    · exact ⟨false,true,7,by simp [point],deal28 a0 a1 a2⟩
  · have hg : g=1 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,false,7,by simp [point],deal29 a0 a1 a2⟩
    · exact ⟨false,false,7,by simp [point],deal30 a0 a1 a2⟩
  · have hg : g=0 := by omega
    subst g
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨false,true,6,by simp [point],deal31 a0 a1 a2⟩
    · omega

theorem usee (a0 : Tax) : Free (coin 4 a0 ::ₘ 0) 1 := by
  intro p f g e
  have v : f ≤ 1 := by omega
  cases p <;> interval_cases f
  · have hg : g=1 := by omega
    subst g
    exact ⟨false,1,by simp [point],deal32 a0⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨true,0,by simp [point],deal34 a0⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨true,1,by simp [point],deal33 a0⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨false,1,by simp [point],deal35 a0⟩

theorem useff (a0 a1 : Tax) : Free (coin 5 a0 ::ₘ coin 5 a1 ::ₘ 0) 3 := by
  intro p f g e
  have v : f ≤ 3 := by omega
  cases p <;> interval_cases f
  · have hg : g=3 := by omega
    subst g
    exact ⟨false,4,by simp [point],deal36 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨true,3,by simp [point],deal38 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨false,3,by simp [point],deal40 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨true,2,by simp [point],deal42 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    exact ⟨true,4,by simp [point],deal37 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨false,4,by simp [point],deal39 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨true,3,by simp [point],deal41 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨false,3,by simp [point],deal43 a0 a1⟩

theorem usegg (a0 a1 : Tax) : Free (coin 6 a0 ::ₘ coin 6 a1 ::ₘ 0) 4 := by
  intro p f g e
  have v : f ≤ 4 := by omega
  cases p <;> interval_cases f
  · have hg : g=4 := by omega
    subst g
    exact ⟨false,6,by simp [point],deal56 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    exact ⟨true,5,by simp [point],deal58 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨false,5,by simp [point],deal60 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨true,4,by simp [point],deal62 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨false,4,by simp [point],deal64 a0 a1⟩
  · have hg : g=4 := by omega
    subst g
    exact ⟨true,6,by simp [point],deal57 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    exact ⟨false,6,by simp [point],deal59 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨true,5,by simp [point],deal61 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨false,5,by simp [point],deal63 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨true,4,by simp [point],deal65 a0 a1⟩

theorem usehh (a0 a1 : Tax) : Free (coin 7 a0 ::ₘ coin 7 a1 ::ₘ 0) 5 := by
  intro p f g e
  have v : f ≤ 5 := by omega
  cases p <;> interval_cases f
  · have hg : g=5 := by omega
    subst g
    exact ⟨false,8,by simp [point],deal44 a0 a1⟩
  · have hg : g=4 := by omega
    subst g
    exact ⟨true,7,by simp [point],deal46 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    exact ⟨false,7,by simp [point],deal48 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨true,6,by simp [point],deal50 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨false,6,by simp [point],deal52 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨true,5,by simp [point],deal54 a0 a1⟩
  · have hg : g=5 := by omega
    subst g
    exact ⟨true,8,by simp [point],deal45 a0 a1⟩
  · have hg : g=4 := by omega
    subst g
    exact ⟨false,8,by simp [point],deal47 a0 a1⟩
  · have hg : g=3 := by omega
    subst g
    exact ⟨true,7,by simp [point],deal49 a0 a1⟩
  · have hg : g=2 := by omega
    subst g
    exact ⟨false,7,by simp [point],deal51 a0 a1⟩
  · have hg : g=1 := by omega
    subst g
    exact ⟨true,6,by simp [point],deal53 a0 a1⟩
  · have hg : g=0 := by omega
    subst g
    exact ⟨false,6,by simp [point],deal55 a0 a1⟩

theorem basicAdd {S R : Multiset Coin} {u v : ℕ}
    (h : Basic S (u+1)) (k : Free R v) : Basic (R+S) ((u+1)+v) := by
  intro f g y e m
  obtain ⟨a,b,c,d,rfl,rfl,e₁,e₂,l⟩ : ∃ a b c d : ℕ, f=a+c ∧ g=b+d ∧ a+b=v ∧ c+d=u+1 ∧
      held y c d := by
    unfold held at *
    let a := min v (f-(if y=5 then 1 else 0))
    refine ⟨a,v-a,f-a,g-(v-a),?_⟩
    unfold a
    split <;> omega
  rw [← e₁] at k
  exact (h c d y e₂ l).join k

def Can (S : Multiset Coin) := ∀ a ∈ S, 4 ≤ a.base ∧ a.base ≤ 7

theorem without {S : Multiset Coin} {a : Coin} (h : Can (a ::ₘ S)) :
    Can S := fun _ m => h _ (Multiset.mem_cons_of_mem m)

theorem thin (S : Multiset Coin) (h : Can S)
    (ne : ∀ a∈S, a.base ≠ 4)
    (np : ∀ a b T, S=a ::ₘ b ::ₘ T → a.base ≠ b.base) :
    ∀ k, weight S + 2 = 2*(k+1) → Basic S (k+1) := by
  have take (S : Multiset Coin) (i : ℕ) (h : ∀ a b T, S=a ::ₘ b ::ₘ T → a.base ≠ b.base) :
      ∃ U : Multiset Coin, (S=U ∨ ∃ a, S=coin i a ::ₘ U) ∧
        (∀ a∈U, a.base ≠ i) ∧ (∀ a b T, U=a ::ₘ b ::ₘ T → a.base ≠ b.base) := by
    by_cases q : ∀ a∈S, a.base ≠ i
    · exact ⟨S,.inl rfl,q,h⟩
    obtain ⟨⟨j,a⟩,m,e⟩ : ∃ a∈S, a.base=i := by
      by_contra r; exact q (fun a m e => r ⟨a,m,e⟩)
    change j=i at e
    subst j
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem m
    refine ⟨U,.inr ⟨a,rfl⟩,?_,?_⟩
    · intro b mb eq
      obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem mb
      exact h _ _ T rfl eq.symm
    rintro b c T rfl
    exact h b c (⟨i,a⟩ ::ₘ T) (by simp [Multiset.cons_swap])
  obtain ⟨U,u,nu,pu⟩ := take S 6 np
  obtain ⟨V,v,nv,pv⟩ := take U 5 pu
  obtain ⟨R,w,nw,_⟩ := take V 7 pv
  have sub {S U : Multiset Coin} {i : ℕ} (g : S=U ∨ ∃ a, S=coin i a ::ₘ U) :
      U ⊆ S := by
    rcases g with rfl|⟨a,rfl⟩
    · exact fun _ m => m
    exact fun _ m => Multiset.mem_cons_of_mem m
  have er : R=0 := by
    by_contra f
    obtain ⟨a,m⟩ := Multiset.exists_mem_of_ne_zero f
    have l := sub w m
    have p := sub v l
    have t := sub u p
    have := h a t
    have := ne a t
    have := nu a p
    have := nv a l
    have := nw a m
    omega
  subst R
  intro k e
  rcases u with rfl|⟨a,rfl⟩ <;> rcases v with rfl|⟨b,rfl⟩ <;> rcases w with rfl|⟨c,rfl⟩ <;>
    simp [weight,coin] at e <;> first | omega | skip
  · have : k=0 := by omega
    subst k; exact useE
  · have : k=4 := by omega
    subst k; exact useEfh b c
  · have : k=2 := by omega
    subst k; exact useEg a
  have : k=6 := by omega
  subst k; exact useEgfh a b c


theorem weight_add (U V : Multiset Coin) : weight (U+V)=weight U+weight V := by
  simp [weight]

theorem groups (S : Multiset Coin) (h : Can S) (k : ℕ) (e : weight S + 2 = 2*(k+1)) :
    Basic S (k+1) := by
  by_cases m : ∃ U V i, S=U+V ∧ U≠0 ∧ Free U i ∧ weight U = 2*i
  · obtain ⟨U,V,i,rfl,ne,p,a⟩ := m
    rw [weight_add,a] at e
    have g := groups V (fun _ h₁ => h _ (Multiset.mem_add.mpr (.inr h₁))) (k-i) (by omega)
    rw [show k+1=k-i+1+i by omega]
    exact basicAdd g p
  have le : ∀ a∈S, a.base ≠ 4 := by
    rintro ⟨i,x⟩ r
    change i≠4
    rintro rfl
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem r
    exact m ⟨coin 4 x ::ₘ 0,V,1,by rw [Multiset.cons_add,zero_add]; rfl,by simp,usee x,rfl⟩
  refine thin S h le ?_ k e
  rintro ⟨i,x⟩ ⟨j,y⟩ T rfl
  change i≠j
  rintro rfl
  have w : 4≤ i ∧ i≤7 := h _ (Multiset.mem_cons_self _ _)
  have v : i≠4 := le _ (Multiset.mem_cons_self _ _)
  have eq : (⟨i,x⟩ : Coin) ::ₘ ⟨i,y⟩ ::ₘ T=(coin i x ::ₘ coin i y ::ₘ 0)+T := by
    rw [Multiset.cons_add,Multiset.cons_add,zero_add]; rfl
  have l : 5≤ i := by omega
  have top := w.2
  interval_cases i
  · exact m ⟨_,T,3,eq,by simp,useff x y,rfl⟩
  · exact m ⟨_,T,4,eq,by simp,usegg x y,rfl⟩
  exact m ⟨_,T,5,eq,by simp,usehh x y,rfl⟩
termination_by S.card
decreasing_by
  subst_vars
  rw [Multiset.card_add]
  have := Multiset.card_pos.mpr ne
  omega


def run56 (f g : ℕ) : Bag := Multiset.replicate f 5+Multiset.replicate g 6
theorem run56_five (f g : ℕ) :
    run56 (f+2) g=run56 f g+Multiset.replicate 2 5 := by
  unfold run56
  rw [Multiset.replicate_add]; ac_rfl
theorem run56_six (f g : ℕ) :
    run56 f (g+2)=run56 f g+Multiset.replicate 2 6 := by
  unfold run56
  rw [Multiset.replicate_add,add_assoc]

theorem select56 (Y : Bag) (h : ∀ i∈Y, i=5 ∨ i=6) : ∃ f g, Y=run56 f g := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [run56]⟩
  | cons i S ih =>
    obtain ⟨f,g,e⟩ := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    rcases h i (Multiset.mem_cons_self _ _) with rfl|rfl
    · exact ⟨f+1,g,by rw [e,run56,run56,Multiset.replicate_succ,Multiset.cons_add]⟩
    exact ⟨f,g+1,by rw [e,run56,run56,Multiset.replicate_succ,Multiset.add_cons]⟩

def Packed (U : Bag) (f g y : ℕ) :=
  ∃ S a b, Can S ∧ xt S=U ∧ held y a b ∧ weight S=2*(a+b-1) ∧
    run56 a b+yt S=run56 f g ∧ 3*a+4*b+2*ct S=3*f+4*g

theorem xt_coin (a : Coin) (W : Multiset Coin) :
    xt (a ::ₘ W)=a.degree ::ₘ xt W := Multiset.map_cons _ _ _
theorem yt_coin (a : Coin) (W : Multiset Coin) :
    yt (a ::ₘ W)=a.tax.j+yt W := by rw [yt,Multiset.map_cons,Multiset.sum_cons]; rfl
theorem ct_coin (a : Coin) (W : Multiset Coin) :
    ct (a ::ₘ W)=a.tax.c+ct W := by rw [ct,Multiset.map_cons,Multiset.sum_cons]; rfl

theorem Packed.extend {U : Bag} {i f g y : ℕ} (h : Packed (i ::ₘ U) f g y) :
    Packed ((i+4) ::ₘ U) (f+2) g y ∧ Packed ((i+4) ::ₘ U) f (g+2) y := by
  obtain ⟨S,a,b,c,e,m,q,r,t⟩ := h
  obtain ⟨w,hw,l⟩ := Multiset.mem_map.mp (show i ∈ S.map Coin.degree from
    by change i ∈ xt S; rw [e]; simp)
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [xt_coin,l] at e
  have e₀ := (Multiset.cons_inj_right _).mp e
  have hw : 4≤w.base ∧ w.base≤7 := c _ (Multiset.mem_cons_self _ _)
  have same (v : Tax) : Can (coin w.base v ::ₘ W) := by
    intro x j
    rcases Multiset.mem_cons.mp j with rfl|j
    · exact hw
    exact without c x j
  have qw (x : Tax) : weight (coin w.base x ::ₘ W)=2*(a+b-1) := by
    simp only [weight,Multiset.map_cons,Multiset.sum_cons,coin] at q ⊢
    exact q
  rw [ct_coin] at t
  rw [yt_coin] at r
  constructor
  · refine ⟨_,a,b,same w.tax.five,?_,m,qw _,?_,?_⟩
    · rw [xt_coin,e₀]
      unfold Coin.degree at l
      simp only [Coin.degree,coin,Tax.five]
      rw [show w.tax.n+4+w.base=i+4 by omega]
    · rw [yt_coin,run56_five,r.symm]
      simp only [coin,Tax.five]
      ac_rfl
    rw [ct_coin]
    simp only [coin,Tax.five]; omega
  refine ⟨_,a,b,same w.tax.six,?_,m,qw _,?_,?_⟩
  · rw [xt_coin,e₀]
    unfold Coin.degree at l
    simp only [Coin.degree,coin,Tax.six]
    rw [show w.tax.n+4+w.base=i+4 by omega]
  · rw [yt_coin,run56_six,r.symm]
    simp only [coin,Tax.six]
    ac_rfl
  rw [ct_coin]
  simp only [coin,Tax.six]; omega


theorem plain (U : Bag) (h : ∀ i∈U, 4≤ i ∧ i≤7) :
    ∃ S, Can S ∧ xt S=U ∧ yt S=0 ∧ ct S=0 ∧ weight S + 2*U.card=U.sum := by
  induction U using Multiset.induction_on with
  | empty =>
    exact ⟨0,by simp [Can],by simp [xt],by simp [yt],by simp [ct],by simp [weight]⟩
  | cons i U ih =>
    obtain ⟨W,c,hx,hy,hc,hw⟩ := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    have l := h i (Multiset.mem_cons_self _ _)
    refine ⟨coin i Tax.zero ::ₘ W,?_,?_,?_,?_,?_⟩
    · intro x m
      rcases Multiset.mem_cons.mp m with rfl|m
      · exact l
      exact c x m
    · rw [xt_coin,hx]
      simp [coin,Coin.degree,Tax.zero]
    · rw [yt_coin,hy,add_zero]; rfl
    · rw [ct_coin,hc,add_zero]; rfl
    rw [Multiset.sum_cons,Multiset.card_cons,weight,Multiset.map_cons,Multiset.sum_cons]
    change i-2 + weight W + 2*(U.card+1)=i+U.sum
    omega

theorem pack (U : Bag) (f g y : ℕ) (low : ∀ i∈U, 4≤ i) (m : held y f g)
    (ev : f%2=0) (e : 2+U.sum=2*(f+g+U.card)) : Packed U f g y := by
  by_cases q : ∀ i∈U, i≤7
  · obtain ⟨S,c,u,h,v,w⟩ := plain U (fun i j => ⟨low i j,q i j⟩)
    refine ⟨S,f,g,c,u,m,by omega,by rw [h,add_zero],by omega⟩
  obtain ⟨j,hj,p⟩ : ∃ i∈U, 8≤ i := by
    by_contra u
    exact q (fun i h => by by_contra l; exact u ⟨i,h,by omega⟩)
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hj
  obtain ⟨i,rfl,z⟩ : ∃ i, j=i+4 ∧ 4≤ i := ⟨j-4,by omega,by omega⟩
  have r : 4*V.card≤V.sum := by
    have t : ∀ a∈V,4≤a := fun _ h => low _ (Multiset.mem_cons_of_mem h)
    clear low q e hj p
    induction V using Multiset.induction_on with
    | empty => simp
    | cons a W ih =>
      have hv := t _ (Multiset.mem_cons_self _ _)
      have w := ih (fun _ h => t _ (Multiset.mem_cons_of_mem h))
      rw [Multiset.card_cons,Multiset.sum_cons]; omega
  rw [Multiset.sum_cons,Multiset.card_cons] at e
  have lo : ∀ a∈i ::ₘ V, 4≤a := by
    intro a h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact z
    exact low _ (Multiset.mem_cons_of_mem h)
  by_cases l : 2≤f ∧ held y (f-2) g
  · have w := pack (i ::ₘ V) (f-2) g y lo l.2 (by omega)
      (by rw [Multiset.sum_cons,Multiset.card_cons]; omega)
    simpa [Nat.sub_add_cancel l.1] using w.extend.1
  have v : 2≤g ∧ held y f (g-2) := by unfold held at *; omega
  have w := pack (i ::ₘ V) f (g-2) y lo v.2 ev
    (by rw [Multiset.sum_cons,Multiset.card_cons]; omega)
  simpa [Nat.sub_add_cancel v.1] using w.extend.2
termination_by f+g
decreasing_by all_goals omega


theorem strip (I : Bag) (h : ∀ i∈I, i=2 ∨ 4≤ i) :
    ∃ c U, I=Multiset.replicate c 2+U ∧ ∀ i∈U, 4≤ i := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | cons i I ih =>
    obtain ⟨c,U,q,w⟩ := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    rcases h i (Multiset.mem_cons_self _ _) with rfl|l
    · exact ⟨c+1,U,by rw [q,Multiset.replicate_succ,Multiset.cons_add],w⟩
    refine ⟨c,i ::ₘ U,by rw [q,Multiset.add_cons],?_⟩
    intro j m
    rcases Multiset.mem_cons.mp m with rfl|m
    · exact l
    exact w _ m

theorem fiveSix (I J : Bag) (y : ℕ) (h : ∀ i∈I, i=2 ∨ 4≤ i)
    (v : ∀ i∈y ::ₘ J, i=5 ∨ i=6)
    (sx : 4+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=4+I.sum) : P 4 y I J := by
  obtain ⟨n,U,rfl,l⟩ := strip I h
  obtain ⟨f,g,e⟩ := select56 _ v
  have m : held y f g := by
    have r := Multiset.mem_cons_self y J
    rw [e,run56,Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_replicate] at r
    unfold held; omega
  have card := congrArg Multiset.card e
  have size := congrArg Multiset.sum e
  simp only [run56,Multiset.card_cons,Multiset.sum_cons,Multiset.card_add,Multiset.sum_add,
    Multiset.card_replicate,Multiset.sum_replicate,smul_eq_mul] at card size sx sy
  have b : f%2=0 := by omega
  obtain ⟨S,a,d,c,u,w,q,r,t⟩ := pack U f g y l m b (by omega)
  have a₁ : 0<a+d := by unfold held at w; omega
  have play := groups S c (a+d-1) (by omega)
  obtain ⟨p,z,k,o,H⟩ := play a d y (by omega) w
  have ct₁ : S.card=U.card := by rw [←u,xt,Multiset.card_map]
  have eq : p=z ∧ n=k+ct S := by
    cases p <;> cases z <;> simp only [point,if_true,Bool.false_eq_true,if_false] at o <;>
      first | omega | exact ⟨rfl,by omega⟩
  obtain ⟨eq,rn⟩ := eq
  subst z
  have ec : Span.Closing (tip p) (tip p) := close2 _ _
  have hs := Path.harden H (by cases p <;> decide)
  have ex : xt (root ::ₘ S)=4 ::ₘ U := by rw [xt_coin,u]; rfl
  have ey : yt (root ::ₘ S)=yt S := by rw [yt_coin]; exact zero_add _
  have ez : ct (root ::ₘ S)=ct S := by rw [ct_coin]; exact Nat.zero_add _
  rw [ex,ey,ez,← rn,Multiset.add_cons,show Multiset.replicate a 5+
    Multiset.replicate d 6+yt S=y ::ₘ J from r.trans e.symm] at hs
  exact hs.marked ec (by simp [sent])

end Mixed


namespace UniformX

abbrev Bag := Multiset ℕ
def BD := ring2 1 3
def BE := ring2 1 4
def state (b : Bool) := if b then BE else BD
def starts (s : ℕ) := ring2 1 s

theorem low (n : ℕ) : Path BD (starts (n+3)) [] [] {4} {n+4} ∅ :=
  flex (l:=BD) (m:=starts (n+3)) (a:=[]) (b:=[]) (I:=[4]) (J:=[n+4])
    (true,33) n BD [129,4096] (replacement [32,33] [99,100])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem rise (n : ℕ) : Path BD (starts (n+4)) [] [] {4} {n+5} ∅ :=
  flex (l:=BD) (m:=starts (n+4)) (a:=[]) (b:=[]) (I:=[4]) (J:=[n+5])
    (true,33) n BD [129,5120] (replacement [32,33] [99,100])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem fall (n : ℕ) : Path BE (starts (n+3)) [] [] (4 ::ₘ 2 ::ₘ 0) {n+5} ∅ :=
  flex (l:=BE) (m:=starts (n+3)) (a:=[]) (b:=[]) (I:=[4,2]) (J:=[n+5])
    (true,33) n BE [129,5184,1] (replacement [32,33] [99,102])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem erase (n : ℕ) : Path (starts (n+2)) (starts n) [] [] {2} 0 ∅ :=
  flex (l:=starts (n+2)) (m:=starts n) (a:=[]) (b:=[]) (I:=[2]) (J:=[])
    (true,1) n (starts 2) [65] (replacement [32,1] [97,96])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem repeatTwo (a n : ℕ) :
    Path (starts (2*n+a)) (starts a) [] [] (Multiset.replicate n 2) 0 ∅ := by
  induction n with
  | zero => simpa using Path.empty (starts a) []
  | succ n ih =>
    rw [show 2*(n+1)+a=2*n+a+2 by omega,Multiset.replicate_succ,← Multiset.singleton_add]
    simpa only [zero_add] using (erase _).plus ih

def Lane (L : Bag) :=
  ∃ b : Bool, ∃ c : ℕ, L.sum=4*L.card+2*c+(if b then 1 else 0) ∧
    Path BD (state b) [] [] (Multiset.replicate L.card 4+Multiset.replicate c 2) L ∅

theorem every (L : Bag) (h : ∀ i∈L, 4≤ i) : Lane L := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨false,0,by simp,by simpa [state] using Path.empty BD []⟩
  | cons i L ih =>
    have lo := h _ (Multiset.mem_cons_self _ _)
    obtain ⟨b,c,u,v⟩ := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    obtain ⟨n,q⟩ : ∃ n, i=2*n+4 ∨ i=2*n+5 := ⟨(i-4)/2,by omega⟩
    rcases q with rfl|rfl
    · have t := ((low (2*n)).plus (repeatTwo 3 n)).plus v
      refine ⟨b,n+c,by rw [Multiset.sum_cons,Multiset.card_cons]; omega,?_⟩
      rw [Multiset.card_cons,Multiset.replicate_succ,Multiset.replicate_add,
        ← Multiset.singleton_add,← Multiset.singleton_add]
      rw [add_zero] at t
      convert t using 1; ac_rfl
    cases b
    · have t := v.plus ((rise (2*n)).plus (repeatTwo 4 n))
      refine ⟨true,c+n,by simp only [Multiset.sum_cons,Multiset.card_cons,if_true,
        Bool.false_eq_true,if_false] at *; omega,?_⟩
      rw [Multiset.card_cons,Multiset.replicate_succ,Multiset.replicate_add,
        ← Multiset.singleton_add,← Multiset.singleton_add]
      rw [add_zero] at t
      convert t using 1 <;> ac_rfl
    have t := v.plus ((fall (2*n)).plus (repeatTwo 3 n))
    refine ⟨false,c+(n+1),by simp only [Multiset.sum_cons,Multiset.card_cons,if_true,
      Bool.false_eq_true,if_false] at *; omega,?_⟩
    rw [Multiset.card_cons,Multiset.replicate_succ,Multiset.replicate_add,
        Multiset.replicate_succ,← Multiset.singleton_add,← Multiset.singleton_add,
        ← Multiset.singleton_add]
    rw [add_zero,← Multiset.singleton_add,show (2 ::ₘ 0 : Bag)={2} by rfl] at t
    convert t using 1 <;> ac_rfl

def EndMark (x y : ℕ) := {p | p ∈ ([(x,y)] : List (ℕ × ℕ))}
theorem stopFive : Path BE BD [] all8 (4 ::ₘ 2 ::ₘ 0) {5} (EndMark 2 5) :=
  frozen_sound (l:=BE) (m:=BD) (p₀:=[]) (p₁:=all8) (I:=[4,2]) (J:=[5]) (Q:=[(2,5)])
    (replacement [32,33] [99,102]) [129,5184,1] (by decide)
theorem stopSix (x : ℕ) (h : x=2 ∨ x=4) :
    Path BD BD [] all8 (4 ::ₘ 2 ::ₘ 0) {6} (EndMark x 6) := by
  rcases h with rfl|rfl
  · exact frozen_sound (l:=BD) (m:=BD) (p₀:=[]) (p₁:=all8) (I:=[4,2]) (J:=[6]) (Q:=[(2,6)])
      (replacement [34,33] [103,102]) [129,6144,65] (by decide)
  exact frozen_sound (l:=BD) (m:=BD) (p₀:=[]) (p₁:=all8) (I:=[4,2]) (J:=[6]) (Q:=[(4,6)])
      (replacement [34,33] [103,102]) [129,6144,65] (by decide)

theorem split (X : Bag) (h : ∀ i∈X, i=2 ∨ i=4) :
    ∃ m n, X=Multiset.replicate m 4+Multiset.replicate n 2 := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | cons i X ih =>
    obtain ⟨m,n,e⟩ := ih (fun _ p => h _ (Multiset.mem_cons_of_mem p))
    rcases h _ (Multiset.mem_cons_self _ _) with rfl|rfl
    · exact ⟨m,n+1,by rw [e,Multiset.replicate_succ,Multiset.add_cons]⟩
    exact ⟨m+1,n,by rw [e,Multiset.replicate_succ,Multiset.cons_add]⟩

theorem uniform {x y : ℕ} {I J : Bag}
    (h : ∀ i∈x ::ₘ I, i=2 ∨ i=4) (w : ∀ j∈J, 4≤j)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (q : y=6 ∨ y=5 ∧ x=2) : P x y I J := by
  obtain ⟨m,n,e⟩ := split _ h
  obtain ⟨b,c,l,g⟩ := every J w
  have ca := congrArg Multiset.card e
  have su := congrArg Multiset.sum e
  simp only [Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,Multiset.sum_cons,
    Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at ca su
  have m₁ : m=J.card+1 := by omega
  have n₁ : n=c+1 := by split at l <;> omega
  have last : Path (state b) BD [] all8 (4 ::ₘ 2 ::ₘ 0) {y} (EndMark x y) := by
    rcases q with rfl|⟨rfl,rfl⟩
    · have f : b=false := by cases b <;> simp at l ⊢; omega
      subst b; exact stopSix x (h _ (Multiset.mem_cons_self _ _))
    have f : b=true := by cases b <;> simp at l ⊢; omega
    subst b; exact stopFive
  have s := (g.append last).harden (by decide)
  rw [Set.empty_union,add_comm J,Multiset.singleton_add] at s
  have p : (Multiset.replicate J.card 4 + Multiset.replicate c 2)+(4 ::ₘ 2 ::ₘ 0)=x ::ₘ I := by
    rw [e,m₁,n₁,Multiset.replicate_succ,Multiset.replicate_succ,← Multiset.singleton_add,
      ← Multiset.singleton_add,← Multiset.singleton_add,← Multiset.singleton_add]
    ac_rfl
  rw [p] at s
  exact s.marked (close2 _ _) (by simp [EndMark])
end UniformX

end Tape
end Flux

namespace Patch
open Finset Equiv Equiv.Perm
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

def T (a b x y : ℕ) (A B : Multiset ℕ) : Prop := ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

namespace More
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tipX : T 1 2 1 0 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 0
    [1000] [10, 0]
    [10, 0] [10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tipY : T 2 1 0 1 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 0 1
    [10] [1, 0]
    [1, 0] [1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop) (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J

section
variable {k n x y : ℕ} {I J : Multiset ℕ}
include hw hW hO hP hT in
theorem withLeaf
    (ih : IH P k n) (lt : I.card + J.card < n)
    (hi : ∀ a ∈ I, k ≤ a) (hj : ∀ b ∈ J, k ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2))
    (sy : y + J.sum = x + I.sum)
    (pay : (2 ≤ x ∧ 2 ≤ y) ∨ (x = 1 ∧ 4 ≤ y ∧ ∃ a ∈ I, 3 ≤ a) ∨
           (y = 1 ∧ 4 ≤ x ∧ ∃ b ∈ J, 3 ≤ b)) :
    P x y I J := by
  rcases pay with ⟨hx,hy⟩ | ⟨rfl,hy,a,ha,h⟩ | ⟨rfl,hx,b,hb,h⟩
  · exact ih _ _ _ _ lt hx hy hi hj sx sy
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ha
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (a-1) (y-2) K J (by omega) (by omega) (by omega)
      (fun i hi' => hi i (Multiset.mem_cons_of_mem hi')) hj (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipX @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 2 ≤ y by omega)] using h'
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hb
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (x-2) (b-1) I K (by omega) (by omega) (by omega)
      hi (fun i hj' => hj i (Multiset.mem_cons_of_mem hj')) (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipY @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega),Nat.sub_add_cancel (show 2 ≤ x by omega)] using h'
end
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile1FB : T 1 4 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5022, 420, 101, 4021, 1201, 4310, 2301] [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile1FA : T 1 4 4 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5022, 420, 101, 4021, 1201, 4310, 2301] [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile2FB : T 1 3 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5022, 21, 110, 201, 1310, 2401, 3410] [52, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 2, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile2FC : T 1 3 5 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5022, 20, 101, 210, 1301, 2410, 3401] [52, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 2, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile2BB : T 1 3 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5422, 4421, 4010, 4101, 210, 1301, 2310] [52, 42, 41, 40, 31, 11, 10, 30, 21, 20, 1, 0]
    [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [52, 42, 41, 11, 31, 21, 1, 40, 10, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile2BC : T 1 3 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5422, 4420, 4001, 4110, 201, 1310, 2301] [52, 42, 41, 40, 31, 11, 10, 30, 21, 20, 1, 0]
    [52, 42, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [52, 42, 41, 11, 31, 21, 1, 40, 10, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile3EC : T 1 3 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4022, 20, 101, 210, 1301, 2310] [42, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 2, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile3BC : T 1 3 2 5 (2 ::ₘ 2 ::ₘ 5 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4322, 3320, 3001, 3110, 201, 1210] [42, 32, 31, 30, 21, 11, 10, 20, 1, 0]
    [42, 32, 31, 30, 21, 20, 11, 10, 1, 0] [42, 32, 31, 11, 21, 1, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile4EA : T 2 2 4 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4021, 4012, 110, 201, 1310, 2301] [42, 41, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 41, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 2, 41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile5FA : T 2 2 4 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [5021, 5012, 110, 201, 1310, 2401, 3410] [52, 51, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 51, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 2, 51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile6UC : T 1 5 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 2
    [6022, 521, 120, 1520, 210, 2310, 3410, 4510] [62, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0]
    [62, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [62, 52, 12, 2, 51, 41, 31, 21, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile6BC : T 1 5 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 2
    [6522, 5421, 5020, 420, 5110, 1210, 2310, 3410] [62, 52, 51, 50, 42, 41, 31, 21, 11, 10, 20, 30, 40, 2, 0]
    [62, 52, 51, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 0] [62, 52, 42, 2, 51, 41, 31, 21, 11, 50, 10, 20, 30, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile7BA : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [3520, 5420, 3021, 421, 3101, 1201, 2401] [52, 50, 42, 41, 40, 32, 30, 21, 20, 11, 10, 31, 2, 1]
    [52, 50, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1] [52, 42, 32, 2, 41, 21, 11, 31, 1, 50, 40, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile7BC : T 2 4 2 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 2
    [3521, 5421, 3020, 420, 3110, 1210, 2410] [52, 51, 42, 41, 40, 32, 31, 21, 20, 11, 10, 30, 2, 0]
    [52, 51, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 2, 0] [52, 42, 32, 2, 51, 41, 31, 21, 11, 40, 20, 10, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tile8BC : T 2 3 2 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [2321, 2420, 4320, 2010, 110, 1310] [42, 40, 32, 31, 30, 22, 21, 20, 11, 10, 1, 0]
    [42, 40, 32, 31, 30, 22, 21, 20, 11, 10, 1, 0] [42, 32, 22, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy400 : T 2 4 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy404 : T 2 4 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy420 : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy424 : T 2 4 2 4 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy500 : T 2 5 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy505 : T 2 5 0 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy520 : T 2 5 2 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy525 : T 2 5 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy606 : T 2 6 0 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 1
    [5010, 110, 1210, 2310, 3410, 4510] [51, 50, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 50, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cy626 : T 2 6 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 1
    [5010, 110, 1210, 2310, 3410, 4510] [51, 50, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 50, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
end
end More
def IH (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J


structure Ready (x y : ℕ) (I J : Multiset ℕ) : Prop where
  ih : IH 2 (I.card + J.card)
  hi : ∀ i ∈ I, 2 ≤ i
  hj : ∀ j ∈ J, 3 ≤ j
  sx : x + I.sum = 2*(I.card + J.card + 2)
  sy : y + J.sum = x + I.sum

def Room (x : ℕ) (I : Multiset ℕ) (a s : ℕ) (A : Multiset ℕ) (l : ℕ) : Prop :=
  ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I

variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}

theorem roomFacts {u : ℕ} {K : Multiset ℕ} (hi : ∀ i ∈ I, 2 ≤ i)
    (hx : (if s = 0 then u+a else s) = x)
    (hi' : (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I) :
    (∀ i ∈ K, 2 ≤ i) ∧ I.card = A.card + K.card + (if s = 0 then 0 else 1) ∧
      x + I.sum = u + K.sum + a + s + A.sum := by
  subst x I
  by_cases h : s = 0 <;> simp [h] at hi ⊢
  · exact ⟨fun i h => hi i (.inr h),by omega⟩
  · exact ⟨fun i h => hi.2 i (.inr h),by omega⟩

set_option maxHeartbeats 800000 in
theorem Ready.use (d : Ready x y I J)
    (tile : T a b s t A B)
    (pay : (l = 2 ∧ r = 2) ∨ (l = 1 ∧ r = 4) ∨ (l = 4 ∧ r = 1))
    (u : Room x I a s A l) (v : Room y J b t B r)
    (bal : let n := A.card + B.card + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1)
           0 < n ∧ a + s + A.sum = 2*n ∧ b + t + B.sum = 2*n) : P x y I J := by
  obtain ⟨c,K,hc,ex,cx,cI⟩ := u
  obtain ⟨f,L,hf,ey,fy,fJ⟩ := v
  obtain ⟨ih,hi,hj,sx,sy⟩ := d
  obtain ⟨hK,ca,cs⟩ := roomFacts hi cx cI
  obtain ⟨hL,fa,fs⟩ := roomFacts (fun z hz => Nat.le_trans (by decide : 2 ≤ 3) (hj z hz)) fy fJ
  dsimp only at bal
  have enough : (2 ≤ c ∧ 2 ≤ f) ∨ (c = 1 ∧ 4 ≤ f ∧ ∃ z ∈ K, 3 ≤ z) ∨
      (f = 1 ∧ 4 ≤ c ∧ ∃ z ∈ L, 3 ≤ z) := by
    rcases pay with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨hc,hf⟩
    · by_cases h : c = 1
      · exact .inr (.inl ⟨h,hf,ex rfl⟩)
      · exact .inl ⟨by clear ex ey; omega,by clear ex ey; omega⟩
    · by_cases h : f = 1
      · exact .inr (.inr ⟨h,hc,ey rfl⟩)
      · exact .inl ⟨by clear ex ey; omega,by clear ex ey; omega⟩
  clear ex ey pay
  have h := More.withLeaf @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) (k:=2) (I:=K) (J:=L) (x:=c) (y:=f) ih (by omega) hK hL
    (by omega) (by omega) enough
  have H := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) tile h
  rwa [cx,fy,cI,fJ] at H

theorem provide (p : ℕ) (K : Multiset ℕ) (amount : a+l ≤ p)
    (mark : (if s = 0 then p else s) = x)
    (tail : (if s = 0 then A + K else A + (p ::ₘ K)) = I)
    (outside : l = 1 → ∃ z ∈ K, 3 ≤ z) : Room x I a s A l :=
  ⟨p-a,K,by omega,outside,by rwa [show p-a+a=p by omega],by rwa [show p-a+a=p by omega]⟩

theorem use1FB {M N : ℕ}
    (hm : 3≤M) (hn : 6≤N) (d : Ready 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile1FB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use1FA {M : ℕ}
    (hm : 3≤M) (d : Ready 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J)) :
    P 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile1FA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide 6 J (by omega) (by simp) (by simp) (by intro h; omega)

theorem use2FB {M N : ℕ}
    (hm : 3≤M) (hn : 5≤N) (d : Ready 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (6 ::ₘ N ::ₘ J)) :
    P 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (6 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile2FB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use2FC {M N : ℕ}
    (hm : 3≤M) (hn : 5≤N) (d : Ready 5 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 5 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile2FC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use2BB {M N : ℕ}
    (hm : 3≤M) (hn : 5≤N) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (6 ::ₘ N ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (6 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile2BB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use2BC {M N : ℕ}
    (hm : 3≤M) (hn : 5≤N) (d : Ready 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile2BC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use3EC {M N : ℕ}
    (hm : 3≤M) (hn : 6≤N) (d : Ready 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J)) :
    P 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile3EC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use3BC {M N : ℕ}
    (hm : 3≤M) (hn : 6≤N) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ 5 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile3BC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use4EA {M : ℕ}
    (hm : 4≤M) (d : Ready 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 6 ::ₘ J)) :
    P 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 6 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile4EA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide 5 J (by omega) (by simp) (by simp) (by intro h; omega)

theorem use5FA {M : ℕ}
    (hm : 4≤M) (d : Ready 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 7 ::ₘ J)) :
    P 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 7 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile5FA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide 6 J (by omega) (by simp) (by simp) (by intro h; omega)

theorem use6UC {M N : ℕ}
    (hm : 3≤M) (hn : 7≤N) (d : Ready 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile6UC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use6BC {M N : ℕ}
    (hm : 3≤M) (hn : 7≤N) (d : Ready 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile6BC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use7BA {M : ℕ}
    (hm : 4≤M) (d : Ready 2 6 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J)) :
    P 2 6 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile7BA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide 6 J (by omega) (by simp) (by simp) (by intro h; omega)

theorem use7BC {M N : ℕ}
    (hm : 4≤M) (hn : 6≤N) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile7BC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem use8BC {M N : ℕ}
    (hm : 4≤M) (hn : 6≤N) (d : Ready 2 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J)) :
    P 2 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ M ::ₘ I) (4 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.tile8BC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem usecy4000
    (hm : 4≤x) (hn : 6≤y) (d : Ready x y (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy400 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide y J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy4001 {z : ℕ}
    (hm : 6≤x) (hn : 5≤y) (hz : 3≤z) (d : Ready x y (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ z ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy400 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide y (z ::ₘ J) (by omega) (by simp) (by simp [Multiset.cons_swap]) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy4040 {N : ℕ}
    (hm : 4≤x) (hn : 6≤N) (d : Ready x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J)) :
    P x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy404 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy4041 {N z : ℕ}
    (hm : 6≤x) (hn : 5≤N) (hz : 3≤z) (d : Ready x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ z ::ₘ J)) :
    P x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy404 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide N (z ::ₘ J) (by omega) (by simp) (by simp) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy4200 {M : ℕ}
    (hm : 4≤M) (hn : 6≤y) (d : Ready 2 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ J)) :
    P 2 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy420 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide y J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy4201 {M z : ℕ}
    (hm : 6≤M) (hn : 5≤y) (hz : 3≤z) (d : Ready 2 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ z ::ₘ J)) :
    P 2 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy420 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide y (z ::ₘ J) (by omega) (by simp) (by simp [Multiset.cons_swap]) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy4240 {M N : ℕ}
    (hm : 4≤M) (hn : 6≤N) (d : Ready 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy424 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy4241 {M N z : ℕ}
    (hm : 6≤M) (hn : 5≤N) (hz : 3≤z) (d : Ready 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ z ::ₘ J)) :
    P 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy424 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N (z ::ₘ J) (by omega) (by simp) (by simp) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy5000
    (hm : 4≤x) (hn : 7≤y) (d : Ready x y (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy500 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide y J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy5001 {z : ℕ}
    (hm : 6≤x) (hn : 6≤y) (hz : 3≤z) (d : Ready x y (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ z ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy500 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide y (z ::ₘ J) (by omega) (by simp) (by simp [Multiset.cons_swap]) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy5050 {N : ℕ}
    (hm : 4≤x) (hn : 7≤N) (d : Ready x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J)) :
    P x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy505 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy5051 {N z : ℕ}
    (hm : 6≤x) (hn : 6≤N) (hz : 3≤z) (d : Ready x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ z ::ₘ J)) :
    P x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy505 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide N (z ::ₘ J) (by omega) (by simp) (by simp) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy5200 {M : ℕ}
    (hm : 4≤M) (hn : 7≤y) (d : Ready 2 y (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ J)) :
    P 2 y (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy520 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide y J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy5201 {M z : ℕ}
    (hm : 6≤M) (hn : 6≤y) (hz : 3≤z) (d : Ready 2 y (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ z ::ₘ J)) :
    P 2 y (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy520 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide y (z ::ₘ J) (by omega) (by simp) (by simp [Multiset.cons_swap]) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy5250 {M N : ℕ}
    (hm : 4≤M) (hn : 7≤N) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy525 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy5251 {M N z : ℕ}
    (hm : 6≤M) (hn : 6≤N) (hz : 3≤z) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ z ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ z ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cy525 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N (z ::ₘ J) (by omega) (by simp) (by simp) (fun _ => ⟨z,by simp,by omega⟩)

theorem usecy6060 {N : ℕ}
    (hm : 4≤x) (hn : 8≤N) (d : Ready x 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J)) :
    P x 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy606 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp) (by simp) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)

theorem usecy6260 {M N : ℕ}
    (hm : 4≤M) (hn : 8≤N) (d : Ready 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cy626 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp) (by simp [Multiset.cons_swap]) (by intro h; omega)
  exact provide N J (by omega) (by simp) (by simp) (by intro h; omega)


abbrev Bag := Multiset ℕ

def Uniform := ∀ {x y : ℕ} {I J : Bag}, (∀ i∈x ::ₘ I, i=2 ∨ i=4) → (∀ j∈J, 4≤j) →
    x+I.sum=2*(I.card+J.card+2) → y+J.sum=x+I.sum → (y=6 ∨ y=5 ∧ x=2) → P x y I J
def Ends := ∀ (I J : Bag) (y : ℕ), (∀ i∈I, i=2 ∨ 4≤ i) → (∀ j∈y ::ₘ J, j=5 ∨ j=6) →
    4+I.sum=2*(I.card+J.card+2) → y+J.sum=4+I.sum → P 4 y I J

def Enough (k : ℕ) (I : Bag) := ∃ a∈I,k≤a
def Bound (k : ℕ) (I : Bag) := ∀ a∈I,k≤a
theorem Bound.sum {k : ℕ} (h : Bound k I) : k*I.card ≤ I.sum := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons i I ih =>
    have := h _ (Multiset.mem_cons_self _ _)
    have := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]; omega

theorem Bound.exactly {k : ℕ} (h : Bound k I) (s : I.sum=k*I.card) : ∀ i∈I,i=k := by
  intro i m
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  have := h _ (Multiset.mem_cons_self _ _)
  have := Bound.sum (I:=L) (k:=k) (fun _ m => h _ (Multiset.mem_cons_of_mem m))
  rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ] at s
  omega

theorem enough {k : ℕ} (h : Enough k I) : ∃ a K, I=a ::ₘ K ∧ k≤a := by
  obtain ⟨a,m,g⟩ := h
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem m
  exact ⟨a,K,rfl,g⟩

theorem ceiling {k : ℕ} (h : ¬Enough k I) : ∀ i∈I,i<k :=
  fun i m => lt_of_not_ge (fun v => h ⟨i,m,v⟩)

theorem oddMember (h : I.sum%2=1) : ∃ a K, I=a ::ₘ K ∧ a%2=1 := by
  induction I using Multiset.induction_on with
  | empty => simp at h
  | cons i I ih =>
    rw [Multiset.sum_cons] at h
    by_cases q : i%2=1
    · exact ⟨i,I,rfl,q⟩
    obtain ⟨j,K,rfl,v⟩ := ih (by omega)
    exact ⟨j,i ::ₘ K,Multiset.cons_swap _ _ _,v⟩

theorem lowTail (h : Ready x y I J) (b : ∀ j∈J,4≤j)
    (v : ∀ i∈I, i=2 ∨ i=4) (u : x=2 ∨ x=4) (q : y=6 ∨ y=5 ∧ x=2)
    (un : Uniform) : P x y I J :=
  un (fun _ m => (Multiset.mem_cons.mp m).elim (fun f => f.symm ▸ u) (v _)) b h.sx h.sy q

theorem firstException {N : ℕ} (un : Uniform) (hn : 8≤N)
    (hi : Bound 4 I) (hj : Bound 5 J)
    (d : Ready 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ N ::ₘ J)) :
    P 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ N ::ₘ J) := by
  have r := d.sx
  have t := d.sy
  simp only [Multiset.sum_cons,Multiset.card_cons] at r t
  have := hi.sum
  have := hj.sum
  have all := hi.exactly (by omega)
  refine un ?_ ?_ d.sx d.sy (.inl rfl)
  · simp; exact fun i m => .inr (all i m)
  simp only [Multiset.forall_mem_cons]
  exact ⟨by decide,(by omega),fun j m => by have := hj _ m; omega⟩

def Done (x y : ℕ) (I J : Bag) := Ready x y I J → P x y I J
def stock (x M : ℕ) (K : Bag) : Bag :=
  2 ::ₘ 2 ::ₘ 2 ::ₘ (if x=2 then M else 2) ::ₘ K
def Carry (x M : ℕ) (K : Bag) :=
  4≤M ∧ (x=M ∨ x=2 ∧ ∀ i∈K,i≤M)
variable {M N : ℕ}

theorem Carry.two (h : Carry x M I) (hm : M=4) (b : ∀ i∈I,i≠3)
    (r : Ready x y (stock x M I) J) (eq : x=2) :
    ∀ i∈x ::ₘ stock x M I, i=2 ∨ i=4 := by
  subst M x
  have up := (h.2.resolve_left (by decide)).2
  have l := r.hi
  simp [stock] at l ⊢
  intro i m
  have := up _ m
  have := l _ m
  have := b _ m
  omega

theorem Carry.even (h : Carry x M I) (r : Ready x y (stock x M I) J) :
    (M+I.sum)%2=0 ∧ Bound 2 I := by
  obtain ⟨hm,h|⟨h,_⟩⟩ := h <;> subst x
  · have e := r.sx
    have b := r.hi
    simp [stock,show M≠2 by omega] at e b
    exact ⟨by omega,b⟩
  have e := r.sx
  have b := r.hi
  simp [stock] at e b
  exact ⟨by omega,b.2⟩

theorem Carry.low (h : Carry x M I) (hm : M=4)
    (r : Ready x y (stock x M I) J) (m : 3∈I) :
    ∃ a K, I=3 ::ₘ a ::ₘ K ∧ 3≤a ∧ (x=2 → a=3) := by
  subst M
  obtain ⟨p,u⟩ := h.even r
  obtain ⟨S,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.sum_cons] at p
  obtain ⟨a,K,rfl,a₁⟩ := oddMember (I:=S) (by omega)
  have := u a (by simp)
  refine ⟨a,K,rfl,by omega,?_⟩
  rintro rfl
  have := (h.2.resolve_left (by decide)).2 a (by simp)
  omega

theorem Carry.five (h : Carry x 5 I)
    (r : Ready x y (stock x 5 I) J) : Enough 3 I := by
  obtain ⟨p,u⟩ := h.even r
  obtain ⟨a,K,rfl,v⟩ := oddMember (I:=I) (by omega)
  have := u a (by simp)
  exact ⟨a,by simp,by omega⟩


theorem run400  (r : Carry x M I) (m : 4≤M)
    (t : 6≤N) :
    Done x N (stock x M I) (4 ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x N (2 ::ₘ 2 ::ₘ 2 ::ₘ (2 ::ₘ I)) (4 ::ₘ J) from usecy4000 m t)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 N (2 ::ₘ 2 ::ₘ M ::ₘ (2 ::ₘ I)) (4 ::ₘ J) from usecy4200 m t)

theorem run440  (r : Carry x M I) (m : 4≤M)
    (t : 6≤N) :
    Done x 4 (stock x M I) (N ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ (2 ::ₘ I)) (N ::ₘ J) from usecy4040 m t)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ (2 ::ₘ I)) (N ::ₘ J) from usecy4240 m t)

theorem run401 {z : ℕ} (r : Carry x M I) (m : 6≤M)
    (t : 5≤N) (l : 3≤z) :
    Done x N (stock x M I) (4 ::ₘ z ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x N (2 ::ₘ 2 ::ₘ 2 ::ₘ (2 ::ₘ I)) (4 ::ₘ z ::ₘ J) from usecy4001 m t l)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 N (2 ::ₘ 2 ::ₘ M ::ₘ (2 ::ₘ I)) (4 ::ₘ z ::ₘ J) from usecy4201 m t l)

theorem run441 {z : ℕ} (r : Carry x M I) (m : 6≤M)
    (t : 5≤N) (l : 3≤z) :
    Done x 4 (stock x M I) (N ::ₘ z ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ (2 ::ₘ I)) (N ::ₘ z ::ₘ J) from usecy4041 m t l)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ (2 ::ₘ I)) (N ::ₘ z ::ₘ J) from usecy4241 m t l)

theorem run500  (r : Carry x M I) (m : 4≤M)
    (t : 7≤N) :
    Done x N (stock x M I) (5 ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x N (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ (I)) (5 ::ₘ J) from usecy5000 m t)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 N (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ (I)) (5 ::ₘ J) from usecy5200 m t)

theorem run550  (r : Carry x M I) (m : 4≤M)
    (t : 7≤N) :
    Done x 5 (stock x M I) (N ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ (I)) (N ::ₘ J) from usecy5050 m t)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ (I)) (N ::ₘ J) from usecy5250 m t)

theorem run501 {z : ℕ} (r : Carry x M I) (m : 6≤M)
    (t : 6≤N) (l : 3≤z) :
    Done x N (stock x M I) (5 ::ₘ z ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x N (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ (I)) (5 ::ₘ z ::ₘ J) from usecy5001 m t l)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 N (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ (I)) (5 ::ₘ z ::ₘ J) from usecy5201 m t l)

theorem run551 {z : ℕ} (r : Carry x M I) (m : 6≤M)
    (t : 6≤N) (l : 3≤z) :
    Done x 5 (stock x M I) (N ::ₘ z ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ (I)) (N ::ₘ z ::ₘ J) from usecy5051 m t l)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ (I)) (N ::ₘ z ::ₘ J) from usecy5251 m t l)

theorem run660  (r : Carry x M I) (m : 4≤M)
    (t : 8≤N) :
    Done x 6 (stock x M (2 ::ₘ I)) (N ::ₘ J) := by
  rcases r.2 with e|⟨e,_⟩
  · subst M; simpa only [stock,if_neg (show x≠2 by omega),Multiset.cons_swap] using
      (show Done x 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ I) (N ::ₘ J) from usecy6060 m t)
  · subst x; simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J) from usecy6260 m t)

theorem upperSum {k : ℕ} (u : ∀ j∈J,j≤k) : J.sum≤k*J.card := by
  induction J using Multiset.induction_on with
  | empty => simp
  | cons a K ih =>
    have := u _ (Multiset.mem_cons_self _ _)
    have := ih (fun _ m => u _ (Multiset.mem_cons_of_mem m))
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]; omega

theorem fullTail (r : Carry x 4 I) (d : Ready x y (stock x 4 I) J)
    (h : ∀ i∈I, i=2 ∨ 4≤ i) (hy : ∀ j∈y ::ₘ J, j=5 ∨ j=6)
    (un : Uniform) (term : Ends) : P x y (stock x 4 I) J := by
  rcases r.2 with e|⟨e,b⟩
  · subst x
    apply term _ _ _ _ hy d.sx d.sy
    simpa [stock] using h
  subst x
  have w : y=5 ∨ y=6 := hy y (by simp)
  exact un (r.two rfl (fun i m => by have := h i m; omega) d rfl)
    (fun j m => by have := hy j (Multiset.mem_cons_of_mem m); omega) d.sx d.sy (by omega)

theorem low4 (un : Uniform) (r : Carry x M I) (hn : 6≤N)
    (hi : N≤6) (hj : Bound 4 J) (up : ∀ j∈J,j≤6) (d : Ready x 5 (stock x M I) (4 ::ₘ N ::ₘ J)) :
    P x 5 (stock x M I) (4 ::ₘ N ::ₘ J) := by
  by_cases b : 6≤M
  · exact run401 r b (by decide) (by omega) d
  have := r.1
  rcases show M=4 ∨ M=5 by omega with rfl|rfl
  · rcases r.2 with q|⟨q,g⟩
    · subst x
      by_cases m : Enough 4 I
      · obtain ⟨a,K,rfl,l⟩ := enough m
        have p : Done 4 5 (stock 4 4 (a ::ₘ K)) (4 ::ₘ N ::ₘ J) := by
          have t : N=6 := by omega
          subst N
          simpa only [stock,if_neg (by decide : (4:ℕ)≠2),Multiset.cons_swap] using
              (show Done 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ a ::ₘ 2 ::ₘ K) (4 ::ₘ 6 ::ₘ J) from use4EA l)
        exact p d
      have u := d.sx
      have v := d.sy
      have i : I.sum≤3*I.card := by
        exact upperSum (fun j h => by have := ceiling m j h; omega)
      simp [stock] at u v
      have := upperSum up
      omega
    subst x
    by_cases m : 3∈I
    · obtain ⟨a,K,rfl,_,t⟩ := r.low rfl d m
      specialize t rfl
      subst a
      have p : Done 2 5 (stock 2 4 (3 ::ₘ 3 ::ₘ K)) (4 ::ₘ N ::ₘ J) := by
        simpa only [stock,if_true,Multiset.cons_swap] using
          (show Done 2 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ K) (4 ::ₘ N ::ₘ J)
            from use8BC (by decide) hn)
      exact p d
    exact un (r.two rfl (fun _ h e => m (e ▸ h)) d rfl)
      (by simp; exact ⟨by omega,hj⟩) d.sx d.sy (.inr ⟨rfl,rfl⟩)
  obtain ⟨a,K,rfl,l⟩ := enough (r.five d)
  have p : Done x 5 (stock x 5 (a ::ₘ K)) (4 ::ₘ N ::ₘ J) := by
    rcases r.2 with e|⟨e,_⟩ <;> subst x
    · simpa only [stock,if_neg (by decide : (5:ℕ)≠2),Multiset.cons_swap] using
        (show Done 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ a ::ₘ 2 ::ₘ K) (4 ::ₘ N ::ₘ J) from use3EC l hn)
    simpa only [stock,if_true,Multiset.cons_swap] using
      (show Done 2 5 (2 ::ₘ 2 ::ₘ 5 ::ₘ a ::ₘ 2 ::ₘ K) (4 ::ₘ N ::ₘ J) from use3BC l hn)
  exact p d

theorem thenFive (un : Uniform) (term : Ends) (r : Carry x M I)
    (b : ∀ a∈J,a=5 ∨ a=6)
    (d : Ready x 5 (stock x M I) (6 ::ₘ 5 ::ₘ J)) :
    P x 5 (stock x M I) (6 ::ₘ 5 ::ₘ J) := by
  by_cases h : 6≤M
  · exact run551 r h (by decide) (by decide) d
  have := r.1
  rcases show M=4 ∨ M=5 by omega with rfl|rfl
  · by_cases m : 3∈I
    · obtain ⟨a,K,rfl,l,w⟩ := r.low rfl d m
      have z : Done x 5 (stock x 4 (3 ::ₘ a ::ₘ K)) (6 ::ₘ 5 ::ₘ J) := by
        rcases r.2 with e|⟨e,_⟩ <;> subst x
        · simpa only [stock,if_neg (by decide : (4:ℕ)≠2),Multiset.cons_swap] using
            (show Done 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ a ::ₘ 2 ::ₘ K) (5 ::ₘ 6 ::ₘ J)
              from use1FB l (by decide))
        specialize w rfl
        subst a
        simpa only [stock,if_true,Multiset.cons_swap] using
          (show Done 2 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 2 ::ₘ K) (5 ::ₘ 6 ::ₘ J)
            from use7BC (by decide) (by decide))
      exact z d
    exact fullTail r d (fun i l => by have := (r.even d).2 _ l; by_contra w; apply m; rwa [← show i=3 by omega])
      (by simpa using b) un term
  obtain ⟨a,K,rfl,l⟩ := enough (r.five d)
  rcases r.2 with e|⟨e,_⟩ <;> subst x
  · exact use2FB l (by decide) d
  exact use2BB l (by decide) d

theorem thenSix (un : Uniform) (term : Ends) (r : Carry x M I)
    (b : ∀ a∈J,a=5 ∨ a=6)
    (d : Ready x 6 (stock x M I) (5 ::ₘ 5 ::ₘ J)) :
    P x 6 (stock x M I) (5 ::ₘ 5 ::ₘ J) := by
  by_cases h : 6≤M
  · exact run501 r h (by decide) (by decide) d
  have := r.1
  rcases show M=4 ∨ M=5 by omega with rfl|rfl
  · by_cases m : 3∈I
    · obtain ⟨a,K,rfl,l,w⟩ := r.low rfl d m
      have z : Done x 6 (stock x 4 (3 ::ₘ a ::ₘ K)) (5 ::ₘ 5 ::ₘ J) := by
        rcases r.2 with e|⟨e,_⟩ <;> subst x
        · simpa only [stock,if_neg (by decide : (4:ℕ)≠2),Multiset.cons_swap] using
            (show Done 4 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ a ::ₘ 2 ::ₘ K) (5 ::ₘ 5 ::ₘ J)
              from use1FA l)
        specialize w rfl
        subst a
        simpa only [stock,if_true,Multiset.cons_swap] using
          (show Done 2 6 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 2 ::ₘ K) (5 ::ₘ 5 ::ₘ J)
            from use7BA (by decide))
      exact z d
    exact fullTail r d (fun i l => by have := (r.even d).2 _ l; by_contra w; apply m; rwa [← show i=3 by omega])
      (by simpa using b) un term
  obtain ⟨a,K,rfl,l⟩ := enough (r.five d)
  rcases r.2 with e|⟨e,_⟩ <;> subst x
  · exact use2FC l (by decide) d
  exact use2BC l (by decide) d

theorem thenHigh (un : Uniform) (r : Carry x M I)
    (hn : 7≤N) (b : Bound 5 J)
    (d : Ready x 6 (stock x M I) (5 ::ₘ N ::ₘ J)) :
    P x 6 (stock x M I) (5 ::ₘ N ::ₘ J) := by
  by_cases h : 6≤M
  · exact run501 r h (by decide) (by omega) d
  have := r.1
  rcases show M=4 ∨ M=5 by omega with rfl|rfl
  · by_cases m : 3∈I
    · obtain ⟨a,K,rfl,l,w⟩ := r.low rfl d m
      rcases r.2 with e|⟨e,_⟩ <;> subst x
      · exact use6UC l hn d
      rw [stock,if_pos rfl,Multiset.cons_swap 4 3] at d ⊢
      exact use6BC l hn d
    have low : ∀ j∈5 ::ₘ N ::ₘ J,4≤j := by
      intro j q
      simp only [Multiset.mem_cons] at q
      rcases q with rfl|rfl|q
      · decide
      · omega
      have := b _ q
      omega
    rcases r.2 with e|⟨e,_⟩ <;> subst x
    · by_cases t : N=7
      · subst N
        have := d.sx
        have a : Enough 4 I := by
          by_contra p
          have u := upperSum (J:=I) (k:=2) (fun i l => by
            have := ceiling p i l
            have : i≠3 := fun e => m (e ▸ l)
            omega)
          simp [stock] at this
          omega
        obtain ⟨j,L,rfl,g⟩ := enough a
        exact use5FA g d
      by_cases a : 2∈I
      · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem a
        rw [Multiset.cons_swap 5 N] at d ⊢
        exact run660 (I:=K) ⟨le_rfl,.inl rfl⟩ le_rfl (by omega) d
      apply firstException un (by omega) _ b d
      intro i u
      have := (r.even d).2 _ u
      have : i≠3 := fun e => m (e ▸ u)
      have : i≠2 := fun e => a (e ▸ u)
      omega
    exact un (r.two rfl (fun _ h e => m (e ▸ h)) d rfl) low d.sx d.sy (.inl rfl)
  obtain ⟨a,K,rfl,l⟩ := enough (r.five d)
  rcases r.2 with e|⟨e,_⟩ <;> subst x
  · exact use2FC l (by omega) d
  exact use2BC l (by omega) d


theorem mark5 (un : Uniform) (term : Ends) (r : Carry x M I)
    (hj : Bound 4 J) (hi : Enough 6 J)
    (d : Ready x 5 (stock x M I) J) : P x 5 (stock x M I) J := by
  by_cases h : Enough 7 J
  · obtain ⟨N,K,rfl,v⟩ := enough h
    exact run550 r r.1 v d
  obtain ⟨N,K,rfl,v⟩ := enough hi
  have b := ceiling h
  have n := b _ (Multiset.mem_cons_self _ _)
  have : N=6 := by omega
  subst N
  by_cases e : 4∈K
  · obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem e
    rw [Multiset.cons_swap 6 4] at d ⊢
    exact low4 un r le_rfl le_rfl (fun j m => hj j (by simp [m]))
      (fun j m => by have := b j (by simp [m]); omega) d
  have m : 5∈K := by
    by_contra w
    have ee : K.sum=6*K.card := by
      have t : Bound 6 K := by
        intro j m
        have := hj j (by simp [m])
        have : j≠4 := fun g => e (g ▸ m)
        have : j≠5 := fun g => w (g ▸ m)
        omega
      exact le_antisymm (upperSum (fun j m => by have := b j (by simp [m]); omega)) t.sum
    have := d.sx
    have := d.sy
    rw [Multiset.sum_cons] at this
    omega
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  apply thenFive un term r _ d
  intro i m
  have := hj i (by simp [m])
  have := b i (by simp [m])
  have : i≠4 := fun g => e (by simp [g ▸ m])
  omega

theorem mark6 (un : Uniform) (term : Ends) (r : Carry x M I)
    (hj : Bound 5 J)
    (d : Ready x 6 (stock x M I) (5 ::ₘ J)) : P x 6 (stock x M I) (5 ::ₘ J) := by
  by_cases h : Enough 7 J
  · obtain ⟨N,K,rfl,v⟩ := enough h
    exact thenHigh un r v (fun _ m => hj _ (Multiset.mem_cons_of_mem m)) d
  have b := ceiling h
  have m : 5∈J := by
    by_contra w
    have ee : J.sum=6*J.card := by
      have t : Bound 6 J := by
        intro j m
        have := hj j m
        have : j≠5 := fun g => w (g ▸ m)
        omega
      exact le_antisymm (upperSum (fun j m => by have := b j m; omega)) t.sum
    have := d.sx
    have := d.sy
    rw [Multiset.sum_cons] at this
    omega
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  apply thenSix un term r _ d
  intro i m
  have := hj i (Multiset.mem_cons_of_mem m)
  have := b i (Multiset.mem_cons_of_mem m)
  omega

theorem mark (un : Uniform) (term : Ends) (r : Carry x M I)
    (hy : 4≤y) (hj : Bound 4 J) (lo : ∃ i∈y ::ₘ J,i≤5) (hi : Enough 6 (y ::ₘ J))
    (d : Ready x y (stock x M I) J) : P x y (stock x M I) J := by
  by_cases m : y≤5
  · obtain ⟨a,h,t⟩ := hi
    have g : Enough 6 J := ⟨a,(Multiset.mem_cons.mp h).resolve_left (by omega),t⟩
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
    · obtain ⟨N,K,rfl,p⟩ := enough g
      exact run440 r r.1 p d
    exact mark5 un term r hj g d
  by_cases f : 4∈J
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem f
    exact run400 r r.1 (by omega) d
  obtain ⟨i,q,j⟩ := lo
  have n := (Multiset.mem_cons.mp q).resolve_left (by omega)
  have := hj i n
  have : i≠4 := fun e => f (e ▸ n)
  have : i=5 := by omega
  subst i
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem n
  by_cases y₁ : 7≤y
  · exact run500 r r.1 y₁ d
  have : y=6 := by omega
  subst y
  apply mark6 un term r _ d
  intro a h
  have := hj a (Multiset.mem_cons_of_mem h)
  have : a≠4 := fun e => f (Multiset.mem_cons_of_mem (e ▸ h))
  omega


theorem highOne (h : Enough 4 I) :
    ∃ M K, I=M ::ₘ K ∧ 4≤M ∧ ∀ j∈K,j≤M := by
  induction I using Multiset.induction_on with
  | empty => simp [Enough] at h
  | cons a I ih =>
    by_cases t : Enough 4 I
    · obtain ⟨M,K,rfl,l,w⟩ := ih t
      rcases le_total a M with e|e
      · exact ⟨M,a ::ₘ K,Multiset.cons_swap _ _ _,l,by simpa using And.intro e w⟩
      exact ⟨a,M ::ₘ K,rfl,by omega,by simp; exact ⟨e,fun j m => (w j m).trans e⟩⟩
    have u := ceiling t
    obtain ⟨i,m,b⟩ := h
    rcases Multiset.mem_cons.mp m with rfl|m
    · exact ⟨_,I,rfl,b,fun j m => by have := u j m; omega⟩
    exact False.elim (t ⟨i,m,b⟩)

theorem carry (hx : 2≤x) (hn : x≠3) (h : Enough 4 (x ::ₘ I))
    (tw : 4≤(x ::ₘ I).count 2) : ∃ M K, I=stock x M K ∧ Carry x M K := by
  by_cases a : x=2
  · subst x
    rw [Multiset.count_cons_self] at tw
    have hh : Multiset.replicate 3 2 ≤ I := Multiset.le_count_iff_replicate_le.mp (by omega)
    obtain ⟨U,rfl⟩ := le_iff_exists_add.mp hh
    have q : Enough 4 U := by
      obtain ⟨i,m,l⟩ := h
      simp at m
      exact ⟨i,m.resolve_left (by omega),l⟩
    obtain ⟨M,K,rfl,g,b⟩ := highOne q
    refine ⟨M,K,?_,g,.inr ⟨rfl,b⟩⟩
    simp [stock,Multiset.replicate_succ,Multiset.cons_swap]
  have p : 4≤x := by omega
  rw [Multiset.count_cons] at tw
  split at tw <;> try omega
  have hh := Multiset.le_count_iff_replicate_le.mp tw
  obtain ⟨K,rfl⟩ := le_iff_exists_add.mp hh
  exact ⟨x,K,by simp [stock,a,Multiset.replicate_succ],p,.inl rfl⟩

theorem manyMarks (un : Uniform) (term : Ends)
    (hx : 2≤x) (hy : 4≤y) (hj : Bound 4 J)
    (lo : ∃ i∈y ::ₘ J,i≤5) (hi : Enough 6 (y ::ₘ J)) (d : Ready x y I J)
    (hn : x≠3) (h : Enough 4 (x ::ₘ I)) (tw : 4≤(x ::ₘ I).count 2) : P x y I J := by
  obtain ⟨M,K,rfl,c⟩ := carry hx hn h tw
  exact mark un term c hy hj lo hi d

end Patch

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro x y I J ih hx hy hi hj sx sy _ lo up n v e
  refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.Patch.manyMarks
    OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.Flux.Tape.UniformX.uniform
    OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.Flux.Tape.Mixed.fiveSix
    hx hy hj lo up ⟨?_,hi,fun j m => by have := hj _ m; omega,sx,sy⟩ e v n
  intro u w K L lt hu hw hk hl
  exact ih u w K L lt hu hw
    (fun i h => Nat.le_trans (by decide : 1≤2) (hk i h))
    (fun i h => Nat.le_trans (by decide : 1≤2) (hl i h))
