import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1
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
# Triangulations with a bivalent vertex, with prescribed vertex degrees and an incident marked pair

Each tile is a square with alternating row and column labels. The two row
entries are its black corners and the two column entries its white corners.
We record both an unsigned edge key and a Boolean side for each port.
Distinct serials distinguish different edges even when their endpoints agree.

The link calculation uses open strings at live labels. Funds composes their
endpoint and degree accounting. A reflected final boundary supplies closed
links. The disagreement calculation at a seam also excludes a bipartition
of the flags and proves connectedness. Web.marked extracts all five tests,
the pairing obstruction and the incidence required by the statement.

A move consumes one, two or three consecutive boundary edges, or a full
digon. Tape replays lists of these moves. Number the frontier slots from
zero, alternating row first. The integer i + 32*x + 1024*y gives the
starting slot i and the degrees x and y of any newly born labels, using
zero for absence. Each move is proved independently of that encoding.
The mask of a fragment records positions whose labels and outgoing serials
can be fixed before the input is known. This permits closure after a chain
of fragments. Arbitrary increments on surviving labels allow repetitions.

The tight equations give mean vertex degree six. Start and stop caps allow
independent ends of a strip. A marked vertex always meets some triangle.
For even vertex degrees the proof uses alternating differences on sorted
degrees. A two with a three, or a two with both a four and a five, enables
a sphere insertion. With no threes or fives we pair the odd high degrees.
Most pairs change the type of the cut at one end of a strip. The exceptional
case uses a family of planar disks, attached along a marked incidence.

For twos and fives without threes or fours we spend one five per unit of
excess over six on ordinary vertices. A six-slot cut permits either
orientation. For bounded excesses the proof selects from seventeen small
profiles admitting both orientations. The other cases use a large reserved
vertex, smaller strips, or an insertion at a vertex of degree at least nine.
-/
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
namespace Triangle
abbrev Bag := Multiset ℕ
def Three (l m : List Slot) (I : Bag) :=
  Path l m [] all8 I (Multiset.replicate (2*I.card) 3) ∅
def Open3 (l m : List Slot) (a : Mask) (I : Bag) :=
  Path l m a all8 I (Multiset.replicate (2*I.card) 3) ∅
theorem Open3.join {l m r : List Slot} {a : Mask} {I J : Bag}
    (h : Open3 l m a I) (k : Open3 m r all8 J) : Open3 l r a (I+J) := by
  unfold Open3 at *
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
  exact h.plus k
theorem Three.join {l m r : List Slot} {I J : Bag} (h : Three l m I)
    (k : Three m r J) : Three l r (I+J) := by
  unfold Three at *
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
  exact (h.restrict (fun _ h => h) (List.nil_subset _)).plus k

def gate (n : ℕ) := ring2 (n+2) 2
def Return (I : Bag) := Three (gate 0) (gate 0) I
theorem Return.add {I J : Bag} (h : Return I) (k : Return J) : Return (I+J) :=
  Three.join h k

theorem load6 (n : ℕ) : Open3 (gate 0) (gate n) [] {n+6} :=
  flex (l:=gate 0) (m:=gate n) (a:=[]) (b:=all8)
    (I:=[n+6]) (J:=[3,3]) (false,32) n (gate 0) [3264,2,3072]
    (replacement [32,34] [102,103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem second (n : ℕ) : Open3 (gate 2) (gate n) all8 ({n+8}+{2}) :=
  flex (l:=gate 2) (m:=gate n) (a:=all8) (b:=all8)
    (I:=[n+8,2]) (J:=[3,3,3,3]) (false,32) n (gate 2) [3328,3136,1,3072,1,3072]
    (replacement [32,37] [111,112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

def Cost (k : ℕ) (I : Bag) := ∀ n, Open3 (gate (n+k)) (gate n) all8 I
theorem two : Cost 4 {2} := by
  intro n
  exact flex (l:=gate (n+4)) (m:=gate n) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[3,3]) (false,0) n (gate 4) [3136,1,3072]
    (replacement [0,34] [102,103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem Cost.add {k j : ℕ} {I J : Bag} (h : Cost k I) (g : Cost j J) :
    Cost (k+j) (I+J) := by
  intro n
  rw [add_comm k,← Nat.add_assoc]
  exact (h (n+j)).join (g n)
theorem emptyCost : Cost 0 0 := by
  intro n
  exact Path.empty _ _
theorem Cost.replicate {k d : ℕ} (h : Cost k {d}) (n : ℕ) :
    Cost (k*n) (Multiset.replicate n d) := by
  induction n with
  | zero => exact emptyCost
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,Multiset.replicate_succ,← Multiset.singleton_add]
    exact h.add ih

theorem Cost.single {k : ℕ} {I : Bag} (h : Cost k I) : Return ({k+6} + I) := by
  have g := h 0
  rw [zero_add] at g
  exact (load6 k).join g
theorem Cost.pair {k j : ℕ} {I J : Bag} (h : Cost k I) (g : Cost j J) :
    Return ({k+8} + I + ({j+8}+{2}) + J) := by
  have u := h 2
  rw [add_comm 2 k] at u
  have v := g 0
  rw [zero_add] at v
  exact (((load6 (k+2)).join u).join (second j)).join v
section
omit [Fintype V] [Fintype F]
structure Start (T : List (Tile V F)) (X : Boundary V F) (B : Born V (Edge V F))
    (D : Born F (Edge V F)) (R : Multiset (Key V F)) : Prop where
  rows : Book 0 X.row B (bag T Tile.rows)
  cols : Book 0 X.col D (bag T Tile.cols)
  balance : bag T Tile.ports + tag false X.keys = pairs R
  tone : ∀ z, (∀ q ∈ T, Tile.flat q (paint false z)) →
    ∃ b, EvenTone X.row (paint false z) b ∧ ∀ q ∈ T, ∀ i j, paint false z (q.edge i j) = b

structure EndCap (T : List (Tile V F)) (X : Boundary V F)
    (R : Multiset (Key V F)) : Prop where
  rows : Book X.row 0 0 (bag T Tile.rows)
  cols : Book X.col 0 0 (bag T Tile.cols)
  balance : bag T Tile.ports = pairs R + tag false X.keys
  tone : ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∀ b, EvenTone X.row (paint t z) b →
    ∀ q ∈ T, ∀ i j, paint t z (q.edge i j) = b

variable {T U : List (Tile V F)} {X Y : Boundary V F} {B B' : Born V (Edge V F)}
    {D D' : Born F (Edge V F)} {R S : Multiset (Key V F)}

theorem Start.next (h : Start T X B D R) (g : Run U X Y B' D' S) :
    Start (T++U) Y (B+B') (D+D') (R+S) := by
  constructor
  · rw [bag_append]; exact h.rows.append (Book.ofFunds g.rows)
  · rw [bag_append]; exact h.cols.append (Book.ofFunds g.cols)
  · rw [bag_append,pairs_add,add_assoc,g.balance,add_comm (pairs S),← add_assoc,h.balance]
  · intro z hz
    obtain ⟨b,hb,e⟩ := h.tone z (fun q hq => hz _ (List.mem_append_left _ hq))
    obtain ⟨hy,f⟩ := g.spread (paint false z) (fun q hq => hz _ (List.mem_append_right _ hq)) b hb
    exact ⟨b,hy,fun q hq => (List.mem_append.mp hq).elim (e q) (f q)⟩
end

theorem Start.web {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] {T U : List (Tile V F)} {X : Boundary V F} {R S : Multiset (Key V F)}
    {d : V → ℕ} {t : F → ℕ} {r : V → Edge V F} {s : F → Edge V F}
    (h : Start T X (census d r) (census t s) R) (g : EndCap U X S)
    (nd : (R+S).Nodup) (hr : ∀ i, (r i).1.1.1 = i) (hs : ∀ j, (s j).1.1.2 = j) :
    Web (T++U) d t := by
  constructor
  · apply shut_pairs _ nd
    rw [bag_append,pairs_add,g.balance,add_comm (pairs S),← add_assoc,h.balance]
  · intro a z hz
    obtain ⟨rfl,p⟩ := g.tone a z (fun q hq => hz _ (List.mem_append_right _ hq))
    obtain ⟨b,hb,e⟩ := h.tone z (fun q hq => hz _ (List.mem_append_left _ hq))
    exact ⟨rfl,b,fun q hq => (List.mem_append.mp hq).elim (e q) (p b hb q)⟩
  · refine ⟨0,r,hr,?_⟩
    simpa only [Multiset.map_zero,bag_append,add_zero] using h.rows.append g.rows
  · refine ⟨0,s,hs,?_⟩
    simpa only [Multiset.map_zero,bag_append,add_zero] using h.cols.append g.cols

def Launch (l : List Slot) (I J : Bag) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∃ hi : ℕ, ∃ z : Env V F, Fit all8 z hi ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Start T (z.cut l) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j)

def Stop (l : List Slot) :=
  ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (z : Env V F) (hi : ℕ),
    ∃ (U : List (Tile V F)) (S : Multiset (Key V F)),
      EndCap U (z.cut l) S ∧ S.Nodup ∧ (∀ k ∈ S, hi ≤ k.2)

theorem Launch.more {l m : List Slot} {I J K L : Bag}
    (h : Launch l I J) (g : Path l m all8 all8 K L ∅) : Launch m (I+K) (J+L) := by
  intro V F _ _ _ _ d t M N hm hn ex ey
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,x,hx,T,R,r,s,u,nd,bR,hr,hs⟩ := h V F d t a p ha hb ea eb
  obtain ⟨hi,mh,z,fz,s2⟩ := g V F d t c e hc he ec ee mid x hx
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',_⟩ := s2 x (fun _ _ => ⟨rfl,rfl,rfl⟩)
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun i x => x.1.1.2 = i) hs hs'
  have fw : Fit all8 w hi := by
    unfold Fit at *
    exact ⟨fun i a => (hw i a).2.2.symm ▸ fz.1 i a,
      fun i a j b e => fz.2 i a j b (((hw i a).2.2.symm.trans e).trans (hw j b).2.2)⟩
  refine ⟨hi,w,fw,T++U,R+S,v,f,?_,?_,?_,hv,hf⟩
  · rw [ev,ef]; exact u.next u'
  · rw [Multiset.nodup_add]
    exact ⟨nd,nd',Multiset.disjoint_left.mpr fun {i} h k => (Nat.not_lt.mpr (bS i k).1) (bR i h)⟩
  · intro i h
    rcases Multiset.mem_add.mp h with h|h
    · exact lt_of_lt_of_le (bR i h) mh
    · exact (bS i h).2
theorem Launch.close {l : List Slot} {x y : ℕ} {I J : Bag}
    (h : Launch l (x ::ₘ I) (y ::ₘ J)) (hc : Stop l)
    (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have vx : Nonempty (Fin (x ::ₘ I).toList.length) := ⟨⟨0,by simp⟩⟩
  have vy : Nonempty (Fin (y ::ₘ J).toList.length) := ⟨⟨0,by simp⟩⟩
  obtain ⟨hi,z,_,T,R,r,s,u,nd,bR,hr,hs⟩ := h _ _ d t _ _ univ.nodup univ.nodup ed et
  obtain ⟨U,S,g,ns,bS⟩ := hc z hi
  have nd' : (R+S).Nodup := Multiset.nodup_add.mpr ⟨nd,ns,Multiset.disjoint_left.mpr
    fun {i} a b => (Nat.not_lt.mpr (bS i b)) (bR i a)⟩
  have web := Start.web (d:=d) (t:=t) (r:=r) (s:=s) u g nd'
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  have hu : ∀ {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
      (T : List (Tile V F)) (d : V → ℕ) (t : F → ℕ), Web T d t →
      univ.val.map d = x ::ₘ I → univ.val.map t = y ::ₘ J → P x y I J := by
    clear * - hx hy
    intro V F _ _ _ _ T d t web ed et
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
  exact hu _ _ _ web ed et

theorem stopCC : Stop (gate 0) := by
  intro V F _ _ z hi
  let x := z.v 0
  let i := z.f 1
  let q := square x x i i (hi,true) (z.tag 1,false) (hi,false) (z.tag 0,false)
  refine ⟨[q],{((x,i),hi)},?_,by simp,by simp⟩
  have cut : z.cut (gate 0) = (Gate.mk x i (z.tag 0) (z.tag 1)).cut := by
    simp [Env.cut,gate,ring2,read,atom,Boundary.plus,Slot.rekey,Gate.cut,x,i]
  rw [cut]
  constructor
  · constructor
    · intro a
      simp [bag,Gate.cut,Tile.rows,Tile.rowAt,q,square,Corner.bill,Live.bill,total]
      split <;> decide
    · intro w _
      cases e : w x i <;> simp [bag,Gate.cut,Tile.rows,Tile.rowAt,q,square,tint,
        Tile.edge,Tile.port,side,Corner.cost,Live.cost,total,e]
  · constructor
    · intro a
      simp [bag,Gate.cut,Tile.cols,Tile.colAt,q,square,Corner.bill,Live.bill,total]
      split <;> decide
    · intro w _
      cases e : w x i <;> simp [bag,Gate.cut,Tile.cols,Tile.colAt,q,square,tint,
        Tile.edge,Tile.port,side,Corner.cost,Live.cost,total,e]
  · rw [show bag [q] Tile.ports = q.ports by simp [bag],Tile.unroll]
    simp only [pairs,tag_add,single_tag,Gate.cut,q,Tile.port,square,if_true,Bool.false_eq_true,if_false]
    ac_rfl
  · intro t f h
    have k := h q (by simp)
    have ht : t = false := by
      have a := k true true
      cases t
      · rfl
      · simp [paint,q,Tile.edge,Tile.port,square] at a
    subst t
    refine ⟨rfl,?_⟩
    intro b hb p hp a c
    obtain rfl : p = q := by simpa using hp
    rw [k,← k false true]
    exact (hb _ (Multiset.mem_singleton_self _)).2
theorem oneMap {A : Type} [DecidableEq A] {f : A → ℕ} {M : Multiset A} {n : ℕ}
    (h : M.map f = {n}) : ∃ i, M = {i} ∧ f i = n := by
  obtain ⟨i,hi,e,he⟩ := (Multiset.map_eq_cons ..).mpr h
  simp at he
  exact ⟨i,by simpa [he] using (Multiset.cons_erase hi).symm,e⟩

theorem startB (n : ℕ) : Launch (ring2 (n+4) 1) {n+6} {3} := by
  intro V F _ _ _ _ d t M N _ _ hx hy
  obtain ⟨x,rfl,ex⟩ := oneMap hx
  obtain ⟨i,rfl,ei⟩ := oneMap hy
  let z : Env V F := ⟨fun _ => x,fun _ => i,id⟩
  let q := square x x i i (2,true) (1,true) (2,false) (0,true)
  refine ⟨8,z,by simp [Fit,z,all8],[q],
    {((x,i),0)} + {((x,i),1)} + {((x,i),2)},
    fun a => side a i 0 true,fun j => side x j 0 true,?_,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · constructor
    · constructor
      · intro a
        simp [Env.cut,ring2,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.rows,
          Tile.rowAt,q,square,anchor,Corner.bill,Live.bill,Birth.bill,total,ex]
        split <;> omega
      · intro w _
        cases e : w x i <;>
          simp [Env.cut,ring2,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.rows,Tile.rowAt,
            q,square,anchor,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,total,e,ex]
    · constructor
      · intro a
        simp [Env.cut,ring2,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.cols,
          Tile.colAt,q,square,anchor,Corner.bill,Live.bill,Birth.bill,total,ei]
        split <;> omega
      · intro w _
        cases e : w x i <;>
          simp [Env.cut,ring2,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.cols,Tile.colAt,
            q,square,anchor,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,total,e,ei]
    · rw [show bag [q] Tile.ports = q.ports by simp [bag],Tile.unroll]
      simp only [Env.cut,ring2,List.map_cons,List.map_nil,Slot.rekey,read,atom,Boundary.plus,
        z,id_eq,add_zero,zero_add,pairs,tag_add,single_tag,q,Tile.port,square,if_true,
        Bool.false_eq_true,if_false,Signed,Key]
      simp only [add_assoc,add_comm,add_left_comm]
    · intro f h
      have a := h q (by simp)
      refine ⟨paint false f (q.edge false false),?_,?_⟩
      · simp only [Env.cut,ring2,List.map_cons,List.map_nil,Slot.rekey,read,atom,Boundary.plus,
          z,id_eq,add_zero,zero_add,if_true,Bool.false_eq_true,if_false,EvenTone,Multiset.mem_singleton]
        rintro _ rfl
        exact ⟨a true false,a false true⟩
      · intro p hp
        obtain rfl : p = q := by simpa using hp
        exact a
  · simp
  · simp

theorem startCC (n : ℕ) : Launch (gate n) {n+6} ({3}+{3}) := by
  have h : Path (ring2 (n+4) 1) (gate n) all8 all8 0 {3} ∅ :=
    flex (l:=ring2 (n+4) 1) (m:=gate n) (a:=all8) (b:=all8)
      (I:=[]) (J:=[3]) (false,0) n (ring2 4 1) [3072]
      (replacement [0,32] [96,97])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  simpa only [add_zero] using (startB n).more h
def twin (a b : ℕ) := ring4 a 2 b 2
set_option maxHeartbeats 1000000 in
theorem stopDB : Stop (twin 3 1) := by
  intro V F _ _ z hi
  let x := z.v 0
  let y := z.v 2
  let i := z.f 1
  let j := z.f 3
  let p := square x y i j (hi,true) (z.tag 1,false) (z.tag 2,false) (hi+1,true)
  let q := square x x i j (hi,false) (z.tag 0,false) (hi+1,false) (z.tag 3,false)
  refine ⟨[p,q],{((x,i),hi)} + {((x,j),hi+1)},?_,by simp,by simp⟩
  let l := z.cut (twin 3 1)
  have hr : l.row =
      {⟨x,3,side x j (z.tag 3) false,side x i (z.tag 0) true⟩} +
      {⟨y,1,side y i (z.tag 1) false,side y j (z.tag 2) true⟩} := by
    simp [l,x,y,i,j,Env.cut,twin,ring4,Slot.rekey,read,atom,Boundary.plus]
  have hc : l.col =
      {⟨i,2,side x i (z.tag 0) true,side y i (z.tag 1) false⟩} +
      {⟨j,2,side y j (z.tag 2) true,side x j (z.tag 3) false⟩} := by
    simp [l,x,y,i,j,Env.cut,twin,ring4,Slot.rekey,read,atom,Boundary.plus]
  change EndCap [p,q] l _
  constructor
  · rw [hr]
    constructor
    · intro a
      simp [bag,Tile.rows,Tile.rowAt,p,q,square,Corner.bill,Live.bill,total]
      split_ifs <;> omega
    · intro w h
      have ex : w x i = w x j := h (p.rowAt false) (by simp [bag,Tile.rows])
      have ey : w y i = w y j := h (p.rowAt true) (by simp [bag,Tile.rows])
      cases a : w x j <;> cases b : w y j <;>
        simp [bag,Tile.rows,Tile.rowAt,p,q,square,tint,Tile.edge,Tile.port,side,Corner.cost,
          Live.cost,total,ex,ey,a,b]
  · rw [hc]
    constructor
    · intro a
      simp [bag,Tile.cols,Tile.colAt,p,q,square,Corner.bill,Live.bill,total]
      split_ifs <;> omega
    · intro w h
      have ei : w x i = w y i := h (p.colAt false) (by simp [bag,Tile.cols])
      have ej : w x j = w y j := h (p.colAt true) (by simp [bag,Tile.cols])
      cases a : w y i <;> cases b : w y j <;>
        simp [bag,Tile.cols,Tile.colAt,p,q,square,tint,Tile.edge,Tile.port,side,Corner.cost,
          Live.cost,total,ei,ej,a,b]
  · rw [show bag [p,q] Tile.ports = p.ports+q.ports by simp [bag],Tile.unroll,Tile.unroll]
    simp only [l,Env.cut,twin,ring4,List.map_cons,List.map_nil,Slot.rekey,read,atom,Boundary.plus,
      add_zero,zero_add,pairs,tag_add,single_tag,p,q,x,y,i,j,Tile.port,square,if_true,
      Bool.false_eq_true,if_false]
    ac_rfl
  · intro t f h
    have a := h p (by simp)
    have b := h q (by simp)
    have ht : t = false := by
      have u := a false true
      have v := b true true
      cases t
      · rfl
      · simp [p,q,square,paint,Tile.edge,Tile.port] at u v
        simp [v] at u
    subst t
    refine ⟨rfl,?_⟩
    intro c w
    rw [hr] at w
    have e : paint false f (p.edge true false) = c :=
      (w ⟨y,1,side y i (z.tag 1) false,side y j (z.tag 2) true⟩ (by simp)).1
    rw [a] at e
    intro r hr u v
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (a u v).trans e
    obtain rfl : r = q := by simpa using hr
    exact (b u v).trans e
theorem Path.turn {l m r : List Slot} {a b : Mask} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m a b I J Q) (eq : m.Perm r) :
    Path l r a b I J Q := by
  intro V F _ _ _ _ f g M N hm hn ex ey lo x hx
  obtain ⟨hi,ge,y,hy,k⟩ := h V F f g M N hm hn ex ey lo x hx
  refine ⟨hi,ge,y,hy,?_⟩
  intro z hz
  obtain ⟨w,hw,T,R,v,u,run,q⟩ := k z hz
  have e : w.cut m = w.cut r := read_perm w.v w.f (eq.map _)
  rw [e] at run
  exact ⟨w,hw,T,R,v,u,run,q⟩
def both (x y : Label) (n k : ℕ) : Shift := fun z => if z=x then n else if z=y then k else 0
theorem double {l m : List Slot} {a b : Mask} {I J : List ℕ} (x y : Label) (n k : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done) (free2 : y ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (both x y n k)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (both x y n k)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (both x y n k)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (both x y n k)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  let d := both x y n k
  have run := boost h d (fun z hy => by unfold d both; simp only [if_neg (show z ≠ x from fun ez => free (ez ▸ hy)),if_neg (show z ≠ y from fun ez => free2 (ez ▸ hy))])
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) run low own (clear_raised d valid) (by simp)
set_option maxHeartbeats 600000 in
theorem startTwin (a b : ℕ) : Launch (twin a b) {a+b+2} ({3}+{3}) := by
  intro V F _ _ _ _ d t M N _ hn hx hy
  obtain ⟨x,rfl,ex⟩ := oneMap hx
  obtain ⟨N₁,N₂,rfl,h₁,h₂⟩ := splitMap t hy
  obtain ⟨i,rfl,ei⟩ := oneMap h₁
  obtain ⟨j,rfl,ej⟩ := oneMap h₂
  have e : j ≠ i := by simpa [ne_comm] using hn
  let z : Env V F := ⟨fun _ => x,fun l => if l=1 then i else j,id⟩
  let q := square x x i j (0,true) (1,true) (2,true) (3,true)
  let u : F → Edge V F := fun k => if k=i then side x i 0 true else side x k 3 false
  refine ⟨8,z,by simp [Fit,z,all8],[q],
    {((x,i),0)}+{((x,i),1)}+{((x,j),2)}+{((x,j),3)},
    fun a => side a i 0 true,u,?_,?_,?_,fun _ _ => rfl,?_⟩
  · constructor
    · constructor
      · intro v
        simp [Env.cut,twin,ring4,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.rows,
          Tile.rowAt,q,square,anchor,Corner.bill,Live.bill,Birth.bill,total,ex]
        split <;> omega
      · intro w h
        have ew : w x i = w x j := h (q.rowAt false) (by simp [bag,Tile.rows])
        cases f : w x j <;>
          simp [Env.cut,twin,ring4,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.rows,Tile.rowAt,
            q,square,anchor,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,total,ew,f,ex]
    · constructor
      · intro v
        simp [Env.cut,twin,ring4,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.cols,
          Tile.colAt,q,square,anchor,Corner.bill,Live.bill,Birth.bill,total,ei,ej]
        split_ifs <;> omega
      · intro w _
        cases f : w x i <;> cases g : w x j <;>
          simp [Env.cut,twin,ring4,read,Slot.rekey,atom,Boundary.plus,z,bag,Tile.cols,Tile.colAt,
            q,square,anchor,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,total,f,g,ei,ej,u,e]
    · rw [show bag [q] Tile.ports = q.ports by simp [bag],Tile.unroll]
      simp only [Env.cut,twin,ring4,List.map_cons,List.map_nil,Slot.rekey,read,atom,Boundary.plus,
        z,id_eq,add_zero,zero_add,pairs,tag_add,single_tag,q,Tile.port,square,if_true,
        Bool.false_eq_true,if_false,Signed,Key,if_neg (by decide : (3:ℕ) ≠ 1)]
      simp only [add_assoc,add_comm,add_left_comm]
    · intro f h
      have c := h q (by simp)
      refine ⟨paint false f (q.edge false false),?_,?_⟩
      · simp only [Env.cut,twin,ring4,List.map_cons,List.map_nil,Slot.rekey,read,atom,Boundary.plus,
          z,id_eq,add_zero,zero_add,if_true,Bool.false_eq_true,if_false,EvenTone,Multiset.mem_singleton,
          Multiset.mem_add,if_neg (by decide : (3:ℕ) ≠ 1)]
        rintro _ (rfl|rfl)
        · exact ⟨c false true,c false false⟩
        · exact ⟨c true false,c true true⟩
      · intro p hp
        obtain rfl : p = q := by simpa using hp
        exact c
  · simp
  · simp
  · simp [u,e,side]
def B (u : ℕ) := twin (2*u+3) 1
def Wedge (u t : ℕ) := twin (2*u+3+2*t) (1+2*t)
abbrev Step (l m : List Slot) (I : Bag) := Open3 l m all8 I

theorem chargeC (u t : ℕ) : Step (Wedge u (t+1)) (Wedge u t) {2} := by
  have h : Step (twin (2*u+2*t+5) (2*t+3)) (twin (2*u+2*t+3) (2*t+1)) {2} :=
    double (l:=twin (2*u+2*t+5) (2*t+3)) (m:=twin (2*u+2*t+3) (2*t+1))
      (a:=all8) (b:=all8) (I:=[2]) (J:=[3,3]) (false,0) (false,2)
      (2*u+2*t) (2*t) (twin 5 3) [3136,1,3074] (replacement [0,34,2,3] [102,103,2,3])
      rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  unfold Wedge
  rw [show 2*u+3+2*(t+1)=2*u+2*t+5 by omega,show 1+2*(t+1)=2*t+3 by omega,
    show 2*u+3+2*t=2*u+2*t+3 by omega,show 1+2*t=2*t+1 by omega]
  exact h

theorem chargeE (u : ℕ) : Step (B (u+1)) (B u) {4} := by
  unfold B
  rw [show 2*(u+1)+3=2*u+5 by omega]
  have h := flex (l:=twin (2*u+5) 1) (m:=(twin (2*u+3) 1).rotate 2)
    (a:=all8) (b:=all8) (I:=[4]) (J:=[3,3]) (false,0) (2*u) (twin 5 1)
    [3200,2,3072] (replacement [0,32,32,34] [96,97,102,103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact Path.turn h (List.rotate_perm _ _)

theorem introduce (v t : ℕ) : Step (B t) (Wedge v t) {2*(v+t)+6} := by
  unfold B Wedge
  rw [show 1+2*t=2*t+1 by omega,show 2*v+3+2*t=2*(v+t)+3 by omega]
  exact double (l:=twin (2*t+3) 1) (m:=twin (2*(v+t)+3) (2*t+1))
    (a:=all8) (b:=all8) (I:=[2*(v+t)+6]) (J:=[3,3]) (false,0) (false,32)
    (2*t) (2*(v+t)) (twin 3 1) [3264,2,3072] (replacement [32,34,0,32] [102,103,96,97])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem manyC (u t : ℕ) : Step (Wedge u t) (B u) (Multiset.replicate t 2) := by
  induction t with
  | zero => exact Path.empty _ _
  | succ t ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add]
    exact (chargeC u t).join ih

theorem manyE (u t : ℕ) : Step (B (u+t)) (B u) (Multiset.replicate t 4) := by
  induction t with
  | zero => exact Path.empty _ _
  | succ t ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,← Nat.add_assoc]
    exact (chargeE (u+t)).join ih
def Ready (l : List Slot) (I : Bag) := Launch l I (Multiset.replicate (2*I.card) 3)
theorem Ready.join {l m : List Slot} {I J : Bag} (h : Ready l I) (k : Step l m J) :
    Ready m (I+J) := by
  unfold Ready at *
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
  exact h.more k
theorem Ready.final {l : List Slot} {x : ℕ} {I J : Bag}
    (h : Ready l (x ::ₘ I)) (hc : Stop l)
    (hx : 0 < x) (hy : ∀ j ∈ J, j = 3)
    (len : 2*(I.card+1) = J.card+1) : P x 3 I J := by
  unfold Ready at h
  rw [Multiset.card_cons,len,Multiset.replicate_succ,← Multiset.eq_replicate_of_mem hy] at h
  exact h.close hc hx hy

abbrev Pool := Multiset (ℕ × ℕ)
def item (p : ℕ × ℕ) : Bag := {2*(p.1+p.2)+6}+Multiset.replicate p.2 4
def load (A : Pool) := A.bind item
def cap (A : Pool) := (A.map Prod.fst).sum
theorem cap_cons (p : ℕ × ℕ) (A : Pool) : cap (p ::ₘ A) = p.1+cap A := by simp [cap]
theorem load_cons (p : ℕ × ℕ) (A : Pool) : load (p ::ₘ A) = item p + load A := by
  simp [load]
theorem localStep (u t e : ℕ) :
    Step (B t) (B u) (item (u+t,e)+Multiset.replicate t 2) := by
  have h := ((introduce (u+e) t).join (manyC (u+e) t)).join (manyE u e)
  rw [show u+e+t=u+t+e by omega] at h
  rw [item]
  dsimp only
  convert h using 1
  ac_rfl

theorem localStart (u t e : ℕ) :
    Ready (B u) (item (u+2*t,e)+Multiset.replicate t 2) := by
  have h : Ready (Wedge (u+e) t) {2*(u+2*t+e)+6} := by
    have w := startTwin (2*(u+e)+3+2*t) (1+2*t)
    rw [show 2*(u+e)+3+2*t+(1+2*t)+2=2*(u+2*t+e)+6 by omega] at w
    exact w
  have g := (h.join (manyC (u+e) t)).join (manyE u e)
  rw [item]
  dsimp only
  convert g using 1
  ac_rfl

theorem biggest (A : Pool) (nz : A ≠ 0) : ∃ v e M, A = (v,e) ::ₘ M ∧ ∀ p ∈ M, p.1 ≤ v := by
  induction A using Multiset.induction_on with
  | empty => contradiction
  | @cons p A ih =>
    by_cases z : A=0
    · subst A
      exact ⟨p.1,p.2,0,rfl,by simp⟩
    obtain ⟨v,e,M,rfl,h⟩ := ih z
    by_cases pv : v ≤ p.1
    · refine ⟨p.1,p.2,_,rfl,?_⟩
      intro q hq
      rcases Multiset.mem_cons.mp hq with rfl|hq
      · exact pv
      · exact (h _ hq).trans pv
    refine ⟨v,e,p ::ₘ M,Multiset.cons_swap ..,?_⟩
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl|hq
    · omega
    · exact h _ hq

theorem back (A : Pool) (b : ℕ) (bound : ∀ p ∈ A, p.1 ≤ b) :
    ∃ u c, u ≤ b ∧ 2*c = cap A + u ∧
      Step (B u) (B 0) (load A + Multiset.replicate c 2) := by
  by_cases z : A=0
  · subst A
    exact ⟨0,0,by omega,by simp [cap],by
      simp only [load,Multiset.zero_bind,Multiset.replicate_zero,add_zero]
      exact Path.empty _ _⟩
  obtain ⟨v,e,M,rfl,h⟩ := biggest A z
  obtain ⟨u,c,hu,eq,p⟩ := back M v h
  have vb : v ≤ b := bound (v,e) (Multiset.mem_cons_self _ _)
  refine ⟨v-u,v-u+c,by omega,by rw [cap_cons]; dsimp; omega,?_⟩
  have g := (localStep u (v-u) e).join p
  rw [show u+(v-u)=v by omega] at g
  rw [load_cons,Multiset.replicate_add]
  convert g using 1
  ac_rfl
termination_by A.card
decreasing_by subst_vars; simp
theorem first (A : Pool) (nz : A ≠ 0) (r : ℕ) (eq : cap A = 2*r) :
    Ready (B 0) (load A + Multiset.replicate r 2) := by
  obtain ⟨v,e,M,rfl,h⟩ := biggest A nz
  obtain ⟨u,c,hu,ec,p⟩ := back M v h
  rw [cap_cons] at eq
  dsimp only at eq
  have g := (localStart u (r-c) e).join p
  rw [show u+2*(r-c)=v by omega] at g
  rw [load_cons,show Multiset.replicate r 2 =
    Multiset.replicate (r-c) 2+Multiset.replicate c 2 by
      rw [← Multiset.replicate_add,show r-c+c=r by omega]]
  convert g using 1
  ac_rfl

def highBag (A : Bag) := A.map (fun v => 2*v+6)
theorem decorate (A : Bag) (n : ℕ) (h : n ≤ A.sum) :
    ∃ P : Pool, load P = highBag A + Multiset.replicate n 4 ∧ cap P+n=A.sum ∧ P.card=A.card := by
  induction A using Multiset.induction_on generalizing n with
  | empty =>
    simp at h
    subst n
    exact ⟨0,by simp [load,cap,highBag]⟩
  | @cons v A ih =>
    rw [Multiset.sum_cons] at h
    obtain ⟨P,e,t,c⟩ := ih (n-v) (by omega)
    refine ⟨(v-n,min v n) ::ₘ P,?_,?_,by simp [c]⟩
    · rw [load_cons,e,item,highBag,highBag,Multiset.map_cons,← Multiset.singleton_add]
      dsimp only
      rw [show v-n+min v n=v by omega,
        show Multiset.replicate n 4 = Multiset.replicate (min v n) 4 + Multiset.replicate (n-v) 4 by
          rw [← Multiset.replicate_add,show min v n+(n-v)=n by omega]]
      ac_rfl
    · rw [cap_cons,Multiset.sum_cons]
      dsimp only
      omega

def pile (A : Bag) (n m : ℕ) := highBag A + Multiset.replicate n 4 + Multiset.replicate m 2
theorem sortedEven (M : Bag) (h : ∀ a ∈ M, 2 ≤ a ∧ a%2=0) :
    ∃ A n m, M = pile A n m ∧ M.sum + 2*n + 4*m = 6*M.card + 2*A.sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp [pile,highBag]⟩
  | @cons x M ih =>
    obtain ⟨A,n,m,e,t⟩ := ih (fun i hi => h _ (Multiset.mem_cons_of_mem hi))
    have g := h x (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons]
    by_cases q : x=2
    · subst x
      refine ⟨A,n,m+1,?_,by omega⟩
      rw [e,pile,pile,Multiset.replicate_succ,Multiset.add_cons]
    by_cases r : x=4
    · subst x
      refine ⟨A,n+1,m,?_,by omega⟩
      rw [e,pile,pile,Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add]
    refine ⟨(x/2-3) ::ₘ A,n,m,?_,by rw [Multiset.sum_cons]; omega⟩
    rw [e,pile,pile,highBag,highBag,Multiset.map_cons,Multiset.cons_add,Multiset.cons_add,
      show 2*(x/2-3)+6=x by omega]

theorem allEven {x : ℕ} {I J : Bag}
    (good : ∀ a ∈ x ::ₘ I, 2 ≤ a ∧ a%2=0)
    (three : ∀ b ∈ J, b=3) (hx : x+I.sum = 2*(I.card+J.card+2)) (hy : 3+J.sum=x+I.sum) :
    P x 3 I J := by
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem three]
    simp
  obtain ⟨A,n,m,e,t⟩ := sortedEven _ good
  rw [Multiset.sum_cons,Multiset.card_cons] at t
  obtain ⟨P,ep,cp,c⟩ := decorate A n (by omega)
  have nz : P ≠ 0 := by
    intro z
    rw [z,Multiset.card_zero] at c
    have za := Multiset.card_eq_zero.mp c.symm
    subst A
    simp only [Multiset.sum_zero] at cp t
    have en : n=0 := by omega
    have em : m=0 := by omega
    simp [pile,highBag,en,em] at e
  have g := first P nz m (by omega)
  rw [ep,← pile,← e] at g
  have := good x (Multiset.mem_cons_self _ _)
  exact g.final stopDB (by omega) three (by omega)
end Triangle
end Tape
namespace Tape.Triangle
open Band
section
variable (T : List (Tile V F))
def Joined := ∀ z, (∀ q ∈ T, Tile.flat q (paint false z)) →
    ∃ b, ∀ q ∈ T, ∀ i j, paint false z (q.edge i j) = b
structure Surface (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Joined T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

namespace Surface
variable {T} {d : V → ℕ} {u : F → ℕ} (H : Surface T d u)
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
theorem valid : W (board T) (Touch T) := by
  refine ⟨Shut.even T H.shut,?_,?_,?_,?_⟩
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
    obtain ⟨v,h⟩ := H.solid (fun k => z k.1.1 k.1.2)
      (fun q hq => hz q.rect (List.mem_map_of_mem hq))
    rintro _ _ _ _ ⟨p,hp,b,c,rfl,rfl⟩ ⟨q,hq,i,j,rfl,rfl⟩
    exact (h p hp b c).trans (h q hq i j).symm

theorem degree : (∀ i, ((board T).map fun q => wt q.1 i).sum = d i) ∧
    ∀ j, ((board T).map fun q => wt q.2 j).sum = u j := by
  obtain ⟨_,_,_,h⟩ := H.rows
  obtain ⟨_,_,_,k⟩ := H.cols
  exact ⟨fun i => (row_bill T i).symm.trans (h.closing i),
    fun j => (col_bill T j).symm.trans (k.closing j)⟩
end Surface
end

section
omit [Fintype V] [Fintype F]
def flatEnd := ring4 1 1 1 1
def last (a : Env V F) := square (a.v 0) (a.v 2) (a.f 1) (a.f 3)
  (a.tag 0,false) (a.tag 1,false) (a.tag 2,false) (a.tag 3,false)

theorem settle (a : Env V F) :
    Book (a.cut flatEnd).row 0 0 (last a).rows ∧
    Book (a.cut flatEnd).col 0 0 (last a).cols ∧
    (last a).ports = tag false (a.cut flatEnd).keys := by
  have c : a.cut flatEnd =
      ⟨{⟨a.v 0,1,side (a.v 0) (a.f 3) (a.tag 3) false,side (a.v 0) (a.f 1) (a.tag 0) true⟩} +
        {⟨a.v 2,1,side (a.v 2) (a.f 1) (a.tag 1) false,side (a.v 2) (a.f 3) (a.tag 2) true⟩},
        {⟨a.f 1,1,side (a.v 0) (a.f 1) (a.tag 0) true,side (a.v 2) (a.f 1) (a.tag 1) false⟩} +
        {⟨a.f 3,1,side (a.v 2) (a.f 3) (a.tag 2) true,side (a.v 0) (a.f 3) (a.tag 3) false⟩},
        {((a.v 0,a.f 1),a.tag 0)} + ({((a.v 2,a.f 1),a.tag 1)} +
        ({((a.v 2,a.f 3),a.tag 2)} + {((a.v 0,a.f 3),a.tag 3)}))⟩ := by
    simp [Env.cut,flatEnd,ring4,Slot.rekey,read,atom,Boundary.plus]
  rw [c]
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro x
      simp [Tile.rows,Tile.rowAt,last,square,Corner.bill,Live.bill,total]
    · intro w h
      have e (b : Bool) : w ((last a).rect.1 b) (a.f 1) = w ((last a).rect.1 b) (a.f 3) :=
        h ((last a).rowAt b) (by cases b <;> simp [Tile.rows])
      have u : w (a.v 0) (a.f 1) = w (a.v 0) (a.f 3) := e false
      have v : w (a.v 2) (a.f 1) = w (a.v 2) (a.f 3) := e true
      simp [Tile.rows,Tile.rowAt,last,square,tint,Tile.edge,Tile.port,side,Corner.cost,
        Live.cost,total,u,v]
  · constructor
    · intro x
      simp [Tile.cols,Tile.colAt,last,square,Corner.bill,Live.bill,total]
    · intro w h
      have e (b : Bool) : w (a.v 0) ((last a).rect.2 b) = w (a.v 2) ((last a).rect.2 b) :=
        h ((last a).colAt b) (by cases b <;> simp [Tile.cols])
      have u : w (a.v 0) (a.f 1) = w (a.v 2) (a.f 1) := e false
      have v : w (a.v 0) (a.f 3) = w (a.v 2) (a.f 3) := e true
      simp [Tile.cols,Tile.colAt,last,square,tint,Tile.edge,Tile.port,side,Corner.cost,
        Live.cost,total,u,v]
  · rw [Tile.unroll]
    simp only [tag_add,single_tag,last,Tile.port,square,if_true,Bool.false_eq_true,if_false,add_assoc]
end
theorem closeSurface {T : List (Tile V F)} {R : Multiset (Key V F)}
    {d : V → ℕ} {t : F → ℕ} {r : V → Edge V F} {s : F → Edge V F} {a : Env V F}
    (h : Start T (a.cut flatEnd) (census d r) (census t s) R)
    (nd : R.Nodup) (hr : ∀ i, (r i).1.1.1 = i) (hs : ∀ j, (s j).1.1.2 = j) :
    Surface (T++[last a]) d t := by
  obtain ⟨u,v,e⟩ := settle a
  constructor
  · apply shut_pairs _ nd
    rw [bag_append,show bag [last a] Tile.ports=(last a).ports by simp [bag],e,h.balance]
  · intro z hz
    obtain ⟨b,hb,f⟩ := h.tone z (fun q hq => hz _ (List.mem_append_left _ hq))
    refine ⟨b,?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact f p hp
    obtain rfl : p = last a := by simpa using hp
    have ha := hz (last a) (by simp)
    have eq : paint false z ((last a).edge false false) = b :=
      (hb ⟨a.v 0,1,side (a.v 0) (a.f 3) (a.tag 3) false,side (a.v 0) (a.f 1) (a.tag 0) true⟩
        (by simp [Env.cut,flatEnd,ring4,Slot.rekey,read,atom,Boundary.plus])).2
    exact fun i j => (ha i j).trans eq
  · refine ⟨0,r,hr,?_⟩
    rw [bag_append,show bag [last a] Tile.rows=(last a).rows by simp [bag]]
    simpa only [Multiset.map_zero,add_zero] using h.rows.append u
  · refine ⟨0,s,hs,?_⟩
    rw [bag_append,show bag [last a] Tile.cols=(last a).cols by simp [bag]]
    simpa only [Multiset.map_zero,add_zero] using h.cols.append v

theorem sealRing : Path (B 0) flatEnd all8 all8 ({4}+{2}) ({3}+{3}) ∅ :=
  flex (l:=B 0) (m:=flatEnd) (a:=all8) (b:=all8)
    (I:=[4,2]) (J:=[3,3]) (false,0) 0 (B 0) [3200,3136,1,0]
    (replacement [32,3,0,33] [105,3,99,102])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

def diskX (e c : ℕ) : Bag := Multiset.replicate c 2+Multiset.replicate e 4+({4}+{2})
def diskY (e c : ℕ) : Bag := Multiset.replicate (2*c+2*e+2) 3

theorem flatStrip (e c : ℕ) :
    Path (Wedge e c) flatEnd all8 all8 (diskX e c) (diskY e c) ∅ := by
  have g := manyE 0 e
  rw [zero_add] at g
  have k := (manyC e c).join g
  unfold Open3 at k
  have h := k.plus sealRing
  rw [diskX,diskY,Multiset.replicate_add]
  rw [Multiset.card_add,Multiset.card_replicate,Multiset.card_replicate,Nat.mul_add] at h
  exact h
theorem costAux : ∀ H K I J : Bool,
    ((if I = true then 2 else 0) + if J = true then 2 else 0) +
        ((if J = true then 1 else 0) +
          ((if I = true then 1 else 0) +
            ((if K = true then 1 else 0) +
              ((if H = true then 1 else 0) + ((if K = true then 1 else 0) + if K = true then 1 else 0))))) ≤
      (if H = true then 1 else 0) +
        ((if K = true then 3 else 0) + ((if I = true then 3 else 0) + if J = true then 3 else 0)) := by decide
theorem portAux {α : Type} (a b c d e f g h : α) :
    let t := fun x => ({(x,true)} : Multiset (α × Bool))
    let s := fun x => ({(x,false)} : Multiset (α × Bool))
    t e+s e+t f+t g + (t a+t b+s f+t h + (t c+t d+s h+s g)) + (s a + (s b + (s c + s d))) =
    (t a+t b+t c+t d+t e+t f+t g+t h) + (s a+s b+s c+s d+s e+s f+s g+s h) := by
  dsimp only
  ac_rfl
section
omit [Fintype V] [Fintype F]
def quay (x y : V) (i j : F) : Env V F :=
  ⟨fun k => if k = 0 then y else x, fun k => if k=1 then i else j,id⟩
def base (x y : V) (h b i j : F) : List (Tile V F) :=
  [square x x h b (4,true) (4,false) (5,true) (6,true),
   square y x i b (0,true) (1,true) (5,false) (7,true),
   square x y j b (2,true) (3,true) (7,false) (6,false)]
def tokens (x y : V) (h b i j : F) : Multiset (Key V F) :=
  {((y,i),0)}+{((x,i),1)}+{((x,j),2)}+{((y,j),3)}+
  {((x,h),4)}+{((x,b),5)}+{((x,b),6)}+{((y,b),7)}
set_option maxHeartbeats 3800000 in
theorem dock (x y : V) (h b i j : F) (e c : ℕ) :
    Start (base x y h b i j) ((quay x y i j).cut (Wedge e c))
      ({⟨x,2*c+5,side x h 4 true⟩}+{⟨y,2*e+2*c+5,side y b 7 true⟩})
      ({⟨h,1,side x h 4 true⟩}+{⟨b,3,side x b 5 true⟩}+
       {⟨i,3,side x i 1 true⟩}+{⟨j,3,side x j 2 true⟩}) (tokens x y h b i j) := by
  let p := square x x h b (4,true) (4,false) (5,true) (6,true)
  let q := square y x i b (0,true) (1,true) (5,false) (7,true)
  let r := square x y j b (2,true) (3,true) (7,false) (6,false)
  change Start [p,q,r] _ _ _ _
  constructor
  · constructor
    · intro a
      simp [quay,Env.cut,Wedge,twin,ring4,read,Slot.rekey,atom,Boundary.plus,bag,Tile.rows,
        Tile.rowAt,p,q,r,square,Corner.bill,Live.bill,Birth.bill,total]
      split_ifs <;> omega
    · intro w hw
      have a : w x h = w x b := hw (p.rowAt false) (by simp [bag,Tile.rows])
      have d : w y i = w y b := hw (q.rowAt false) (by simp [bag,Tile.rows])
      have f : w x i = w x b := hw (q.rowAt true) (by simp [bag,Tile.rows])
      have g : w x j = w x b := hw (r.rowAt false) (by simp [bag,Tile.rows])
      have l : w y j = w y b := hw (r.rowAt true) (by simp [bag,Tile.rows])
      cases m : w x b <;> cases n : w y b <;>
        simp [quay,Env.cut,Wedge,twin,ring4,read,Slot.rekey,atom,Boundary.plus,bag,Tile.rows,
          Tile.rowAt,p,q,r,square,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,
          total,a,d,f,g,l,m,n] <;> omega
  · constructor
    · intro a
      simp [quay,Env.cut,Wedge,twin,ring4,read,Slot.rekey,atom,Boundary.plus,bag,Tile.cols,
        Tile.colAt,p,q,r,square,Corner.bill,Live.bill,Birth.bill,total]
      split_ifs <;> omega
    · intro w hw
      have a : w y b = w x b := hw (q.colAt true) (by simp [bag,Tile.cols])
      have d : w y i = w x i := hw (q.colAt false) (by simp [bag,Tile.cols])
      have f : w x j = w y j := hw (r.colAt false) (by simp [bag,Tile.cols])
      simp [quay,Env.cut,Wedge,twin,ring4,read,Slot.rekey,atom,Boundary.plus,bag,Tile.cols,
        Tile.colAt,p,q,r,square,tint,Tile.edge,Tile.port,side,Corner.cost,Live.cost,Birth.cost,
        total,a,d,f]
      exact costAux (w x h) (w x b) (w x i) (w y j)
  · rw [show bag [p,q,r] Tile.ports = p.ports + (q.ports + r.ports) by simp [bag],
      Tile.unroll,Tile.unroll,Tile.unroll]
    simp only [quay,Env.cut,Wedge,twin,ring4,List.map_cons,List.map_nil,Slot.rekey,read,atom,
      Boundary.plus,id_eq,add_zero,zero_add,pairs,tokens,tag_add,single_tag,p,q,r,Tile.port,
      square,if_true,Bool.false_eq_true,if_false,Signed,Key,if_neg (by decide : (3:ℕ) ≠ 1),
      if_neg (by decide : (2:ℕ) ≠ 0)]
    exact portAux ((y,i),0) ((x,i),1) ((x,j),2) ((y,j),3) ((x,h),4) ((x,b),5) ((x,b),6) ((y,b),7)
  · intro z hz
    have a := hz p (by simp)
    have d := hz q (by simp)
    have f := hz r (by simp)
    let w := paint false z
    have eq : w (q.edge false false) = w (p.edge false false) :=
      (d true true).symm.trans (a true true)
    have er : w (r.edge false false) = w (p.edge false false) :=
      (f false true).symm.trans (a false true)
    refine ⟨w (p.edge false false),?_,?_⟩
    · simp only [quay,Env.cut,Wedge,twin,ring4,List.map_cons,List.map_nil,Slot.rekey,read,atom,
        Boundary.plus,id_eq,add_zero,zero_add,if_true,Bool.false_eq_true,if_false,EvenTone,
        Multiset.mem_singleton,Multiset.mem_add,if_neg (by decide : (3:ℕ) ≠ 1),
        if_neg (by decide : (2:ℕ) ≠ 0)]
      rintro _ (rfl|rfl)
      · exact ⟨(f true false).trans er,eq⟩
      · exact ⟨(d true false).trans eq,(f false false).trans er⟩
    · intro t ht u v
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact a _ _
      · exact (d _ _).trans eq
      · exact (f _ _).trans er
end
abbrev CX (e c : ℕ) : Bag := (2*e+2*c+5) ::ₘ diskX e c
abbrev DY (e c : ℕ) : Bag := 3 ::ₘ 3 ::ₘ 3 ::ₘ diskY e c
set_option maxHeartbeats 1200000 in
theorem doStrip (d : V → ℕ) (t : F → ℕ) (x : V) (h : F) (e c : ℕ)
    (dx : d x=2*c+5) (th : t h=1) (a : univ.val.map d = d x ::ₘ CX e c)
    (b : univ.val.map t = t h ::ₘ DY e c) :
    ∃ (T : List (Tile V F)), Surface T d t ∧ Touch T x h := by
  have nv : Nonempty V := ⟨x⟩
  have nf : Nonempty F := ⟨h⟩
  have ae : ((univ : Finset V).val.erase x).map d = CX e c := by
    conv_lhs at a => rw [← Multiset.cons_erase (mem_univ x),Multiset.map_cons]
    exact (Multiset.cons_inj_right _).mp a
  have be : ((univ : Finset F).val.erase h).map t = DY e c := by
    conv_lhs at b => rw [← Multiset.cons_erase (mem_univ h),Multiset.map_cons]
    exact (Multiset.cons_inj_right _).mp b
  obtain ⟨y,hy,dy,em⟩ := (Multiset.map_eq_cons ..).mpr ae
  obtain ⟨k,hk,tk,eb⟩ := (Multiset.map_eq_cons ..).mpr be
  obtain ⟨i,hi,ti,ec⟩ := (Multiset.map_eq_cons ..).mpr eb
  obtain ⟨j,hj,tj,en⟩ := (Multiset.map_eq_cons ..).mpr ec
  let M := (univ.val.erase x).erase y
  let N := (((univ.val.erase h).erase k).erase i).erase j
  have am : univ.val = ({x}+{y})+M := by
    rw [add_assoc,Multiset.singleton_add y,Multiset.cons_erase hy,Multiset.singleton_add,
      Multiset.cons_erase (mem_univ x)]
  have bn : univ.val = ({h}+{k}+{i}+{j})+N := by
    rw [add_assoc,Multiset.singleton_add j,Multiset.cons_erase hj,add_assoc,
      Multiset.singleton_add i,Multiset.cons_erase hi,add_assoc,Multiset.singleton_add k,
      Multiset.cons_erase hk,Multiset.singleton_add,Multiset.cons_erase (mem_univ h)]
  have n₁ : (({x}+{y})+M).Nodup := am ▸ univ.nodup
  have n₂ : (({h}+{k}+{i}+{j})+N).Nodup := bn ▸ univ.nodup
  obtain ⟨nxy,nm,dis⟩ := Multiset.nodup_add.mp n₁
  obtain ⟨nhk,nn,dis'⟩ := Multiset.nodup_add.mp n₂
  have yx : y ≠ x := by simpa [ne_comm] using nxy
  change (h ::ₘ k ::ₘ i ::ₘ {j} : Multiset F).Nodup at nhk
  rw [Multiset.nodup_cons,Multiset.nodup_cons,Multiset.nodup_cons] at nhk
  have hk' : h ≠ k ∧ h ≠ i ∧ h ≠ j := by simpa using nhk.1
  have ki : k ≠ i ∧ k ≠ j := by simpa using nhk.2.1
  have ij : i ≠ j := by simpa using nhk.2.2.1
  let z := quay x y i j
  have fit : Fit all8 z 8 := by simp [Fit,z,quay,all8]
  obtain ⟨_,_,_,_,f⟩ := flatStrip e c V F d t M N nm nn em en 8 z fit
  obtain ⟨w,_,U,S,r,s,run,ns,hs,hr,ht,_⟩ := f z (fun _ _ => ⟨rfl,rfl,rfl⟩)
  let r₀ : V → Edge V F := fun v => if v=x then side x h 4 true else side v k 7 true
  let s₀ : F → Edge V F := fun u => if u=h then side x h 4 true else if u=k then
    side x k 5 true else if u=i then side x i 1 true else side x u 2 true
  have er : ∀ v ∈ ({x}+{y} : Multiset V), (r₀ v).1.1.1 = v := by simp [r₀,yx,side]
  have es : ∀ u ∈ ({h}+{k}+{i}+{j} : Multiset F), (s₀ u).1.1.2 = u := by
    simp [s₀,side,Ne.symm hk'.1,Ne.symm hk'.2.1,Ne.symm hk'.2.2,Ne.symm ki.1,
      Ne.symm ki.2,Ne.symm ij]
  obtain ⟨v,ev,hv⟩ := splice dis d r₀ r (fun i p => p.1.1.1=i) er hr
  obtain ⟨g,eg,hg⟩ := splice dis' t s₀ s (fun j p => p.1.1.2=j) es ht
  have st : Start (base x y h k i j) (z.cut (Wedge e c))
      (({x}+{y} : Multiset V).map (anchor d r₀))
      (({h}+{k}+{i}+{j} : Multiset F).map (anchor t s₀)) (tokens x y h k i j) := by
    simp only [Multiset.map_add,Multiset.map_singleton,anchor,r₀,s₀,dx,dy,th,ti,tj,tk,
      if_true,if_neg yx,if_neg (Ne.symm hk'.1),if_neg (Ne.symm hk'.2.1),if_neg (Ne.symm hk'.2.2),
      if_neg (Ne.symm ki.1),if_neg (Ne.symm ki.2),if_neg (Ne.symm ij)]
    exact dock x y h k i j e c
  have a₀ := st.next run
  rw [← ev,← eg,← am,← bn] at a₀
  rw [← am] at hv
  rw [← bn] at hg
  have nd : (tokens x y h k i j + S).Nodup := by
    rw [Multiset.nodup_add]
    refine ⟨by simp [tokens],ns,Multiset.disjoint_left.mpr ?_⟩
    intro k' hk'' hs'
    have l := (hs k' hs').1
    simp [tokens] at hk''
    rcases hk'' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at l
  refine ⟨_,closeSurface (d:=d) (t:=t) (r:=v) (s:=g) a₀ nd
    (fun i => hv i (mem_univ i)) (fun j => hg j (mem_univ j)),?_⟩
  exact ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),false,false,rfl,rfl⟩
def DiskClaim (a b x y : ℕ) (A B : Multiset ℕ) : Prop := ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

theorem optBag {A : Type} [Fintype A] [DecidableEq A] (f : Option A → ℕ) :
    univ.val.map f = f none ::ₘ univ.val.map (f ∘ some) := by
  let e : A ↪ Option A := ⟨some,fun _ _ h => Option.some.inj h⟩
  have q : (univ : Finset (Option A)).erase none = univ.map e := by
    ext a
    cases a <;> simp [e]
    rename_i x
    exact ⟨x,rfl⟩
  have u : (univ : Finset (Option A)).val = none ::ₘ (univ.map e).val := by
    rw [← q,← Finset.cons_val (notMem_erase _ _)]
    congr 1
    ext a
    simp
  rw [u,Multiset.map_cons,Finset.map_val,Multiset.map_map]
  rfl

theorem planar (e c : ℕ) : DiskClaim (2*c+5) 1 0 0 (CX e c) (DY e c) := by
  let d := fun a : Option (Fin (CX e c).toList.length) => a.elim (2*c+5) (CX e c).toList.get
  let t := fun a : Option (Fin (DY e c).toList.length) => a.elim 1 (DY e c).toList.get
  have ed : univ.val.map (d ∘ some) = CX e c :=
    (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map (t ∘ some) = DY e c :=
    (Chunk.map_list _).trans (Multiset.coe_toList _)
  obtain ⟨L,u,p⟩ := doStrip d t none none e c rfl rfl
    (by rw [optBag,ed]) (by rw [optBag,et])
  obtain ⟨a,b⟩ := u.degree
  refine ⟨_,_,board L,Touch L,none,none,a none,b none,?_,?_,rfl,rfl,p,p,u.valid⟩
  · exact (congrArg (fun k => univ.val.map (k ∘ some)) (funext a)).trans ed
  · exact (congrArg (fun k => univ.val.map (k ∘ some)) (funext b)).trans et
def arc (l m : List Slot) (I : Bag) (j : ℕ) :=
  Path l m all8 all8 I (Multiset.replicate j 3) ∅
theorem arc.add {l m k : List Slot} {I J : Bag} {i j : ℕ}
    (p : arc l m I i) (q : arc m k J j) : arc l k (I+J) (i+j) := by
  unfold arc at *
  rw [Multiset.replicate_add]
  exact p.plus q
theorem toArc {l m : List Slot} {I : Bag} (h : Step l m I) : arc l m I (2*I.card) := h

def bar (a b y : ℕ) := ring4 (a+1) 2 (b+1) y
theorem barPay (a b y : ℕ) (hy : y=1 ∨ y=2) :
    Step (bar (a+2) (b+2) y) (bar a b y) {2} := by
  rcases hy with rfl|rfl
  · exact double (l:=bar (a+2) (b+2) 1) (m:=bar a b 1)
      (a:=all8) (b:=all8) (I:=[2]) (J:=[3,3]) (false,0) (false,2) a b
      (bar 2 2 1) [3136,1,3074] (replacement [0,34,2,3] [102,103,2,3])
      rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact double (l:=bar (a+2) (b+2) 2) (m:=bar a b 2)
      (a:=all8) (b:=all8) (I:=[2]) (J:=[3,3]) (false,0) (false,2) a b
      (bar 2 2 2) [3136,1,3074] (replacement [0,34,2,3] [102,103,2,3])
      rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem barAll (a b n y : ℕ) (hy : y=1 ∨ y=2) :
    Step (bar (a+2*n) (b+2*n) y) (bar a b y) (Multiset.replicate n 2) := by
  induction n with
  | zero => exact Path.empty _ _
  | succ n ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,Nat.mul_succ,← Nat.add_assoc,
      ← Nat.add_assoc]
    exact (barPay _ _ _ hy).join ih

theorem forkGate (a b : ℕ) : Step (gate (a+1)) (bar (b+2) a 2) {b+5} :=
  double (l:=gate (a+1)) (m:=bar (b+2) a 2)
    (a:=all8) (b:=all8) (I:=[b+5]) (J:=[3,3]) (false,0) (false,32) a b
    (gate 1) [3232,3074] (replacement [32,33,0,32] [99,100,96,97])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

def rail (n : ℕ) := twin (n+2) 1
theorem lowLoad (n : ℕ) : Step (B 0) (rail n) {n+5} :=
  flex (l:=B 0) (m:=rail n) (a:=all8) (b:=all8)
    (I:=[n+5]) (J:=[3,3]) (false,32) n (B 0) [3232,2,3072]
    (replacement [32,34,0,32] [102,103,96,97])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem railPay (n : ℕ) : Step (rail (n+2)) (rail n) {4} := by
  have h := flex (l:=rail (n+2)) (m:=(rail n).rotate 2)
    (a:=all8) (b:=all8) (I:=[4]) (J:=[3,3]) (false,0) n (rail 2)
    [3200,2,3072] (replacement [0,32,32,34] [96,97,102,103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact Path.turn h (List.rotate_perm _ _)

theorem railAll (n e : ℕ) : Step (rail (n+2*e)) (rail n) (Multiset.replicate e 4) := by
  induction e with
  | zero => exact Path.empty _ _
  | succ e ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,Nat.mul_succ,← Nat.add_assoc]
    exact (railPay _).join ih

theorem railZero (n : ℕ) : Step (rail 0) (gate n) {n+7} :=
  flex (l:=rail 0) (m:=gate n) (a:=all8) (b:=all8)
    (I:=[n+7]) (J:=[3,3]) (false,32) n (rail 0) [3296,2,0,3072]
    (replacement [32,35] [105,106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem railGrow (a b : ℕ) : Step (rail (a+2)) (bar (b+5) (a+1) 2) {b+9} :=
  double (l:=rail (a+2)) (m:=bar (b+5) (a+1) 2)
    (a:=all8) (b:=all8) (I:=[b+9]) (J:=[3,3]) (false,0) (false,32) a b
    (rail 2) [3360,2,3072] (replacement [32,34,0,32] [102,103,96,97])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem down (n : ℕ) : Step (bar (n+5) 1 2) (gate n) {2} :=
  flex (l:=bar (n+5) 1 2) (m:=gate n) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[3,3]) (false,0) n (bar 5 1 2) [3136,1,2,3072]
    (replacement [0,35] [105,106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
def ramp (n : ℕ) := bar (n+2) 1 1
theorem rise (n : ℕ) : arc (B 1) (ramp n) ({n+7}+{2}) 3 :=
  flex (l:=B 1) (m:=ramp n) (a:=all8) (b:=all8) (I:=[n+7,2]) (J:=[3,3,3])
    (false,32) n (B 1) [3296,3136,1,0,3072] (replacement [32,36,0,33] [108,109,99,102])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem bend (n : ℕ) : Step (ramp (n+2)) (ramp n) {4} :=
  flex (l:=ramp (n+2)) (m:=ramp n) (a:=all8) (b:=all8) (I:=[4]) (J:=[3,3])
    (false,0) n (ramp 2) [3200,3074,1] (replacement [0,32,32,33] [96,97,99,102])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem bends (n e : ℕ) : Step (ramp (n+2*e)) (ramp n) (Multiset.replicate e 4) := by
  induction e with
  | zero => exact Path.empty _ _
  | succ e ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,Nat.mul_succ,← Nat.add_assoc]
    exact (bend _).join ih

theorem peak (a b : ℕ) : Step (ramp a) (bar a (b+4) 1) {b+7} :=
  double (l:=ramp a) (m:=bar a (b+4) 1)
    (a:=all8) (b:=all8) (I:=[b+7]) (J:=[3,3]) (false,0) (false,32) a b
    (ramp 0) [3296,3074,1] (replacement [0,32,32,33] [96,97,99,102])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem descend (n : ℕ) : arc (bar 0 (n+4) 1) (gate n) 0 1 :=
  flex (l:=bar 0 (n+4) 1) (m:=gate n) (a:=all8) (b:=all8) (I:=[]) (J:=[3])
    (false,2) n (bar 0 4 1) [2,3072] (replacement [2,33] [99,100])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem oneEight : Step (B 1) (B 0) ({8}+{2}) := by
  have h := flex (l:=B 1) (m:=(B 0).rotate 2) (a:=all8) (b:=all8) (I:=[8,2])
    (J:=[3,3,3,3]) (false,32) 0 (B 1) [3328,3136,1,0,3072,3074]
    (replacement [32,36,0,37] [108,109,111,112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact Path.turn h (List.rotate_perm _ _)
def Stage (l m : List Slot) (I : Bag) := Step l m I ∧ Ready m I
theorem Stage.more {l m k : List Slot} {I J : Bag} (p : Stage l m I) (h : Step m k J) :
    Stage l k (I+J) := ⟨p.1.join h,p.2.join h⟩
abbrev A0 := gate 0
theorem beginA (n : ℕ) : Stage A0 (gate n) {n+6} :=
  ⟨Path.restrict (load6 n) (List.nil_subset _) (fun _ h => h),startCC n⟩
theorem beginB (n : ℕ) : Stage (B 0) (rail n) {n+5} :=
  ⟨lowLoad n,startTwin (n+2) 1⟩

def duo (a b e : ℕ) : Bag := {2*(a+e)+5}+{2*b+7}+Multiset.replicate e 4
def put (I : Bag) (n : ℕ) := I+Multiset.replicate n 2
theorem pay0 (k : ℕ) : Step (gate (4*k)) A0 (Multiset.replicate k 2) := by
  have p := two.replicate k 0
  rw [zero_add] at p
  exact p
theorem payA (s k : ℕ) : Step (gate (4*k+s)) (gate s) (Multiset.replicate k 2) := by
  have p := two.replicate k s
  rw [add_comm s] at p
  exact p

theorem forward (r t k e : ℕ) :
    Stage A0 (B r) (put (duo (t+r) (t+2*k) e) (k+t)) := by
  have p := (beginA (4*k+(2*t+1))).more (payA (2*t+1) k)
  have q := p.more (forkGate (2*t) (2*(t+r+e)))
  have h := barAll (2*(r+e)+2) 0 t 2 (by decide)
  rw [show 2*(r+e)+2+2*t=2*(t+r+e)+2 by omega,zero_add] at h
  have g := q.more h
  have f := g.more (manyE r e)
  rw [show 4*k+(2*t+1)+6=2*(t+2*k)+7 by omega] at f
  unfold put duo
  rw [Multiset.replicate_add]
  convert f using 1
  ac_rfl

theorem reverseLow (k e : ℕ) :
    Stage (B 0) A0 (put (duo 0 (2*k) e) k) := by
  have p := ((beginB (0+2*e)).more (railAll 0 e)).more (railZero (4*k))
  have f := p.more (pay0 k)
  unfold put duo
  rw [show 2*(2*k)=4*k by omega,zero_add]
  rw [zero_add] at f
  convert f using 1
  ac_rfl

theorem reverseHigh (s k e : ℕ) :
    Stage (B 0) A0 (put (duo (s+1) (s+1+2*k) e) (k+(s+1))) := by
  have p := (beginB ((2*s+2)+2*e)).more (railAll (2*s+2) e)
  have q := p.more (railGrow (2*s) (4*k+2*s))
  have h := barAll (4*k+5) 1 s 2 (by decide)
  rw [show 4*k+5+2*s=4*k+2*s+5 by omega,add_comm 1] at h
  have f := ((q.more h).more (down (4*k))).more (pay0 k)
  rw [show 2*s+2+2*e+5=2*(s+1+e)+5 by omega,
    show 4*k+2*s+9=2*(s+1+2*k)+7 by omega] at f
  unfold put duo
  rw [Multiset.replicate_add,Multiset.replicate_succ,← Multiset.singleton_add]
  convert f using 1
  ac_rfl

theorem reverseOne (s k e : ℕ) :
    Step (B 1) A0 (put (duo (s+1) (s+2*k) e) (k+s)+{2}) := by
  have p := (rise (2*s+2*e)).add (toArc (bends (2*s) e))
  have q := p.add (toArc (peak (2*s) (4*k+2*s)))
  have h := barAll 0 (4*k+4) s 1 (by decide)
  rw [zero_add,show 4*k+4+2*s=4*k+2*s+4 by omega] at h
  have f := ((q.add (toArc h)).add (descend (4*k))).add (toArc (pay0 k))
  rw [show 2*s+2*e+7=2*(s+1+e)+5 by omega,
    show 4*k+2*s+7=2*(s+2*k)+7 by omega,add_zero] at f
  unfold put duo
  rw [Multiset.replicate_add]
  unfold arc at f
  unfold Step Open3
  convert f using 1
  · ac_rfl
  · congr 1
    simp only [Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate]
    omega
def Go (I : Bag) := I=0 ∨ Stage A0 A0 I
def Z (I : Bag) := Stage A0 (B 0) I ∧ Stage (B 0) A0 I
def O1 (I : Bag) := Stage A0 (B 1) I ∧ Step (B 1) A0 (I+{2})
def Sw (r : ℕ) (I : Bag) := (r=0 ∧ Z I) ∨ (r=1 ∧ O1 I)

theorem switches (a b e : ℕ) (h : a ≤ b+1) (ha : a≠0 ∨ b%2=0) :
    ∃ r n, 2*n+r=a+b ∧ Sw r (put (duo a b e) n) := by
  by_cases p : a ≤ b ∧ (b-a)%2=0
  · obtain ⟨_,ep⟩ := p
    let k := (b-a)/2
    have eq : b=a+2*k := by unfold k; omega
    rw [eq]
    refine ⟨0,k+a,by omega,.inl ⟨rfl,?_,?_⟩⟩
    · exact forward 0 a k e
    · cases a with
      | zero => simpa using reverseLow k e
      | succ s => exact reverseHigh s k e
  have na : a ≠ 0 := by rintro rfl; simp at ha; exact p ⟨Nat.zero_le _,ha⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero na
  let k := (b-s)/2
  have eq : b=s+2*k := by unfold k; omega
  rw [eq]
  exact ⟨1,k+s,by omega,.inr ⟨rfl,forward 1 s k e,reverseOne s k e⟩⟩

theorem Go.add {I J : Bag} (h : Go I) (g : Go J) : Go (I+J) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases g with rfl|g
  · rw [add_zero]; exact .inr h
  exact .inr (h.more g.1)

def Opt (P : Bag → Prop) (M : Bag) := M=0 ∨ P M
def Rem (I : Bag) (r : ℕ) :=
  ∃ M N L, I=M+N+L ∧ Go M ∧ Opt Z N ∧ ((r=0 ∧ L=0) ∨ (r=1 ∧ O1 L))

theorem Rem.addGo {I J : Bag} {r : ℕ} (h : Rem I r) (g : Go J) : Rem (J+I) r := by
  obtain ⟨M,N,L,rfl,u,v,w⟩ := h
  exact ⟨J+M,N,L,by ac_rfl,g.add u,v,w⟩
theorem Rem.addZ {I J : Bag} {r : ℕ} (h : Rem I r) (g : Z J) : Rem (J+I) r := by
  obtain ⟨M,N,L,rfl,u,v,w⟩ := h
  rcases v with rfl|v
  · exact ⟨M,J,L,by rw [add_zero]; ac_rfl,u,.inr g,w⟩
  exact ⟨J+N+M,0,L,by rw [add_zero]; ac_rfl,Go.add (.inr (g.1.more v.2.1)) u,.inl rfl,w⟩

theorem Rem.addO {I J : Bag} {r : ℕ} (h : Rem I r) (g : O1 J) :
    ∃ s, r+1=2*r+s ∧ Rem (J+I+Multiset.replicate r 2) s := by
  obtain ⟨M,N,L,rfl,u,v,w⟩ := h
  rcases w with ⟨rfl,rfl⟩|⟨rfl,w⟩
  · exact ⟨1,rfl,M,N,J,by simp only [Multiset.replicate_zero,add_zero]; ac_rfl,u,v,.inr ⟨rfl,g⟩⟩
  exact ⟨0,rfl,J+(L+{2})+M,N,0,by
    rw [add_zero,show Multiset.replicate 1 2=({2}:Bag) from rfl]; ac_rfl,
    Go.add (.inr (g.1.more w.2)) u,v,.inl ⟨rfl,rfl⟩⟩
def Folded (I : Bag) := ∃ n r, I.sum = 6*I.card + 2*(2*n+r) ∧ Rem (put I n) r
theorem Rem.small {I : Bag} {r : ℕ} (h : Rem I r) : r ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ := h <;> decide

theorem foldAdd {I J : Bag} {c r : ℕ} (h : Folded I) (g : Sw r (put J c))
    (e : J.sum = 6*J.card + 2*(2*c+r)) : Folded (J+I) := by
  obtain ⟨n,t,p,z⟩ := h
  rcases g with ⟨rfl,g⟩|⟨rfl,g⟩
  · refine ⟨c+n,t,by rw [Multiset.sum_add,Multiset.card_add]; omega,?_⟩
    convert z.addZ g using 1
    unfold put
    rw [Multiset.replicate_add]
    ac_rfl
  obtain ⟨s,f,k⟩ := z.addO g
  refine ⟨c+n+t,s,by rw [Multiset.sum_add,Multiset.card_add]; omega,?_⟩
  convert k using 1
  unfold put
  rw [Multiset.replicate_add,Multiset.replicate_add]
  ac_rfl

theorem foldPair {I : Bag} (h : Folded I) (a b e : ℕ) (hab : a ≤ b+1) (ha : a≠0 ∨ b%2=0) :
    Folded (duo a b e+I) := by
  obtain ⟨r,c,eq,g⟩ := switches a b e hab ha
  refine foldAdd h g ?_
  simp [duo]
  omega

def OddHigh (A : Bag) := ∀ x ∈ A, 7 ≤ x ∧ x%2=1
theorem extractOdd {A : Bag} (h : OddHigh A) (nz : A ≠ 0) :
    ∃ a M, A=(2*a+7) ::ₘ M ∧ OddHigh M ∧ ∀ x ∈ M, 2*a+7 ≤ x := by
  induction A using Multiset.induction_on with
  | empty => contradiction
  | @cons x A ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hh : OddHigh A := fun i s => h _ (Multiset.mem_cons_of_mem s)
    have ex : x = 2*((x-7)/2)+7 := by omega
    by_cases z : A=0
    · exact ⟨(x-7)/2,A,congrArg (fun k => k ::ₘ A) ex,hh,by simp [z]⟩
    obtain ⟨a,M,rfl,f,g⟩ := ih hh z
    by_cases q : x ≤ 2*a+7
    · refine ⟨(x-7)/2,_,congrArg (fun k => k ::ₘ _) ex,hh,?_⟩
      intro i p
      rcases Multiset.mem_cons.mp p with rfl|p
      · omega
      · have := g i p; omega
    refine ⟨a,x ::ₘ M,Multiset.cons_swap ..,?_,?_⟩
    · intro i p
      rcases Multiset.mem_cons.mp p with rfl|p
      · exact hx
      · exact f _ p
    · intro i p
      rcases Multiset.mem_cons.mp p with rfl|p
      · omega
      · exact g _ p

theorem foldOdd (A : Bag) (h : OddHigh A) (p : A.sum%2=0) : Folded A := by
  by_cases z : A=0
  · subst A
    exact ⟨0,0,by simp,0,0,0,by simp [put],.inl rfl,.inl rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨a,M,rfl,u,v⟩ := extractOdd h z
  obtain ⟨b,N,rfl,f,_⟩ := extractOdd u (by intro q; subst M; simp at p)
  have g := v _ (Multiset.mem_cons_self _ _)
  rw [Multiset.sum_cons,Multiset.sum_cons] at p
  have e := foldPair (foldOdd N f (by omega)) (a+1) b 0 (by omega) (by omega)
  simpa [duo,Nat.mul_add,show 2*a+2+5=2*a+7 by omega,Multiset.singleton_add] using e
termination_by A.card
decreasing_by subst_vars; simp only [Multiset.card_cons]; omega
def Complete (I : Bag) := ∃ l, Stop l ∧ Ready l I

theorem Complete.real {x : ℕ} {I J : Bag} (h : Complete (x ::ₘ I))
    (hx : 0 < x) (hy : ∀ j ∈ J, j = 3)
    (len : 2*(I.card+1) = J.card+1) : P x 3 I J := by
  obtain ⟨l,g,h⟩ := h
  exact h.final g hx hy len

theorem Rem.done {I : Bag} (h : Rem I 0) (nz : I ≠ 0) : Complete I := by
  obtain ⟨M,N,L,rfl,g,z,⟨_,rfl⟩|⟨p,_⟩⟩ := h
  · rw [add_zero]
    rcases g with rfl|g
    · rcases z with rfl|z
      · simp at nz
      rw [zero_add]
      exact ⟨B 0,stopDB,z.1.2⟩
    rcases z with rfl|z
    · rw [add_zero]
      exact ⟨A0,stopCC,g.2⟩
    exact ⟨B 0,stopDB,g.2.join z.1.1⟩
  · contradiction

theorem Rem.doneOne {I K : Bag} (h : Rem I 1) (k : Ready (B 1) K) : Complete (I+K+{2}) := by
  obtain ⟨M,N,L,rfl,g,z,p⟩ := h
  rcases p with ⟨p,_⟩|⟨_,p⟩
  · contradiction
  have r := k.join p.2
  have q : Ready A0 (K+(L+{2})+M) := by
    rcases g with rfl|g
    · rwa [add_zero]
    exact r.join g.1
  rcases z with rfl|z
  · refine ⟨A0,stopCC,?_⟩
    rw [add_zero]
    convert q using 1
    ac_rfl
  refine ⟨B 0,stopDB,?_⟩
  convert q.join z.1.1 using 1
  ac_rfl

def evenPack (A : Bag) (n : ℕ) := put (highBag A) n
theorem even_one (a : ℕ) : Stage A0 A0 ({2*(2*a)+6}+Multiset.replicate a 2) := by
  rw [show 2*(2*a)=4*a by omega]
  exact (beginA (4*a)).more (pay0 a)
theorem even_two (a b : ℕ) :
    Stage A0 A0 ({2*(2*a+1)+6}+{2*(2*b+1)+6}+Multiset.replicate (a+b+1) 2) := by
  have h := (beginA (4*a+2)).more (payA 2 a)
  have j : Step (gate 2) (gate (4*b)) ({4*b+8}+{2}) := second (4*b)
  have g := (h.more j).more (pay0 b)
  rw [show 2*(2*a+1)+6=4*a+2+6 by omega,show 2*(2*b+1)+6=4*b+8 by omega,
    Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_add]
  convert g using 1
  ac_rfl
theorem oddOne {A : Bag} (h : A.sum % 2 = 1) : ∃ i B, A = (2*i+1) ::ₘ B := by
  induction A using Multiset.induction_on with
  | empty => simp at h
  | cons x A ih =>
    rw [Multiset.sum_cons] at h
    by_cases p : x%2 = 0
    · obtain ⟨i,B,rfl⟩ := ih (by omega)
      exact ⟨i,x ::ₘ B,Multiset.cons_swap ..⟩
    · exact ⟨x/2,A,congrArg (fun n => n ::ₘ A) (by omega : x = 2*(x/2)+1)⟩
theorem bundle (A : Bag) (n : ℕ) (t : A.sum = 2*n) : Go (evenPack A n) := by
  by_cases z : A = 0
  · subst A
    simp at t
    subst n
    exact .inl (by simp [evenPack,put,highBag])
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero z
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.sum_cons] at t
  by_cases p : x%2=0
  · have q := bundle B (n-x/2) (by omega)
    have e : evenPack (x ::ₘ B) n =
        ({2*(2*(x/2))+6}+Multiset.replicate (x/2) 2) + evenPack B (n-x/2) := by
      unfold evenPack put highBag
      have r : Multiset.replicate n 2 =
          Multiset.replicate (x/2) 2 + Multiset.replicate (n-x/2) 2 := by
        rw [← Multiset.replicate_add,show x/2+(n-x/2)=n by omega]
      rw [r,Multiset.map_cons,← Multiset.singleton_add,show 2*(x/2)=x by omega]
      ac_rfl
    rw [e]
    exact Go.add (.inr (even_one _)) q
  obtain ⟨b,C,rfl⟩ := oddOne (A:=B) (by omega)
  rw [Multiset.sum_cons] at t
  let m := x/2+b+1
  have q := bundle C (n-m) (by unfold m; omega)
  have e : evenPack (x ::ₘ (2*b+1) ::ₘ C) n =
      ({2*(2*(x/2)+1)+6}+{2*(2*b+1)+6}+Multiset.replicate m 2) + evenPack C (n-m) := by
    unfold evenPack put highBag
    have r : Multiset.replicate n 2 =
        Multiset.replicate m 2 + Multiset.replicate (n-m) 2 := by
      rw [← Multiset.replicate_add,show m+(n-m)=n by unfold m; omega]
    rw [r,Multiset.map_cons,Multiset.map_cons,← Multiset.singleton_add,← Multiset.singleton_add,
      show 2*(x/2)+1=x by omega]
    ac_rfl
  rw [e]
  exact Go.add (.inr (even_two _ _)) q
termination_by A.card
decreasing_by
  all_goals subst_vars
  all_goals (simp only [Multiset.card_cons]; omega)
theorem sumHigh (A : Bag) : (highBag A).sum = 6*A.card+2*A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [highBag]
  | cons a A ih =>
    unfold highBag at *
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Multiset.card_cons]
    omega

theorem oddStart (v : ℕ) :
    Ready (B 1) ({2*(2*v+1)+6}+Multiset.replicate v 2) := by
  have h := localStart 1 v 0
  simp only [item,Multiset.replicate_zero,add_zero] at h
  rw [add_comm 1] at h
  exact h

theorem joined {I : Bag} (A : Bag) (c : ℕ) (fold : Folded I)
    (nz : highBag A+I+Multiset.replicate c 2 ≠ 0)
    (eq : 2*A.sum+I.sum=6*I.card+4*c) : Complete (highBag A+I+Multiset.replicate c 2) := by
  obtain ⟨n,r,t,h⟩ := fold
  have := h.small
  by_cases hr : r=0
  · subst r
    have g := bundle A (c-n) (by omega)
    have z := h.addGo g
    have e : highBag A+I+Multiset.replicate c 2 = evenPack A (c-n)+put I n := by
      unfold evenPack put
      rw [show Multiset.replicate c 2=Multiset.replicate (c-n) 2+Multiset.replicate n 2 by
        rw [← Multiset.replicate_add,show c-n+n=c by omega]]
      ac_rfl
    rw [e] at nz ⊢
    exact z.done nz
  have er : r=1 := by omega
  subst r
  obtain ⟨v,D,rfl⟩ := oddOne (A:=A) (by omega)
  rw [Multiset.sum_cons] at eq
  let m := c-n-v-1
  have g := bundle D m (by unfold m; omega)
  have k := (h.addGo g).doneOne (oddStart v)
  have e : Multiset.replicate c 2 = Multiset.replicate m 2+Multiset.replicate n 2+
      Multiset.replicate v 2+{2} := by
    rw [← Multiset.replicate_add,← Multiset.replicate_add,add_comm _ ({2} : Bag),
      Multiset.singleton_add,← Multiset.replicate_succ,show m+n+v+1=c by unfold m; omega]
  unfold evenPack put highBag at k
  rw [highBag,Multiset.map_cons,← Multiset.singleton_add,e]
  convert k using 1
  ac_rfl
set_option maxHeartbeats 1200000 in
theorem rare0I : Stage A0 (B 0) (duo 0 1 1 + {8} + {2}) := by
  have h := frozen_sound (l:=gate 1) (m:=(B 0).rotate 2)
    (p₀:=all8) (p₁:=all8) (I:=[9, 4, 8, 2]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (Q:=[])
    (replacement [35, 36, 32, 42] [108, 109, 126, 127]) [3360, 3200, 3074, 3328, 3074, 2, 0, 3072, 3136, 1, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  have h := Path.turn h (List.rotate_perm _ _)
  have g : Step (gate 1) (B 0) ({9}+{4}+{8}+{2}) := h
  have v := (beginA 1).more g
  unfold duo
  convert v using 1
  simp only [show Multiset.replicate 1 4=({4}:Bag) from rfl,Nat.reduceAdd,Nat.reduceMul]
  simp only [add_comm,add_left_comm]
set_option maxHeartbeats 1200000 in
theorem rare1I : Stage A0 (B 0) (duo 0 1 2 + {8} + {2}) := by
  have h := frozen_sound (l:=gate 2) (m:=(B 0).rotate 2)
    (p₀:=all8) (p₁:=all8) (I:=[4, 9, 9, 4, 2]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (Q:=[])
    (replacement [33, 43, 34, 45] [129, 130, 135, 136]) [3200, 3360, 3360, 3074, 3074, 2, 3202, 3074, 3, 3136, 1, 3074, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  have h := Path.turn h (List.rotate_perm _ _)
  have g : Step (gate 2) (B 0) ({4}+{9}+{9}+{4}+{2}) := h
  have v := (beginA 2).more g
  unfold duo
  convert v using 1
  simp only [show Multiset.replicate 2 4=({4}+{4}:Bag) from rfl,Nat.reduceAdd,Nat.reduceMul]
  simp only [add_assoc,add_comm,add_left_comm]
set_option maxHeartbeats 1200000 in
theorem rare0HH : Stage A0 (B 0) (duo 0 1 1 + {7}+{7} + {2}) := by
  have h := frozen_sound (l:=gate 1) (m:=(B 0).rotate 2)
    (p₀:=all8) (p₁:=all8) (I:=[4, 7, 9, 7, 2]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (Q:=[])
    (replacement [41, 44, 38, 45] [132, 133, 135, 136]) [3200, 3296, 3074, 2, 3, 3072, 3360, 2, 3072, 3296, 3136, 1, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  have h := Path.turn h (List.rotate_perm _ _)
  have g : Step (gate 1) (B 0) ({4}+{7}+{9}+{7}+{2}) := h
  have v := (beginA 1).more g
  unfold duo
  convert v using 1
  simp only [show Multiset.replicate 1 4=({4}:Bag) from rfl,Nat.reduceAdd,Nat.reduceMul]
  simp only [add_assoc,add_comm,add_left_comm]
set_option maxHeartbeats 1200000 in
theorem rare1HH : Stage A0 (B 0) (duo 0 1 2 + {7}+{7} + {2}) := by
  have h := frozen_sound (l:=gate 1) (m:=(B 0).rotate 2)
    (p₀:=all8) (p₁:=all8) (I:=[4, 7, 9, 9, 2, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (Q:=[])
    (replacement [41, 45, 45, 48] [135, 136, 144, 145]) [3200, 3296, 3074, 2, 3, 3072, 3360, 2, 3072, 3360, 3136, 1, 3072, 3200, 3074, 1, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  have h := Path.turn h (List.rotate_perm _ _)
  have g : Step (gate 1) (B 0) ({4}+{7}+{9}+{9}+{2}+{4}) := h
  have v := (beginA 1).more g
  unfold duo
  convert v using 1
  simp only [show Multiset.replicate 2 4=({4}+{4}:Bag) from rfl,Nat.reduceAdd,Nat.reduceMul]
  simp only [add_assoc,add_comm,add_left_comm]
theorem oddFloor {N : Bag} (h : OddHigh N) : 7*N.card ≤ N.sum := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons x N ih =>
    have := h _ (Multiset.mem_cons_self _ _)
    have := ih (fun i hi => h _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

theorem twoOdd {N : Bag} (h : OddHigh N) (k : N.sum=6*N.card+2) :
    N={7}+{7} := by
  have bound := oddFloor h
  obtain ⟨a,M,rfl,hm,_⟩ := extractOdd h (by rintro rfl; simp at k)
  rw [Multiset.card_cons,Multiset.sum_cons] at k bound
  obtain ⟨b,L,rfl,hl,_⟩ := extractOdd hm (by rintro rfl; simp at k)
  rw [Multiset.card_cons,Multiset.sum_cons] at k bound
  have z := Multiset.card_eq_zero.mp (by omega : L.card = 0)
  subst L
  simp only [Multiset.card_zero,Multiset.sum_zero] at k
  rw [show a=0 by omega,show b=0 by omega]
  rfl

theorem sumOne {A : Bag} (h : A.sum=1) : ∃ D, A=1 ::ₘ D ∧ D.sum=0 := by
  obtain ⟨i,D,rfl⟩ := oddOne (A:=A) (by omega)
  rw [Multiset.sum_cons] at h
  exact ⟨D,by rw [show i=0 by omega],by omega⟩

theorem joinRare {M D : Bag} (g : Stage A0 (B 0) M) (d : D.sum=0) :
    Complete (highBag D + M) := by
  have h := bundle D 0 d
  simp only [evenPack,put,Multiset.replicate_zero,add_zero] at h
  refine ⟨B 0,stopDB,?_⟩
  rcases h with h|h
  · rw [h,zero_add]
    exact g.2
  exact h.2.join g.1

theorem smallCase {a b : ℕ} {A N : Bag} (h : OddHigh N) (ab : a≤b)
    (bo : b%2≠0) (eq : 2*A.sum + 2*b + N.sum = 6*N.card+4) :
    Complete (highBag A + (duo 0 b (a+1)+N) + Multiset.replicate 1 2) := by
  have g := oddFloor h
  have b1 : b=1 := by omega
  subst b
  by_cases z : A.sum=0
  · have n : N={7}+{7} := twoOdd h (by omega)
    have j : Stage A0 (B 0) (duo 0 1 (a+1)+{7}+{7}+{2}) := by
      rcases (by omega : a=0 ∨ a=1) with rfl|rfl
      · exact rare0HH
      · exact rare1HH
    rw [n,show Multiset.replicate 1 2=({2}:Bag) from rfl]
    convert joinRare j z using 1
    ac_rfl
  have n : N=0 := Multiset.card_eq_zero.mp (by omega)
  have j : Stage A0 (B 0) (duo 0 1 (a+1)+{8}+{2}) := by
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl
    · exact rare0I
    · exact rare1I
  obtain ⟨D,rfl,d⟩ := sumOne (A:=A) (by omega)
  rw [n,add_zero,show Multiset.replicate 1 2=({2}:Bag) from rfl,
    show highBag (1 ::ₘ D) = {8}+highBag D by rw [highBag,highBag,Multiset.map_cons,Multiset.singleton_add]]
  convert joinRare j d using 1
  ac_rfl
def shape (A O : Bag) (e c : ℕ) : Bag :=
  highBag A + O + Multiset.replicate e 4 + Multiset.replicate c 2

theorem sortShape (M : Bag) (h : ∀ x ∈ M, x=2 ∨ x=4 ∨ 6 ≤ x) :
    ∃ A O e c, M=shape A O e c ∧ OddHigh O ∧ c=M.count 2 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [shape,highBag,OddHigh]⟩
  | @cons x M ih =>
    obtain ⟨A,O,e,c,m,o,t⟩ := ih (fun i hi => h _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.count_cons]
    rcases h x (Multiset.mem_cons_self _ _) with rfl|rfl|p
    · refine ⟨A,O,e,c+1,?_,o,by simp [t]⟩
      rw [m,shape,shape,Multiset.replicate_succ,Multiset.add_cons]
    · refine ⟨A,O,e+1,c,?_,o,by simp [t]⟩
      rw [m,shape,shape,Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add]
    rw [if_neg (by omega : 2≠x),add_zero]
    by_cases q : x%2=0
    · refine ⟨(x/2-3) ::ₘ A,O,e,c,?_,o,t⟩
      rw [m,shape,shape,highBag,highBag,Multiset.map_cons,Multiset.cons_add,Multiset.cons_add,
        Multiset.cons_add,show 2*(x/2-3)+6=x by omega]
    · refine ⟨A,x ::ₘ O,e,c,?_,?_,t⟩
      · rw [m,shape,shape,Multiset.add_cons,Multiset.cons_add,Multiset.cons_add]
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl|hi
        · omega
        · exact o _ hi

theorem shapeEq {A O : Bag} {e c : ℕ} (h : (shape A O e c).sum=6*(shape A O e c).card) :
    2*A.sum+O.sum=6*O.card+2*e+4*c := by
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,sumHigh,
    Multiset.card_add,Multiset.card_replicate] at h
  have ha : (highBag A).card=A.card := by simp [highBag]
  omega

theorem shapes {A N : Bag} {e c a b : ℕ} (le : e ≤ a+1) :
    shape A ((2*a+7) ::ₘ (2*b+7) ::ₘ N) e c =
      highBag A + (duo (a+1-e) b e + N) + Multiset.replicate c 2 := by
  unfold shape duo
  rw [show 2*(a+1-e+e)+5=2*a+7 by omega,← Multiset.singleton_add,← Multiset.singleton_add]
  ac_rfl

theorem normal {A N : Bag} {e c a b : ℕ} (le : e ≤ a+1) (h : OddHigh N)
    (ab : a≤b) (q : 2*A.sum+(2*a+7+(2*b+7+N.sum))=6*(N.card+1+1)+2*e+4*c)
    (ex : a+1≠e ∨ b%2=0 ∨ c=1) :
    Complete (shape A ((2*a+7) ::ₘ (2*b+7) ::ₘ N) e c) := by
  rw [shapes le]
  by_cases g : a+1-e≠0 ∨ b%2=0
  · have f := foldPair (foldOdd N h (by omega)) (a+1-e) b e (by omega) g
    apply joined A c f
    · simp [duo]
    · simp only [duo,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_replicate,
        smul_eq_mul,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate]
      omega
  have ee : e=a+1 := by omega
  have cc : c=1 := by omega
  rw [ee,cc,Nat.sub_self]
  exact smallCase h ab (by omega) (by omega)
end Tape.Triangle
end Flux

namespace C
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


variable {V F : Type}
/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J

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

def Fits (x : ℕ) (I : Multiset ℕ) (a s : ℕ) (A : Multiset ℕ) : Prop :=
  A ≤ I ∧ if s = 0 then a + 2 ≤ x else x = s ∧ ∃ k ∈ I - A, a + 2 ≤ k

theorem peel {x a s k : ℕ} {I A : Multiset ℕ}
    (h : Fits x I a s A) (hi : ∀ i ∈ I, k ≤ i) :
    ∃ u : ℕ, ∃ K : Multiset ℕ, 2 ≤ u ∧ (∀ i ∈ K, k ≤ i) ∧
      (if s = 0 then u + a else s) = x ∧
      (if s = 0 then A + K else A + ((u + a) ::ₘ K)) = I ∧
      I.card = A.card + K.card + (if s = 0 then 0 else 1) ∧
      x + I.sum = u + K.sum + a + s + A.sum := by
  obtain ⟨ha,h⟩ := h
  have e : A + (I - A) = I := add_tsub_cancel_of_le ha
  have hu : ∀ i ∈ I - A, k ≤ i := fun i h => hi i (Multiset.mem_of_le tsub_le_self h)
  split at h
  · rename_i hz
    subst s
    refine ⟨x-a,I-A,by omega,hu,by simp; omega,by simpa using e,?_,?_⟩
    · simpa using (congrArg Multiset.card e).symm
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add] at j
      omega
  · rename_i hs
    obtain ⟨rfl,z,hz,h⟩ := h
    obtain ⟨K,eq⟩ := Multiset.exists_cons_of_mem hz
    rw [eq] at hu e
    refine ⟨z-a,K,by omega,fun i h => hu i (Multiset.mem_cons_of_mem h),by simp [hs],?_,?_,?_⟩
    · rw [if_neg hs,show z-a+a=z by omega,e]
    · have j := congrArg Multiset.card e
      rw [Multiset.card_add, Multiset.card_cons] at j
      rw [if_neg hs]
      omega
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add, Multiset.sum_cons] at j
      omega

set_option maxHeartbeats 800000 in
theorem insertSphere {a b s t x y k : ℕ} {I J A B : Multiset ℕ}
    (ih : IH k (I.card + J.card))
    (hi : ∀ i ∈ I, k ≤ i) (hj : ∀ j ∈ J, k ≤ j)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (h : T a b s t A B) (u : Fits x I a s A) (v : Fits y J b t B)
    (bal : let m := A.card + B.card + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1)
           0 < m ∧ a + s + A.sum = 2*m ∧ b + t + B.sum = 2*m) : P x y I J := by
  obtain ⟨c,K,hc,hK,cx,cI,ca,cs⟩ := peel u hi
  obtain ⟨d,L,hd,hL,dy,dJ,da,ds⟩ := peel v hj
  dsimp only at bal
  have p := ih c d K L (by omega) hc hd hK hL (by omega) (by omega)
  have w := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) h p
  rwa [cx,dy,cI,dJ] at w

set_option maxHeartbeats 1600000 in
theorem mono : T 5 1 0 0 (3 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)
    _ _ _ _ _ _ 2 3 [2230,2001,2002,2112,112]
    [23,20,21,22,0,1,2,11,12] [23,20,21,22,1,0,2,11,12] [23,20,21,22,0,1,2,11,12]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem remark {x y z : ℕ} {I J K : Multiset ℕ} (p : P z y K J)
    (e : z ::ₘ K = x ::ₘ I) (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  obtain ⟨V,F,_,_,_,_,L,C,_,_,ed,et,_,_,_,w,o⟩ := p
  let d := fun u => (L.map fun r => wt r.1 u).sum
  let t := fun v => (L.map fun r => wt r.2 v).sum
  have ed' : univ.val.map d = x ::ₘ I := ed.trans e
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (ed'.symm ▸ Multiset.mem_cons_self x I :
    x ∈ univ.val.map d)
  have ex : ∃ q ∈ L, ∃ b, q.1 b = i := by
    by_contra a
    have ze : d i = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact show wt q.1 i = 0 by
        simp [wt,show q.1 false ≠ i from fun c => a ⟨q,hq,false,c⟩,
          show q.1 true ≠ i from fun c => a ⟨q,hq,true,c⟩]
    omega
  obtain ⟨q,hq,b,hb⟩ := ex
  let j := q.2 false
  have ej : t j = y := by
    have hj : t j ∈ univ.val.map t := Multiset.mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [show univ.val.map t = y ::ₘ J from et] at hj
    exact (Multiset.mem_cons.mp hj).elim id (hy _)
  exact ⟨V,F,_,_,_,_,L,C,i,j,ed',et,rfl,ej,hb ▸ w.2.1 q hq b false,w,o⟩
theorem high {M : Multiset ℕ} (h : 6*M.card < M.sum) : ∃ a ∈ M, 7 ≤ a := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | @cons x M ih =>
    by_cases hx : 7 ≤ x
    · exact ⟨x, Multiset.mem_cons_self _ _,hx⟩
    rw [Multiset.sum_cons,Multiset.card_cons] at h
    obtain ⟨i,hi,p⟩ := ih (by omega)
    exact ⟨i,Multiset.mem_cons_of_mem hi,p⟩

theorem cd {x : ℕ} {I J : Multiset ℕ}
    (ih : IH 1 (I.card + J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (ht : 2 ∈ x ::ₘ I) (hd : 3 ∈ x ::ₘ I)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = x + I.sum) : P x 3 I J := by
  have ej := Multiset.eq_replicate_of_mem hj
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [ej]
    simp
  obtain ⟨L,e⟩ := Multiset.exists_cons_of_mem hd
  rw [e,Multiset.mem_cons] at ht
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem (ht.resolve_left (by decide))
  have c := congrArg Multiset.card e
  have s := congrArg Multiset.sum e
  simp only [Multiset.card_cons,Multiset.sum_cons] at c s
  obtain ⟨a,ha,hg⟩ := high (M:=M) (by omega)
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons] at s
  rw [Multiset.card_cons] at c
  have e' : a ::ₘ 3 ::ₘ 2 ::ₘ N = x ::ₘ I := by
    rw [e,Multiset.cons_swap a,Multiset.cons_swap a]
  have pos : ∀ i ∈ (3 ::ₘ 2 ::ₘ N), 1 ≤ i := by
    intro i h
    have j : i ∈ a ::ₘ 3 ::ₘ 2 ::ₘ N := Multiset.mem_cons_of_mem h
    rw [e',Multiset.mem_cons] at j
    rcases j with rfl|j
    · omega
    · exact le_trans (by decide) (hi _ j)
  refine remark (insertSphere (k:=1) ?_ pos (fun j h => by rw [hj _ h]; decide)
    ?_ ?_ mono ?_ ?_ (by decide)) e' (by omega) hj
  · simpa only [Multiset.card_cons,show I.card=N.card+2 by omega] using ih
  · simp only [Multiset.card_cons,Multiset.sum_cons]; omega
  · simp only [Multiset.sum_cons]; omega
  · refine ⟨?_,by simpa using hg⟩
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
  · refine ⟨?_,by simp⟩
    change Multiset.replicate 3 3 ≤ J
    conv_rhs => rw [ej]
    exact (Multiset.replicate_le_replicate _).mpr (by omega)
set_option maxHeartbeats 3600000 in
theorem tileCCF : T 7 1 0 0 (5 ::ₘ 2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)
    _ _ _ _ _ _ 3 5 [3350, 3001, 3112, 1012, 3023, 3234, 2034, 304]
    [35, 23, 24, 33, 3, 34, 4, 30, 0, 32, 2, 11, 31, 12, 1] [35, 32, 33, 31, 30, 34, 11, 12, 23, 24, 2, 3, 4, 0, 1] [35, 33, 23, 3, 30, 0, 32, 2, 12, 34, 4, 24, 11, 31, 1]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
set_option maxHeartbeats 3600000 in
theorem tileCEF : T 5 1 0 0 (5 ::ₘ 4 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)
    _ _ _ _ _ _ 3 5 [3350, 3001, 1012, 1223, 2023, 1034, 304, 3114]
    [35, 22, 23, 13, 3, 14, 4, 30, 0, 34, 31, 2, 11, 12, 1] [22, 23, 35, 30, 31, 34, 13, 14, 11, 12, 2, 3, 4, 0, 1] [35, 13, 23, 3, 30, 0, 14, 34, 4, 22, 2, 12, 11, 31, 1]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
theorem useMono {x z a m : ℕ} {I J K A : Multiset ℕ}
    (ih : IH 1 (I.card + J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = x + I.sum)
    (t : T a 1 0 0 A (Multiset.replicate m 3))
    (eq : x ::ₘ I = z ::ₘ K) (hz : a+2 ≤ z) (hA : A ≤ K)
    (bal : a + A.sum = 2*(A.card+m) ∧ 1+3*m = 2*(A.card+m)) : P x 3 I J := by
  have ej := Multiset.eq_replicate_of_mem hj
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [ej]
    simp
  have c := congrArg Multiset.card eq
  have s := congrArg Multiset.sum eq
  rw [Multiset.card_cons,Multiset.card_cons] at c
  rw [Multiset.sum_cons,Multiset.sum_cons] at s
  have pos : ∀ i ∈ K, 1 ≤ i := by
    intro i h
    have j : i ∈ z ::ₘ K := Multiset.mem_cons_of_mem h
    rw [← eq,Multiset.mem_cons] at j
    rcases j with rfl|j
    · omega
    · exact le_trans (by decide) (hi _ j)
  have len := Multiset.card_le_card hA
  have jy : Fits 3 J 1 0 (Multiset.replicate m 3) := by
    refine ⟨?_,by simp⟩
    conv_rhs => rw [ej]
    exact (Multiset.replicate_le_replicate _).mpr (by omega)
  rw [show I.card=K.card by omega] at ih
  refine remark (insertSphere ih pos (fun j h => by rw [hj _ h]; decide)
    (by omega) (by omega) t ⟨hA,by simpa using hz⟩ jy ?_) eq.symm (by omega) hj
  simp
  omega

theorem cef {x : ℕ} {I J : Multiset ℕ}
    (ih : IH 1 (I.card + J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (ht : 2 ∈ x ::ₘ I) (he : 4 ∈ x ::ₘ I) (hf : 5 ∈ x ::ₘ I)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = x + I.sum) : P x 3 I J := by
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hj]
    simp
  obtain ⟨L,e⟩ := Multiset.exists_cons_of_mem hf
  rw [e,Multiset.mem_cons] at he
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem (he.resolve_left (by decide))
  simp only [e,Multiset.mem_cons] at ht
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem
    ((ht.resolve_left (by decide)).resolve_left (by decide))
  have c := congrArg Multiset.card e
  have s := congrArg Multiset.sum e
  simp only [Multiset.card_cons,Multiset.sum_cons] at c s
  obtain ⟨a,ha,hg⟩ := high (M:=N) (by omega)
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ha
  have e' : x ::ₘ I = a ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ K := by
    rw [e,Multiset.cons_swap a,Multiset.cons_swap a,Multiset.cons_swap a]
  refine useMono (m:=5) ih hx hi hj sx sy tileCEF e' hg ?_ (by decide)
  exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _
    (Multiset.cons_le_cons _ (Multiset.zero_le _)))
end C
namespace Flux.Tape.Triangle
open Finset
theorem place {x : ℕ} {I J A N : Bag} {a b e c : ℕ}
    (ih : C.IH 1 (I.card+J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : 3+J.sum=x+I.sum)
    (eq : x ::ₘ I=shape A ((2*a+7) ::ₘ (2*b+7) ::ₘ N) e c)
    (u t : ℕ) (eu : 2*u+2*t+5=2*a+7) (mt : t≤b) (em : u+1≤e) (cm : t+1≤c) :
    P x 3 I J := by
  let K := (2*a+7) ::ₘ (highBag A+N+Multiset.replicate e 4+Multiset.replicate c 2)
  have eq' : x ::ₘ I=(2*b+7) ::ₘ K := by
    unfold K
    rw [eq,shape,Multiset.cons_swap (2*a+7)]
    simp only [Multiset.add_cons,Multiset.cons_add]
  have t' : C.T (2*t+5) 1 0 0 (CX u t) (Multiset.replicate (2*t+2*u+5) 3) := by
    have g : C.T (2*t+5) 1 0 0 (CX u t) (DY u t) := planar u t
    exact g
  refine C.useMono ih hx hi hj sx sy t' eq' (by omega) ?_ ?_
  · unfold CX K
    rw [eu]
    apply Multiset.cons_le_cons
    have e4 := (Multiset.replicate_le_replicate 4).mpr em
    have c2 := (Multiset.replicate_le_replicate 2).mpr cm
    have hh : diskX u t=Multiset.replicate (u+1) 4+Multiset.replicate (t+1) 2 := by
      rw [diskX,Multiset.replicate_succ,Multiset.replicate_succ,← Multiset.singleton_add,
        ← Multiset.singleton_add]
      ac_rfl
    rw [hh,add_assoc (highBag A+N)]
    exact (add_le_add e4 c2).trans (le_add_self)
  · simp [CX,diskX]
    omega

set_option maxHeartbeats 800000 in
theorem ce {x : ℕ} {I J : Bag}
    (ih : C.IH 1 (I.card+J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (ht : 2 ∈ x ::ₘ I) (hd : 3 ∉ x ::ₘ I) (hf : 5 ∉ x ::ₘ I)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : 3+J.sum=x+I.sum) : P x 3 I J := by
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hj]
    simp
  have g : ∀ i ∈ x ::ₘ I, i=2 ∨ i=4 ∨ 6≤ i := by
    intro i h
    have h3 : i≠3 := by rintro rfl; contradiction
    have h5 : i≠5 := by rintro rfl; contradiction
    rcases Multiset.mem_cons.mp h with rfl|h
    · omega
    · have := hi _ h; omega
  obtain ⟨A,O,e,c,eq,odd,cc⟩ := sortShape _ g
  have cp : 0<c := cc.symm ▸ Multiset.count_pos.mpr ht
  have q := shapeEq (A:=A) (O:=O) (e:=e) (c:=c) (by
    rw [← eq,Multiset.card_cons,Multiset.sum_cons]; omega)
  by_cases z : O=0
  · subst O
    refine allEven ?_ hj sx sy
    rw [eq]
    unfold shape highBag
    intro i h
    simp only [Multiset.mem_add,Multiset.mem_replicate,Multiset.notMem_zero,
      Multiset.mem_map] at h
    rcases h with ((⟨k,_,rfl⟩|h)|⟨_,rfl⟩)|⟨_,rfl⟩ <;> first | contradiction | omega
  obtain ⟨a,M,rfl,f,l⟩ := extractOdd odd z
  rw [Multiset.sum_cons,Multiset.card_cons] at q
  obtain ⟨b,N,rfl,h,_⟩ := extractOdd f (by intro zm; rw [zm] at q; simp at q; omega)
  rw [Multiset.sum_cons,Multiset.card_cons] at q
  have ab : a ≤ b := by have := l _ (Multiset.mem_cons_self _ _); omega
  by_cases se : a+2 ≤ e
  · exact place ih hx hi hj sx sy eq (a+1) 0 (by omega) (by omega) se cp
  by_cases ex : a+1≠e ∨ b%2=0 ∨ c=1
  · have k := normal (by omega : e≤a+1) h ab q ex
    rw [← eq] at k
    exact k.real (by omega) hj (by omega)
  exact place ih hx hi hj sx sy eq a 1 (by omega) (by omega) (by omega) (by omega)
namespace Five
def six (a b c : ℕ) : List Slot :=
  [⟨false,0,a,(5,5),(1,0)⟩,⟨true,1,2,(0,0),(2,1)⟩,⟨false,2,b,(1,1),(3,2)⟩,
   ⟨true,3,2,(2,2),(4,3)⟩,⟨false,4,c,(3,3),(5,4)⟩,⟨true,5,2,(4,4),(0,5)⟩]
def cut6 (s : Bool) (n : ℕ) := if s then six (n+3) 2 1 else six (n+3) 1 2
def keep (s : Bool) : Mask := if s then [0,1,2,3,5] else [0,1,3,4,5]

set_option maxHeartbeats 800000 in
theorem reflectSix : Span.Closing (cut6 false 0) (cut6 true 0) := by
  intro V F z h
  let w : Env V F := ⟨fun i => z.v ((6-i)%6),fun i => z.f (6-i),fun i => z.tag (5-i)⟩
  have p01 : z.tag 0 ≠ z.tag 1 := fun e => (by decide : (0:ℕ) ≠ 1) (h 0 (by decide) 1 (by decide) e)
  have p03 : z.tag 0 ≠ z.tag 3 := fun e => (by decide : (0:ℕ) ≠ 3) (h 0 (by decide) 3 (by decide) e)
  have p05 : z.tag 0 ≠ z.tag 5 := fun e => (by decide : (0:ℕ) ≠ 5) (h 0 (by decide) 5 (by decide) e)
  have p21 : z.tag 2 ≠ z.tag 1 := fun e => (by decide : (2:ℕ) ≠ 1) (h 2 (by decide) 1 (by decide) e)
  have p23 : z.tag 2 ≠ z.tag 3 := fun e => (by decide : (2:ℕ) ≠ 3) (h 2 (by decide) 3 (by decide) e)
  have p25 : z.tag 2 ≠ z.tag 5 := fun e => (by decide : (2:ℕ) ≠ 5) (h 2 (by decide) 5 (by decide) e)
  have p41 : z.tag 4 ≠ z.tag 1 := fun e => (by decide : (4:ℕ) ≠ 1) (h 4 (by decide) 1 (by decide) e)
  have p43 : z.tag 4 ≠ z.tag 3 := fun e => (by decide : (4:ℕ) ≠ 3) (h 4 (by decide) 3 (by decide) e)
  have p45 : z.tag 4 ≠ z.tag 5 := fun e => (by decide : (4:ℕ) ≠ 5) (h 4 (by decide) 5 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp only [cut6,six,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,
      zero_add,add_zero,Nat.reduceSub,Nat.reduceMod,Multiset.map_add,Multiset.map_singleton,
      Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [cut6,six,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub,Nat.reduceMod]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p01,p03,p05,p21,p23,p25,p41,p43,p45]
    · simp [Separate,side,Ne.symm p01,Ne.symm p03,Ne.symm p05,Ne.symm p21,Ne.symm p23,
        Ne.symm p25,Ne.symm p41,Ne.symm p43,Ne.symm p45]
    · intro k hx hy
      simp [Agree] at hx hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x m
      rcases m with rfl|rfl|rfl <;> constructor <;> dsimp only <;> grind
theorem load6 (s : Bool) (n : ℕ) :
    Open3 (cut6 s 0) (cut6 s n) (keep s) {n+6} := by
  cases s
  · have h := flex (l:=cut6 false 0) (m:=cut6 false n) (a:=keep false) (b:=all8)
      (I:=[n+6]) (J:=[3, 3]) (false,32) n (cut6 false 0) [3264, 2, 3072]
      (replacement [32, 34, 4, 5, 0, 32] [102, 103, 4, 5, 96, 97])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact h
  · have h := flex (l:=cut6 true 0) (m:=(cut6 true n).rotate 4) (a:=keep true) (b:=all8)
      (I:=[n+6]) (J:=[3, 3]) (false,32) n (cut6 true 0) [3269, 5, 3076]
      (replacement [32, 32, 0, 1, 2, 34] [97, 98, 0, 1, 102, 103])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact Path.turn h (List.rotate_perm _ _)
theorem pay (s : Bool) (n : ℕ) :
    Step (cut6 s (n+1)) (cut6 (!s) n) {5} := by
  cases s
  · have h := flex (l:=cut6 false (n+1)) (m:=(cut6 true n).rotate 2) (a:=all8) (b:=all8)
      (I:=[5]) (J:=[3, 3]) (false,0) n (cut6 false 1) [3232, 2, 3072]
      (replacement [0, 32, 32, 34, 4, 5] [96, 97, 102, 103, 4, 5])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact Path.turn h (List.rotate_perm _ _)
  · have h := flex (l:=cut6 true (n+1)) (m:=(cut6 false n).rotate 2) (a:=all8) (b:=all8)
      (I:=[5]) (J:=[3, 3]) (false,0) n (cut6 true 1) [3237, 5, 3076]
      (replacement [0, 1, 2, 34, 32, 32] [0, 1, 102, 103, 97, 98])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact Path.turn h (List.rotate_perm _ _)
theorem initial (s : Bool) : Path (gate 2) (cut6 s 0) [] (keep s) ({5}+{5})
    (Multiset.replicate 4 3) ∅ := by
  cases s
  · have h := flex (l:=gate 2) (m:=cut6 false 0) (a:=[]) (b:=keep false)
      (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) 0 (gate 2) [3232, 3074, 3232, 3074]
      (replacement [34, 35, 0, 32, 32, 34] [105, 106, 96, 97, 102, 103])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact h
  · have h := flex (l:=gate 2) (m:=(cut6 true 0).rotate 2) (a:=[]) (b:=keep true)
      (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) 0 (gate 2) [3232, 3232, 3074, 3074]
      (replacement [33, 34, 32, 35, 0, 33] [102, 103, 105, 106, 99, 100])
      rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
    exact Path.turn h (List.rotate_perm _ _)
theorem exitC : Step (cut6 false 6) (gate 2) {2} :=
  flex (l:=cut6 false 6) (m:=gate 2) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[3,3]) (false,0) 0 (cut6 false 6) [3140,1,3,1,3072]
    (replacement [0,36] [108,109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
def pack (A : Bag) := A.map (fun x => x+6)+Multiset.replicate A.sum 5
def setFive (A : Bag) (c f : ℕ) :=
  A.map (fun x => x+6)+Multiset.replicate c 2+Multiset.replicate f 5

theorem pack_cons (x : ℕ) (A : Bag) :
    pack (x ::ₘ A) = ({x+6}+Multiset.replicate x 5)+pack A := by
  rw [pack,pack,Multiset.sum_cons,Multiset.map_cons,← Multiset.singleton_add,Multiset.replicate_add]
  ac_rfl

theorem spend (s : Bool) (b n : ℕ) : ∃ t, Open3 (cut6 t 0) (cut6 s b) (keep t)
    ({b+n+6}+Multiset.replicate n 5) := by
  induction n generalizing s b with
  | zero =>
    rw [Multiset.replicate_zero,add_zero]
    exact ⟨s,load6 s b⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih (!s) (b+1)
    have f := h.join (pay (!s) b)
    rw [Bool.not_not,show b+1+n=b+(n+1) by omega] at f
    refine ⟨t,?_⟩
    rw [Multiset.replicate_succ,← Multiset.singleton_add]
    convert f using 1
    ac_rfl

theorem follow {s : Bool} {m : List Slot} {I : Bag} (h : Open3 (cut6 s 0) m (keep s) I) :
    Step (cut6 s 0) m I :=
  Path.restrict h (by cases s <;> decide) (fun _ h => h)

theorem feed (A : Bag) {m : List Slot} {I : Bag} {s : Bool}
    (h : Open3 (cut6 s 0) m (keep s) I) :
    ∃ t, Open3 (cut6 t 0) m (keep t) (pack A+I) := by
  induction A using Multiset.induction_on with
  | empty => simpa [pack] using (show ∃ t, Open3 (cut6 t 0) m (keep t) I from ⟨s,h⟩)
  | cons x A ih =>
    obtain ⟨u,k⟩ := ih
    obtain ⟨t,g⟩ := spend u 0 x
    rw [zero_add] at g
    rw [pack_cons,add_assoc]
    exact ⟨t,g.join (follow k)⟩

theorem through (A : Bag) (s : Bool) : ∃ t, Step (cut6 t 0) (cut6 s 0) (pack A) := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨s,?_⟩
    simp only [pack,Multiset.map_zero,Multiset.sum_zero,Multiset.replicate_zero,add_zero]
    exact Path.empty _ _
  | cons x A ih =>
    obtain ⟨u,k⟩ := ih
    obtain ⟨t,g⟩ := spend u 0 x
    rw [zero_add] at g
    rw [pack_cons]
    exact ⟨t,(follow g).join k⟩

def EitherWay (I : Bag) := ∀ t, Three (cut6 false 0) (cut6 t 0) I
def Solved (I : Bag) := ∀ x (K J : Bag), x ::ₘ K = I → 0 < x →
    (∀ j ∈ J, j=3) → 2*(K.card+1)=J.card+1 → P x 3 K J

theorem bySeam {l m : List Slot} {I : Bag} (h : Three l m I)
    (cl : Span.Closing l m) (ok : ∀ z ∈ m, Inside all8 z) : Solved I := by
  intro x K J e hx hj len
  unfold Three at h
  rw [← e,Multiset.card_cons,len,Multiset.replicate_succ,← Multiset.eq_replicate_of_mem hj] at h
  exact (h.harden ok).uniform cl hx hj

theorem byCore {D A : Bag} (p : EitherWay D) : Solved (D+pack A) := by
  obtain ⟨t,g⟩ := through A true
  have h := (show Open3 _ _ [] D from p t).join g
  exact bySeam h reflectSix (by decide)

theorem large (v : ℕ) (A : Bag) :
    Solved (setFive ((v+6) ::ₘ A) 1 (A.sum+v+2)) := by
  obtain ⟨s,h⟩ := spend false 6 v
  obtain ⟨t,k⟩ := feed A (h.join exitC)
  have u := initial t
  let I : Bag := {5}+{5}
  let M : Bag := pack A+({6+v+6}+Multiset.replicate v 5+{2})
  have a : Path (gate 2) (cut6 t 0) [] (keep t) I (Multiset.replicate (2*I.card) 3) ∅ := u
  have p : Three (gate 2) (gate 2) (I+M) := by
    rw [Three,Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
    exact a.plus k
  have eq : setFive ((v+6) ::ₘ A) 1 (A.sum+v+2)=I+M := by
    unfold setFive I M pack
    rw [Multiset.map_cons,← Multiset.singleton_add,Multiset.replicate_add,Multiset.replicate_add,
      show Multiset.replicate 1 2=({2}:Bag) from rfl,
      show Multiset.replicate 2 5=({5}+{5}:Bag) from rfl,add_comm 6 v]
    simp only [add_assoc,add_comm,add_left_comm]
  rw [eq]
  exact bySeam p (close2 4 2) (by decide)
theorem script {l m : List Slot} {a : Mask} {M : Bag} (j : ℕ) (I : List ℕ)
    (u : Change) (w : List ℕ)
    (e : M = I) (p : frozen l (m.rotate j) a all8 u I (List.replicate (2*I.length) 3) [] w = true) :
    Open3 l m a M := by
  have k := frozen_sound u w p
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at k
  rw [e,Open3,Multiset.coe_card]
  exact Path.turn k (List.rotate_perm _ _)
set_option maxHeartbeats 2000000 in
theorem coreHL : EitherWay (setFive ([1, 5] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 11, 7, 5, 2]
      (replacement [35, 46, 42, 45, 38, 41] [138, 139, 135, 136, 123, 124]) [3232, 2, 3072, 3424, 2, 3072, 3296, 2, 0, 3072, 3234, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 11, 7, 5, 2]
      (replacement [35, 38, 38, 42, 42, 46] [114, 115, 126, 127, 138, 139]) [3232, 2, 3072, 3424, 2, 3072, 3296, 2, 0, 3072, 3232, 3074, 3136, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreIK : EitherWay (setFive ([2, 4] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 8, 10, 5, 2]
      (replacement [38, 46, 42, 45, 35, 38] [138, 139, 135, 136, 114, 115]) [3232, 2, 3072, 3328, 2, 3072, 3392, 2, 0, 3072, 3232, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 8, 10, 5, 2]
      (replacement [38, 41, 35, 42, 42, 46] [123, 124, 126, 127, 138, 139]) [3232, 2, 3072, 3328, 2, 3072, 3392, 2, 0, 3072, 3234, 3074, 3136, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreIL : EitherWay (setFive ([2, 5] : List ℕ) 1 3) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 11, 8, 5, 2]
      (replacement [43, 49, 45, 48, 38, 43] [147, 148, 144, 145, 129, 130]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3328, 3074, 3232, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 5, 11, 8, 5, 2]
      (replacement [43, 48, 38, 44, 44, 49] [144, 145, 132, 133, 147, 148]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3328, 3232, 3074, 3136, 1, 3072, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreJJ : EitherWay (setFive ([3, 3] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 9, 9, 2, 5]
      (replacement [45, 46, 35, 38, 38, 45] [138, 139, 114, 115, 135, 136]) [3232, 2, 3072, 3360, 2, 3072, 3360, 2, 0, 3072, 3136, 1, 3074, 3232, 3074]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 2 [5, 9, 9, 2, 5]
      (replacement [44, 45, 38, 46, 35, 44] [135, 136, 138, 139, 132, 133]) [3232, 2, 3072, 3360, 2, 3072, 3360, 2, 0, 3072, 3136, 1, 3232, 3074, 3074]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreJK : EitherWay (setFive ([3, 4] : List ℕ) 1 3) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 10, 5, 9, 5, 2]
      (replacement [42, 49, 43, 44, 35, 48] [147, 148, 132, 133, 144, 145]) [3232, 2, 3072, 3392, 2, 3072, 3232, 2, 0, 3072, 3361, 3232, 3074, 3, 3136, 1, 3074, 3074]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 10, 5, 9, 5, 2]
      (replacement [42, 42, 35, 45, 45, 49] [127, 128, 135, 136, 147, 148]) [3232, 2, 3072, 3392, 2, 3072, 3232, 2, 0, 3072, 3361, 3, 3074, 3232, 3074, 3136, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreJL : EitherWay (setFive ([3, 5] : List ℕ) 1 4) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 2 [5, 5, 11, 9, 2, 5, 5]
      (replacement [48, 49, 47, 52, 43, 48] [147, 148, 156, 157, 144, 145]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3360, 3136, 1, 3072, 3232, 3232, 3074, 3074, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 0 [5, 5, 11, 9, 2, 5, 5]
      (replacement [51, 52, 43, 47, 47, 51] [156, 157, 141, 142, 153, 154]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3360, 3136, 1, 3072, 3232, 3074, 1, 3074, 3232, 3074]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreKK : EitherWay (setFive ([4, 4] : List ℕ) 1 4) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 10, 10, 2, 5, 5]
      (replacement [51, 52, 43, 49, 49, 51] [156, 157, 147, 148, 153, 154]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3392, 3136, 1, 3072, 1, 3072, 3232, 3074, 3232, 3074]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 2 [5, 5, 10, 10, 2, 5, 5]
      (replacement [50, 51, 49, 52, 43, 50] [153, 154, 156, 157, 150, 151]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3392, 3136, 1, 3072, 1, 3072, 3232, 3232, 3074, 3074]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreKL : EitherWay (setFive ([4, 5] : List ℕ) 1 5) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 10, 5, 11, 2, 5, 5]
      (replacement [54, 55, 44, 52, 52, 54] [165, 166, 156, 157, 162, 163]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3232, 3424, 3074, 3136, 1, 3072, 4, 0, 3072, 3232, 3074, 3232, 3074]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 2 [5, 5, 10, 5, 11, 2, 5, 5]
      (replacement [53, 54, 52, 55, 44, 53] [162, 163, 165, 166, 159, 160]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3232, 3424, 3074, 3136, 1, 3072, 4, 0, 3072, 3232, 3232, 3074, 3074]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreLL : EitherWay (setFive ([5, 5] : List ℕ) 1 6) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 4 [5, 5, 11, 11, 5, 2, 5, 5, 5]
      (replacement [43, 49, 49, 55, 55, 58] [147, 148, 165, 166, 174, 175]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3424, 3232, 3074, 3136, 1, 3072, 3232, 3074, 161, 3072, 1, 3074, 3232, 3074, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 2 [5, 5, 11, 11, 5, 2, 5, 5, 5]
      (replacement [43, 55, 55, 58, 51, 52] [165, 166, 174, 175, 156, 157]) [3232, 2, 3072, 3232, 2, 3072, 3424, 2, 0, 0, 3072, 3424, 3074, 3232, 3136, 1, 3072, 3232, 3074, 161, 3072, 2, 3072, 3232, 3074, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHHK : EitherWay (setFive ([1, 1, 4] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 4 [5, 5, 10, 7, 7, 2]
      (replacement [45, 48, 38, 43, 43, 49] [144, 145, 129, 130, 147, 148]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3296, 3074, 3296, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 0 [5, 5, 10, 7, 7, 2]
      (replacement [44, 49, 43, 48, 38, 44] [147, 148, 144, 145, 132, 133]) [3232, 2, 3072, 3232, 2, 3072, 3392, 2, 0, 0, 3072, 3296, 3296, 3074, 3136, 1, 3072, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHIJ : EitherWay (setFive ([1, 2, 3] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 7, 9, 5, 8, 2]
      (replacement [44, 49, 38, 42, 42, 44] [147, 148, 126, 127, 132, 133]) [3232, 2, 3072, 3296, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3328, 2, 3072, 3136, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 7, 9, 8, 2, 5]
      (replacement [42, 46, 46, 48, 38, 49] [138, 139, 144, 145, 147, 148]) [3232, 2, 3072, 3296, 2, 3072, 3360, 2, 0, 3072, 3328, 3136, 1, 3072, 3232, 2, 3072, 3074]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreIII : EitherWay (setFive ([2, 2, 2] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 4 [5, 8, 8, 8, 2, 5]
      (replacement [42, 45, 35, 46, 46, 49] [135, 136, 138, 139, 147, 148]) [3232, 2, 3072, 3328, 2, 3072, 3328, 2, 0, 3072, 3328, 3136, 1, 3072, 3234, 3074, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 2 [5, 8, 8, 8, 2, 5]
      (replacement [46, 47, 42, 49, 38, 46] [141, 142, 147, 148, 138, 139]) [3232, 2, 3072, 3328, 2, 3072, 3328, 2, 0, 3072, 3328, 3074, 3136, 1, 3234, 3074, 2, 3072]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreIIJ : EitherWay (setFive ([2, 2, 3] : List ℕ) 1 3) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 8, 9, 8, 5, 2]
      (replacement [46, 52, 48, 51, 43, 46] [156, 157, 153, 154, 138, 139]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3360, 2, 3072, 3328, 3074, 3232, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 5, 8, 9, 8, 5, 2]
      (replacement [46, 51, 43, 47, 47, 52] [153, 154, 141, 142, 156, 157]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3360, 2, 3072, 3328, 3232, 3074, 3136, 1, 3072, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHHHJ : EitherWay (setFive ([1, 1, 1, 3] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 9, 7, 7, 7, 2]
      (replacement [48, 52, 44, 45, 43, 48] [156, 157, 135, 136, 144, 145]) [3232, 2, 3072, 3232, 2, 3072, 3360, 2, 0, 0, 3072, 3296, 3296, 3074, 2, 3072, 3296, 3074, 3136, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 5, 9, 7, 7, 7, 2]
      (replacement [46, 47, 43, 49, 44, 52] [141, 142, 147, 148, 156, 157]) [3232, 2, 3072, 3232, 2, 3072, 3360, 2, 0, 0, 3072, 3296, 3296, 3074, 3296, 3074, 2, 3072, 3138, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHHII : EitherWay (setFive ([1, 1, 2, 2] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 4 [5, 5, 8, 8, 7, 7, 2]
      (replacement [48, 51, 43, 46, 46, 52] [153, 154, 138, 139, 156, 157]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3296, 3074, 3296, 3136, 1, 3072, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 0 [5, 5, 8, 8, 7, 7, 2]
      (replacement [47, 52, 46, 51, 43, 47] [156, 157, 153, 154, 141, 142]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3296, 3296, 3074, 3136, 1, 3072, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHHHHI : EitherWay (setFive ([1, 1, 1, 1, 2] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 5, 8, 7, 7, 7, 7, 2]
      (replacement [51, 55, 47, 48, 46, 51] [165, 166, 144, 145, 153, 154]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3296, 3074, 2, 3072, 3296, 3074, 3136, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 5, 8, 7, 7, 7, 7, 2]
      (replacement [49, 50, 46, 52, 47, 55] [150, 151, 156, 157, 165, 166]) [3232, 2, 3072, 3232, 2, 3072, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3296, 3074, 3296, 3074, 2, 3072, 3138, 1, 3076]
      (by decide) (by decide)
set_option maxHeartbeats 2000000 in
theorem coreHHHHHH : EitherWay (setFive ([1, 1, 1, 1, 1, 1] : List ℕ) 1 2) := by
  intro t
  cases t
  · exact script (l:=cut6 false 0) (m:=cut6 false 0) (a:=[]) 0 [5, 7, 5, 7, 7, 7, 7, 7, 2]
      (replacement [54, 58, 50, 51, 49, 54] [174, 175, 153, 154, 162, 163]) [3232, 2, 3072, 3296, 2, 3072, 3232, 2, 0, 3072, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3296, 3074, 2, 3072, 3296, 3074, 3136, 1, 3076]
      (by decide) (by decide)
  · exact script (l:=cut6 false 0) (m:=cut6 true 0) (a:=[]) 4 [5, 7, 5, 7, 7, 7, 7, 7, 2]
      (replacement [52, 53, 49, 55, 50, 58] [159, 160, 165, 166, 174, 175]) [3232, 2, 3072, 3296, 2, 3072, 3232, 2, 0, 3072, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3296, 3074, 3296, 3074, 2, 3072, 3138, 1, 3076]
      (by decide) (by decide)
def Has (A : Bag) := ∃ D ≤ A, 4≤D.sum ∧ EitherWay (setFive D 1 (D.sum-4))

theorem tot (A : Bag) (b : ∀ x ∈ A, x≤5) :
    A.sum = A.count 1+2*A.count 2+3*A.count 3+4*A.count 4+5*A.count 5 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons x A ih =>
    have p := ih (fun i hi => b _ (Multiset.mem_cons_of_mem hi))
    have v := b x (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,p]
    interval_cases x <;> simp <;> omega

theorem assemble {A : Bag} (h : Has A) : Solved (setFive A 1 (A.sum-4)) := by
  obtain ⟨D,l,g,p⟩ := h
  obtain ⟨K,rfl⟩ := exists_add_of_le l
  have e : setFive (D+K) 1 ((D+K).sum-4) = setFive D 1 (D.sum-4)+pack K := by
    unfold setFive pack
    rw [Multiset.sum_add,show D.sum+K.sum-4=D.sum-4+K.sum by omega,
      Multiset.map_add,Multiset.replicate_add]
    ac_rfl
  rw [e]
  exact byCore p
set_option maxHeartbeats 4000000 in
theorem has (A : Bag) (b : ∀ x ∈ A, x≤5) (g : 6≤A.sum) : Has A := by
  have eq := tot A b
  by_cases hHL : 1≤A.count 1 ∧ 1≤A.count 5
  · refine ⟨([1, 5] : List ℕ),?_,by decide,coreHL⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 1 ≤ A.count 1
      omega
    by_cases u5 : i=5
    · subst i
      change 1 ≤ A.count 5
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u5])]
    exact Nat.zero_le _
  by_cases hIK : 1≤A.count 2 ∧ 1≤A.count 4
  · refine ⟨([2, 4] : List ℕ),?_,by decide,coreIK⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u2 : i=2
    · subst i
      change 1 ≤ A.count 2
      omega
    by_cases u4 : i=4
    · subst i
      change 1 ≤ A.count 4
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u2,u4])]
    exact Nat.zero_le _
  by_cases hIL : 1≤A.count 2 ∧ 1≤A.count 5
  · refine ⟨([2, 5] : List ℕ),?_,by decide,coreIL⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u2 : i=2
    · subst i
      change 1 ≤ A.count 2
      omega
    by_cases u5 : i=5
    · subst i
      change 1 ≤ A.count 5
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u2,u5])]
    exact Nat.zero_le _
  by_cases hJJ : 2≤A.count 3
  · refine ⟨([3, 3] : List ℕ),?_,by decide,coreJJ⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u3 : i=3
    · subst i
      change 2 ≤ A.count 3
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u3])]
    exact Nat.zero_le _
  by_cases hJK : 1≤A.count 3 ∧ 1≤A.count 4
  · refine ⟨([3, 4] : List ℕ),?_,by decide,coreJK⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u3 : i=3
    · subst i
      change 1 ≤ A.count 3
      omega
    by_cases u4 : i=4
    · subst i
      change 1 ≤ A.count 4
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u3,u4])]
    exact Nat.zero_le _
  by_cases hJL : 1≤A.count 3 ∧ 1≤A.count 5
  · refine ⟨([3, 5] : List ℕ),?_,by decide,coreJL⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u3 : i=3
    · subst i
      change 1 ≤ A.count 3
      omega
    by_cases u5 : i=5
    · subst i
      change 1 ≤ A.count 5
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u3,u5])]
    exact Nat.zero_le _
  by_cases hKK : 2≤A.count 4
  · refine ⟨([4, 4] : List ℕ),?_,by decide,coreKK⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u4 : i=4
    · subst i
      change 2 ≤ A.count 4
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u4])]
    exact Nat.zero_le _
  by_cases hKL : 1≤A.count 4 ∧ 1≤A.count 5
  · refine ⟨([4, 5] : List ℕ),?_,by decide,coreKL⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u4 : i=4
    · subst i
      change 1 ≤ A.count 4
      omega
    by_cases u5 : i=5
    · subst i
      change 1 ≤ A.count 5
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u4,u5])]
    exact Nat.zero_le _
  by_cases hLL : 2≤A.count 5
  · refine ⟨([5, 5] : List ℕ),?_,by decide,coreLL⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u5 : i=5
    · subst i
      change 2 ≤ A.count 5
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u5])]
    exact Nat.zero_le _
  by_cases hHHK : 2≤A.count 1 ∧ 1≤A.count 4
  · refine ⟨([1, 1, 4] : List ℕ),?_,by decide,coreHHK⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 2 ≤ A.count 1
      omega
    by_cases u4 : i=4
    · subst i
      change 1 ≤ A.count 4
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u4])]
    exact Nat.zero_le _
  by_cases hHIJ : 1≤A.count 1 ∧ 1≤A.count 2 ∧ 1≤A.count 3
  · refine ⟨([1, 2, 3] : List ℕ),?_,by decide,coreHIJ⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 1 ≤ A.count 1
      omega
    by_cases u2 : i=2
    · subst i
      change 1 ≤ A.count 2
      omega
    by_cases u3 : i=3
    · subst i
      change 1 ≤ A.count 3
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u2,u3])]
    exact Nat.zero_le _
  by_cases hIII : 3≤A.count 2
  · refine ⟨([2, 2, 2] : List ℕ),?_,by decide,coreIII⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u2 : i=2
    · subst i
      change 3 ≤ A.count 2
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u2])]
    exact Nat.zero_le _
  by_cases hIIJ : 2≤A.count 2 ∧ 1≤A.count 3
  · refine ⟨([2, 2, 3] : List ℕ),?_,by decide,coreIIJ⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u2 : i=2
    · subst i
      change 2 ≤ A.count 2
      omega
    by_cases u3 : i=3
    · subst i
      change 1 ≤ A.count 3
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u2,u3])]
    exact Nat.zero_le _
  by_cases hHHHJ : 3≤A.count 1 ∧ 1≤A.count 3
  · refine ⟨([1, 1, 1, 3] : List ℕ),?_,by decide,coreHHHJ⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 3 ≤ A.count 1
      omega
    by_cases u3 : i=3
    · subst i
      change 1 ≤ A.count 3
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u3])]
    exact Nat.zero_le _
  by_cases hHHII : 2≤A.count 1 ∧ 2≤A.count 2
  · refine ⟨([1, 1, 2, 2] : List ℕ),?_,by decide,coreHHII⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 2 ≤ A.count 1
      omega
    by_cases u2 : i=2
    · subst i
      change 2 ≤ A.count 2
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u2])]
    exact Nat.zero_le _
  by_cases hHHHHI : 4≤A.count 1 ∧ 1≤A.count 2
  · refine ⟨([1, 1, 1, 1, 2] : List ℕ),?_,by decide,coreHHHHI⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 4 ≤ A.count 1
      omega
    by_cases u2 : i=2
    · subst i
      change 1 ≤ A.count 2
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1,u2])]
    exact Nat.zero_le _
  by_cases hHHHHHH : 6≤A.count 1
  · refine ⟨([1, 1, 1, 1, 1, 1] : List ℕ),?_,by decide,coreHHHHHH⟩
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases u1 : i=1
    · subst i
      change 6 ≤ A.count 1
      omega
    rw [Multiset.count_eq_zero.mpr (by simp [u1])]
    exact Nat.zero_le _
  omega
set_option maxHeartbeats 2000000 in
theorem partCHHIA : Stage A0 (B 0) ({2}+{7}+{7}+{8}) := by
  have k : Step (gate 1) (B 0) ({2}+{7}+{8}) := by
    exact script (l:=(gate 1)) (m:=(B 0)) (a:=all8) 0 [7, 8, 2]
      (replacement [33, 39, 32, 38] [117, 118, 114, 115]) [3296, 3328, 3074, 3136, 1, 0, 3072, 3074]
      (by decide) (by decide)
  have h : Stage A0 (gate 1) {7} := beginA 1
  convert h.more k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCHHIB : Stage (B 0) A0 ({2}+{7}+{7}+{8}) := by
  refine ⟨?_,?_⟩
  · exact script (l:=(B 0)) (m:=A0) (a:=all8) 0 [8, 7, 2, 7]
      (replacement [40, 44] [132, 133]) [3328, 3296, 3074, 2, 0, 3072, 3136, 1, 3296, 3074, 1, 2, 3072]
      (by decide) (by decide)
  have k : Step (twin 1 5) A0 ({2}+{7}+{7}) := by
    exact script (l:=(twin 1 5)) (m:=A0) (a:=all8) 0 [7, 2, 7]
      (replacement [37, 41] [123, 124]) [3297, 3136, 1, 1, 3072, 3296, 3074, 1, 2, 3072]
      (by decide) (by decide)
  have h : Ready (twin 1 5) {8} := startTwin 1 5
  convert h.join k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCHHHHB : Stage (B 0) (B 0) ({2}+{7}+{7}+{7}+{7}) := by
  refine ⟨?_,?_⟩
  · exact script (l:=(B 0)) (m:=(B 0)) (a:=all8) 2 [7, 7, 7, 7, 2]
      (replacement [39, 39, 38, 46] [118, 119, 138, 139]) [3296, 3296, 3074, 2, 0, 3072, 3296, 3297, 3074, 3, 3138, 1, 3072, 4, 3072]
      (by decide) (by decide)
  have k : Step (twin 1 4) (B 0) ({2}+{7}+{7}+{7}) := by
    exact script (l:=(twin 1 4)) (m:=(B 0)) (a:=all8) 0 [7, 7, 2, 7]
      (replacement [38, 43, 33, 38] [129, 130, 114, 115]) [3297, 3296, 3074, 3, 3136, 1, 3296, 3074, 1, 3072, 4, 3072]
      (by decide) (by decide)
  have h : Ready (twin 1 4) {7} := startTwin 1 4
  convert h.join k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCIIB : Stage (B 0) (B 0) ({2}+{8}+{8}) := by
  refine ⟨?_,?_⟩
  · exact script (l:=(B 0)) (m:=(B 0)) (a:=all8) 2 [8, 8, 2]
      (replacement [33, 34, 32, 40] [102, 103, 120, 121]) [3328, 3328, 3074, 2, 0, 3072, 3136, 1, 3074]
      (by decide) (by decide)
  have k : Step (twin 1 5) (B 0) ({2}+{8}) := by
    exact script (l:=(twin 1 5)) (m:=(B 0)) (a:=all8) 2 [8, 2]
      (replacement [32, 36, 2, 37] [108, 109, 111, 112]) [3329, 3136, 1, 1, 3072, 3074]
      (by decide) (by decide)
  have h : Ready (twin 1 5) {8} := startTwin 1 5
  convert h.join k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partFFIB : Stage (B 0) (B 0) ({5}+{5}+{8}) := by
  refine ⟨?_,?_⟩
  · exact script (l:=(B 0)) (m:=(B 0)) (a:=all8) 0 [5, 8, 5]
      (replacement [39, 40, 33, 39] [120, 121, 117, 118]) [3232, 3328, 3074, 2, 0, 3, 3072, 3232, 3074]
      (by decide) (by decide)
  have k : Step (twin 1 2) (B 0) ({5}+{8}) := by
    exact script (l:=(twin 1 2)) (m:=(B 0)) (a:=all8) 0 [8, 5]
      (replacement [36, 37, 32, 36] [111, 112, 108, 109]) [3329, 3, 1, 3072, 3232, 3074]
      (by decide) (by decide)
  have h : Ready (twin 1 2) {5} := startTwin 1 2
  convert h.join k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCFLA : Stage A0 (B 0) ({2}+{5}+{11}) := by
  have k : Step (gate 5) (B 0) ({2}+{5}) := by
    exact script (l:=(gate 5)) (m:=(B 0)) (a:=all8) 0 [2, 5]
      (replacement [35, 36, 0, 35] [108, 109, 105, 106]) [3136, 1, 3072, 3232, 3074]
      (by decide) (by decide)
  have h : Stage A0 (gate 5) {11} := beginA 5
  convert h.more k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCFHKA : Stage A0 (B 0) ({2}+{5}+{7}+{10}) := by
  have k : Step (gate 4) (B 0) ({2}+{5}+{7}) := by
    exact script (l:=(gate 4)) (m:=(B 0)) (a:=all8) 0 [2, 7, 5]
      (replacement [38, 39, 35, 38] [117, 118, 114, 115]) [3136, 1, 3072, 3296, 2, 3072, 3232, 3074]
      (by decide) (by decide)
  have h : Stage A0 (gate 4) {10} := beginA 4
  convert h.more k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCFIJA : Stage A0 (B 0) ({2}+{5}+{8}+{9}) := by
  have k : Step (gate 3) (B 0) ({2}+{5}+{8}) := by
    exact script (l:=(gate 3)) (m:=(B 0)) (a:=all8) 2 [5, 8, 2]
      (replacement [33, 36, 32, 39] [108, 109, 117, 118]) [3232, 3328, 3136, 1, 3072, 3074, 1, 3074]
      (by decide) (by decide)
  have h : Stage A0 (gate 3) {9} := beginA 3
  convert h.more k using 1
  ac_rfl
set_option maxHeartbeats 2000000 in
theorem partCFHHJA : Stage A0 A0 ({2}+{5}+{7}+{7}+{9}) := by
  have k : Step (gate 3) A0 ({2}+{5}+{7}+{7}) := by
    exact script (l:=(gate 3)) (m:=A0) (a:=all8) 0 [5, 7, 2, 7]
      (replacement [37, 43] [129, 130]) [3232, 3296, 3136, 1, 3072, 3296, 3074, 3074, 1, 3, 2, 3072]
      (by decide) (by decide)
  have h : Stage A0 (gate 3) {9} := beginA 3
  convert h.more k using 1
  ac_rfl
def Roll (M : Bag) := M=0 ∨ Stage (B 0) (B 0) M ∨ Z M

theorem Roll.plus {M N : Bag} (m : Roll M) (n : Roll N) : Roll (M+N) := by
  rcases m with rfl|m|⟨ma,mb⟩
  · rwa [zero_add]
  · rcases n with rfl|n|⟨na,nb⟩
    · rw [add_zero]; exact .inr (.inl m)
    · exact .inr (.inl (m.more n.1))
    exact .inr (.inr ⟨add_comm N M ▸ na.more m.1,m.more nb.1⟩)
  rcases n with rfl|n|⟨na,nb⟩
  · rw [add_zero]; exact .inr (.inr ⟨ma,mb⟩)
  · exact .inr (.inr ⟨ma.more n.1,add_comm N M ▸ n.more mb.1⟩)
  exact .inr (.inl (mb.more na.1))

theorem Roll.done {M : Bag} (m : Roll M) : Solved M := by
  intro x K J e hx hj len
  rw [← e] at m
  rcases m with h|h|h
  · simp at h
  · exact h.2.final stopDB hx hj len
  exact h.1.2.final stopDB hx hj len

def blocks (c f h i : ℕ) := Multiset.replicate c 2 + Multiset.replicate f 5 +
  Multiset.replicate h 7 + Multiset.replicate i 8

theorem blocksAdd (c f h i d g j k : ℕ) :
    blocks (c+d) (f+g) (h+j) (i+k)=blocks c f h i+blocks d g j k := by
  simp only [blocks,Multiset.replicate_add]; ac_rfl

theorem fh : Z ({5}+{7}) := by
  have p := forward 0 0 0 0
  have q := reverseLow 0 0
  simpa [Z,put,duo] using And.intro p q

theorem rollBlocks (c f h i : ℕ) (e : h+2*i=4*c+f) : Roll (blocks c f h i) := by
  by_cases cp : c>0
  · by_cases ip : i≥2
    · have p : Roll (blocks 1 0 0 2) := .inr (.inl (by
        convert partCIIB using 1
        decide))
      rw [show blocks c f h i=blocks 1 0 0 2+blocks (c-1) f h (i-2) by
        rw [← blocksAdd]; congr 1 <;> omega]
      exact p.plus (rollBlocks _ _ _ _ (by omega))
    by_cases il : i=1
    · have p : Roll (blocks 1 0 2 1) := .inr (.inr (by
        convert (show Z _ from ⟨partCHHIA,partCHHIB⟩) using 1
        decide))
      rw [show blocks c f h i=blocks 1 0 2 1+blocks (c-1) f (h-2) 0 by
        rw [← blocksAdd]; congr 1 <;> omega]
      exact p.plus (rollBlocks _ _ _ _ (by omega))
    have p : Roll (blocks 1 0 4 0) := .inr (.inl (by
      convert partCHHHHB using 1
      decide))
    rw [show blocks c f h i=blocks 1 0 4 0+blocks (c-1) f (h-4) 0 by
      rw [← blocksAdd]; congr 1 <;> omega]
    exact p.plus (rollBlocks _ _ _ _ (by omega))
  by_cases ip : i>0
  · have p : Roll (blocks 0 2 0 1) := .inr (.inl (by
      convert partFFIB using 1
      decide))
    rw [show blocks c f h i=blocks 0 2 0 1+blocks 0 (f-2) h (i-1) by
      rw [← blocksAdd]; congr 1 <;> omega]
    exact p.plus (rollBlocks _ _ _ _ (by omega))
  by_cases hp : h>0
  · have p : Roll (blocks 0 1 1 0) := .inr (.inr (by convert fh using 1; decide))
    rw [show blocks c f h i=blocks 0 1 1 0+blocks 0 (f-1) (h-1) 0 by
      rw [← blocksAdd]; congr 1 <;> omega]
    exact p.plus (rollBlocks _ _ _ _ (by omega))
  left
  rw [show c=0 by omega,show f=0 by omega,show i=0 by omega,show h=0 by omega]
  decide
termination_by c+f
decreasing_by all_goals omega
theorem splitLow (A : Bag) (h : ∀ a ∈ A, a≤2) : ∃ g i j : ℕ, i+2*j=A.sum ∧
    A.map (fun x => x+6)=Multiset.replicate g 6+Multiset.replicate i 7+Multiset.replicate j 8 := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp⟩
  | @cons a A ih =>
    have m := h _ (Multiset.mem_cons_self _ _)
    obtain ⟨g,i,j,e,p⟩ := ih fun k hk => h _ (Multiset.mem_cons_of_mem hk)
    rw [Multiset.sum_cons,Multiset.map_cons,p]
    interval_cases a
    · exact ⟨g+1,i,j,by omega,by rw [Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add]⟩
    · exact ⟨g,i+1,j,by omega,by rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add]⟩
    · exact ⟨g,i,j+1,by omega,by rw [Multiset.replicate_succ,Multiset.add_cons]⟩

theorem sixes (g : ℕ) : Roll (Multiset.replicate g 6) ∧ Go (Multiset.replicate g 6) := by
  induction g with
  | zero => exact ⟨.inl rfl,.inl rfl⟩
  | succ g ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add]
    exact ⟨Roll.plus (.inr (.inl (beginB 1))) ih.1,Go.add (.inr (beginA 0)) ih.2⟩

theorem short (A : Bag) (c f : ℕ) (h : ∀ a ∈ A, a≤2) (e : A.sum=4*c+f) :
    Solved (setFive A c f) := by
  obtain ⟨g,i,j,m,p⟩ := splitLow A h
  rw [setFive,p]
  apply Roll.done
  convert (sixes g).1.plus (rollBlocks c f i j (by omega)) using 1
  unfold blocks
  ac_rfl

theorem startTo {M : Bag} {l : List Slot} (g : ℕ) (s : Stage A0 l M) (h : Stop l) :
    Solved (Multiset.replicate g 6 + M) := by
  intro x K J e hx hj len
  have r : Ready l (Multiset.replicate g 6 + M) := by
    rcases (sixes g).2 with z|p
    · rw [z,zero_add]; exact s.2
    exact p.2.join s.1
  rw [← e] at r
  exact r.final h hx hj len

theorem lone {v : ℕ} {A : Bag} (hv : 3≤v) (he : v+A.sum=5) :
    Solved (setFive (v ::ₘ A) 1 1) := by
  have h : ∀ a ∈ A, a≤2 := by
    intro a ha
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.sum_cons] at he
    omega
  obtain ⟨g,i,j,m,p⟩ := splitLow A h
  rw [setFive,Multiset.map_cons,p,← Multiset.singleton_add]
  have cases : (v=5 ∧ i=0 ∧ j=0) ∨ (v=4 ∧ i=1 ∧ j=0) ∨
      (v=3 ∧ i=0 ∧ j=1) ∨ (v=3 ∧ i=2 ∧ j=0) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · convert startTo g partCFLA stopDB using 1
    simp [Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
  · convert startTo g partCFHKA stopDB using 1
    simp [Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
  · convert startTo g partCFIJA stopDB using 1
    simp [Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
  · convert startTo g partCFHHJA stopCC using 1
    simp [Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
theorem sortFive (M : Bag) (h : ∀ x ∈ M, x=2 ∨ x=5 ∨ 6 ≤ x) :
    ∃ A c f, M=setFive A c f ∧ c=M.count 2 ∧ f=M.count 5 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp [setFive]⟩
  | @cons x M ih =>
    obtain ⟨A,c,f,m,t,v⟩ := ih (fun i hi => h _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.count_cons,Multiset.count_cons]
    rcases h x (Multiset.mem_cons_self _ _) with rfl|rfl|p
    · refine ⟨A,c+1,f,?_,by simp [t,v]⟩
      rw [m,setFive,setFive,Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add]
    · refine ⟨A,c,f+1,?_,by simp [t,v]⟩
      rw [m,setFive,setFive,Multiset.replicate_succ,Multiset.add_cons]
    refine ⟨(x-6) ::ₘ A,c,f,?_,by simp [t,v,show 2≠x by omega,show 5≠x by omega]⟩
    rw [m,setFive,setFive,Multiset.map_cons,Multiset.cons_add,Multiset.cons_add,
      show x-6+6=x by omega]

theorem fiveEq {A : Bag} {c f : ℕ} (h : (setFive A c f).sum=6*(setFive A c f).card) :
    A.sum=4*c+f := by
  have a : (A.map (fun x => x+6)).sum=A.sum+6*A.card := by
    clear h
    induction A using Multiset.induction_on with
    | empty => simp
    | @cons x A ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,Multiset.card_cons]
      omega
  simp only [setFive,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,a,
    Multiset.card_add,Multiset.card_replicate,Multiset.card_map] at h
  omega

theorem one (A : Bag) (f : ℕ) (hf : 1≤f) (e : A.sum=4+f) :
    Solved (setFive A 1 f) := by
  by_cases h : ∀ a ∈ A, a≤2
  · exact short A 1 f h e
  by_cases hp : f=1
  · subst f
    obtain ⟨v,r⟩ := not_forall.mp h
    obtain ⟨hv,p⟩ := Classical.not_imp.mp r
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.sum_cons] at e
    exact lone (by omega) e
  by_cases g : ∀ a ∈ A, a≤5
  · rw [show f=A.sum-4 by omega]
    exact assemble (has A g (by omega))
  obtain ⟨v,r⟩ := not_forall.mp g
  obtain ⟨hv,p⟩ := Classical.not_imp.mp r
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [Multiset.sum_cons] at e
  rw [show f=K.sum+(v-6)+2 by omega,show v=v-6+6 by omega]
  rw [show v-6+6-6=v-6 by omega]
  exact large _ _
theorem cf {x : ℕ} {I J : Bag}
    (ih : C.IH 1 (I.card+J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (ht : 2 ∈ x ::ₘ I) (hd : 3 ∉ x ::ₘ I) (he : 4 ∉ x ::ₘ I) (hf : 5 ∈ x ::ₘ I)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : 3+J.sum=x+I.sum) : P x 3 I J := by
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hj]
    simp
  have g : ∀ i ∈ x ::ₘ I, i=2 ∨ i=5 ∨ 6≤ i := by
    intro i h
    have h3 : i≠3 := by rintro rfl; contradiction
    have h4 : i≠4 := by rintro rfl; contradiction
    rcases Multiset.mem_cons.mp h with rfl|h
    · omega
    · have := hi _ h; omega
  obtain ⟨A,c,f,eq,cc,ff⟩ := sortFive _ g
  have cp : 0<c := cc.symm ▸ Multiset.count_pos.mpr ht
  have fp : 0<f := ff.symm ▸ Multiset.count_pos.mpr hf
  have q := fiveEq (A:=A) (c:=c) (f:=f) (by
    rw [← eq,Multiset.card_cons,Multiset.sum_cons]; omega)
  by_cases p : c=1
  · rw [p] at eq q
    exact one A f fp q x I J eq (by omega) hj (by omega)
  by_cases l : ∀ a ∈ A, a≤2
  · exact short A c f l q x I J eq (by omega) hj (by omega)
  obtain ⟨v,h⟩ := not_forall.mp l
  obtain ⟨hv,hh⟩ := Classical.not_imp.mp h
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [setFive,Multiset.map_cons,Multiset.cons_add,Multiset.cons_add] at eq
  refine C.useMono (m:=5) ih hx hi hj sx sy C.tileCCF eq (by omega) ?_ (by decide)
  rw [add_assoc]
  have cm := (Multiset.replicate_le_replicate 2).mpr (show 2≤c by omega)
  have fm := (Multiset.replicate_le_replicate 5).mpr (show 1≤f by omega)
  exact (show 5 ::ₘ 2 ::ₘ 2 ::ₘ (0:Bag) ≤ Multiset.replicate c 2+Multiset.replicate f 5 from
    (show 5 ::ₘ 2 ::ₘ 2 ::ₘ (0:Bag)=Multiset.replicate 2 2+Multiset.replicate 1 5 by decide) ▸
      add_le_add cm fm).trans le_add_self
end Five

theorem withTwo {x : ℕ} {I J : Bag}
    (ih : C.IH 1 (I.card+J.card))
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (ht : 2 ∈ x ::ₘ I)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : 3+J.sum=x+I.sum) : P x 3 I J := by
  by_cases hd : 3∈x ::ₘ I
  · exact C.cd ih hx hi hj ht hd sx sy
  by_cases hf : 5∈x ::ₘ I
  · by_cases he : 4∈x ::ₘ I
    · exact C.cef ih hx hi hj ht he hf sx sy
    exact Five.cf ih hx hi hj ht hd he hf sx sy
  exact ce ih hx hi hj ht hd hf sx sy
end Flux.Tape.Triangle

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.H1 := by
  intro x I J
  exact Flux.Tape.Triangle.withTwo
