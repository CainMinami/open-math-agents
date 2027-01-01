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
# Twos and threes against mixed faces

The profile forces two threes per face. For faces up to eight we
group the degrees into strips, reserving a core to carry the mark.
For a face of degree at least nine we use a cycle with a pendant or
a theta graph. The exceptional eight admits four more strip templates
after removing sixes.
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

abbrev Bag := Multiset ℕ

def Enough (k : ℕ) (I : Bag) := ∃ a∈I,k≤a
def Bound (k : ℕ) (I : Bag) := ∀ a∈I,k≤a
theorem ceiling {k : ℕ} (h : ¬Enough k I) : ∀ i∈I,i<k :=
  fun i m => lt_of_not_ge (fun v => h ⟨i,m,v⟩)

end Patch
namespace Flux.Tape.Refills
open Band

abbrev Bag := Multiset ℕ
def twice (m c : ℕ) : Bag := Multiset.replicate c 2 + Multiset.replicate (2*m) 3
def faces (e f g h i : ℕ) : Bag :=
  Multiset.replicate e 4+Multiset.replicate f 5+Multiset.replicate g 6+
  Multiset.replicate h 7+Multiset.replicate i 8

def Lot (e f g h i c : ℕ) (Q : Demand) :=
  Chunk (twice (e+f+g+h+i) c) (faces e f g h i) Q

def Plain (e f g h i c : ℕ) :=
  e+f+g+h+i+c=0 ∨ Lot e f g h i c ∅

def Good (e f g h i c y : ℕ) :=
  ∀ x : ℕ, x=2 ∨ x=3 → ∃ Q, (x,y)∈Q ∧ Lot e f g h i c Q

variable {e f g h i c a b r s t u y : ℕ}

theorem plus {Q : Demand} (p : Lot e f g h i c Q) (q : Plain a b r s t u) :
    Lot (e+a) (f+b) (g+r) (h+s) (i+t) (c+u) Q := by
  rcases q with eq|q
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ r=0 ∧ s=0 ∧ t=0 ∧ u=0 := by omega
    exact p
  unfold Lot at *
  have w : Chunk _ _ _ := p.append q
  rw [Set.union_empty] at w
  rw [show e+a+(f+b)+(g+r)+(h+s)+(i+t)=(e+f+g+h+i)+(a+b+r+s+t) by omega]
  have xl : twice (e+f+g+h+i+(a+b+r+s+t)) (c+u)=twice (e+f+g+h+i) c+twice (a+b+r+s+t) u := by
    unfold twice
    rw [Nat.mul_add 2 (e+f+g+h+i),Multiset.replicate_add,Multiset.replicate_add]
    ac_rfl
  have yl : faces (e+a) (f+b) (g+r) (h+s) (i+t)=faces e f g h i+faces a b r s t := by
    simp only [faces,Multiset.replicate_add]
    ac_rfl
  rw [xl,yl]
  exact @w

theorem Plain.more (p : Plain e f g h i c) (q : Plain a b r s t u) :
    Plain (e+a) (f+b) (g+r) (h+s) (i+t) (c+u) := by
  rcases p with eq|p
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ c=0 := by omega
    simpa using q
  exact .inr (plus p q)

theorem Good.more (p : Good e f g h i c y) (q : Plain a b r s t u) :
    Good (e+a) (f+b) (g+r) (h+s) (i+t) (c+u) y := by
  intro x d
  obtain ⟨Q,w,z⟩ := p x d
  exact ⟨Q,w,plus z q⟩


set_option maxHeartbeats 1600000 in
theorem keyI0 : Lot 0 0 0 0 1 1 {z | z ∈ ([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3]) (J:=[8]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 65, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+0+0+1) 1 = ([3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 0 0 0 1 = ([8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

theorem blockI : Plain 0 0 0 0 1 1 := by
  right
  intro V F _ _ d t M N hm hn ex ey r
  obtain ⟨u,l,w,m,f⟩ := keyI0 d t M N hm hn ex ey r
  refine ⟨u,l,w,m,?_⟩
  intro z
  obtain ⟨T,B,c,v,h,k,s,q,r,_⟩ := f z
  exact ⟨T,B,c,v,h,k,s,q,r,by simp [Covers]⟩
theorem goodII : Good 0 0 0 0 1 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyI0⟩
  · exact ⟨_,by simp,keyI0⟩

set_option maxHeartbeats 1600000 in
theorem keyHH0 : Lot 0 0 0 2 0 1 {z | z ∈ ([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3]) (J:=[7, 7]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 7232, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+0+2+0) 1 = ([3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 0 2 0 = ([7, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

theorem blockHH : Plain 0 0 0 2 0 1 := by
  right
  intro V F _ _ d t M N hm hn ex ey r
  obtain ⟨u,l,w,m,f⟩ := keyHH0 d t M N hm hn ex ey r
  refine ⟨u,l,w,m,?_⟩
  intro z
  obtain ⟨T,B,c,v,h,k,s,q,r,_⟩ := f z
  exact ⟨T,B,c,v,h,k,s,q,r,by simp [Covers]⟩
theorem goodHHH : Good 0 0 0 2 0 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyHH0⟩
  · exact ⟨_,by simp,keyHH0⟩

set_option maxHeartbeats 1600000 in
theorem keyG0 : Lot 0 0 1 0 0 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3]) (J:=[6]) (Q:=[]) [6240, 2, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+0+1+0+0) 0 = ([3, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 0 0 = ([6] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockG : Plain 0 0 1 0 0 0 := .inr keyG0

set_option maxHeartbeats 1600000 in
theorem keyEHH0 : Lot 1 0 0 2 0 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3]) (J:=[7, 4, 7]) (Q:=[]) [7264, 2, 97, 4192, 99, 7170, 97, 0, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (1+0+0+2+0) 0 = ([3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 2 0 = ([7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockEHH : Plain 1 0 0 2 0 0 := .inr keyEHH0

set_option maxHeartbeats 1600000 in
theorem keyFFHH0 : Lot 0 2 0 2 0 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 5, 5, 7]) (Q:=[]) [7264, 2, 97, 5216, 99, 5122, 97, 97, 7170, 97, 0, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+2+0+2+0) 0 = ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 0 = ([7, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFFHH : Plain 0 2 0 2 0 0 := .inr keyFFHH0

set_option maxHeartbeats 1600000 in
theorem keyEEII0 : Lot 2 0 0 0 2 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 4, 4, 8]) (Q:=[]) [8288, 2, 97, 4192, 99, 4192, 8194, 97, 0, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (2+0+0+0+2) 0 = ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 0 0 2 = ([8, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockEEII : Plain 2 0 0 0 2 0 := .inr keyEEII0

set_option maxHeartbeats 1600000 in
theorem keyEFFII0 : Lot 1 2 0 0 2 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 5, 4, 5, 8]) (Q:=[]) [8288, 2, 97, 5216, 99, 4192, 101, 5124, 97, 8192, 97, 0, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (1+2+0+0+2) 0 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 0 2 = ([8, 5, 4, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockEFFII : Plain 1 2 0 0 2 0 := .inr keyEFFII0

set_option maxHeartbeats 1600000 in
theorem keyFFFFII0 : Lot 0 4 0 0 2 0 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 5, 5, 5, 5, 8]) (Q:=[]) [8288, 2, 97, 5216, 99, 5216, 101, 5124, 97, 99, 5124, 97, 8192, 97, 0, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+4+0+0+2) 0 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 4 0 0 2 = ([8, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFFFFII : Plain 0 4 0 0 2 0 := .inr keyFFFFII0

set_option maxHeartbeats 1600000 in
theorem keyFHI0 : Lot 0 1 0 1 1 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3]) (J:=[7, 5, 8]) (Q:=[]) [7264, 2, 97, 5216, 99, 8194, 65, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+1+0+1+1) 1 = ([3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 1 1 = ([7, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFHI : Plain 0 1 0 1 1 1 := .inr keyFHI0

set_option maxHeartbeats 1600000 in
theorem keyFHHH0 : Lot 0 1 0 3 0 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 5, 7]) (Q:=[]) [7264, 2, 97, 7264, 99, 5122, 65, 97, 97, 7170, 97, 0, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+1+0+3+0) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 3 0 = ([7, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFHHH : Plain 0 1 0 3 0 1 := .inr keyFHHH0

set_option maxHeartbeats 1600000 in
theorem keyEII0 : Lot 1 0 0 0 2 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3]) (J:=[8, 4, 8]) (Q:=[]) [8288, 2, 97, 4192, 99, 8256, 1, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (1+0+0+0+2) 1 = ([3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 0 2 = ([8, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockEII : Plain 1 0 0 0 2 1 := .inr keyEII0

set_option maxHeartbeats 1600000 in
theorem keyEHHI0 : Lot 1 0 0 2 1 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 4, 7]) (Q:=[]) [7264, 2, 97, 8256, 97, 0, 97, 4192, 99, 7170, 97, 0, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (1+0+0+2+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 2 1 = ([7, 8, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockEHHI : Plain 1 0 0 2 1 1 := .inr keyEHHI0

set_option maxHeartbeats 1600000 in
theorem keyFFII0 : Lot 0 2 0 0 2 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[8, 5, 5, 8]) (Q:=[]) [8288, 2, 97, 5216, 99, 5184, 97, 8192, 97, 0, 97, 1, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+2+0+0+2) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 0 2 = ([8, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFFII : Plain 0 2 0 0 2 1 := .inr keyFFII0

set_option maxHeartbeats 1600000 in
theorem keyFFHHI0 : Lot 0 2 0 2 1 1 ∅ := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 5, 7]) (Q:=[]) [7264, 2, 97, 8256, 97, 0, 97, 5216, 99, 5122, 97, 97, 7170, 97, 0, 97] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
  unfold Lot
  have ex : twice (0+2+0+2+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 1 = ([7, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem blockFFHHI : Plain 0 2 0 2 1 1 := .inr keyFFHHI0

set_option maxHeartbeats 1600000 in
theorem keyGHHHH0 : Lot 0 0 1 4 0 2 {z | z ∈ ([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3]) (J:=[7, 6, 7, 7, 7]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 6240, 99, 7170, 97, 97, 7232, 97, 67, 4, 99, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+4+0) 2 = ([3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 4 0 = ([7, 6, 7, 7, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodGHHHHG : Good 0 0 1 4 0 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyGHHHH0⟩
  · exact ⟨_,by simp,keyGHHHH0⟩

set_option maxHeartbeats 1600000 in
theorem keyGHHI0 : Lot 0 0 1 2 1 2 {z | z ∈ ([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 2, 3, 3]) (J:=[7, 6, 7, 8]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 6240, 99, 7170, 65, 97, 97, 8192, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+2+1) 2 = ([3, 3, 3, 3, 2, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 2 1 = ([7, 6, 7, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodGHHIG : Good 0 0 1 2 1 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyGHHI0⟩
  · exact ⟨_,by simp,keyGHHI0⟩

set_option maxHeartbeats 1600000 in
theorem keyGII0 : Lot 0 0 1 0 2 2 {z | z ∈ ([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 2, 3, 3]) (J:=[8, 6, 8]) (Q:=[(2, 6), (3, 6)]) [8288, 2, 97, 6208, 97, 97, 8194, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+0+2) 2 = ([3, 3, 2, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 0 2 = ([8, 6, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodGIIG : Good 0 0 1 0 2 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyGII0⟩
  · exact ⟨_,by simp,keyGII0⟩

set_option maxHeartbeats 1600000 in
theorem keyFHHHHH0 : Lot 0 1 0 5 0 2 {z | z ∈ ([(2, 5), (2, 7), (3, 5), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 7, 7, 5, 7]) (Q:=[(2, 5), (2, 7), (3, 5), (3, 7)]) [7264, 2, 97, 7232, 97, 0, 97, 7264, 2, 97, 7264, 99, 5122, 65, 97, 97, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+5+0) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 5 0 = ([7, 7, 7, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFHHHHHF : Good 0 1 0 5 0 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHHHHH0⟩
  · exact ⟨_,by simp,keyFHHHHH0⟩
theorem goodFHHHHHH : Good 0 1 0 5 0 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHHHHH0⟩
  · exact ⟨_,by simp,keyFHHHHH0⟩

set_option maxHeartbeats 1600000 in
theorem keyFHHHI0 : Lot 0 1 0 3 1 2 {z | z ∈ ([(2, 5), (2, 7), (3, 5), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 7, 7, 5, 8]) (Q:=[(2, 5), (2, 7), (3, 5), (3, 7)]) [7264, 2, 97, 7232, 97, 0, 97, 7264, 2, 97, 5216, 99, 8194, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+3+1) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 3 1 = ([7, 7, 7, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFHHHIF : Good 0 1 0 3 1 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHHHI0⟩
  · exact ⟨_,by simp,keyFHHHI0⟩
theorem goodFHHHIH : Good 0 1 0 3 1 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHHHI0⟩
  · exact ⟨_,by simp,keyFHHHI0⟩

set_option maxHeartbeats 1600000 in
theorem keyFHII0 : Lot 0 1 0 1 2 2 {z | z ∈ ([(2, 5), (2, 7), (3, 5), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 8, 5, 8]) (Q:=[(2, 5), (2, 7), (3, 5), (3, 7)]) [7264, 2, 97, 8256, 97, 0, 97, 5216, 99, 8194, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+1+2) 2 = ([3, 3, 2, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 1 2 = ([7, 8, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFHIIF : Good 0 1 0 1 2 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHII0⟩
  · exact ⟨_,by simp,keyFHII0⟩
theorem goodFHIIH : Good 0 1 0 1 2 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFHII0⟩
  · exact ⟨_,by simp,keyFHII0⟩

set_option maxHeartbeats 1600000 in
theorem keyEHHHHI0 : Lot 1 0 0 4 1 2 {z | z ∈ ([(2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3]) (J:=[7, 7, 7, 4, 7, 8]) (Q:=[(2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)]) [7264, 2, 97, 7264, 99, 7170, 97, 97, 4192, 69, 101, 7168, 4, 97, 97, 8194, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+4+1) 2 = ([3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 4 1 = ([7, 7, 7, 4, 7, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodEHHHHIE : Good 1 0 0 4 1 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHHHI0⟩
  · exact ⟨_,by simp,keyEHHHHI0⟩
theorem goodEHHHHIH : Good 1 0 0 4 1 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHHHI0⟩
  · exact ⟨_,by simp,keyEHHHHI0⟩
theorem goodEHHHHII : Good 1 0 0 4 1 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHHHI0⟩
  · exact ⟨_,by simp,keyEHHHHI0⟩

set_option maxHeartbeats 1600000 in
theorem keyEHHII0 : Lot 1 0 0 2 2 2 {z | z ∈ ([(2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 7, 8, 4, 8]) (Q:=[(2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)]) [7264, 2, 97, 7232, 97, 0, 97, 8288, 2, 97, 4192, 99, 8256, 1, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+2+2) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 2 2 = ([7, 7, 8, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodEHHIIE : Good 1 0 0 2 2 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHII0⟩
  · exact ⟨_,by simp,keyEHHII0⟩
theorem goodEHHIIH : Good 1 0 0 2 2 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHII0⟩
  · exact ⟨_,by simp,keyEHHII0⟩
theorem goodEHHIII : Good 1 0 0 2 2 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHII0⟩
  · exact ⟨_,by simp,keyEHHII0⟩

set_option maxHeartbeats 1600000 in
theorem keyEIII0 : Lot 1 0 0 0 3 2 {z | z ∈ ([(2, 4), (2, 8), (3, 4), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[8, 8, 4, 8]) (Q:=[(2, 4), (2, 8), (3, 4), (3, 8)]) [8288, 2, 65, 97, 8288, 2, 97, 4192, 99, 8256, 1, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+0+3) 2 = ([3, 2, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 0 3 = ([8, 8, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodEIIIE : Good 1 0 0 0 3 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEIII0⟩
  · exact ⟨_,by simp,keyEIII0⟩
theorem goodEIIII : Good 1 0 0 0 3 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEIII0⟩
  · exact ⟨_,by simp,keyEIII0⟩

set_option maxHeartbeats 1600000 in
theorem keyFFHHHHI0 : Lot 0 2 0 4 1 2 {z | z ∈ ([(2, 5), (2, 8), (3, 5), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 7, 7, 5, 7, 5, 8]) (Q:=[(2, 5), (2, 8), (3, 5), (3, 8)]) [7264, 2, 97, 7232, 97, 0, 97, 7264, 2, 97, 5216, 99, 7170, 97, 97, 5122, 97, 97, 8256, 1, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+4+1) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 4 1 = ([7, 7, 7, 5, 7, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFFHHHHIF : Good 0 2 0 4 1 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFHHHHI0⟩
  · exact ⟨_,by simp,keyFFHHHHI0⟩
theorem goodFFHHHHII : Good 0 2 0 4 1 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFHHHHI0⟩
  · exact ⟨_,by simp,keyFFHHHHI0⟩

set_option maxHeartbeats 1600000 in
theorem keyFFHHII0 : Lot 0 2 0 2 2 2 {z | z ∈ ([(2, 5), (3, 5), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 8, 5, 5, 8]) (Q:=[(2, 5), (3, 5), (3, 8)]) [7264, 2, 97, 7232, 97, 0, 97, 8288, 2, 97, 5216, 99, 5184, 97, 8192, 97, 0, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+2+2) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 2 = ([7, 7, 8, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 1600000 in
theorem keyFFHHII1 : Lot 0 2 0 2 2 2 {z | z ∈ ([(2, 8), (3, 5), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 8, 5, 5, 7]) (Q:=[(2, 8), (3, 5), (3, 8)]) [7264, 2, 97, 8256, 97, 0, 97, 8256, 97, 0, 97, 5216, 99, 5122, 97, 97, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+2+2) 2 = ([3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 2 = ([7, 8, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFFHHIIF : Good 0 2 0 2 2 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFHHII0⟩
  · exact ⟨_,by simp,keyFFHHII0⟩
theorem goodFFHHIII : Good 0 2 0 2 2 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFHHII1⟩
  · exact ⟨_,by simp,keyFFHHII0⟩

set_option maxHeartbeats 1600000 in
theorem keyFFIII0 : Lot 0 2 0 0 3 2 {z | z ∈ ([(2, 5), (2, 8), (3, 5), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[8, 8, 5, 5, 8]) (Q:=[(2, 5), (2, 8), (3, 5), (3, 8)]) [8288, 2, 65, 97, 8288, 2, 97, 5216, 99, 5184, 97, 8192, 97, 0, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+0+3) 2 = ([3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 0 3 = ([8, 8, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodFFIIIF : Good 0 2 0 0 3 2 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFIII0⟩
  · exact ⟨_,by simp,keyFFIII0⟩
theorem goodFFIIII : Good 0 2 0 0 3 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyFFIII0⟩
  · exact ⟨_,by simp,keyFFIII0⟩

set_option maxHeartbeats 1600000 in
theorem keyEHHHHHH0 : Lot 1 0 0 6 0 2 {z | z ∈ ([(2, 4), (2, 7), (3, 4), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 7, 7, 7, 4, 7]) (Q:=[(2, 4), (2, 7), (3, 4), (3, 7)]) [7264, 2, 97, 7264, 99, 7170, 65, 97, 97, 7264, 7170, 97, 97, 97, 4098, 65, 99, 0, 99, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+6+0) 2 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 6 0 = ([7, 7, 7, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem goodEHHHHHHE : Good 1 0 0 6 0 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHHHHH0⟩
  · exact ⟨_,by simp,keyEHHHHHH0⟩
theorem goodEHHHHHHH : Good 1 0 0 6 0 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,keyEHHHHHH0⟩
  · exact ⟨_,by simp,keyEHHHHHH0⟩

theorem Plain.fill (p : Plain a b r s t u) (ha : a≤e) (hb : b≤f)
    (hr : r≤g) (hs : s≤h) (ht : t≤ i) (hu : u≤c)
    (q : Plain (e-a) (f-b) (g-r) (h-s) (i-t) (c-u)) : Plain e f g h i c := by
  have w := q.more p
  rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.sub_add_cancel hr,
    Nat.sub_add_cancel hs,Nat.sub_add_cancel ht,Nat.sub_add_cancel hu] at w

theorem Good.fill (p : Good a b r s t u y) (ha : a≤e) (hb : b≤f)
    (hr : r≤g) (hs : s≤h) (ht : t≤ i) (hu : u≤c)
    (q : Plain (e-a) (f-b) (g-r) (h-s) (i-t) (c-u)) : Good e f g h i c y := by
  have w := p.more q
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hr,
    Nat.add_sub_of_le hs,Nat.add_sub_of_le ht,Nat.add_sub_of_le hu] at w

theorem paid (h i c : ℕ) (v : h+2*i=2*c) : Plain 0 0 0 h i c := by
  induction c generalizing h i with
  | zero => left; omega
  | succ c ih =>
    by_cases l : 0< i
    · refine blockI.fill le_rfl le_rfl le_rfl (by omega) l (by omega) ?_
      exact ih _ _ (by omega)
    refine blockHH.fill le_rfl le_rfl le_rfl (by omega) (by omega) (by omega) ?_
    exact ih _ _ (by omega)

set_option maxHeartbeats 1300000 in
theorem rest (e f h i c : ℕ) (p : 2≤c) (q : h+2*i=2*c+2*e+f)
    (x : e=0 ∨ h≤1) (y : f≤1 ∨ h≤1) (z : e≤1 ∨ i≤1)
    (r : e=0 ∨ f≤1 ∨ i≤1) (s : f≤3 ∨ i≤1) : Plain e f 0 h i c := by
  by_cases u : 2≤h
  · have t : e=0 := by omega
    subst e
    rcases show f=0 ∨ f=1 by omega with rfl|rfl
    · exact paid h i c (by omega)
    refine blockFHHH.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact paid _ _ _ (by omega)
  have zz : 2≤ i := by omega
  rcases show e=0 ∨ e=1 by omega with rfl|rfl
  · rcases show f=0 ∨ f=1 ∨ f=2 ∨ f=3 by omega with rfl|rfl|rfl|rfl
    · exact paid h i c (by omega)
    · refine blockFHI.fill le_rfl le_rfl le_rfl (by omega) (by omega) (by omega) ?_
      exact paid _ _ _ (by omega)
    · refine blockFFII.fill le_rfl le_rfl le_rfl (by omega) (by omega) (by omega) ?_
      exact paid _ _ _ (by omega)
    have pair := blockFHI.more blockFFII
    refine pair.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact paid _ _ _ (by omega)
  rcases show f=0 ∨ f=1 by omega with rfl|rfl
  · refine blockEII.fill le_rfl le_rfl le_rfl (by omega) (by omega) (by omega) ?_
    exact paid _ _ _ (by omega)
  have pair := blockFHI.more blockEII
  refine pair.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact paid _ _ _ (by omega)

set_option maxHeartbeats 1000000 in
theorem regular (e f g h i c : ℕ) (p : 2≤c) (q : h+2*i=2*c+2*e+f) :
    Plain e f g h i c := by
  by_cases a : 0<g
  · refine blockG.fill (by omega) (by omega) a (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p q
  have : g=0 := by omega
  subst g
  by_cases x : e=0 ∨ h≤1
  case neg =>
    refine blockEHH.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p (by omega)
  by_cases y : f≤1 ∨ h≤1
  case neg =>
    refine blockFFHH.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p (by omega)
  by_cases z : e≤1 ∨ i≤1
  case neg =>
    refine blockEEII.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p (by omega)
  by_cases r : e=0 ∨ f≤1 ∨ i≤1
  case neg =>
    refine blockEFFII.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p (by omega)
  by_cases s : f≤3 ∨ i≤1
  case neg =>
    refine blockFFFFII.fill (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ p (by omega)
  exact rest e f h i c p q x y z r s
termination_by e+f+g+h+i
decreasing_by all_goals omega


theorem leadG6 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lG : 1≤g) :
    Good e f g h i c 6 := by
  by_cases u : 2≤ i
  · refine goodGIIG.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 1≤ i
  · refine goodGHHIG.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodGHHHHG.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem leadFH5 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lF : 1≤f) (lH : 1≤h) :
    Good e f g h i c 5 := by
  by_cases u : 2≤ i
  · refine goodFHIIF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 1≤ i
  · refine goodFHHHIF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodFHHHHHF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem leadFH7 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lF : 1≤f) (lH : 1≤h) :
    Good e f g h i c 7 := by
  by_cases u : 2≤ i
  · refine goodFHIIH.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 1≤ i
  · refine goodFHHHIH.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodFHHHHHH.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem leadEI4 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lE : 1≤e) (lI : 1≤ i) :
    Good e f g h i c 4 := by
  by_cases u : 3≤ i
  · refine goodEIIIE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 2≤ i
  · refine goodEHHIIE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodEHHHHIE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem leadFFI5 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lF : 2≤f) (lI : 1≤ i) :
    Good e f g h i c 5 := by
  by_cases u : 3≤ i
  · refine goodFFIIIF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 2≤ i
  · refine goodFFHHIIF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodFFHHHHIF.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem leadEHH4 (w : 4≤c) (q : h+2*i=2*c+2*e+f)
    (lE : 1≤e) (lH : 2≤h) :
    Good e f g h i c 4 := by
  by_cases u : 2≤ i
  · refine goodEHHIIE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  by_cases t : 1≤ i
  · refine goodEHHHHIE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)
  · refine goodEHHHHHHE.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    exact regular _ _ _ _ _ _ (by omega) (by omega)

theorem marked (w : 4≤c) (q : h+2*i=2*c+2*e+f) (v : y∈faces e f g h i) :
    Good e f g h i c y := by
  simp only [faces,Multiset.mem_add,Multiset.mem_replicate] at v
  rcases v with (((⟨l,rfl⟩|⟨l,rfl⟩)|⟨l,rfl⟩)|⟨l,rfl⟩)|⟨l,rfl⟩
  · by_cases d : 0< i
    · exact leadEI4 w q (by omega) d
    exact leadEHH4 w q (by omega) (by omega)
  · by_cases d : 0<h
    · exact leadFH5 w q (by omega) d
    exact leadFFI5 w q (by omega) (by omega)
  · exact leadG6 w q (by omega)
  · by_cases d : 2≤h
    · refine goodHHH.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      exact regular _ _ _ _ _ _ (by omega) (by omega)
    exact leadFH7 w q (by omega) (by omega)
  refine goodII.fill (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact regular _ _ _ _ _ _ (by omega) (by omega)


theorem splitY (Y : Bag) (w : ∀ j∈Y,4≤j ∧ j≤8) : ∃ a b g h i, Y=faces a b g h i := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,0,by simp [faces]⟩
  | cons j Y ih =>
    obtain ⟨a,b,g,h,i,rfl⟩ := ih (fun _ v => w _ (Multiset.mem_cons_of_mem v))
    obtain ⟨l,u⟩ := w j (Multiset.mem_cons_self _ _)
    interval_cases j
    · exact ⟨a+1,b,g,h,i,by simp [faces,Multiset.replicate_succ]⟩
    · exact ⟨a,b+1,g,h,i,by simp [faces,Multiset.replicate_succ]⟩
    · exact ⟨a,b,g+1,h,i,by simp [faces,Multiset.replicate_succ]⟩
    · exact ⟨a,b,g,h+1,i,by simp [faces,Multiset.replicate_succ]⟩
    exact ⟨a,b,g,h,i+1,by simp [faces,Multiset.replicate_succ]⟩

theorem splitX (X : Bag) (w : ∀ j∈X,j=2 ∨ j=3) :
    ∃ k, X=Multiset.replicate (X.count 2) 2+Multiset.replicate k 3 := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons j X ih =>
    obtain ⟨k,e⟩ := ih (fun _ v => w _ (Multiset.mem_cons_of_mem v))
    rcases w _ (Multiset.mem_cons_self _ _) with rfl|rfl
    · exact ⟨k,by rw [Multiset.count_cons_self,Multiset.replicate_succ,Multiset.cons_add,←e]⟩
    exact ⟨k+1,by rw [Multiset.count_cons,if_neg (by decide),Nat.add_zero,
      Multiset.replicate_succ,Multiset.add_cons,←e]⟩

theorem upto8 {x y : ℕ} {I J : Bag} (hx : ∀ i∈x ::ₘ I, i=2 ∨ i=3)
    (hy : ∀ j∈y ::ₘ J, 4≤j ∧ j≤8)
    (tw : 4≤(x ::ₘ I).count 2)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum) : P x y I J := by
  obtain ⟨k,f⟩ := splitX _ hx
  obtain ⟨a,b,g,h,i,e⟩ := splitY _ hy
  have m : y∈faces a b g h i := e ▸ Multiset.mem_cons_self _ _
  have r := congrArg Multiset.card f
  have s := congrArg Multiset.sum f
  have t := congrArg Multiset.card e
  have u := congrArg Multiset.sum e
  simp only [faces,Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,
    Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at r s t u
  obtain ⟨Q,v,H⟩ := marked tw (by omega) m x (hx x (Multiset.mem_cons_self _ _))
  unfold Lot twice at H
  rw [show 2*(a+b+g+h+i)=k by omega,←f,←e] at H
  exact H.close v



def Rare (J : Bag) := ∃ Q, (2,8)∈Q ∧ (3,8)∈Q ∧
    Chunk (twice (J.card+2) 4) (8 ::ₘ 5 ::ₘ J) Q

theorem Rare.more {J : Bag} (h : Rare J) : Rare (6 ::ₘ J) := by
  obtain ⟨Q,u,v,p⟩ := h
  have q : Chunk (Multiset.replicate 2 3) ({6} : Bag) ∅ := keyG0
  have w : Chunk _ _ _ := p.append q
  rw [Set.union_empty] at w
  refine ⟨Q,u,v,?_⟩
  unfold twice at *
  rw [Multiset.card_cons, show 2*(J.card+1+2)=2*(J.card+2)+2 by omega,
    Multiset.replicate_add,←add_assoc]
  rw [add_comm _ ({6} : Bag),Multiset.singleton_add] at w
  rw [Multiset.cons_swap 6 8,Multiset.cons_swap 6 5] at w
  exact @w


set_option maxHeartbeats 2400000 in
theorem rareIIJ : Rare (8 ::ₘ 8 ::ₘ 9 ::ₘ 0) := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 3]) (J:=[8, 8, 8, 5, 9]) (Q:=[(2,8),(3,8)]) [8288, 2, 65, 97, 8288, 2, 65, 97, 8288, 2, 97, 5184, 97, 97, 9218, 97, 0, 65, 97] (by decide)
  refine ⟨{z | z∈([(2,8),(3,8)] : List (ℕ × ℕ))},by simp,by simp,?_⟩
  have ex : twice ((8 ::ₘ 8 ::ₘ 9 ::ₘ 0).card+2) 4=([3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : (8 ::ₘ 5 ::ₘ (8 ::ₘ 8 ::ₘ 9 ::ₘ 0))=([8, 8, 8, 5, 9] : List ℕ) := by decide
  rwa [ex,ey]

set_option maxHeartbeats 2400000 in
theorem rareIL : Rare (8 ::ₘ 11 ::ₘ 0) := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 2, 3]) (J:=[8, 8, 5, 11]) (Q:=[(2,8),(3,8)]) [8288, 2, 65, 97, 8288, 2, 97, 5184, 97, 97, 11266, 97, 0, 65, 65, 97] (by decide)
  refine ⟨{z | z∈([(2,8),(3,8)] : List (ℕ × ℕ))},by simp,by simp,?_⟩
  have ex : twice ((8 ::ₘ 11 ::ₘ 0).card+2) 4=([3, 2, 3, 3, 3, 2, 3, 3, 3, 2, 2, 3] : List ℕ) := by decide
  have ey : (8 ::ₘ 5 ::ₘ (8 ::ₘ 11 ::ₘ 0))=([8, 8, 5, 11] : List ℕ) := by decide
  rwa [ex,ey]

set_option maxHeartbeats 2400000 in
theorem rareJK : Rare (9 ::ₘ 10 ::ₘ 0) := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 2, 3]) (J:=[8, 9, 5, 10]) (Q:=[(2,8),(3,8)]) [8288, 2, 65, 97, 9312, 2, 65, 97, 5216, 99, 10242, 65, 97, 1, 65, 97] (by decide)
  refine ⟨{z | z∈([(2,8),(3,8)] : List (ℕ × ℕ))},by simp,by simp,?_⟩
  have ex : twice ((9 ::ₘ 10 ::ₘ 0).card+2) 4=([3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 2, 3] : List ℕ) := by decide
  have ey : (8 ::ₘ 5 ::ₘ (9 ::ₘ 10 ::ₘ 0))=([8, 9, 5, 10] : List ℕ) := by decide
  rwa [ex,ey]

set_option maxHeartbeats 2400000 in
theorem rareN : Rare (13 ::ₘ 0) := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 2, 2, 2, 3, 3]) (J:=[8, 13, 5]) (Q:=[(2,8),(3,8)]) [8288, 2, 65, 97, 13408, 2, 97, 5184, 65, 65, 97, 1, 97] (by decide)
  refine ⟨{z | z∈([(2,8),(3,8)] : List (ℕ × ℕ))},by simp,by simp,?_⟩
  have ex : twice ((13 ::ₘ 0).card+2) 4=([3, 2, 3, 3, 3, 2, 2, 2, 3, 3] : List ℕ) := by decide
  have ey : (8 ::ₘ 5 ::ₘ (13 ::ₘ 0))=([8, 13, 5] : List ℕ) := by decide
  rwa [ex,ey]

def AtLeast (J : Bag) := ∀ j∈J,8≤j
theorem size {J : Bag} (b : AtLeast J) : 8*J.card≤J.sum := by
  induction J using Multiset.induction_on with
  | empty => simp
  | cons i J ih =>
    have := b i (Multiset.mem_cons_self _ _)
    have := ih (fun _ m => b _ (Multiset.mem_cons_of_mem m))
    rw [Multiset.card_cons,Multiset.sum_cons]; omega

theorem excess0 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+0) : J=0 := by
  have := size b
  exact Multiset.card_eq_zero.mp (by omega)
theorem excess1 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+1) : False := by
  have := size b
  have h : J=0 := Multiset.card_eq_zero.mp (by omega)
  simp [h] at e

theorem excess2 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+2) :
    J=(8 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤8 := by omega
    interval_cases i
    · rcases excess0 t (by omega) with rfl; decide
theorem excess3 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+3) :
    J=(9 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤9 := by omega
    interval_cases i
    · exact False.elim (excess1 t (by omega))
    · rcases excess0 t (by omega) with rfl; decide
theorem excess4 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+4) :
    J=(8 ::ₘ 8 ::ₘ 0) ∨ J=(10 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤10 := by omega
    interval_cases i
    · rcases excess2 t (by omega) with rfl; decide
    · exact False.elim (excess1 t (by omega))
    · rcases excess0 t (by omega) with rfl; decide
theorem excess5 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+5) :
    J=(8 ::ₘ 9 ::ₘ 0) ∨ J=(11 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤11 := by omega
    interval_cases i
    · rcases excess3 t (by omega) with rfl; decide
    · rcases excess2 t (by omega) with rfl; decide
    · exact False.elim (excess1 t (by omega))
    · rcases excess0 t (by omega) with rfl; decide
theorem excess6 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+6) :
    J=(8 ::ₘ 8 ::ₘ 8 ::ₘ 0) ∨ J=(8 ::ₘ 10 ::ₘ 0) ∨ J=(9 ::ₘ 9 ::ₘ 0) ∨ J=(12 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤12 := by omega
    interval_cases i
    · rcases excess4 t (by omega) with rfl|rfl <;> decide
    · rcases excess3 t (by omega) with rfl; decide
    · rcases excess2 t (by omega) with rfl; decide
    · exact False.elim (excess1 t (by omega))
    · rcases excess0 t (by omega) with rfl; decide
theorem excess7 {J : Bag} (b : AtLeast J) (e : J.sum=6*J.card+7) :
    J=(8 ::ₘ 8 ::ₘ 9 ::ₘ 0) ∨ J=(8 ::ₘ 11 ::ₘ 0) ∨ J=(9 ::ₘ 10 ::ₘ 0) ∨ J=(13 ::ₘ 0) := by
  induction J using Multiset.induction_on with
  | empty => simp at e
  | cons i J _ =>
    have t : AtLeast J := fun _ m => b _ (Multiset.mem_cons_of_mem m)
    have := size t
    have l := b i (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    have w : i≤13 := by omega
    interval_cases i
    · rcases excess5 t (by omega) with rfl|rfl <;> decide
    · rcases excess4 t (by omega) with rfl|rfl <;> decide
    · rcases excess3 t (by omega) with rfl; decide
    · rcases excess2 t (by omega) with rfl; decide
    · exact False.elim (excess1 t (by omega))
    · rcases excess0 t (by omega) with rfl; decide

theorem rare (J : Bag) (e : J.sum=6*J.card+7) (b : ∀ j∈J,j=6 ∨ 8≤j) : Rare J := by
  by_cases q : 6∈J
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem q
    rw [Multiset.sum_cons,Multiset.card_cons] at e
    exact (rare K (by omega) (fun _ m => b _ (Multiset.mem_cons_of_mem m))).more
  have t : AtLeast J := by
    intro j m
    exact (b j m).resolve_left (fun p => q (p ▸ m))
  rcases excess7 t e with rfl|rfl|rfl|rfl
  · exact rareIIJ
  · exact rareIL
  · exact rareJK
  · exact rareN
termination_by J.card
decreasing_by
  subst_vars
  simp


end Flux.Tape.Refills
namespace Patch
namespace Hinges
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue (readTile)

def stack (c d : ℕ) := Multiset.replicate c 2 + Multiset.replicate d 3
variable {x y a b c d l r s t N : ℕ} {I J A B : Bag}

def Supply (x : ℕ) (I : Bag) (c d a l : ℕ) :=
  ∃ (p : ℕ) (K : Bag), x ::ₘ I = stack c d + (p ::ₘ K) ∧
    a+l ≤ p ∧ (l=1 → ∃ z ∈ K, 3 ≤ z)

theorem Supply.pay (h : Supply x I c d a l) (e : x ::ₘ A = stack c d) :
    Room x I a x A l := by
  obtain ⟨p,K,u,v,w⟩ := h
  have pos : x≠0 := by
    have m : x∈stack c d := e ▸ Multiset.mem_cons_self _ _
    simp only [stack,Multiset.mem_add,Multiset.mem_replicate] at m
    omega
  rw [←e,Multiset.cons_add] at u
  exact provide p K v (by simp [pos]) (by simpa [pos] using ((Multiset.cons_inj_right x).mp u).symm) w

theorem useX (tile : T a b x t A B) (h : Ready x y I J)
    (p : Supply x I c d a l) (u : x ::ₘ A=stack c d)
    (q : Room y J b t B r)
    (pay : (l=2 ∧ r=2) ∨ (l=1 ∧ r=4))
    (bal : let n := A.card + B.card + (if x=0 then 0 else 1) + (if t=0 then 0 else 1)
           0<n ∧ a+x+A.sum=2*n ∧ b+t+B.sum=2*n) : P x y I J :=
  h.use tile (pay.elim Or.inl (fun g => .inr (.inl g))) (p.pay u) q bal

def Stock (x : ℕ) (I : Bag) (c d : ℕ) := x ::ₘ I = stack c d

theorem Stock.take (h : Stock x I c d) {f g : ℕ}
    (cf : f≤c) (dg : g+1≤d) (al : a+l≤3)
    (out : l=1 → g+2≤d) : Supply x I f g a l := by
  refine ⟨3,stack (c-f) (d-g-1),?_,al,?_⟩
  · have eq : d=g+((d-g-1)+1) := by omega
    unfold Stock at h
    rw [h,stack,stack,stack]
    conv => lhs; lhs; rw [← Nat.add_sub_of_le cf,Multiset.replicate_add]
    conv => lhs; rhs; rw [eq,Multiset.replicate_add,Multiset.replicate_succ]
    simp only [Multiset.add_cons]
    apply congrArg (Multiset.cons 3)
    ac_rfl
  intro e
  exact ⟨3,Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by have := out e; omega,rfl⟩)),le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem tilepay42 : T 1 6 2 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4311, 3010, 110, 1210, 2310] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tilepay43 : T 1 6 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actpay4 (hm : 8≤y) (m : x=2 ∨ x=3)
    (p : Supply x I 3 1 1 2) (d : Ready x y I (4 ::ₘ J)) : P x y I (4 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=2) tilepay42 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=2) tilepay43 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tilemin42 : T 1 6 2 4 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4311, 3010, 110, 1210, 2310] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tilemin43 : T 1 6 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actmin4 {N : ℕ} (hm : 8≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 3 1 1 2) (d : Ready x 4 I (N ::ₘ J)) : P x 4 I (N ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=2) tilemin42 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=2) tilemin43 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth452 : T 2 3 2 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [2321, 2420, 4320, 2010, 110, 1310] [42, 40, 32, 31, 30, 22, 21, 20, 11, 10, 1, 0]
    [42, 40, 32, 31, 30, 22, 21, 20, 11, 10, 1, 0] [42, 32, 22, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth453 : T 2 3 3 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [321, 420, 4320, 110, 1210, 2310] [42, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 32, 2, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth45 {N : ℕ} (hm : 7≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 2 2 2 1) (d : Ready x 5 I (N ::ₘ 4 ::ₘ J)) : P x 5 I (N ::ₘ 4 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth452 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth453 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth462 : T 2 4 2 6 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [3421, 3520, 5020, 420, 3110, 1210, 2410] [52, 50, 42, 41, 32, 31, 30, 21, 11, 10, 20, 40, 2, 0]
    [52, 50, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 2, 0] [52, 32, 42, 2, 41, 31, 21, 11, 50, 30, 10, 20, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth463 : T 2 4 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [421, 520, 5120, 1420, 210, 2310, 3410] [52, 50, 42, 41, 12, 10, 40, 31, 30, 21, 20, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [52, 12, 42, 2, 41, 31, 21, 1, 50, 10, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth46 {N : ℕ} (hm : 8≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 3 2 2 1) (d : Ready x 6 I (N ::ₘ 4 ::ₘ J)) : P x 6 I (N ::ₘ 4 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth462 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth463 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth472 : T 2 5 2 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [4521, 4620, 6020, 120, 1520, 4210, 2310, 3510] [62, 60, 52, 51, 42, 41, 40, 31, 21, 20, 30, 50, 12, 10, 2, 0]
    [62, 60, 52, 51, 50, 42, 41, 40, 31, 30, 21, 20, 12, 10, 2, 0] [62, 42, 52, 12, 2, 51, 41, 31, 21, 60, 40, 20, 30, 50, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth473 : T 2 5 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [521, 620, 6120, 1220, 2520, 310, 3410, 4510] [62, 60, 52, 51, 22, 12, 10, 20, 50, 41, 40, 31, 30, 2, 1, 0]
    [62, 60, 52, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [62, 12, 22, 52, 2, 51, 41, 31, 1, 60, 10, 20, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth47 {N : ℕ} (hm : 9≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 4 2 2 1) (d : Ready x 7 I (N ::ₘ 4 ::ₘ J)) : P x 7 I (N ::ₘ 4 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth472 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth473 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tilepay52 : T 1 7 2 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5411, 4010, 110, 1210, 2310, 3410] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tilepay53 : T 1 7 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actpay5 (hm : 9≤y) (m : x=2 ∨ x=3)
    (p : Supply x I 4 1 1 2) (d : Ready x y I (5 ::ₘ J)) : P x y I (5 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=2) tilepay52 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=2) tilepay53 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tilemin52 : T 1 7 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5411, 4010, 110, 1210, 2310, 3410] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tilemin53 : T 1 7 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actmin5 {N : ℕ} (hm : 9≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 4 1 1 2) (d : Ready x 5 I (N ::ₘ J)) : P x 5 I (N ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=2) tilemin52 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=2) tilemin53 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth562 : T 2 3 2 6 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [3421, 3520, 5420, 3010, 110, 1210, 2410] [52, 50, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 1, 0]
    [52, 50, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 1, 0] [52, 42, 32, 41, 31, 21, 11, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth563 : T 2 3 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [421, 520, 5420, 110, 1210, 2310, 3410] [52, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 41, 31, 21, 11, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth56 {N : ℕ} (hm : 7≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 3 2 2 1) (d : Ready x 6 I (N ::ₘ 5 ::ₘ J)) : P x 6 I (N ::ₘ 5 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth562 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth563 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth572 : T 2 4 2 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [4521, 4620, 6020, 520, 4110, 1210, 2310, 3510] [62, 60, 52, 51, 42, 41, 40, 31, 21, 11, 10, 20, 30, 50, 2, 0]
    [62, 60, 52, 51, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 0] [62, 42, 52, 2, 51, 41, 31, 21, 11, 60, 40, 10, 20, 30, 50, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth573 : T 2 4 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [521, 620, 6120, 1520, 210, 2310, 3410, 4510] [62, 60, 52, 51, 12, 10, 50, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [62, 60, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [62, 12, 52, 2, 51, 41, 31, 21, 1, 60, 10, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth57 {N : ℕ} (hm : 8≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 4 2 2 1) (d : Ready x 7 I (N ::ₘ 5 ::ₘ J)) : P x 7 I (N ::ₘ 5 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth572 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth573 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileth582 : T 2 5 2 8 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [5621, 5720, 7020, 120, 1620, 5210, 2310, 3410, 4610] [72, 70, 62, 61, 52, 51, 50, 41, 31, 21, 20, 30, 40, 60, 12, 10, 2, 0]
    [72, 70, 62, 61, 60, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 0] [72, 52, 62, 12, 2, 61, 51, 41, 31, 21, 70, 50, 20, 30, 40, 60, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileth583 : T 2 5 3 8 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [621, 720, 7120, 1220, 2620, 310, 3410, 4510, 5610] [72, 70, 62, 61, 22, 12, 10, 20, 60, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [72, 70, 62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [72, 12, 22, 62, 2, 61, 51, 41, 31, 1, 70, 10, 20, 60, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actth58 {N : ℕ} (hm : 9≤N) (m : x=2 ∨ x=3)
    (p : Supply x I 5 2 2 1) (d : Ready x 8 I (N ::ₘ 5 ::ₘ J)) : P x 8 I (N ::ₘ 5 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileth582 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileth583 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileother52 : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [3520, 5420, 3021, 421, 3101, 1201, 2401] [52, 50, 42, 41, 40, 32, 30, 21, 20, 11, 10, 31, 2, 1]
    [52, 50, 42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1] [52, 42, 32, 2, 41, 21, 11, 31, 1, 50, 40, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileother53 : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [520, 5420, 121, 1421, 201, 2301, 3401] [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 42, 12, 2, 41, 31, 21, 11, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actother5 (hm : 8≤y) (m : x=2 ∨ x=3)
    (p : Supply x I 3 2 2 1) (d : Ready x y I (5 ::ₘ 5 ::ₘ J)) : P x y I (5 ::ₘ 5 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileother52 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileother53 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
set_option maxHeartbeats 1600000 in
theorem tileother72 : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [4520, 4621, 6021, 521, 4101, 1201, 2301, 3501] [62, 61, 52, 50, 42, 41, 40, 31, 21, 11, 10, 20, 30, 51, 2, 1]
    [62, 61, 52, 51, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1] [62, 42, 52, 2, 61, 41, 11, 21, 31, 51, 1, 50, 40, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileother73 : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [520, 621, 6121, 1521, 201, 2301, 3401, 4501] [62, 61, 52, 12, 11, 51, 50, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [62, 61, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [62, 12, 52, 2, 61, 11, 51, 41, 31, 21, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem actother7 (hm : 8≤y) (m : x=2 ∨ x=3)
    (p : Supply x I 4 2 2 1) (d : Ready x y I (5 ::ₘ 7 ::ₘ J)) : P x y I (5 ::ₘ 7 ::ₘ J) := by
  rcases m with rfl|rfl
  · refine useX (r:=4) tileother72 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)
  · refine useX (r:=4) tileother73 d p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y J hm rfl (by simp) (by intro h; omega)

def Special := ∀ {x : ℕ} {I J : Bag}, x=2 ∨ x=3 →
    Stock x I 4 (2*(J.card+2)) → J.sum=6*J.card+7 →
    (∀ j∈J,j=6 ∨ 8≤j) → P x 8 I (5 ::ₘ J)

theorem eight (sp : Special) (m : x=2 ∨ x=3) (p : Stock x I 4 d) (k : 4≤d)
    (lo : Bound 5 J) (r : Ready x 8 I (5 ::ₘ J)) : P x 8 I (5 ::ₘ J) := by
  by_cases a : 5∈J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem a
    exact actother5 le_rfl m (p.take (by decide) (by omega) (by decide) (by intro; omega)) r
  by_cases b : 7∈J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem b
    exact actother7 le_rfl m (p.take (by decide) (by omega) (by decide) (by intro; omega)) r
  have s := r.sx
  have t := r.sy
  unfold Stock at p
  have f := congrArg Multiset.card p
  have g := congrArg Multiset.sum p
  simp only [stack,Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,
    Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at s t f g
  refine sp m ?_ (by omega) ?_
  · rwa [show 2*(J.card+2)=d by omega]
  intro j w
  have := lo j w
  have : j≠5 := by rintro rfl; contradiction
  have : j≠7 := by rintro rfl; contradiction
  omega

theorem middle (sp : Special) (m : x=2 ∨ x=3) (p : Stock x I c d)
    (w : 4≤c) (k : 4≤d) (l : 9≤N) (lo : Bound 5 J) (v : 6≤y) (u : y≤8)
    (r : Ready x y I (N ::ₘ 5 ::ₘ J)) : P x y I (N ::ₘ 5 ::ₘ J) := by
  interval_cases y
  · exact actth56 (by omega) m (p.take (by omega) (by omega) (by decide) (by intro; omega)) r
  · exact actth57 (by omega) m (p.take (by omega) (by omega) (by decide) (by intro; omega)) r
  by_cases q : 5≤c
  · exact actth58 l m (p.take q (by omega) (by decide) (by intro; omega)) r
  have : c=4 := by omega
  subst c
  rw [Multiset.cons_swap N 5] at r ⊢
  exact eight sp m p k (by simp [Bound]; exact ⟨by omega,lo⟩) r

theorem thFour (m : x=2 ∨ x=3) (p : Stock x I c d)
    (w : 4≤c) (k : 4≤d) (l : 9≤N) (v : 5≤y) (u : y≤7)
    (r : Ready x y I (N ::ₘ 4 ::ₘ J)) : P x y I (N ::ₘ 4 ::ₘ J) := by
  interval_cases y
  · exact actth45 (by omega) m (p.take (by omega) (by omega) (by decide) (by intro; omega)) r
  · exact actth46 (by omega) m (p.take (by omega) (by omega) (by decide) (by intro; omega)) r
  exact actth47 l m (p.take w (by omega) (by decide) (by intro; omega)) r

theorem tall (sp : Special) (m : x=2 ∨ x=3) (p : Stock x I c d) (w : 4≤c) (k : 4≤d)
    (l : 4≤y) (b : Bound 4 J) (min : ∃ j∈y ::ₘ J,j≤5) (max : Enough 9 (y ::ₘ J))
    (r : Ready x y I J) : P x y I J := by
  have p4 : Supply x I 3 1 1 2 := p.take (by omega) (by omega) (by decide) (by intro; omega)
  have p5 : Supply x I 4 1 1 2 := p.take w (by omega) (by decide) (by intro; omega)
  by_cases f : y=4
  · subst y
    obtain ⟨N,t,u⟩ := max
    obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp t).resolve_left (by omega))
    exact actmin4 (by omega) m p4 r
  by_cases a : 4∈J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem a
    by_cases q : 8≤y
    · exact actpay4 q m p4 r
    obtain ⟨N,t,u⟩ := max
    simp only [Multiset.mem_cons] at t
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ((t.resolve_left (by omega)).resolve_left (by omega))
    rw [Multiset.cons_swap 4 N] at r ⊢
    exact thFour m p w k u (by omega) (by omega) r
  have b5 : Bound 5 J := by
    intro j h
    have := b j h
    have : j≠4 := by rintro rfl; contradiction
    omega
  by_cases g : y=5
  · subst y
    obtain ⟨N,t,u⟩ := max
    obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp t).resolve_left (by omega))
    exact actmin5 u m p5 r
  obtain ⟨j,h,s⟩ := min
  have z := (Multiset.mem_cons.mp h).resolve_left (by omega)
  have eq := le_antisymm s (b5 j z)
  subst j
  obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem z
  by_cases q : 9≤y
  · exact actpay5 q m p5 r
  obtain ⟨N,t,u⟩ := max
  simp only [Multiset.mem_cons] at t
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ((t.resolve_left (by omega)).resolve_left (by omega))
  rw [Multiset.cons_swap 5 N] at r ⊢
  exact middle sp m p w k u (fun i h => b5 i (by simp [h])) (by omega) (by omega) r


theorem rareUse : Special := by
  intro x I J hx h w b
  obtain ⟨Q,u,v,q⟩ := Flux.Tape.Refills.rare J w b
  change x ::ₘ I=Flux.Tape.Refills.twice (J.card+2) 4 at h
  rw [←h] at q
  exact q.close (hx.elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ v))

theorem all {x y : ℕ} {I J : Bag} (hx : ∀ i∈x ::ₘ I,i=2 ∨ i=3)
    (l : 4≤y) (b : Bound 4 J) (w : 4≤(x ::ₘ I).count 2)
    (lo : ∃ i∈y ::ₘ J,i≤5) (r : Ready x y I J) : P x y I J := by
  by_cases q : Enough 9 (y ::ₘ J)
  · obtain ⟨d,e⟩ := Flux.Tape.Refills.splitX _ hx
    have card := congrArg Multiset.card e
    have sum := congrArg Multiset.sum e
    simp only [Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,
      Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at card sum
    have : 1≤J.card := by
      by_contra h
      have h := Multiset.card_eq_zero.mp (show J.card=0 by omega)
      subst J
      simp [Enough] at q lo
      omega
    have := r.sx
    exact tall rareUse (hx _ (Multiset.mem_cons_self _ _)) e w (by omega) l b lo q r
  refine Flux.Tape.Refills.upto8 hx ?_ w r.sx r.sy
  intro j h
  exact ⟨(Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ l) (b _),by have := ceiling q j h; omega⟩
end Hinges
end Patch

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro x y I J ih hx hy hi hj sx sy _ lo _ w b
  refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.Patch.Hinges.all ?_ hy hj w lo
    ⟨?_,hi,fun i m => by have := hj _ m; omega,sx,sy⟩
  · intro i m
    have h : 2≤ i := (Multiset.mem_cons.mp m).elim (fun e => e.symm ▸ hx) (hi _)
    have := b i m
    omega
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i m => Nat.le_trans (by decide : 1≤2) (hk i m))
    (fun i m => Nat.le_trans (by decide : 1≤2) (hl i m))
