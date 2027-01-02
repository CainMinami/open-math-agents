import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
# A two and a three, with face degrees between four and eight

Strip off neutral groups and single payments, preserving the marked
face. Under the two sum identities there are forty terminal requests
up to the choice of vertex mark. Eight use exceptions. Reinstating
any removed group except the hexagon resolves those exceptions.
The remaining profiles use reflected periods or contradict the low
face hypothesis.

The signed strip method and search build on the work of gp1 and gp4.
The proof of reflection at longer boundaries adapts gp4's method.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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

end Tape
end Flux
namespace Flux.Tape
open Band
namespace Bounded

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


set_option maxHeartbeats 2500000 in
theorem verifyEEEEIIIII0 : Lot 4 0 0 0 5 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 8, 4, 8, 4, 4, 4, 8]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 8289, 97, 8289, 97, 4098, 101, 97, 8196, 97, 99, 4165, 103, 4102, 97, 0, 101, 3, 99, 4192, 8194, 101, 99, 3, 3, 97] (by decide)
  unfold Lot
  have ex : twice (4+0+0+0+5) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 4 0 0 0 5 = ([8, 8, 8, 4, 8, 4, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEEEIIIIIE : Good 4 0 0 0 5 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEEEIIIII0⟩
  · exact ⟨_,by simp,verifyEEEEIIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEEFFIIIII0 : Lot 3 2 0 0 5 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 4, 8, 8, 8, 4, 5, 5, 4, 8]) (Q:=[(2, 4), (3, 4)]) [8288, 2, 97, 4192, 99, 8257, 4, 97, 0, 97, 8288, 2, 97, 8289, 97, 4192, 5122, 99, 99, 99, 5124, 101, 97, 4096, 101, 8196, 97, 0, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (3+2+0+0+5) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 3 2 0 0 5 = ([8, 4, 8, 8, 8, 4, 5, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEEFFIIIIIE : Good 3 2 0 0 5 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEEFFIIIII0⟩
  · exact ⟨_,by simp,verifyEEEFFIIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEEHHHHII0 : Lot 3 0 0 4 2 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 4, 7, 7, 8, 4, 7, 4, 8]) (Q:=[(2, 4), (3, 4)]) [7265, 1, 97, 4192, 99, 7170, 97, 0, 97, 7265, 1, 97, 8289, 97, 4096, 97, 97, 7168, 99, 97, 4162, 101, 8196, 101, 97, 0, 3, 97] (by decide)
  unfold Lot
  have ex : twice (3+0+0+4+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 3 0 0 4 2 = ([7, 4, 7, 7, 8, 4, 7, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEEHHHHIIE : Good 3 0 0 4 2 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEEHHHHII0⟩
  · exact ⟨_,by simp,verifyEEEHHHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEEHHIII0 : Lot 3 0 0 2 3 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 4, 8, 7, 4, 8, 4, 7]) (Q:=[(2, 4), (3, 4)]) [8288, 2, 97, 4192, 99, 8257, 4, 97, 0, 97, 7265, 1, 97, 4193, 97, 8192, 99, 1, 97, 4193, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (3+0+0+2+3) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 3 0 0 2 3 = ([8, 4, 8, 7, 4, 8, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEEHHIIIE : Good 3 0 0 2 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEEHHIII0⟩
  · exact ⟨_,by simp,verifyEEEHHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEFFFFIIIII0 : Lot 2 4 0 0 5 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 4, 8, 5, 5, 8, 5, 5, 4, 8]) (Q:=[(2, 4), (3, 4)]) [8288, 2, 97, 8288, 99, 4162, 1, 97, 0, 97, 8288, 2, 97, 5216, 99, 5218, 101, 8194, 101, 97, 5120, 101, 97, 5120, 101, 4100, 99, 99, 99, 8194, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+4+0+0+5) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 4 0 0 5 = ([8, 8, 4, 8, 5, 5, 8, 5, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEFFFFIIIIIE : Good 2 4 0 0 5 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFFFFIIIII0⟩
  · exact ⟨_,by simp,verifyEEFFFFIIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEFFHHHHII0 : Lot 2 2 0 4 2 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 5, 4, 8, 7, 4, 7, 7, 5, 7]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 5217, 97, 4194, 101, 8196, 97, 99, 7170, 1, 99, 97, 4193, 97, 7264, 71, 6, 101, 7170, 1, 97, 97, 5120, 97, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+2+0+4+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 2 0 4 2 = ([8, 5, 4, 8, 7, 4, 7, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEFFHHHHIIE : Good 2 2 0 4 2 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFFHHHHII0⟩
  · exact ⟨_,by simp,verifyEEFFHHHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEFFHHIII0 : Lot 2 2 0 2 3 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 5, 5, 8, 7, 8, 8, 4, 4]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 5217, 97, 5120, 99, 97, 8192, 97, 0, 97, 7265, 97, 8192, 97, 97, 8288, 101, 4163, 103, 97, 4096, 6, 97, 3, 2, 97] (by decide)
  unfold Lot
  have ex : twice (2+2+0+2+3) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 2 0 2 3 = ([7, 5, 5, 8, 7, 8, 8, 4, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEFFHHIIIE : Good 2 2 0 2 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFFHHIII0⟩
  · exact ⟨_,by simp,verifyEEFFHHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEFFIIII0 : Lot 2 2 0 0 4 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 8, 4, 5, 5, 4, 8]) (Q:=[(2, 8), (3, 8)]) [8289, 1, 65, 97, 8288, 2, 97, 8289, 97, 4194, 101, 5124, 97, 5120, 97, 97, 97, 4100, 97, 8192, 97, 99, 3, 2, 97] (by decide)
  unfold Lot
  have ex : twice (2+2+0+0+4) 1 = ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 2 0 0 4 = ([8, 8, 8, 4, 5, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEFFIIIII : Good 2 2 0 0 4 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFFIIII0⟩
  · exact ⟨_,by simp,verifyEEFFIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEFHIII0 : Lot 2 1 0 1 3 1 {z | z∈([(2, 7), (3, 4), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 8, 5, 4, 4, 8]) (Q:=[(2, 7), (3, 4), (3, 7)]) [7264, 2, 97, 8256, 99, 1, 97, 8288, 99, 5122, 99, 97, 4195, 97, 4098, 101, 97, 8192, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+1+0+1+3) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 1 0 1 3 = ([7, 8, 8, 5, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEEFHIII1 : Lot 2 1 0 1 3 1 {z | z∈([(2, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 5, 8, 7, 4, 8, 4]) (Q:=[(2, 4)]) [8289, 1, 97, 5217, 97, 8289, 7172, 101, 99, 4096, 69, 99, 97, 0, 99, 8289, 4100, 99, 0, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (2+1+0+1+3) 1 = ([3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 1 0 1 3 = ([8, 5, 8, 7, 4, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEFHIIIE : Good 2 1 0 1 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFHIII1⟩
  · exact ⟨_,by simp,verifyEEFHIII0⟩
theorem leadEEFHIIIH : Good 2 1 0 1 3 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEFHIII0⟩
  · exact ⟨_,by simp,verifyEEFHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEGHHII0 : Lot 2 0 1 2 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 6, 7, 8, 4, 4, 8]) (Q:=[(2, 6), (3, 6)]) [7265, 1, 97, 6241, 97, 7168, 99, 97, 8257, 4, 97, 97, 4193, 97, 4096, 101, 97, 8194, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+1+2+2) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 1 2 2 = ([7, 6, 7, 8, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEGHHIIG : Good 2 0 1 2 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEGHHII0⟩
  · exact ⟨_,by simp,verifyEEGHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEGIII0 : Lot 2 0 1 0 3 1 {z | z∈([(2, 4), (3, 4), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 4, 6, 8, 4]) (Q:=[(2, 4), (3, 4), (3, 6)]) [8288, 2, 97, 8288, 99, 4160, 101, 6148, 97, 0, 97, 97, 8289, 97, 4096, 1, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+1+0+3) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 1 0 3 = ([8, 8, 4, 6, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEEGIII1 : Lot 2 0 1 0 3 1 {z | z∈([(2, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 6, 4, 4, 8]) (Q:=[(2, 6)]) [8289, 1, 97, 8289, 97, 6208, 1, 99, 97, 4192, 4098, 99, 99, 99, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+1+0+3) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 1 0 3 = ([8, 8, 6, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEGIIIE : Good 2 0 1 0 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEGIII0⟩
  · exact ⟨_,by simp,verifyEEGIII0⟩
theorem leadEEGIIIG : Good 2 0 1 0 3 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEGIII1⟩
  · exact ⟨_,by simp,verifyEEGIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEHHHHHH0 : Lot 2 0 0 6 0 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 7, 7, 4, 7, 7, 4, 7]) (Q:=[(2, 4), (3, 4)]) [7265, 1, 97, 7265, 97, 7168, 97, 97, 4192, 69, 101, 7168, 4, 99, 97, 7168, 97, 97, 4098, 97, 97, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+0+6+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 0 6 0 = ([7, 7, 7, 4, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEHHHHHHE : Good 2 0 0 6 0 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEHHHHHH0⟩
  · exact ⟨_,by simp,verifyEEHHHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEHHHHI0 : Lot 2 0 0 4 1 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[7, 8, 4, 7, 7, 4, 7]) (Q:=[(2, 4), (3, 4)]) [7265, 1, 97, 8288, 99, 4098, 99, 97, 7170, 97, 97, 7267, 97, 4098, 101, 65, 4, 99, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+0+4+1) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 0 4 1 = ([7, 8, 4, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEHHHHIE : Good 2 0 0 4 1 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEHHHHI0⟩
  · exact ⟨_,by simp,verifyEEHHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEHHIII0 : Lot 2 0 0 2 3 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 8, 8, 8, 4, 4, 7]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 8256, 99, 1, 97, 8289, 97, 8192, 99, 97, 4194, 101, 4160, 1, 99, 0, 99, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+0+2+3) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 0 2 3 = ([7, 8, 8, 8, 4, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEHHIIIE : Good 2 0 0 2 3 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEHHIII0⟩
  · exact ⟨_,by simp,verifyEEHHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEEIIII0 : Lot 2 0 0 0 4 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 8, 4, 4, 8]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 8256, 97, 97, 8194, 97, 97, 4160, 101, 97, 4100, 97, 99, 8192, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (2+0+0+0+4) 2 = ([3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 2 0 0 0 4 = ([8, 8, 8, 4, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEEIIIIE : Good 2 0 0 0 4 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEEIIII0⟩
  · exact ⟨_,by simp,verifyEEIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFFFFFIIIII0 : Lot 1 6 0 0 5 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 4, 5, 8, 5, 8, 5, 5, 5, 5, 8]) (Q:=[(2, 4), (3, 4)]) [8288, 2, 97, 8289, 97, 4162, 101, 97, 5122, 1, 99, 97, 8192, 99, 1, 97, 5216, 99, 8194, 99, 97, 5120, 99, 97, 5216, 101, 5124, 101, 5124, 99, 99, 99, 8196, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+6+0+0+5) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 6 0 0 5 = ([8, 8, 4, 5, 8, 5, 8, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFFFFFIIIIIE : Good 1 6 0 0 5 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFFFFIIIII0⟩
  · exact ⟨_,by simp,verifyEFFFFFFIIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFFFHHHHII0 : Lot 1 4 0 4 2 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[8, 5, 5, 7, 7, 5, 5, 7, 8, 4, 7]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 5217, 97, 5218, 101, 7172, 97, 99, 7172, 101, 5124, 99, 97, 97, 5221, 7174, 103, 8198, 97, 99, 101, 99, 4102, 103, 65, 6, 4, 99, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+4+0+4+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 4 0 4 2 = ([8, 5, 5, 7, 7, 5, 5, 7, 8, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFFFHHHHIIE : Good 1 4 0 4 2 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFFHHHHII0⟩
  · exact ⟨_,by simp,verifyEFFFFHHHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFFFHHIII0 : Lot 1 4 0 2 3 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 8, 4, 5, 5, 5, 8, 5, 7]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 8289, 97, 8192, 97, 97, 4160, 101, 97, 5124, 101, 97, 5217, 5126, 103, 8198, 103, 5, 101, 97, 97, 5124, 1, 97, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+4+0+2+3) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 4 0 2 3 = ([7, 8, 8, 4, 5, 5, 5, 8, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFFFHHIIIE : Good 1 4 0 2 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFFHHIII0⟩
  · exact ⟨_,by simp,verifyEFFFFHHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFFFIIII0 : Lot 1 4 0 0 4 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 4, 8, 5, 5, 5, 5, 8]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 97, 8257, 99, 97, 4096, 99, 97, 8194, 97, 97, 5122, 97, 97, 5218, 101, 5124, 97, 99, 5124, 101, 8196, 97, 99, 3, 2, 97] (by decide)
  unfold Lot
  have ex : twice (1+4+0+0+4) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 4 0 0 4 = ([8, 8, 4, 8, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFFFIIIII : Good 1 4 0 0 4 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFFIIII0⟩
  · exact ⟨_,by simp,verifyEFFFFIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFFHIII0 : Lot 1 3 0 1 3 1 {z | z∈([(2, 4), (3, 4), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 5, 8, 4, 5, 8]) (Q:=[(2, 4), (3, 4), (3, 7)]) [7264, 2, 97, 8289, 97, 5120, 99, 97, 5218, 8194, 101, 97, 97, 4196, 71, 103, 5120, 1, 101, 99, 8192, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+3+0+1+3) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 3 0 1 3 = ([7, 8, 5, 5, 8, 4, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEFFFHIII1 : Lot 1 3 0 1 3 1 {z | z∈([(2, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 8, 5, 4, 5, 5, 8]) (Q:=[(2, 7)]) [7265, 1, 97, 8257, 97, 0, 97, 8288, 99, 5122, 99, 97, 4192, 101, 5124, 97, 5120, 101, 97, 97, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+3+0+1+3) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 3 0 1 3 = ([7, 8, 8, 5, 4, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFFHIIIE : Good 1 3 0 1 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFHIII0⟩
  · exact ⟨_,by simp,verifyEFFFHIII0⟩
theorem leadEFFFHIIIH : Good 1 3 0 1 3 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFFHIII1⟩
  · exact ⟨_,by simp,verifyEFFFHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFGHHII0 : Lot 1 2 1 2 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 6, 5, 8, 5, 7, 4, 7]) (Q:=[(2, 6), (3, 6)]) [8288, 2, 97, 6208, 97, 97, 5122, 97, 97, 8194, 99, 1, 97, 5216, 99, 7170, 97, 97, 4098, 99, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+1+2+2) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 1 2 2 = ([8, 6, 5, 8, 5, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFGHHIIG : Good 1 2 1 2 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFGHHII0⟩
  · exact ⟨_,by simp,verifyEFFGHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFGIII0 : Lot 1 2 1 0 3 1 {z | z∈([(2, 4), (3, 4), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[8, 6, 8, 5, 5, 4, 8]) (Q:=[(2, 4), (3, 4), (3, 6)]) [8288, 2, 97, 6240, 99, 8288, 101, 5124, 101, 97, 5220, 103, 4098, 103, 65, 6, 101, 8194, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+1+0+3) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 1 0 3 = ([8, 6, 8, 5, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEFFGIII1 : Lot 1 2 1 0 3 1 {z | z∈([(2, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 6, 8, 5, 4, 5, 8]) (Q:=[(2, 6)]) [8288, 2, 97, 6209, 99, 97, 8192, 99, 97, 5120, 99, 97, 4192, 101, 5124, 101, 97, 8192, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+1+0+3) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 1 0 3 = ([8, 6, 8, 5, 4, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFGIIIE : Good 1 2 1 0 3 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFGIII0⟩
  · exact ⟨_,by simp,verifyEFFGIII0⟩
theorem leadEFFGIIIG : Good 1 2 1 0 3 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFGIII1⟩
  · exact ⟨_,by simp,verifyEFFGIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFHHHHHH0 : Lot 1 2 0 6 0 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 5, 7, 7, 5, 7, 7, 4, 7]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 5216, 99, 7170, 97, 97, 7170, 99, 97, 5217, 7172, 97, 97, 97, 7269, 97, 4100, 65, 101, 0, 4, 99, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+6+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 6 0 = ([7, 5, 7, 7, 5, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFHHHHHHE : Good 1 2 0 6 0 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFHHHHHH0⟩
  · exact ⟨_,by simp,verifyEFFHHHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFHHHHI0 : Lot 1 2 0 4 1 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 5, 7, 5, 7, 7, 4, 8]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 5216, 99, 7170, 99, 97, 5120, 99, 97, 7266, 7170, 97, 0, 99, 97, 4162, 101, 97, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+4+1) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 4 1 = ([7, 5, 7, 5, 7, 7, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFHHHHIE : Good 1 2 0 4 1 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFHHHHI0⟩
  · exact ⟨_,by simp,verifyEFFHHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFHHII0 : Lot 1 2 0 2 2 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 5, 8, 4, 5, 7]) (Q:=[(2, 8), (3, 8)]) [8289, 1, 65, 97, 7264, 2, 97, 5217, 97, 8192, 97, 97, 4098, 97, 97, 5120, 99, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+2+2) 1 = ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 2 2 = ([8, 7, 5, 8, 4, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFHHIII : Good 1 2 0 2 2 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFHHII0⟩
  · exact ⟨_,by simp,verifyEFFHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFHHIII0 : Lot 1 2 0 2 3 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 8, 5, 8, 4, 5, 7]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 65, 97, 7264, 2, 97, 8289, 97, 5120, 99, 97, 8289, 97, 4096, 69, 101, 0, 99, 5120, 97, 97, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+2+3) 2 = ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 2 3 = ([8, 7, 8, 5, 8, 4, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFHHIIIE : Good 1 2 0 2 3 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFHHIII0⟩
  · exact ⟨_,by simp,verifyEFFHHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFIII0 : Lot 1 2 0 0 3 1 {z | z∈([(2, 5), (3, 5)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 5, 5, 4, 8]) (Q:=[(2, 5), (3, 5)]) [8289, 1, 97, 8289, 97, 5185, 4, 97, 97, 5120, 97, 97, 4194, 8194, 101, 97, 0, 3, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+0+3) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 0 3 = ([8, 8, 5, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFIIIF : Good 1 2 0 0 3 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFIII0⟩
  · exact ⟨_,by simp,verifyEFFIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFFIIII0 : Lot 1 2 0 0 4 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[8, 5, 8, 8, 5, 4, 8]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 5185, 97, 97, 8194, 97, 0, 97, 8289, 97, 5120, 99, 97, 4195, 65, 8194, 97, 0, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+2+0+0+4) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 2 0 0 4 = ([8, 5, 8, 8, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFFIIIIE : Good 1 2 0 0 4 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFFIIII0⟩
  · exact ⟨_,by simp,verifyEFFIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFGHII0 : Lot 1 1 1 1 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 6, 8, 4]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 8288, 99, 5122, 99, 97, 6210, 1, 97, 97, 8290, 101, 4098, 1, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+1+1+2) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 1 1 2 = ([7, 8, 5, 6, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFGHIIG : Good 1 1 1 1 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFGHII0⟩
  · exact ⟨_,by simp,verifyEFGHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFHHHHH0 : Lot 1 1 0 5 0 1 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[7, 5, 7, 7, 4, 7, 7]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 5217, 97, 7168, 99, 97, 7168, 97, 97, 4194, 7170, 99, 99, 67, 4, 99, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+0+5+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 0 5 0 = ([7, 5, 7, 7, 4, 7, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFHHHHHE : Good 1 1 0 5 0 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHHHHH0⟩
  · exact ⟨_,by simp,verifyEFHHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFHHHI0 : Lot 1 1 0 3 1 1 {z | z∈([(2, 4), (2, 7), (3, 4), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 5, 7, 7, 4, 8]) (Q:=[(2, 4), (2, 7), (3, 4), (3, 7)]) [7264, 2, 97, 5216, 99, 7170, 99, 97, 7168, 99, 97, 4162, 97, 99, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+0+3+1) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 0 3 1 = ([7, 5, 7, 7, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFHHHIE : Good 1 1 0 3 1 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHHHI0⟩
  · exact ⟨_,by simp,verifyEFHHHI0⟩
theorem leadEFHHHIH : Good 1 1 0 3 1 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHHHI0⟩
  · exact ⟨_,by simp,verifyEFHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEFHII0 : Lot 1 1 0 1 2 1 {z | z∈([(2, 5), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 8, 4, 5, 8]) (Q:=[(2, 5), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8)]) [7264, 2, 97, 8288, 99, 4098, 97, 97, 5120, 99, 97, 8259, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+0+1+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 0 1 2 = ([7, 8, 4, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEFHII1 : Lot 1 1 0 1 2 1 {z | z∈([(2, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 8, 5, 4, 8]) (Q:=[(2, 4)]) [7264, 2, 97, 8289, 97, 5120, 99, 97, 4161, 101, 97, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+0+1+2) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 0 1 2 = ([7, 8, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEFHII2 : Lot 1 1 0 1 2 1 {z | z∈([(2, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 5, 4, 8]) (Q:=[(2, 7)]) [8288, 2, 97, 7232, 99, 97, 5120, 97, 97, 4194, 8194, 99, 3, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+1+0+1+2) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 1 0 1 2 = ([8, 7, 5, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEFHIIE : Good 1 1 0 1 2 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHII1⟩
  · exact ⟨_,by simp,verifyEFHII0⟩
theorem leadEFHIIF : Good 1 1 0 1 2 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHII0⟩
  · exact ⟨_,by simp,verifyEFHII0⟩
theorem leadEFHIIH : Good 1 1 0 1 2 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHII2⟩
  · exact ⟨_,by simp,verifyEFHII0⟩
theorem leadEFHIII : Good 1 1 0 1 2 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEFHII0⟩
  · exact ⟨_,by simp,verifyEFHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEGHHHH0 : Lot 1 0 1 4 0 1 {z | z∈([(2, 4), (3, 4), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3]) (J:=[7, 7, 7, 4, 6, 7]) (Q:=[(2, 4), (3, 4), (3, 6)]) [7264, 2, 97, 7265, 97, 7168, 99, 97, 4194, 69, 101, 6144, 4, 97, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+1+4+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 1 4 0 = ([7, 7, 7, 4, 6, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEGHHHH1 : Lot 1 0 1 4 0 1 {z | z∈([(2, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 6, 7, 7, 4, 7]) (Q:=[(2, 6)]) [7265, 1, 97, 6240, 99, 7170, 67, 97, 97, 7170, 97, 97, 4098, 97, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+1+4+0) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 1 4 0 = ([7, 6, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEGHHHHE : Good 1 0 1 4 0 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEGHHHH0⟩
  · exact ⟨_,by simp,verifyEGHHHH0⟩
theorem leadEGHHHHG : Good 1 0 1 4 0 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEGHHHH1⟩
  · exact ⟨_,by simp,verifyEGHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEGHHI0 : Lot 1 0 1 2 1 1 {z | z∈([(2, 4), (3, 4), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 6, 7, 4, 8]) (Q:=[(2, 4), (3, 4), (3, 6)]) [7264, 2, 97, 6240, 99, 7170, 99, 97, 4163, 101, 97, 8196, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+1+2+1) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 1 2 1 = ([7, 6, 7, 4, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyEGHHI1 : Lot 1 0 1 2 1 1 {z | z∈([(2, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 6, 7, 4, 7]) (Q:=[(2, 6)]) [8289, 1, 97, 6209, 99, 97, 7168, 99, 97, 4096, 97, 97, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+1+2+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 1 2 1 = ([8, 6, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEGHHIE : Good 1 0 1 2 1 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEGHHI0⟩
  · exact ⟨_,by simp,verifyEGHHI0⟩
theorem leadEGHHIG : Good 1 0 1 2 1 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEGHHI1⟩
  · exact ⟨_,by simp,verifyEGHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEGII0 : Lot 1 0 1 0 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3]) (J:=[8, 6, 8, 4]) (Q:=[(2, 6), (3, 6)]) [8288, 2, 97, 6240, 99, 8290, 101, 4098, 101, 65, 4, 3, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+1+0+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : faces 1 0 1 0 2 = ([8, 6, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEGIIG : Good 1 0 1 0 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEGII0⟩
  · exact ⟨_,by simp,verifyEGII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEHHHHHH0 : Lot 1 0 0 6 0 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 7, 7, 7, 4, 7]) (Q:=[(2, 4), (3, 4)]) [7265, 1, 97, 7265, 97, 7168, 65, 99, 97, 7265, 97, 7168, 101, 97, 4096, 69, 97, 3, 99, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+6+0) 2 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 6 0 = ([7, 7, 7, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEHHHHHHE : Good 1 0 0 6 0 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEHHHHHH0⟩
  · exact ⟨_,by simp,verifyEHHHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEHHHHI0 : Lot 1 0 0 4 1 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[8, 7, 7, 7, 4, 7]) (Q:=[(2, 4), (3, 4)]) [8289, 1, 97, 7233, 97, 97, 7170, 99, 97, 7264, 101, 4098, 69, 101, 0, 99, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+4+1) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 4 1 = ([8, 7, 7, 7, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEHHHHIE : Good 1 0 0 4 1 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEHHHHI0⟩
  · exact ⟨_,by simp,verifyEHHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEHHI0 : Lot 1 0 0 2 1 1 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 4, 7]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 8257, 97, 0, 97, 4192, 99, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+2+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 2 1 = ([7, 8, 4, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEHHIH : Good 1 0 0 2 1 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEHHI0⟩
  · exact ⟨_,by simp,verifyEHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEHHII0 : Lot 1 0 0 2 2 2 {z | z∈([(2, 4), (3, 4)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 7, 8, 8, 4]) (Q:=[(2, 4), (3, 4)]) [7264, 2, 97, 7232, 97, 0, 97, 8288, 2, 97, 8288, 99, 4163, 4, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+2+2) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 2 2 = ([7, 7, 8, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEHHIIE : Good 1 0 0 2 2 2 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEHHII0⟩
  · exact ⟨_,by simp,verifyEHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyEII0 : Lot 1 0 0 0 2 1 {z | z∈([(2, 4), (2, 8), (3, 4), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3]) (J:=[8, 8, 4]) (Q:=[(2, 4), (2, 8), (3, 4), (3, 8)]) [8288, 2, 97, 8289, 97, 4160, 1, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (1+0+0+0+2) 1 = ([3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 1 0 0 0 2 = ([8, 8, 4] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadEIIE : Good 1 0 0 0 2 1 4 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEII0⟩
  · exact ⟨_,by simp,verifyEII0⟩
theorem leadEIII : Good 1 0 0 0 2 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyEII0⟩
  · exact ⟨_,by simp,verifyEII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFFFIIII0 : Lot 0 6 0 0 4 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 5, 8, 5, 5, 5, 5, 5, 8]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 65, 97, 8289, 1, 97, 5216, 99, 8289, 97, 5120, 101, 97, 5120, 101, 5124, 101, 99, 99, 5120, 101, 97, 5122, 101, 8196, 99, 0, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+6+0+0+4) 1 = ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 6 0 0 4 = ([8, 8, 5, 8, 5, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFFFIIIII : Good 0 6 0 0 4 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFFFIIII0⟩
  · exact ⟨_,by simp,verifyFFFFFFIIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFFHIII0 : Lot 0 5 0 1 3 1 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 8, 5, 5, 5, 5, 8]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 8257, 99, 1, 97, 5216, 99, 8194, 99, 97, 5120, 99, 97, 5216, 101, 5124, 97, 99, 5124, 101, 97, 8194, 4, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+5+0+1+3) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 5 0 1 3 = ([7, 8, 5, 8, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFFHIIIH : Good 0 5 0 1 3 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFFHIII0⟩
  · exact ⟨_,by simp,verifyFFFFFHIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFGHHII0 : Lot 0 4 1 2 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 5, 7, 8, 6, 5, 5, 5, 8]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 5216, 99, 7170, 99, 97, 8192, 97, 97, 6210, 1, 99, 97, 5216, 101, 5122, 101, 97, 5120, 101, 97, 8192, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+4+1+2+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 4 1 2 2 = ([7, 5, 7, 8, 6, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFGHHIIG : Good 0 4 1 2 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFGHHII0⟩
  · exact ⟨_,by simp,verifyFFFFGHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFGIII0 : Lot 0 4 1 0 3 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 6, 8, 5, 5, 5, 5, 8]) (Q:=[(2, 6), (3, 6)]) [8288, 2, 97, 6208, 97, 97, 8194, 99, 97, 5120, 97, 97, 5218, 101, 5124, 101, 97, 5122, 97, 99, 8194, 1, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+4+1+0+3) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 4 1 0 3 = ([8, 6, 8, 5, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFGIIIG : Good 0 4 1 0 3 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFGIII0⟩
  · exact ⟨_,by simp,verifyFFFFGIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFHHII0 : Lot 0 4 0 2 2 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 5, 8, 5, 5, 7]) (Q:=[(2, 8), (3, 8)]) [7264, 2, 97, 8256, 97, 0, 97, 5216, 99, 5122, 99, 97, 8192, 97, 0, 97, 5216, 99, 5122, 97, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+4+0+2+2) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 4 0 2 2 = ([7, 8, 5, 5, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFHHIII : Good 0 4 0 2 2 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFHHII0⟩
  · exact ⟨_,by simp,verifyFFFFHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFFIII0 : Lot 0 4 0 0 3 1 {z | z∈([(2, 5), (3, 5)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3]) (J:=[8, 5, 5, 8, 5, 5, 8]) (Q:=[(2, 5), (3, 5)]) [8288, 2, 97, 5216, 99, 5216, 101, 8196, 101, 5124, 101, 97, 97, 5120, 97, 8192, 97, 99, 67, 5, 2, 97] (by decide)
  unfold Lot
  have ex : twice (0+4+0+0+3) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 4 0 0 3 = ([8, 5, 5, 8, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFFIIIF : Good 0 4 0 0 3 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFFIII0⟩
  · exact ⟨_,by simp,verifyFFFFIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFGHII0 : Lot 0 3 1 1 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 6, 5, 8, 5, 5, 7]) (Q:=[(2, 6), (3, 6)]) [8289, 1, 97, 6209, 99, 97, 5120, 97, 97, 8194, 99, 1, 97, 5216, 99, 5122, 99, 97, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+3+1+1+2) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 3 1 1 2 = ([8, 6, 5, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFGHIIG : Good 0 3 1 1 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFGHII0⟩
  · exact ⟨_,by simp,verifyFFFGHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFHHHI0 : Lot 0 3 0 3 1 1 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 5, 7, 5, 5, 7]) (Q:=[(2, 7), (3, 7)]) [8288, 2, 97, 7232, 97, 97, 5122, 99, 97, 7267, 5124, 101, 3, 97, 97, 5120, 99, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+3+0+3+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 3 0 3 1 = ([8, 7, 5, 7, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFHHHIH : Good 0 3 0 3 1 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFHHHI0⟩
  · exact ⟨_,by simp,verifyFFFHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFFHII0 : Lot 0 3 0 1 2 1 {z | z∈([(2, 5), (2, 8), (3, 5), (3, 7), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 5, 5, 8, 5, 8]) (Q:=[(2, 5), (2, 8), (3, 5), (3, 7), (3, 8)]) [7264, 2, 97, 5216, 99, 5122, 97, 97, 8194, 97, 0, 97, 5217, 97, 8192, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+3+0+1+2) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 3 0 1 2 = ([7, 5, 5, 8, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyFFFHII1 : Lot 0 3 0 1 2 1 {z | z∈([(2, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 5, 5, 5, 8]) (Q:=[(2, 7)]) [8289, 1, 97, 7265, 97, 5216, 5122, 101, 65, 101, 5124, 97, 97, 8196, 97, 0, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+3+0+1+2) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 3 0 1 2 = ([8, 7, 5, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFFHIIF : Good 0 3 0 1 2 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFHII0⟩
  · exact ⟨_,by simp,verifyFFFHII0⟩
theorem leadFFFHIIH : Good 0 3 0 1 2 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFHII1⟩
  · exact ⟨_,by simp,verifyFFFHII0⟩
theorem leadFFFHIII : Good 0 3 0 1 2 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFFHII0⟩
  · exact ⟨_,by simp,verifyFFFHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFGHHHH0 : Lot 0 2 1 4 0 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[7, 5, 7, 6, 7, 5, 7]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 5216, 99, 7170, 99, 97, 6144, 97, 97, 7233, 101, 5124, 101, 3, 99, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+1+4+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 1 4 0 = ([7, 5, 7, 6, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFGHHHHG : Good 0 2 1 4 0 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFGHHHH0⟩
  · exact ⟨_,by simp,verifyFFGHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFGHHI0 : Lot 0 2 1 2 1 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3]) (J:=[8, 6, 7, 5, 5, 7]) (Q:=[(2, 6), (3, 6)]) [8289, 1, 97, 6241, 97, 7264, 101, 5122, 101, 65, 101, 5124, 1, 97, 97, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+1+2+1) 1 = ([3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 1 2 1 = ([8, 6, 7, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFGHHIG : Good 0 2 1 2 1 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFGHHI0⟩
  · exact ⟨_,by simp,verifyFFGHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFGII0 : Lot 0 2 1 0 2 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[8, 5, 5, 6, 8]) (Q:=[(2, 6), (3, 6)]) [8288, 2, 97, 5216, 99, 5218, 101, 6146, 69, 97, 8192, 99, 3, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+1+0+2) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 1 0 2 = ([8, 5, 5, 6, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFGIIG : Good 0 2 1 0 2 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFGII0⟩
  · exact ⟨_,by simp,verifyFFGII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFHHHH0 : Lot 0 2 0 4 0 1 {z | z∈([(2, 5), (3, 5)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[7, 5, 7, 7, 5, 7]) (Q:=[(2, 5), (3, 5)]) [7264, 2, 97, 5216, 99, 7170, 99, 97, 7168, 99, 97, 5219, 65, 5, 99, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+4+0) 1 = ([3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 4 0 = ([7, 5, 7, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFHHHHF : Good 0 2 0 4 0 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFHHHH0⟩
  · exact ⟨_,by simp,verifyFFHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFHHI0 : Lot 0 2 0 2 1 1 {z | z∈([(2, 5), (3, 5), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 5, 7]) (Q:=[(2, 5), (3, 5), (3, 7)]) [7264, 2, 97, 8288, 99, 5122, 65, 97, 97, 5122, 97, 97, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+2+1) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 1 = ([7, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p

set_option maxHeartbeats 2500000 in
theorem verifyFFHHI1 : Lot 0 2 0 2 1 1 {z | z∈([(2, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 8, 5, 5, 7]) (Q:=[(2, 7)]) [7265, 1, 97, 8257, 99, 1, 97, 5216, 99, 5122, 99, 97, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+2+1) 1 = ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 1 = ([7, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFHHIF : Good 0 2 0 2 1 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFHHI0⟩
  · exact ⟨_,by simp,verifyFFHHI0⟩
theorem leadFFHHIH : Good 0 2 0 2 1 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFHHI1⟩
  · exact ⟨_,by simp,verifyFFHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFHHII0 : Lot 0 2 0 2 2 2 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 8, 5, 5, 7]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 65, 97, 7265, 1, 97, 8257, 99, 1, 97, 5217, 97, 5120, 99, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+2+2) 2 = ([3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 2 2 = ([8, 7, 8, 5, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFHHIII : Good 0 2 0 2 2 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFHHII0⟩
  · exact ⟨_,by simp,verifyFFHHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFII0 : Lot 0 2 0 0 2 1 {z | z∈([(2, 5), (3, 5)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[8, 5, 8, 5]) (Q:=[(2, 5), (3, 5)]) [8288, 2, 97, 5216, 99, 8291, 5124, 69, 97, 97, 0, 3, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+0+2) 1 = ([3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 0 2 = ([8, 5, 8, 5] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFIIF : Good 0 2 0 0 2 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFII0⟩
  · exact ⟨_,by simp,verifyFFII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFFIII0 : Lot 0 2 0 0 3 2 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[8, 8, 5, 5, 8]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 97, 8257, 97, 97, 5122, 99, 97, 5218, 69, 8194, 99, 3, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+2+0+0+3) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 2 0 0 3 = ([8, 8, 5, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFFIIII : Good 0 2 0 0 3 2 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFFIII0⟩
  · exact ⟨_,by simp,verifyFFIII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFGHHH0 : Lot 0 1 1 3 0 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3]) (J:=[7, 6, 7, 5, 7]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 6240, 99, 7170, 97, 65, 99, 5122, 99, 97, 7168, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+1+3+0) 1 = ([3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 1 3 0 = ([7, 6, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFGHHHG : Good 0 1 1 3 0 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFGHHH0⟩
  · exact ⟨_,by simp,verifyFGHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFGHI0 : Lot 0 1 1 1 1 1 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 3, 3, 2, 3, 3]) (J:=[7, 5, 6, 8]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 5216, 99, 6146, 99, 97, 8192, 65, 97, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+1+1+1) 1 = ([3, 3, 3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 1 1 1 = ([7, 5, 6, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFGHIG : Good 0 1 1 1 1 1 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFGHI0⟩
  · exact ⟨_,by simp,verifyFGHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFHHH0 : Lot 0 1 0 3 0 1 {z | z∈([(2, 5), (2, 7), (3, 5), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 3]) (J:=[7, 7, 5, 7]) (Q:=[(2, 5), (2, 7), (3, 5), (3, 7)]) [7264, 2, 97, 7264, 99, 5122, 65, 97, 97, 7170, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+3+0) 1 = ([3, 3, 3, 3, 2, 3, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 3 0 = ([7, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFHHHF : Good 0 1 0 3 0 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHHH0⟩
  · exact ⟨_,by simp,verifyFHHH0⟩
theorem leadFHHHH : Good 0 1 0 3 0 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHHH0⟩
  · exact ⟨_,by simp,verifyFHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFHHHI0 : Lot 0 1 0 3 1 2 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3]) (J:=[7, 8, 7, 5, 7]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 8257, 99, 1, 97, 7265, 97, 5120, 99, 65, 99, 7170, 99, 1, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+3+1) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 3 1 = ([7, 8, 7, 5, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFHHHIH : Good 0 1 0 3 1 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHHHI0⟩
  · exact ⟨_,by simp,verifyFHHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFHI0 : Lot 0 1 0 1 1 1 {z | z∈([(2, 5), (2, 8), (3, 5), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3]) (J:=[7, 5, 8]) (Q:=[(2, 5), (2, 8), (3, 5), (3, 8)]) [7264, 2, 97, 5216, 99, 8194, 65, 99, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+1+1) 1 = ([3, 3, 3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 1 1 = ([7, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFHIF : Good 0 1 0 1 1 1 5 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHI0⟩
  · exact ⟨_,by simp,verifyFHI0⟩
theorem leadFHII : Good 0 1 0 1 1 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHI0⟩
  · exact ⟨_,by simp,verifyFHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyFHII0 : Lot 0 1 0 1 2 2 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 3, 3, 2, 3]) (J:=[7, 8, 5, 8]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 8257, 99, 1, 97, 5217, 97, 8192, 97, 65, 2, 97] (by decide)
  unfold Lot
  have ex : twice (0+1+0+1+2) 2 = ([3, 3, 2, 3, 3, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 1 0 1 2 = ([7, 8, 5, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadFHIIH : Good 0 1 0 1 2 2 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyFHII0⟩
  · exact ⟨_,by simp,verifyFHII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyGHHHH0 : Lot 0 0 1 4 0 2 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3]) (J:=[7, 7, 7, 6, 7]) (Q:=[(2, 6), (3, 6)]) [7265, 1, 97, 7265, 97, 7168, 67, 97, 97, 6241, 65, 5, 99, 7168, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+4+0) 2 = ([3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 4 0 = ([7, 7, 7, 6, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadGHHHHG : Good 0 0 1 4 0 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyGHHHH0⟩
  · exact ⟨_,by simp,verifyGHHHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyGHHI0 : Lot 0 0 1 2 1 2 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 3, 3, 2, 3, 3, 3, 2, 3]) (J:=[7, 7, 6, 8]) (Q:=[(2, 6), (3, 6)]) [7264, 2, 97, 7264, 99, 6146, 67, 97, 97, 8288, 69, 4, 2, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+2+1) 2 = ([3, 3, 3, 3, 2, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 2 1 = ([7, 7, 6, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadGHHIG : Good 0 0 1 2 1 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyGHHI0⟩
  · exact ⟨_,by simp,verifyGHHI0⟩

set_option maxHeartbeats 2500000 in
theorem verifyGII0 : Lot 0 0 1 0 2 2 {z | z∈([(2, 6), (3, 6)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3, 3, 2, 3]) (J:=[8, 6, 8]) (Q:=[(2, 6), (3, 6)]) [8289, 1, 97, 6209, 99, 97, 8192, 97, 65, 2, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+1+0+2) 2 = ([3, 3, 2, 3, 3, 3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 0 1 0 2 = ([8, 6, 8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadGIIG : Good 0 0 1 0 2 2 6 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyGII0⟩
  · exact ⟨_,by simp,verifyGII0⟩

set_option maxHeartbeats 2500000 in
theorem verifyHH0 : Lot 0 0 0 2 0 1 {z | z∈([(2, 7), (3, 7)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 3, 2, 3, 3]) (J:=[7, 7]) (Q:=[(2, 7), (3, 7)]) [7264, 2, 97, 7232, 97, 0, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+0+2+0) 1 = ([3, 3, 2, 3, 3] : List ℕ) := by decide
  have ey : faces 0 0 0 2 0 = ([7, 7] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadHHH : Good 0 0 0 2 0 1 7 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyHH0⟩
  · exact ⟨_,by simp,verifyHH0⟩

set_option maxHeartbeats 2500000 in
theorem verifyI0 : Lot 0 0 0 0 1 1 {z | z∈([(2, 8), (3, 8)] : List (ℕ × ℕ))} := by
  have p : Chunk _ _ _ := check_sound (I:=[3, 2, 3]) (J:=[8]) (Q:=[(2, 8), (3, 8)]) [8288, 2, 65, 97] (by decide)
  unfold Lot
  have ex : twice (0+0+0+0+1) 1 = ([3, 2, 3] : List ℕ) := by decide
  have ey : faces 0 0 0 0 1 = ([8] : List ℕ) := by decide
  rw [ex,ey]
  exact @p
theorem leadII : Good 0 0 0 0 1 1 8 := by
  rintro x (rfl|rfl)
  · exact ⟨_,by simp,verifyI0⟩
  · exact ⟨_,by simp,verifyI0⟩


inductive Trouble : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
 | badEEIII : Trouble 2 0 0 0 3 1 4
 | badEFFIII : Trouble 1 2 0 0 3 1 4
 | badEHHHH : Trouble 1 0 0 4 0 1 4
 | badEHHI : Trouble 1 0 0 2 1 1 4
 | badFFII : Trouble 0 2 0 0 2 1 8
 | badFHI : Trouble 0 1 0 1 1 1 7
 | badGHH : Trouble 0 0 1 2 0 1 6
 | badGI : Trouble 0 0 1 0 1 1 6
def Row (e f g h i c y : ℕ) := Good e f g h i c y ∨ Trouble e f g h i c y

theorem appendHH (p : Row e f g h i c y) : Good (e+0) (f+0) (g+0) (h+2) (i+0) (c+1) y := by
  rcases p with hp|hp
  · exact hp.more blockHH
  cases hp with
  | badEEIII => exact leadEEHHIIIE
  | badEFFIII => exact leadEFFHHIIIE
  | badEHHHH => exact leadEHHHHHHE
  | badEHHI => exact leadEHHHHIE
  | badFFII => exact leadFFHHIII
  | badFHI => exact leadFHHHIH
  | badGHH => exact leadGHHHHG
  | badGI => exact leadGHHIG

theorem appendI (p : Row e f g h i c y) : Good (e+0) (f+0) (g+0) (h+0) (i+1) (c+1) y := by
  rcases p with hp|hp
  · exact hp.more blockI
  cases hp with
  | badEEIII => exact leadEEIIIIE
  | badEFFIII => exact leadEFFIIIIE
  | badEHHHH => exact leadEHHHHIE
  | badEHHI => exact leadEHHIIE
  | badFFII => exact leadFFIIII
  | badFHI => exact leadFHIIH
  | badGHH => exact leadGHHIG
  | badGI => exact leadGIIG

theorem appendEHH (p : Row e f g h i c y) : Good (e+1) (f+0) (g+0) (h+2) (i+0) (c+0) y := by
  rcases p with hp|hp
  · exact hp.more blockEHH
  cases hp with
  | badEEIII => exact leadEEEHHIIIE
  | badEFFIII => exact leadEEFFHHIIIE
  | badEHHHH => exact leadEEHHHHHHE
  | badEHHI => exact leadEEHHHHIE
  | badFFII => exact leadEFFHHIII
  | badFHI => exact leadEFHHHIH
  | badGHH => exact leadEGHHHHG
  | badGI => exact leadEGHHIG

theorem appendFFHH (p : Row e f g h i c y) : Good (e+0) (f+2) (g+0) (h+2) (i+0) (c+0) y := by
  rcases p with hp|hp
  · exact hp.more blockFFHH
  cases hp with
  | badEEIII => exact leadEEFFHHIIIE
  | badEFFIII => exact leadEFFFFHHIIIE
  | badEHHHH => exact leadEFFHHHHHHE
  | badEHHI => exact leadEFFHHHHIE
  | badFFII => exact leadFFFFHHIII
  | badFHI => exact leadFFFHHHIH
  | badGHH => exact leadFFGHHHHG
  | badGI => exact leadFFGHHIG

theorem appendEEII (p : Row e f g h i c y) : Good (e+2) (f+0) (g+0) (h+0) (i+2) (c+0) y := by
  rcases p with hp|hp
  · exact hp.more blockEEII
  cases hp with
  | badEEIII => exact leadEEEEIIIIIE
  | badEFFIII => exact leadEEEFFIIIIIE
  | badEHHHH => exact leadEEEHHHHIIE
  | badEHHI => exact leadEEEHHIIIE
  | badFFII => exact leadEEFFIIIII
  | badFHI => exact leadEEFHIIIH
  | badGHH => exact leadEEGHHIIG
  | badGI => exact leadEEGIIIG

theorem appendEFFII (p : Row e f g h i c y) : Good (e+1) (f+2) (g+0) (h+0) (i+2) (c+0) y := by
  rcases p with hp|hp
  · exact hp.more blockEFFII
  cases hp with
  | badEEIII => exact leadEEEFFIIIIIE
  | badEFFIII => exact leadEEFFFFIIIIIE
  | badEHHHH => exact leadEEFFHHHHIIE
  | badEHHI => exact leadEEFFHHIIIE
  | badFFII => exact leadEFFFFIIIII
  | badFHI => exact leadEFFFHIIIH
  | badGHH => exact leadEFFGHHIIG
  | badGI => exact leadEFFGIIIG

theorem appendFFFFII (p : Row e f g h i c y) : Good (e+0) (f+4) (g+0) (h+0) (i+2) (c+0) y := by
  rcases p with hp|hp
  · exact hp.more blockFFFFII
  cases hp with
  | badEEIII => exact leadEEFFFFIIIIIE
  | badEFFIII => exact leadEFFFFFFIIIIIE
  | badEHHHH => exact leadEFFFFHHHHIIE
  | badEHHI => exact leadEFFFFHHIIIE
  | badFFII => exact leadFFFFFFIIIII
  | badFHI => exact leadFFFFFHIIIH
  | badGHH => exact leadFFFFGHHIIG
  | badGI => exact leadFFFFGIIIG

set_option maxHeartbeats 2200000 in
theorem endE (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ e)
    (nHH : ¬(2≤ h ∧ 2≤c))
    (nI : ¬(1≤ i ∧ 2≤c))
    (nEHH : ¬(2≤ e ∧ 2≤ h))
    (nFFHH : ¬(2≤ f ∧ 2≤ h))
    (nEEII : ¬(3≤ e ∧ 2≤ i))
    (nEFFII : ¬(2≤ e ∧ 2≤ f ∧ 2≤ i))
    (nFFFFII : ¬(4≤ f ∧ 2≤ i))
    : Row e f 0 h i c 4 := by
  have one : c=1 := by omega
  subst c
  by_cases p1F1 : f < 1
  ·
    by_cases p2H1 : h < 1
    ·
      by_cases p3E2 : e < 2
      ·
        obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=0 ∧ i=2 := by omega
        exact .inl leadEIIE
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=2 ∧ f=0 ∧ h=0 ∧ i=3 := by omega
      exact .inr .badEEIII
    by_cases p2H3 : h < 3
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=2 ∧ i=1 := by omega
      exact .inr .badEHHI
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=4 ∧ i=0 := by omega
    exact .inr .badEHHHH
  by_cases p1I3 : i < 3
  ·
    by_cases p2H2 : h < 2
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=1 ∧ i=2 := by omega
      exact .inl leadEFHIIE
    by_cases p2H4 : h < 4
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=3 ∧ i=1 := by omega
      exact .inl leadEFHHHIE
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=5 ∧ i=0 := by omega
    exact .inl leadEFHHHHHE
  by_cases p1E2 : e < 2
  ·
    by_cases p2F3 : f < 3
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=2 ∧ h=0 ∧ i=3 := by omega
      exact .inr .badEFFIII
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=3 ∧ h=1 ∧ i=3 := by omega
    exact .inl leadEFFFHIIIE
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=2 ∧ f=1 ∧ h=1 ∧ i=3 := by omega
  exact .inl leadEEFHIIIE

set_option maxHeartbeats 1400000 in
theorem rowE (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ e)
    : Row e f 0 h i c 4 := by
  generalize hn : e+f+h+i=n
  induction n using Nat.strong_induction_on generalizing e f h i c with
  | h n ih =>
    subst n
    by_cases nHH : 2≤ h ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-2)+(i-0)) (by omega) (e-0) (f-0) (h-2) (i-0) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show h-2+2=h by omega, show c-1+1=c by omega] using b
    by_cases nI : 1≤ i ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-0)+(i-1)) (by omega) (e-0) (f-0) (h-0) (i-1) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendI a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show i-1+1=i by omega, show c-1+1=c by omega] using b
    by_cases nEHH : 2≤ e ∧ 2≤ h
    · have a := ih ((e-1)+(f-0)+(h-2)+(i-0)) (by omega) (e-1) (f-0) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show h-2+2=h by omega] using b
    by_cases nFFHH : 2≤ f ∧ 2≤ h
    · have a := ih ((e-0)+(f-2)+(h-2)+(i-0)) (by omega) (e-0) (f-2) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-2+2=f by omega,show h-2+2=h by omega] using b
    by_cases nEEII : 3≤ e ∧ 2≤ i
    · have a := ih ((e-2)+(f-0)+(h-0)+(i-2)) (by omega) (e-2) (f-0) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEEII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-2+2=e by omega,show i-2+2=i by omega] using b
    by_cases nEFFII : 2≤ e ∧ 2≤ f ∧ 2≤ i
    · have a := ih ((e-1)+(f-2)+(h-0)+(i-2)) (by omega) (e-1) (f-2) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show f-2+2=f by omega,show i-2+2=i by omega] using b
    by_cases nFFFFII : 4≤ f ∧ 2≤ i
    · have a := ih ((e-0)+(f-4)+(h-0)+(i-2)) (by omega) (e-0) (f-4) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-4+4=f by omega,show i-2+2=i by omega] using b
    exact endE _ _ _ _ _ hc bal mr nHH nI nEHH nFFHH nEEII nEFFII nFFFFII

set_option maxHeartbeats 2200000 in
theorem endF (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ f)
    (nHH : ¬(2≤ h ∧ 2≤c))
    (nI : ¬(1≤ i ∧ 2≤c))
    (nEHH : ¬(1≤ e ∧ 2≤ h))
    (nFFHH : ¬(3≤ f ∧ 2≤ h))
    (nEEII : ¬(2≤ e ∧ 2≤ i))
    (nEFFII : ¬(1≤ e ∧ 3≤ f ∧ 2≤ i))
    (nFFFFII : ¬(5≤ f ∧ 2≤ i))
    : Row e f 0 h i c 5 := by
  have one : c=1 := by omega
  subst c
  by_cases p1I2 : i < 2
  ·
    by_cases p2F2 : f < 2
    ·
      by_cases p3H2 : h < 2
      ·
        obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=1 ∧ i=1 := by omega
        exact .inl leadFHIF
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=3 ∧ i=0 := by omega
      exact .inl leadFHHHF
    by_cases p2H3 : h < 3
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=2 ∧ i=1 := by omega
      exact .inl leadFFHHIF
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=4 ∧ i=0 := by omega
    exact .inl leadFFHHHHF
  by_cases p1E1 : e < 1
  ·
    by_cases p2F3 : f < 3
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=0 ∧ i=2 := by omega
      exact .inl leadFFIIF
    by_cases p2F4 : f < 4
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=3 ∧ h=1 ∧ i=2 := by omega
      exact .inl leadFFFHIIF
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=4 ∧ h=0 ∧ i=3 := by omega
    exact .inl leadFFFFIIIF
  by_cases p1F2 : f < 2
  ·
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=1 ∧ i=2 := by omega
    exact .inl leadEFHIIF
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=2 ∧ h=0 ∧ i=3 := by omega
  exact .inl leadEFFIIIF

set_option maxHeartbeats 1400000 in
theorem rowF (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ f)
    : Row e f 0 h i c 5 := by
  generalize hn : e+f+h+i=n
  induction n using Nat.strong_induction_on generalizing e f h i c with
  | h n ih =>
    subst n
    by_cases nHH : 2≤ h ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-2)+(i-0)) (by omega) (e-0) (f-0) (h-2) (i-0) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show h-2+2=h by omega, show c-1+1=c by omega] using b
    by_cases nI : 1≤ i ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-0)+(i-1)) (by omega) (e-0) (f-0) (h-0) (i-1) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendI a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show i-1+1=i by omega, show c-1+1=c by omega] using b
    by_cases nEHH : 1≤ e ∧ 2≤ h
    · have a := ih ((e-1)+(f-0)+(h-2)+(i-0)) (by omega) (e-1) (f-0) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show h-2+2=h by omega] using b
    by_cases nFFHH : 3≤ f ∧ 2≤ h
    · have a := ih ((e-0)+(f-2)+(h-2)+(i-0)) (by omega) (e-0) (f-2) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-2+2=f by omega,show h-2+2=h by omega] using b
    by_cases nEEII : 2≤ e ∧ 2≤ i
    · have a := ih ((e-2)+(f-0)+(h-0)+(i-2)) (by omega) (e-2) (f-0) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEEII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-2+2=e by omega,show i-2+2=i by omega] using b
    by_cases nEFFII : 1≤ e ∧ 3≤ f ∧ 2≤ i
    · have a := ih ((e-1)+(f-2)+(h-0)+(i-2)) (by omega) (e-1) (f-2) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show f-2+2=f by omega,show i-2+2=i by omega] using b
    by_cases nFFFFII : 5≤ f ∧ 2≤ i
    · have a := ih ((e-0)+(f-4)+(h-0)+(i-2)) (by omega) (e-0) (f-4) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-4+4=f by omega,show i-2+2=i by omega] using b
    exact endF _ _ _ _ _ hc bal mr nHH nI nEHH nFFHH nEEII nEFFII nFFFFII

set_option maxHeartbeats 2200000 in
theorem endG (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (nHH : ¬(2≤ h ∧ 2≤c))
    (nI : ¬(1≤ i ∧ 2≤c))
    (nEHH : ¬(1≤ e ∧ 2≤ h))
    (nFFHH : ¬(2≤ f ∧ 2≤ h))
    (nEEII : ¬(2≤ e ∧ 2≤ i))
    (nEFFII : ¬(1≤ e ∧ 2≤ f ∧ 2≤ i))
    (nFFFFII : ¬(4≤ f ∧ 2≤ i))
    : Row e f 1 h i c 6 := by
  have one : c=1 := by omega
  subst c
  by_cases p1I2 : i < 2
  ·
    by_cases p2F1 : f < 1
    ·
      by_cases p3H1 : h < 1
      ·
        obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=0 ∧ h=0 ∧ i=1 := by omega
        exact .inr .badGI
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=0 ∧ h=2 ∧ i=0 := by omega
      exact .inr .badGHH
    by_cases p2H2 : h < 2
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=1 ∧ i=1 := by omega
      exact .inl leadFGHIG
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=3 ∧ i=0 := by omega
    exact .inl leadFGHHHG
  by_cases p1E1 : e < 1
  ·
    by_cases p2F3 : f < 3
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=0 ∧ i=2 := by omega
      exact .inl leadFFGIIG
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=3 ∧ h=1 ∧ i=2 := by omega
    exact .inl leadFFFGHIIG
  by_cases p1F1 : f < 1
  ·
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=0 ∧ i=2 := by omega
    exact .inl leadEGIIG
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=1 ∧ i=2 := by omega
  exact .inl leadEFGHIIG

set_option maxHeartbeats 1400000 in
theorem rowG (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    : Row e f 1 h i c 6 := by
  generalize hn : e+f+h+i=n
  induction n using Nat.strong_induction_on generalizing e f h i c with
  | h n ih =>
    subst n
    by_cases nHH : 2≤ h ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-2)+(i-0)) (by omega) (e-0) (f-0) (h-2) (i-0) (c-1) (by omega) (by omega) rfl
      have b := appendHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show h-2+2=h by omega, show c-1+1=c by omega] using b
    by_cases nI : 1≤ i ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-0)+(i-1)) (by omega) (e-0) (f-0) (h-0) (i-1) (c-1) (by omega) (by omega) rfl
      have b := appendI a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show i-1+1=i by omega, show c-1+1=c by omega] using b
    by_cases nEHH : 1≤ e ∧ 2≤ h
    · have a := ih ((e-1)+(f-0)+(h-2)+(i-0)) (by omega) (e-1) (f-0) (h-2) (i-0) (c-0) (by omega) (by omega) rfl
      have b := appendEHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show h-2+2=h by omega] using b
    by_cases nFFHH : 2≤ f ∧ 2≤ h
    · have a := ih ((e-0)+(f-2)+(h-2)+(i-0)) (by omega) (e-0) (f-2) (h-2) (i-0) (c-0) (by omega) (by omega) rfl
      have b := appendFFHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-2+2=f by omega,show h-2+2=h by omega] using b
    by_cases nEEII : 2≤ e ∧ 2≤ i
    · have a := ih ((e-2)+(f-0)+(h-0)+(i-2)) (by omega) (e-2) (f-0) (h-0) (i-2) (c-0) (by omega) (by omega) rfl
      have b := appendEEII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-2+2=e by omega,show i-2+2=i by omega] using b
    by_cases nEFFII : 1≤ e ∧ 2≤ f ∧ 2≤ i
    · have a := ih ((e-1)+(f-2)+(h-0)+(i-2)) (by omega) (e-1) (f-2) (h-0) (i-2) (c-0) (by omega) (by omega) rfl
      have b := appendEFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show f-2+2=f by omega,show i-2+2=i by omega] using b
    by_cases nFFFFII : 4≤ f ∧ 2≤ i
    · have a := ih ((e-0)+(f-4)+(h-0)+(i-2)) (by omega) (e-0) (f-4) (h-0) (i-2) (c-0) (by omega) (by omega) rfl
      have b := appendFFFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-4+4=f by omega,show i-2+2=i by omega] using b
    exact endG _ _ _ _ _ hc bal nHH nI nEHH nFFHH nEEII nEFFII nFFFFII

set_option maxHeartbeats 2200000 in
theorem endH (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ h)
    (nHH : ¬(3≤ h ∧ 2≤c))
    (nI : ¬(1≤ i ∧ 2≤c))
    (nEHH : ¬(1≤ e ∧ 3≤ h))
    (nFFHH : ¬(2≤ f ∧ 3≤ h))
    (nEEII : ¬(2≤ e ∧ 2≤ i))
    (nEFFII : ¬(1≤ e ∧ 2≤ f ∧ 2≤ i))
    (nFFFFII : ¬(4≤ f ∧ 2≤ i))
    : Row e f 0 h i c 7 := by
  have one : c=1 := by omega
  subst c
  by_cases p1H2 : h < 2
  ·
    by_cases p2E1 : e < 1
    ·
      by_cases p3F2 : f < 2
      ·
        obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=1 ∧ i=1 := by omega
        exact .inr .badFHI
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=3 ∧ h=1 ∧ i=2 := by omega
      exact .inl leadFFFHIIH
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=1 ∧ i=2 := by omega
    exact .inl leadEFHIIH
  by_cases p1F1 : f < 1
  ·
    by_cases p2E1 : e < 1
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=0 ∧ h=2 ∧ i=0 := by omega
      exact .inl leadHHH
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=2 ∧ i=1 := by omega
    exact .inl leadEHHIH
  by_cases p1F2 : f < 2
  ·
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=3 ∧ i=0 := by omega
    exact .inl leadFHHHH
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=2 ∧ i=1 := by omega
  exact .inl leadFFHHIH

set_option maxHeartbeats 1400000 in
theorem rowH (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ h)
    : Row e f 0 h i c 7 := by
  generalize hn : e+f+h+i=n
  induction n using Nat.strong_induction_on generalizing e f h i c with
  | h n ih =>
    subst n
    by_cases nHH : 3≤ h ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-2)+(i-0)) (by omega) (e-0) (f-0) (h-2) (i-0) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show h-2+2=h by omega, show c-1+1=c by omega] using b
    by_cases nI : 1≤ i ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-0)+(i-1)) (by omega) (e-0) (f-0) (h-0) (i-1) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendI a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show i-1+1=i by omega, show c-1+1=c by omega] using b
    by_cases nEHH : 1≤ e ∧ 3≤ h
    · have a := ih ((e-1)+(f-0)+(h-2)+(i-0)) (by omega) (e-1) (f-0) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show h-2+2=h by omega] using b
    by_cases nFFHH : 2≤ f ∧ 3≤ h
    · have a := ih ((e-0)+(f-2)+(h-2)+(i-0)) (by omega) (e-0) (f-2) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-2+2=f by omega,show h-2+2=h by omega] using b
    by_cases nEEII : 2≤ e ∧ 2≤ i
    · have a := ih ((e-2)+(f-0)+(h-0)+(i-2)) (by omega) (e-2) (f-0) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEEII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-2+2=e by omega,show i-2+2=i by omega] using b
    by_cases nEFFII : 1≤ e ∧ 2≤ f ∧ 2≤ i
    · have a := ih ((e-1)+(f-2)+(h-0)+(i-2)) (by omega) (e-1) (f-2) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show f-2+2=f by omega,show i-2+2=i by omega] using b
    by_cases nFFFFII : 4≤ f ∧ 2≤ i
    · have a := ih ((e-0)+(f-4)+(h-0)+(i-2)) (by omega) (e-0) (f-4) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-4+4=f by omega,show i-2+2=i by omega] using b
    exact endH _ _ _ _ _ hc bal mr nHH nI nEHH nFFHH nEEII nEFFII nFFFFII

set_option maxHeartbeats 2200000 in
theorem endI (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ i)
    (nHH : ¬(2≤ h ∧ 2≤c))
    (nI : ¬(2≤ i ∧ 2≤c))
    (nEHH : ¬(1≤ e ∧ 2≤ h))
    (nFFHH : ¬(2≤ f ∧ 2≤ h))
    (nEEII : ¬(2≤ e ∧ 3≤ i))
    (nEFFII : ¬(1≤ e ∧ 2≤ f ∧ 3≤ i))
    (nFFFFII : ¬(4≤ f ∧ 3≤ i))
    : Row e f 0 h i c 8 := by
  have one : c=1 := by omega
  subst c
  by_cases p1H1 : h < 1
  ·
    by_cases p2E1 : e < 1
    ·
      by_cases p3F1 : f < 1
      ·
        obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=0 ∧ h=0 ∧ i=1 := by omega
        exact .inl leadII
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=2 ∧ h=0 ∧ i=2 := by omega
      exact .inr .badFFII
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=0 ∧ h=0 ∧ i=2 := by omega
    exact .inl leadEIII
  by_cases p1E1 : e < 1
  ·
    by_cases p2F2 : f < 2
    ·
      obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=1 ∧ h=1 ∧ i=1 := by omega
      exact .inl leadFHII
    obtain ⟨rfl,rfl,rfl,rfl⟩ : e=0 ∧ f=3 ∧ h=1 ∧ i=2 := by omega
    exact .inl leadFFFHIII
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ f=1 ∧ h=1 ∧ i=2 := by omega
  exact .inl leadEFHIII

set_option maxHeartbeats 1400000 in
theorem rowI (e f h i c : ℕ) (hc : 1≤c) (bal : h+2*i=2*c+2*e+f)
    (mr : 1≤ i)
    : Row e f 0 h i c 8 := by
  generalize hn : e+f+h+i=n
  induction n using Nat.strong_induction_on generalizing e f h i c with
  | h n ih =>
    subst n
    by_cases nHH : 2≤ h ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-2)+(i-0)) (by omega) (e-0) (f-0) (h-2) (i-0) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show h-2+2=h by omega, show c-1+1=c by omega] using b
    by_cases nI : 2≤ i ∧ 2≤c
    · have a := ih ((e-0)+(f-0)+(h-0)+(i-1)) (by omega) (e-0) (f-0) (h-0) (i-1) (c-1) (by omega) (by omega) (by omega) rfl
      have b := appendI a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show i-1+1=i by omega, show c-1+1=c by omega] using b
    by_cases nEHH : 1≤ e ∧ 2≤ h
    · have a := ih ((e-1)+(f-0)+(h-2)+(i-0)) (by omega) (e-1) (f-0) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show h-2+2=h by omega] using b
    by_cases nFFHH : 2≤ f ∧ 2≤ h
    · have a := ih ((e-0)+(f-2)+(h-2)+(i-0)) (by omega) (e-0) (f-2) (h-2) (i-0) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFHH a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-2+2=f by omega,show h-2+2=h by omega] using b
    by_cases nEEII : 2≤ e ∧ 3≤ i
    · have a := ih ((e-2)+(f-0)+(h-0)+(i-2)) (by omega) (e-2) (f-0) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEEII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-2+2=e by omega,show i-2+2=i by omega] using b
    by_cases nEFFII : 1≤ e ∧ 2≤ f ∧ 3≤ i
    · have a := ih ((e-1)+(f-2)+(h-0)+(i-2)) (by omega) (e-1) (f-2) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendEFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show e-1+1=e by omega,show f-2+2=f by omega,show i-2+2=i by omega] using b
    by_cases nFFFFII : 4≤ f ∧ 3≤ i
    · have a := ih ((e-0)+(f-4)+(h-0)+(i-2)) (by omega) (e-0) (f-4) (h-0) (i-2) (c-0) (by omega) (by omega) (by omega) rfl
      have b := appendFFFFII a
      left
      simpa only [Nat.sub_zero,Nat.add_zero,show f-4+4=f by omega,show i-2+2=i by omega] using b
    exact endI _ _ _ _ _ hc bal mr nHH nI nEHH nFFHH nEEII nEFFII nFFFFII

theorem turn {l m r : List Slot} {a b : Mask} {I J : Multiset ℕ} {Q : Demand}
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


def ring6 (a b c d e f : ℕ) : List Slot :=
  [⟨false,0,a,(5,5),(1,0)⟩,
   ⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,
   ⟨true,3,d,(2,2),(4,3)⟩,
   ⟨false,4,e,(3,3),(5,4)⟩,
   ⟨true,5,f,(4,4),(0,5)⟩]
set_option maxHeartbeats 3600000 in
theorem close6 (a b c d e f : ℕ) : Span.Closing (ring6 a b c d e f) (ring6 a f e d c b) := by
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
  · simp only [ring6,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,zero_add,add_zero,
      Nat.reduceSub,Nat.reduceMod,Multiset.map_add,Multiset.map_singleton,Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [ring6,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub,Nat.reduceMod]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p01,p03,p05,p21,p23,p25,p41,p43,p45]
    · simp [Separate,side,Ne.symm p01,Ne.symm p03,Ne.symm p05,Ne.symm p21,Ne.symm p23,Ne.symm p25,Ne.symm p41,Ne.symm p43,Ne.symm p45]
    · intro k hx hy
      simp [Agree] at hx hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x e
      rcases e with rfl|rfl|rfl <;> constructor <;> grind
def ring8 (a b c d e f g h : ℕ) : List Slot :=
  [⟨false,0,a,(7,7),(1,0)⟩,
   ⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,
   ⟨true,3,d,(2,2),(4,3)⟩,
   ⟨false,4,e,(3,3),(5,4)⟩,
   ⟨true,5,f,(4,4),(6,5)⟩,
   ⟨false,6,g,(5,5),(7,6)⟩,
   ⟨true,7,h,(6,6),(0,7)⟩]
set_option maxHeartbeats 3600000 in
theorem close8 (a b c d e f g h : ℕ) : Span.Closing (ring8 a b c d e f g h) (ring8 a h g f e d c b) := by
  intro V F z h
  let w : Env V F := ⟨fun i => z.v ((8-i)%8),fun i => z.f (8-i),fun i => z.tag (7-i)⟩
  have p01 : z.tag 0 ≠ z.tag 1 := fun e => (by decide : (0:ℕ) ≠ 1) (h 0 (by decide) 1 (by decide) e)
  have p03 : z.tag 0 ≠ z.tag 3 := fun e => (by decide : (0:ℕ) ≠ 3) (h 0 (by decide) 3 (by decide) e)
  have p05 : z.tag 0 ≠ z.tag 5 := fun e => (by decide : (0:ℕ) ≠ 5) (h 0 (by decide) 5 (by decide) e)
  have p07 : z.tag 0 ≠ z.tag 7 := fun e => (by decide : (0:ℕ) ≠ 7) (h 0 (by decide) 7 (by decide) e)
  have p21 : z.tag 2 ≠ z.tag 1 := fun e => (by decide : (2:ℕ) ≠ 1) (h 2 (by decide) 1 (by decide) e)
  have p23 : z.tag 2 ≠ z.tag 3 := fun e => (by decide : (2:ℕ) ≠ 3) (h 2 (by decide) 3 (by decide) e)
  have p25 : z.tag 2 ≠ z.tag 5 := fun e => (by decide : (2:ℕ) ≠ 5) (h 2 (by decide) 5 (by decide) e)
  have p27 : z.tag 2 ≠ z.tag 7 := fun e => (by decide : (2:ℕ) ≠ 7) (h 2 (by decide) 7 (by decide) e)
  have p41 : z.tag 4 ≠ z.tag 1 := fun e => (by decide : (4:ℕ) ≠ 1) (h 4 (by decide) 1 (by decide) e)
  have p43 : z.tag 4 ≠ z.tag 3 := fun e => (by decide : (4:ℕ) ≠ 3) (h 4 (by decide) 3 (by decide) e)
  have p45 : z.tag 4 ≠ z.tag 5 := fun e => (by decide : (4:ℕ) ≠ 5) (h 4 (by decide) 5 (by decide) e)
  have p47 : z.tag 4 ≠ z.tag 7 := fun e => (by decide : (4:ℕ) ≠ 7) (h 4 (by decide) 7 (by decide) e)
  have p61 : z.tag 6 ≠ z.tag 1 := fun e => (by decide : (6:ℕ) ≠ 1) (h 6 (by decide) 1 (by decide) e)
  have p63 : z.tag 6 ≠ z.tag 3 := fun e => (by decide : (6:ℕ) ≠ 3) (h 6 (by decide) 3 (by decide) e)
  have p65 : z.tag 6 ≠ z.tag 5 := fun e => (by decide : (6:ℕ) ≠ 5) (h 6 (by decide) 5 (by decide) e)
  have p67 : z.tag 6 ≠ z.tag 7 := fun e => (by decide : (6:ℕ) ≠ 7) (h 6 (by decide) 7 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp only [ring8,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,zero_add,add_zero,
      Nat.reduceSub,Nat.reduceMod,Multiset.map_add,Multiset.map_singleton,Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [ring8,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub,Nat.reduceMod]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p01,p03,p05,p07,p21,p23,p25,p27,p41,p43,p45,p47,p61,p63,p65,p67]
    · simp [Separate,side,Ne.symm p01,Ne.symm p03,Ne.symm p05,Ne.symm p07,Ne.symm p21,Ne.symm p23,Ne.symm p25,Ne.symm p27,Ne.symm p41,Ne.symm p43,Ne.symm p45,Ne.symm p47,Ne.symm p61,Ne.symm p63,Ne.symm p65,Ne.symm p67]
    · intro k hx hy
      simp [Agree] at hx hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x e
      rcases e with rfl|rfl|rfl|rfl <;> constructor <;> grind

set_option maxHeartbeats 3200000 in
theorem rimEEIIICE : Path (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8
    (twice 5 1) (faces 2 0 0 0 3) {q | q ∈ ([(2, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring4 1 2 2 3) (m:=(ring4 1 3 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]) (J:=[8, 8, 8, 4, 4]) (Q:=[(2, 4)])
    (replacement [44, 39, 41, 37] [141, 123, 124, 132]) [99, 8192, 97, 0, 97, 8288, 99, 8194, 99, 97, 4193, 97, 4195, 65, 7, 4] (by decide)
  rw [show ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] : List ℕ) = twice 5 1 from by decide,
    show ([8, 8, 8, 4, 4] : List ℕ) = faces 2 0 0 0 3 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEEIIIDE : Path (ring2 2 2) (ring2 2 2) [] all8
    (twice 5 1) (faces 2 0 0 0 3) {q | q ∈ ([(3, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring2 2 2) (m:=(ring2 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 4, 8, 4]) (Q:=[(3, 4)])
    (replacement [47, 41] [142, 141]) [8288, 2, 65, 97, 8288, 2, 97, 4192, 99, 8289, 4100, 97, 97, 0, 3, 97] (by decide)
  rw [show ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 5 1 from by decide,
    show ([8, 8, 4, 8, 4] : List ℕ) = faces 2 0 0 0 3 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEFFIIICE : Path (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8
    (twice 6 1) (faces 1 2 0 0 3) {q | q ∈ ([(2, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring4 1 2 2 3) (m:=(ring4 1 3 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]) (J:=[8, 5, 8, 8, 5, 4]) (Q:=[(2, 4)])
    (replacement [47, 42, 45, 45] [143, 135, 136, 150]) [99, 8192, 97, 0, 97, 5216, 99, 8194, 97, 97, 8194, 99, 97, 5219, 97, 4194, 71, 6, 5] (by decide)
  rw [show ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] : List ℕ) = twice 6 1 from by decide,
    show ([8, 5, 8, 8, 5, 4] : List ℕ) = faces 1 2 0 0 3 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEFFIIIDE : Path (ring2 2 2) (ring2 2 2) [] all8
    (twice 6 1) (faces 1 2 0 0 3) {q | q ∈ ([(3, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring2 2 2) (m:=(ring2 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 5, 5, 4, 8]) (Q:=[(3, 4)])
    (replacement [50, 46] [151, 150]) [8289, 1, 65, 97, 8289, 1, 97, 5217, 97, 5217, 4100, 97, 97, 97, 8196, 1, 99, 0, 97] (by decide)
  rw [show ([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 6 1 from by decide,
    show ([8, 8, 5, 5, 4, 8] : List ℕ) = faces 1 2 0 0 3 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEHHHHCE : Path (ring8 1 2 2 1 2 2 2 4) (ring8 1 4 2 2 2 1 2 2) [] all8
    (twice 5 1) (faces 1 0 0 4 0) {q | q ∈ ([(2, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring8 1 2 2 1 2 2 2 4) (m:=(ring8 1 4 2 2 2 1 2 2).rotate 6) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3]) (J:=[7, 7, 7, 7, 4]) (Q:=[(2, 4)])
    (replacement [44, 43, 45, 37, 41, 40, 47, 46] [133, 135, 136, 123, 124, 141, 142, 140]) [103, 7168, 1, 99, 97, 7168, 101, 97, 7168, 101, 97, 7168, 101, 97, 4163, 103] (by decide)
  rw [show ([3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] : List ℕ) = twice 5 1 from by decide,
    show ([7, 7, 7, 7, 4] : List ℕ) = faces 1 0 0 4 0 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEHHHHDE : Path (ring2 2 2) (ring2 2 2) [] all8
    (twice 5 1) (faces 1 0 0 4 0) {q | q ∈ ([(3, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring2 2 2) (m:=(ring2 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[7, 7, 7, 4, 7]) (Q:=[(3, 4)])
    (replacement [47, 44] [142, 141]) [7265, 1, 97, 7233, 97, 0, 97, 7265, 1, 97, 4192, 99, 7170, 99, 1, 97] (by decide)
  rw [show ([3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 5 1 from by decide,
    show ([7, 7, 7, 4, 7] : List ℕ) = faces 1 0 0 4 0 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEHHICE : Path (ring8 1 2 2 1 2 2 2 4) (ring8 1 4 2 2 2 1 2 2) [] all8
    (twice 4 1) (faces 1 0 0 2 1) {q | q ∈ ([(2, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring8 1 2 2 1 2 2 2 4) (m:=(ring8 1 4 2 2 2 1 2 2).rotate 6) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 3, 3, 3, 3, 2, 3]) (J:=[8, 7, 7, 4]) (Q:=[(2, 4)])
    (replacement [41, 40, 42, 33, 38, 37, 44, 43] [124, 126, 127, 114, 115, 132, 133, 131]) [103, 8192, 1, 99, 97, 7168, 101, 97, 7168, 101, 97, 4163, 103] (by decide)
  rw [show ([3, 3, 3, 3, 3, 3, 3, 2, 3] : List ℕ) = twice 4 1 from by decide,
    show ([8, 7, 7, 4] : List ℕ) = faces 1 0 0 2 1 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimEHHIDE : Path (ring2 2 2) (ring2 2 2) [] all8
    (twice 4 1) (faces 1 0 0 2 1) {q | q ∈ ([(3, 4)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring2 2 2) (m:=(ring2 2 2).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 2, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 7, 4, 7]) (Q:=[(3, 4)])
    (replacement [44, 41] [133, 132]) [8288, 2, 65, 97, 7265, 1, 97, 4193, 97, 7168, 97, 0, 97] (by decide)
  rw [show ([3, 2, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 4 1 from by decide,
    show ([8, 7, 4, 7] : List ℕ) = faces 1 0 0 2 1 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimFFIICI : Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
    (twice 4 1) (faces 0 2 0 0 2) {q | q ∈ ([(2, 8)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring6 2 1 2 2 2 3) (m:=(ring6 2 3 2 2 2 1).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 5, 5]) (Q:=[(2, 8)])
    (replacement [44, 43, 43, 37, 42, 40] [133, 130, 131, 126, 127, 132]) [8192, 65, 5, 99, 97, 8194, 97, 97, 5122, 97, 97, 5218, 101] (by decide)
  rw [show ([2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 4 1 from by decide,
    show ([8, 8, 5, 5] : List ℕ) = faces 0 2 0 0 2 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimFFIIDI : Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
    (twice 4 1) (faces 0 2 0 0 2) {q | q ∈ ([(3, 8)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring6 2 1 2 2 2 3) (m:=(ring6 2 3 2 2 2 1).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[2, 3, 3, 3, 3, 3, 3, 3, 3]) (J:=[8, 8, 5, 5]) (Q:=[(3, 8)])
    (replacement [44, 43, 43, 37, 42, 40] [133, 130, 131, 126, 127, 132]) [8192, 65, 5, 99, 97, 8194, 97, 97, 5122, 97, 97, 5218, 101] (by decide)
  rw [show ([2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) = twice 4 1 from by decide,
    show ([8, 8, 5, 5] : List ℕ) = faces 0 2 0 0 2 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimFHICH : Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
    (twice 3 1) (faces 0 1 0 1 1) {q | q ∈ ([(2, 7)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring6 2 1 2 2 2 3) (m:=(ring6 2 3 2 2 2 1).rotate 2) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 2, 3, 3, 3]) (J:=[7, 8, 5]) (Q:=[(2, 7)])
    (replacement [38, 34, 41, 39, 40, 32] [115, 123, 124, 120, 121, 114]) [7168, 97, 8192, 97, 97, 65, 101, 5122, 97, 99] (by decide)
  rw [show ([3, 3, 3, 2, 3, 3, 3] : List ℕ) = twice 3 1 from by decide,
    show ([7, 8, 5] : List ℕ) = faces 0 1 0 1 1 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimFHIDH : Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
    (twice 3 1) (faces 0 1 0 1 1) {q | q ∈ ([(3, 7)] : List (ℕ × ℕ))} := by
  have h := frozen_sound (l:=ring6 2 1 2 2 2 3) (m:=(ring6 2 3 2 2 2 1).rotate 0) (p₀:=[]) (p₁:=all8)
    (I:=[3, 3, 3, 3, 2, 3, 3]) (J:=[7, 8, 5]) (Q:=[(3, 7)])
    (replacement [41, 35, 40, 37, 38, 32] [124, 120, 121, 114, 115, 123]) [7168, 101, 97, 8192, 97, 5120, 97, 65, 97, 99] (by decide)
  rw [show ([3, 3, 3, 3, 2, 3, 3] : List ℕ) = twice 3 1 from by decide,
    show ([7, 8, 5] : List ℕ) = faces 0 1 0 1 1 from by decide] at h
  exact turn h (List.rotate_perm _ _)

set_option maxHeartbeats 3200000 in
theorem rimG : Path (ring6 2 1 2 2 2 3) (ring6 2 1 2 2 2 3) [] []
    (twice 1 0) (faces 0 0 1 0 0) ∅ := by
  have h := frozen_sound (l:=ring6 2 1 2 2 2 3) (m:=(ring6 2 1 2 2 2 3).rotate 4) (p₀:=[]) (p₁:=[])
    (I:=[3, 3]) (J:=[6]) (Q:=[])
    (replacement [33, 3, 4, 5, 34, 32] [100, 3, 4, 102, 103, 99]) [6144, 97, 99] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))}=∅ by simp] at h
  rw [show ([3, 3] : List ℕ) = twice 1 0 from by decide,
    show ([6] : List ℕ) = faces 0 0 1 0 0 from by decide] at h
  exact turn h (List.rotate_perm _ _)


def Real (e f g h i c y : ℕ) :=
  ∀ (x : ℕ) (I J : Bag), (x=2 ∨ x=3) →
    x ::ₘ I=twice (e+f+g+h+i) c → y ::ₘ J=faces e f g h i → P x y I J

theorem Good.real (v : Good e f g h i c y) : Real e f g h i c y := by
  intro x I J a u w
  obtain ⟨Q,m,t⟩ := v x a
  unfold Lot at t
  rw [←u,←w] at t
  exact t.close m

theorem Good.six (v : Good e f g h i c y) (n : ℕ) : Good e f (g+n) h i c y := by
  induction n with
  | zero => exact v
  | succ n ih => exact ih.more blockG

theorem sixes (n : ℕ) :
    Path (ring6 2 1 2 2 2 3) (ring6 2 1 2 2 2 3) [] []
      (twice n 0) (faces 0 0 n 0 0) ∅ := by
  induction n with
  | zero => simpa [twice,faces] using Path.empty (ring6 2 1 2 2 2 3) []
  | succ n ih =>
    have t := ih.append rimG
    rw [Set.empty_union] at t
    simpa only [twice,faces,Nat.mul_add,Multiset.replicate_add,
      Multiset.replicate_zero,zero_add,add_zero] using t

theorem withSix {Q : Demand}
    (v : Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
      (twice (e+f+0+h+i) c) (faces e f 0 h i) Q) (n : ℕ) :
    Path (ring6 2 1 2 2 2 3) (ring6 2 3 2 2 2 1) [] all8
      (twice (e+f+n+h+i) c) (faces e f n h i) Q := by
  have z := (sixes n).append v
  rw [Set.empty_union] at z
  rw [show e+f+n+h+i=n+(e+f+0+h+i) by omega]
  have a : twice (n+(e+f+0+h+i)) c = twice n 0 + twice (e+f+0+h+i) c := by
    simp only [twice,Nat.mul_add,Multiset.replicate_add,Multiset.replicate_zero,zero_add]
    ac_rfl
  have b : faces e f n h i=faces 0 0 n 0 0 + faces e f 0 h i := by
    simp only [faces,Multiset.replicate_zero,zero_add,add_zero]
    ac_rfl
  rwa [a,b]

theorem finishPath {l m : List Slot} {Q : Demand} {x : ℕ} {I J : Bag}
    (p : Path l m [] all8 (twice (e+f+g+h+i) c) (faces e f g h i) Q)
    (ok : ∀ a ∈ m, Inside all8 a) (hcl : Span.Closing l m)
    (u : x ::ₘ I=twice (e+f+g+h+i) c) (w : y ::ₘ J=faces e f g h i)
    (q : (x,y) ∈ Q) : P x y I J := by
  rw [←u,←w] at p
  exact (p.harden ok).marked hcl q


theorem Row.real (p : Row e f g h i c y) (n : ℕ) (low : 1≤e+f) : Real e f (g+n) h i c y := by
  rcases p with v|v
  · exact (v.six n).real
  cases v with
  | badEEIII =>
    cases n with
    | succ n =>
      rw [zero_add,add_comm n 1]
      exact (leadEEGIIIE.six n).real
    | zero =>
      rintro x I J (rfl|rfl) u w
      · exact finishPath (e:=2) (f:=0) (h:=0) (i:=3) (c:=1) (g:=0) rimEEIIICE (by decide) (close4 1 2 2 3) u w (by simp)
      · exact finishPath (e:=2) (f:=0) (h:=0) (i:=3) (c:=1) (g:=0) rimEEIIIDE (by decide) (close2 2 2) u w (by simp)
  | badEFFIII =>
    cases n with
    | succ n =>
      rw [zero_add,add_comm n 1]
      exact (leadEFFGIIIE.six n).real
    | zero =>
      rintro x I J (rfl|rfl) u w
      · exact finishPath (e:=1) (f:=2) (h:=0) (i:=3) (c:=1) (g:=0) rimEFFIIICE (by decide) (close4 1 2 2 3) u w (by simp)
      · exact finishPath (e:=1) (f:=2) (h:=0) (i:=3) (c:=1) (g:=0) rimEFFIIIDE (by decide) (close2 2 2) u w (by simp)
  | badEHHHH =>
    cases n with
    | succ n =>
      rw [zero_add,add_comm n 1]
      exact (leadEGHHHHE.six n).real
    | zero =>
      rintro x I J (rfl|rfl) u w
      · exact finishPath (e:=1) (f:=0) (h:=4) (i:=0) (c:=1) (g:=0) rimEHHHHCE (by decide) (close8 1 2 2 1 2 2 2 4) u w (by simp)
      · exact finishPath (e:=1) (f:=0) (h:=4) (i:=0) (c:=1) (g:=0) rimEHHHHDE (by decide) (close2 2 2) u w (by simp)
  | badEHHI =>
    cases n with
    | succ n =>
      rw [zero_add,add_comm n 1]
      exact (leadEGHHIE.six n).real
    | zero =>
      rintro x I J (rfl|rfl) u w
      · exact finishPath (e:=1) (f:=0) (h:=2) (i:=1) (c:=1) (g:=0) rimEHHICE (by decide) (close8 1 2 2 1 2 2 2 4) u w (by simp)
      · exact finishPath (e:=1) (f:=0) (h:=2) (i:=1) (c:=1) (g:=0) rimEHHIDE (by decide) (close2 2 2) u w (by simp)
  | badFFII =>
    rw [zero_add]
    rintro x I J (rfl|rfl) u w
    · exact finishPath (e:=0) (f:=2) (h:=0) (i:=2) (c:=1) (g:=n) (withSix (e:=0) (f:=2) (h:=0) (i:=2) (c:=1) rimFFIICI n) (by decide) (close6 2 1 2 2 2 3) u w (by simp)
    · exact finishPath (e:=0) (f:=2) (h:=0) (i:=2) (c:=1) (g:=n) (withSix (e:=0) (f:=2) (h:=0) (i:=2) (c:=1) rimFFIIDI n) (by decide) (close6 2 1 2 2 2 3) u w (by simp)
  | badFHI =>
    rw [zero_add]
    rintro x I J (rfl|rfl) u w
    · exact finishPath (e:=0) (f:=1) (h:=1) (i:=1) (c:=1) (g:=n) (withSix (e:=0) (f:=1) (h:=1) (i:=1) (c:=1) rimFHICH n) (by decide) (close6 2 1 2 2 2 3) u w (by simp)
    · exact finishPath (e:=0) (f:=1) (h:=1) (i:=1) (c:=1) (g:=n) (withSix (e:=0) (f:=1) (h:=1) (i:=1) (c:=1) rimFHIDH n) (by decide) (close6 2 1 2 2 2 3) u w (by simp)
  | badGHH =>
    omega
  | badGI =>
    omega


theorem total (hc : 1≤c) (bal : h+2*i=2*c+2*e+f) (lo : 1≤e+f)
    (t : y∈faces e f g h i) : Real e f g h i c y := by
  simp only [faces,Multiset.mem_add,Multiset.mem_replicate] at t
  rcases t with (((⟨l,rfl⟩|⟨l,rfl⟩)|⟨l,rfl⟩)|⟨l,rfl⟩)|⟨l,rfl⟩
  · simpa only [zero_add] using (rowE e f h i c hc bal (by omega)).real g lo
  · simpa only [zero_add] using (rowF e f h i c hc bal (by omega)).real g lo
  · simpa only [show 1+(g-1)=g by omega] using (rowG e f h i c hc bal).real (g-1) lo
  · simpa only [zero_add] using (rowH e f h i c hc bal (by omega)).real g lo
  simpa only [zero_add] using (rowI e f h i c hc bal (by omega)).real g lo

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

theorem bounded {x y : ℕ} {I J : Bag} (hx : ∀ i∈x ::ₘ I, i=2 ∨ i=3)
    (hy : ∀ j∈y ::ₘ J, 4≤j ∧ j≤8)
    (tw : 2∈x ::ₘ I) (lo : ∃ b∈y ::ₘ J,b≤5)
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
  obtain ⟨j,w,z⟩ := lo
  rw [e] at w
  simp only [faces,Multiset.mem_add,Multiset.mem_replicate] at w
  refine total (Multiset.count_pos.mpr tw) (by omega) (by omega) m x I J
    (hx x (Multiset.mem_cons_self _ _)) ?_ e
  unfold twice
  rwa [show 2*(a+b+g+h+i)=k by omega]

end Bounded
end Flux.Tape

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro x y I J _ hx hy hi hj sx sy tw lo _ lx ly
  refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.Flux.Tape.Bounded.bounded ?_ ?_ tw lo sx sy
  · intro i m
    have a : 2 ≤ i := (Multiset.mem_cons.mp m).elim (fun e => e.symm ▸ hx) (hi i)
    have := lx i m
    omega
  exact fun i m => ⟨(Multiset.mem_cons.mp m).elim (fun e => e.symm ▸ hy) (hj i),ly i m⟩
