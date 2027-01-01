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
# A marked three and at least four twos

Choose a lowest face. Insert its cycle with a pendant if the opposite
payer suffices. Otherwise two faces of a theta graph cost at most
eight on the second face. The only shortages of twos give eight
inventories handled by reflected strips. Uses the marked gluing
theorem of the ancestor and the team's signed strip construction.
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
end Tape
end Flux
namespace Flux.Tape.Threes
open Band
abbrev Bag := Multiset ℕ
def Listed (X Y : Bag) := ∀ {y : ℕ} {I J : Bag}, 3 ::ₘ I=X → y ::ₘ J=Y → P 3 y I J


set_option maxHeartbeats 2000000 in
theorem hitCCCCDHEHHE {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 7 ::ₘ 0)) (q : 4 ::ₘ J=(4 ::ₘ 7 ::ₘ 7 ::ₘ 0)) :
    P 3 4 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[7, 2, 3, 2, 2, 2]) (J:=[7, 4, 7]) (Q:=[(3,4)])
    [7392, 2, 4160, 97, 7232, 65, 5, 65, 2] (by decide)
  have t : 3 ::ₘ I=([7, 2, 3, 2, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 4 ::ₘ J=([7, 4, 7] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDHEHHH {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 7 ::ₘ 0)) (q : 7 ::ₘ J=(4 ::ₘ 7 ::ₘ 7 ::ₘ 0)) :
    P 3 7 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 7, 2, 2, 2]) (J:=[7, 7, 4]) (Q:=[(3,7)])
    [7264, 2, 65, 225, 7168, 4160, 65, 67, 2] (by decide)
  have t : 3 ::ₘ I=([3, 2, 7, 2, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 7 ::ₘ J=([7, 7, 4] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDHEHH : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 7 ::ₘ 0) (4 ::ₘ 7 ::ₘ 7 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(4 ::ₘ 7 ::ₘ 7 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDHEHHE p q
  · exact hitCCCCDHEHHH p q
  · exact hitCCCCDHEHHH p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFEHJE {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 4 ::ₘ J=(4 ::ₘ 7 ::ₘ 9 ::ₘ 0)) :
    P 3 4 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[4, 3, 5, 2, 2, 2, 2]) (J:=[4, 9, 7]) (Q:=[(3,4)])
    [4224, 2, 9312, 2, 161, 7232, 65, 67, 67, 3] (by decide)
  have t : 3 ::ₘ I=([4, 3, 5, 2, 2, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 4 ::ₘ J=([4, 9, 7] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFEHJH {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 7 ::ₘ J=(4 ::ₘ 7 ::ₘ 9 ::ₘ 0)) :
    P 3 7 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 4, 2, 2, 5, 2]) (J:=[7, 9, 4]) (Q:=[(3,7)])
    [7264, 2, 65, 129, 9216, 65, 65, 161, 4160, 1] (by decide)
  have t : 3 ::ₘ I=([3, 2, 4, 2, 2, 5, 2] : List ℕ) := p.trans (by decide)
  have u : 7 ::ₘ J=([7, 9, 4] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFEHJJ {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 9 ::ₘ J=(4 ::ₘ 7 ::ₘ 9 ::ₘ 0)) :
    P 3 9 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 2, 4, 2, 5, 2]) (J:=[9, 7, 4]) (Q:=[(3,9)])
    [9312, 2, 65, 65, 129, 7168, 65, 161, 4160, 1] (by decide)
  have t : 3 ::ₘ I=([3, 2, 2, 4, 2, 5, 2] : List ℕ) := p.trans (by decide)
  have u : 9 ::ₘ J=([9, 7, 4] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDEFEHJ : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0) (4 ::ₘ 7 ::ₘ 9 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(4 ::ₘ 7 ::ₘ 9 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDEFEHJE p q
  · exact hitCCCCDEFEHJH p q
  · exact hitCCCCDEFEHJJ p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFFHIF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 7 ::ₘ 8 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 5, 2, 2, 2, 2]) (J:=[5, 8, 7]) (Q:=[(3,5)])
    [5216, 2, 129, 8192, 161, 7232, 65, 67, 67, 3] (by decide)
  have t : 3 ::ₘ I=([3, 4, 5, 2, 2, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([5, 8, 7] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFFHIH {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 7 ::ₘ J=(5 ::ₘ 7 ::ₘ 8 ::ₘ 0)) :
    P 3 7 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 4, 2, 5, 2, 2]) (J:=[7, 8, 5]) (Q:=[(3,7)])
    [7264, 2, 65, 129, 8192, 65, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 4, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 7 ::ₘ J=([7, 8, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDEFFHII {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 7 ::ₘ 8 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 4, 2, 5, 2, 2]) (J:=[8, 7, 5]) (Q:=[(3,8)])
    [8288, 2, 65, 129, 7232, 1, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 4, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([8, 7, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDEFFHI : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0) (5 ::ₘ 7 ::ₘ 8 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 7 ::ₘ 8 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDEFFHIF p q
  · exact hitCCCCDEFFHIH p q
  · exact hitCCCCDEFFHII p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDFFIJF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 5, 2, 2, 2, 3]) (J:=[8, 5, 9]) (Q:=[(3,5)])
    [8288, 2, 65, 97, 5280, 2, 9280, 65, 3, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 2, 3, 5, 2, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([8, 5, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDFFIJI {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 2, 5, 2, 2]) (J:=[8, 9, 5]) (Q:=[(3,8)])
    [8288, 2, 65, 97, 9312, 2, 65, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 3, 3, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([8, 9, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDFFIJJ {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0)) (q : 9 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 9 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 3, 3, 2, 5, 2, 2]) (J:=[8, 9, 5]) (Q:=[(3,9)])
    [8288, 2, 65, 97, 9312, 2, 65, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 3, 3, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 9 ::ₘ J=([8, 9, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDDDFFIJ : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDDDFFIJF p q
  · exact hitCCCCDDDFFIJI p q
  · exact hitCCCCDDDFFIJJ p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDEEFIJF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 2, 4, 2, 2, 3]) (J:=[5, 8, 9]) (Q:=[(3,5)])
    [5216, 2, 129, 8192, 65, 65, 129, 9216, 65, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 2, 4, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([5, 8, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDEEFIJI {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 2, 4, 2, 2, 3]) (J:=[5, 9, 8]) (Q:=[(3,8)])
    [5216, 2, 129, 9216, 65, 65, 129, 8256, 1, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 2, 4, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([5, 9, 8] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDEEFIJJ {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0)) (q : 9 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 9 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 2, 4, 2, 2, 3]) (J:=[5, 8, 9]) (Q:=[(3,9)])
    [5216, 2, 129, 8192, 65, 65, 129, 9216, 65, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 2, 4, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 9 ::ₘ J=([5, 8, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDDEEFIJ : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDDEEFIJF p q
  · exact hitCCCCDDEEFIJI p q
  · exact hitCCCCDDEEFIJJ p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCCDEFFIJF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 5, 2, 2, 2, 2, 2]) (J:=[5, 9, 8]) (Q:=[(3,5)])
    [5216, 2, 129, 9216, 161, 8256, 65, 67, 67, 67, 3] (by decide)
  have t : 3 ::ₘ I=([3, 4, 5, 2, 2, 2, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([5, 9, 8] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCCDEFFIJI {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 4, 2, 2, 5, 2, 2]) (J:=[8, 9, 5]) (Q:=[(3,8)])
    [8288, 2, 65, 129, 9280, 1, 65, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 4, 2, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([8, 9, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCCDEFFIJJ {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0)) (q : 9 ::ₘ J=(5 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 9 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 2, 2, 4, 2, 5, 2, 2]) (J:=[9, 8, 5]) (Q:=[(3,9)])
    [9312, 2, 65, 65, 129, 8192, 65, 161, 5184, 65, 3] (by decide)
  have t : 3 ::ₘ I=([3, 2, 2, 4, 2, 5, 2, 2] : List ℕ) := p.trans (by decide)
  have u : 9 ::ₘ J=([9, 8, 5] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCCDEFFIJ : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0) (5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 8 ::ₘ 9 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCCDEFFIJF p q
  · exact hitCCCCCDEFFIJI p q
  · exact hitCCCCCDEFFIJJ p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDEFILF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 8 ::ₘ 11 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 2, 2, 3]) (J:=[5, 8, 11]) (Q:=[(3,5)])
    [5216, 2, 129, 8192, 65, 97, 11328, 97, 0, 65, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([5, 8, 11] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDEFILI {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 8 ::ₘ 11 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 2, 2, 3]) (J:=[5, 8, 11]) (Q:=[(3,8)])
    [5216, 2, 129, 8192, 65, 97, 11328, 97, 0, 65, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([5, 8, 11] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDEFILL {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 11 ::ₘ J=(5 ::ₘ 8 ::ₘ 11 ::ₘ 0)) :
    P 3 11 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 2, 2, 3]) (J:=[5, 8, 11]) (Q:=[(3,11)])
    [5216, 2, 129, 8192, 65, 97, 11328, 97, 0, 65, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 2, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 11 ::ₘ J=([5, 8, 11] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDDDDEFIL : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (5 ::ₘ 8 ::ₘ 11 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 8 ::ₘ 11 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl
  · exact hitCCCCDDDDEFILF p q
  · exact hitCCCCDDDDEFILI p q
  · exact hitCCCCDDDDEFILL p q

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDDDEFIIJF {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 5 ::ₘ J=(5 ::ₘ 8 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 5 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3]) (J:=[5, 8, 8, 9]) (Q:=[(3,5)])
    [5216, 2, 129, 8192, 65, 97, 8256, 97, 0, 97, 9280, 97, 0, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 5 ::ₘ J=([5, 8, 8, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDDDEFIIJI {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 8 ::ₘ J=(5 ::ₘ 8 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 8 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3]) (J:=[5, 8, 8, 9]) (Q:=[(3,8)])
    [5216, 2, 129, 8192, 65, 97, 8256, 97, 0, 97, 9280, 97, 0, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 8 ::ₘ J=([5, 8, 8, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

set_option maxHeartbeats 2000000 in
theorem hitCCCCDDDDDDEFIIJJ {I J : Bag} (p : 3 ::ₘ I=(2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0)) (q : 9 ::ₘ J=(5 ::ₘ 8 ::ₘ 8 ::ₘ 9 ::ₘ 0)) :
    P 3 9 I J := by
  have h : Chunk _ _ _ := check_sound (I:=[3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3]) (J:=[5, 8, 8, 9]) (Q:=[(3,9)])
    [5216, 2, 129, 8192, 65, 97, 8256, 97, 0, 97, 9280, 97, 0, 65, 97] (by decide)
  have t : 3 ::ₘ I=([3, 4, 2, 3, 2, 3, 3, 2, 3, 2, 3] : List ℕ) := p.trans (by decide)
  have u : 9 ::ₘ J=([5, 8, 8, 9] : List ℕ) := q.trans (by decide)
  rw [←t,←u] at h
  exact h.close (by simp)

theorem listCCCCDDDDDDEFIIJ : Listed (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (5 ::ₘ 8 ::ₘ 8 ::ₘ 9 ::ₘ 0) := by
  intro y I J p q
  have w : y∈(5 ::ₘ 8 ::ₘ 8 ::ₘ 9 ::ₘ 0) := q ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact hitCCCCDDDDDDEFIIJF p q
  · exact hitCCCCDDDDDDEFIIJI p q
  · exact hitCCCCDDDDDDEFIIJI p q
  · exact hitCCCCDDDDDDEFIIJJ p q
end Flux.Tape.Threes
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

end Patch
namespace Patch
namespace Threes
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


variable {f g k M D E : ℕ} {K L : Bag}

theorem fund (h : 3 ::ₘ I=stack c d + (M ::ₘ K)) (u : f≤c) (v : g≤d) (w : a+2≤M) :
    Supply 3 I f g a 2 := by
  refine ⟨M,stack (c-f) (d-g)+K,?_,w,by intro; omega⟩
  rw [h,stack,stack,stack]
  conv => lhs; lhs; lhs; rw [← Nat.add_sub_of_le u,Multiset.replicate_add]
  conv => lhs; lhs; rhs; rw [← Nat.add_sub_of_le v,Multiset.replicate_add]
  simp only [Multiset.add_cons]
  apply congrArg (Multiset.cons M)
  ac_rfl

def Across (d b N y : ℕ) (J : Bag) :=
  (y=d ∨ y=b ∨ y=N) ∧ ∃ L, y ::ₘ J=d ::ₘ b ::ₘ N ::ₘ L

theorem Across.cases (u : Across d b N y J) :
    (y=d ∧ ∃ L, J=N ::ₘ b ::ₘ L) ∨ (y=b ∧ ∃ L, J=N ::ₘ d ::ₘ L) ∨
      (y=N ∧ ∃ L, J=d ::ₘ b ::ₘ L) := by
  obtain ⟨h,L,v⟩ := u
  rcases h with t|t|t
  · subst d; left
    exact ⟨rfl,L,(Multiset.cons_inj_right y).mp (by simpa only [Multiset.cons_swap] using v)⟩
  · subst b; right; left
    exact ⟨rfl,L,(Multiset.cons_inj_right y).mp (by simpa only [Multiset.cons_swap] using v)⟩
  subst N; right; right
  exact ⟨rfl,L,(Multiset.cons_inj_right y).mp (by simpa only [Multiset.cons_swap] using v)⟩
set_option maxHeartbeats 1600000 in
theorem tile4B : T 1 6 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tile4A : T 1 6 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem pend4 (h : y=4 ∨ y=N) (e : y ::ₘ J=4 ::ₘ N ::ₘ L)
    (g : 8≤N) (p : Supply 3 I 3 1 1 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h with rfl|s
  · have eq := (Multiset.cons_inj_right _).mp e
    subst J
    refine useX (r:=2) tile4B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  subst N
  rw [Multiset.cons_swap 4 y] at e
  have eq := (Multiset.cons_inj_right y).mp e
  subst J
  refine useX (r:=2) tile4A r p (by decide) ?_ (by decide) (by decide +kernel)
  exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS44B : T 3 2 3 4 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 3 2
    [3020, 3021, 3101, 1201, 2001] [32, 31, 30, 21, 11, 10, 20, 2, 1, 0]
    [32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [32, 2, 31, 11, 21, 1, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS44A : T 3 2 3 0 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 3 2
    [3020, 3021, 3101, 1201, 2001] [32, 31, 30, 21, 11, 10, 20, 2, 1, 0]
    [32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [32, 2, 31, 11, 21, 1, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS44 (h : Across 4 4 N y J) (g : 4≤N)
    (p : Supply 3 I 2 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS44B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS44B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS44A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD44B : T 2 4 3 4 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [420, 4320, 121, 1321, 201, 2301] [42, 40, 32, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [42, 40, 32, 31, 30, 21, 20, 12, 11, 2, 1, 0] [42, 32, 12, 2, 31, 21, 11, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD44A : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [420, 4320, 121, 1321, 201, 2301] [42, 40, 32, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [42, 40, 32, 31, 30, 21, 20, 12, 11, 2, 1, 0] [42, 32, 12, 2, 31, 21, 11, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD44 (h : Across 4 4 N y J) (g : 6≤N)
    (p : Supply 3 I 2 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD44B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD44B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD44A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS45B : T 3 3 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [4020, 4121, 1021, 4201, 2301, 3001] [42, 41, 40, 31, 21, 20, 30, 12, 11, 2, 1, 0]
    [42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [42, 12, 2, 41, 21, 31, 11, 1, 40, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS45C : T 3 3 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [4021, 4120, 1020, 4210, 2310, 3010] [42, 41, 40, 31, 21, 20, 30, 12, 10, 2, 1, 0]
    [42, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [42, 12, 2, 41, 21, 31, 1, 40, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS45A : T 3 3 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [4020, 4121, 1021, 4201, 2301, 3001] [42, 41, 40, 31, 21, 20, 30, 12, 11, 2, 1, 0]
    [42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [42, 12, 2, 41, 21, 31, 11, 1, 40, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS45 (h : Across 4 5 N y J) (g : 5≤N)
    (p : Supply 3 I 3 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS45B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS45C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS45A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD45B : T 2 3 3 4 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [320, 421, 4321, 101, 1201, 2301] [42, 41, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 41, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 32, 2, 41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD45C : T 2 3 3 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [321, 420, 4320, 110, 1210, 2310] [42, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 32, 2, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD45A : T 2 3 3 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [320, 421, 4321, 101, 1201, 2301] [42, 41, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [42, 41, 32, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 32, 2, 41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD45 (h : Across 4 5 N y J) (g : 5≤N)
    (p : Supply 3 I 2 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD45B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD45C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD45A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS46B : T 3 4 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5020, 5121, 1221, 2021, 5301, 3401, 4001] [52, 51, 50, 41, 31, 30, 40, 22, 12, 11, 21, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [52, 12, 22, 2, 51, 31, 41, 11, 21, 1, 50, 30, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS46C : T 3 4 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5021, 5120, 1220, 2020, 5310, 3410, 4010] [52, 51, 50, 41, 31, 30, 40, 22, 12, 10, 20, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [52, 12, 22, 2, 51, 31, 41, 1, 50, 30, 40, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS46A : T 3 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5020, 5121, 1221, 2021, 5301, 3401, 4001] [52, 51, 50, 41, 31, 30, 40, 22, 12, 11, 21, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [52, 12, 22, 2, 51, 31, 41, 11, 21, 1, 50, 30, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS46 (h : Across 4 6 N y J) (g : 6≤N)
    (p : Supply 3 I 4 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS46B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS46C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS46A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD46B : T 2 4 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [420, 521, 5121, 1421, 201, 2301, 3401] [52, 51, 42, 12, 11, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [52, 51, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 12, 42, 2, 51, 11, 41, 31, 21, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD46C : T 2 4 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [421, 520, 5120, 1420, 210, 2310, 3410] [52, 50, 42, 41, 12, 10, 40, 31, 30, 21, 20, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [52, 12, 42, 2, 41, 31, 21, 1, 50, 10, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD46A : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [420, 521, 5121, 1421, 201, 2301, 3401] [52, 51, 42, 12, 11, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [52, 51, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 12, 42, 2, 51, 11, 41, 31, 21, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD46 (h : Across 4 6 N y J) (g : 6≤N)
    (p : Supply 3 I 3 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD46B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD46C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD46A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS47B : T 3 5 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6020, 6121, 1221, 2321, 3021, 6401, 4501, 5001] [62, 61, 60, 51, 41, 40, 50, 32, 22, 12, 11, 21, 31, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 32, 31, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 32, 2, 61, 41, 51, 11, 21, 31, 1, 60, 40, 50, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS47C : T 3 5 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6021, 6120, 1220, 2320, 3020, 6410, 4510, 5010] [62, 61, 60, 51, 41, 40, 50, 32, 22, 12, 10, 20, 30, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 32, 30, 22, 20, 12, 10, 2, 1, 0] [62, 12, 22, 32, 2, 61, 41, 51, 1, 60, 40, 50, 10, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS47A : T 3 5 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6020, 6121, 1221, 2321, 3021, 6401, 4501, 5001] [62, 61, 60, 51, 41, 40, 50, 32, 22, 12, 11, 21, 31, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 32, 31, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 32, 2, 61, 41, 51, 11, 21, 31, 1, 60, 40, 50, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS47 (h : Across 4 7 N y J) (g : 7≤N)
    (p : Supply 3 I 5 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS47B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS47C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS47A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD47B : T 2 5 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [520, 621, 6121, 1221, 2521, 301, 3401, 4501] [62, 61, 52, 22, 12, 11, 21, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [62, 61, 52, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 52, 2, 61, 11, 21, 51, 41, 31, 1, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD47C : T 2 5 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [521, 620, 6120, 1220, 2520, 310, 3410, 4510] [62, 60, 52, 51, 22, 12, 10, 20, 50, 41, 40, 31, 30, 2, 1, 0]
    [62, 60, 52, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [62, 12, 22, 52, 2, 51, 41, 31, 1, 60, 10, 20, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD47A : T 2 5 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [520, 621, 6121, 1221, 2521, 301, 3401, 4501] [62, 61, 52, 22, 12, 11, 21, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [62, 61, 52, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 52, 2, 61, 11, 21, 51, 41, 31, 1, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD47 (h : Across 4 7 N y J) (g : 7≤N)
    (p : Supply 3 I 4 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD47B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD47C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD47A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tile5B : T 1 7 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tile5A : T 1 7 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem pend5 (h : y=5 ∨ y=N) (e : y ::ₘ J=5 ::ₘ N ::ₘ L)
    (g : 9≤N) (p : Supply 3 I 4 1 1 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h with rfl|s
  · have eq := (Multiset.cons_inj_right _).mp e
    subst J
    refine useX (r:=2) tile5B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  subst N
  rw [Multiset.cons_swap 5 y] at e
  have eq := (Multiset.cons_inj_right y).mp e
  subst J
  refine useX (r:=2) tile5A r p (by decide) ?_ (by decide) (by decide +kernel)
  exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS55B : T 3 2 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [4020, 4021, 4101, 1201, 2301, 3001] [42, 41, 40, 31, 21, 11, 10, 20, 30, 2, 1, 0]
    [42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 2, 41, 11, 21, 31, 1, 40, 10, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS55A : T 3 2 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 4 2
    [4020, 4021, 4101, 1201, 2301, 3001] [42, 41, 40, 31, 21, 11, 10, 20, 30, 2, 1, 0]
    [42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [42, 2, 41, 11, 21, 31, 1, 40, 10, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS55 (h : Across 5 5 N y J) (g : 4≤N)
    (p : Supply 3 I 3 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS55B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS55B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS55A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD55B : T 2 4 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [520, 5420, 121, 1421, 201, 2301, 3401] [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 42, 12, 2, 41, 31, 21, 11, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD55A : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [520, 5420, 121, 1421, 201, 2301, 3401] [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 42, 12, 2, 41, 31, 21, 11, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD55 (h : Across 5 5 N y J) (g : 6≤N)
    (p : Supply 3 I 3 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD55B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD55B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD55A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS56B : T 3 3 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5020, 5121, 1021, 5201, 2301, 3401, 4001] [52, 51, 50, 41, 31, 21, 20, 30, 40, 12, 11, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 12, 2, 51, 21, 31, 41, 11, 1, 50, 20, 30, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS56C : T 3 3 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5021, 5120, 1020, 5210, 2310, 3410, 4010] [52, 51, 50, 41, 31, 21, 20, 30, 40, 12, 10, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [52, 12, 2, 51, 21, 31, 41, 1, 50, 20, 30, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS56A : T 3 3 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [5020, 5121, 1021, 5201, 2301, 3401, 4001] [52, 51, 50, 41, 31, 21, 20, 30, 40, 12, 11, 2, 1, 0]
    [52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [52, 12, 2, 51, 21, 31, 41, 11, 1, 50, 20, 30, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS56 (h : Across 5 6 N y J) (g : 5≤N)
    (p : Supply 3 I 4 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS56B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS56C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS56A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD56B : T 2 3 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [420, 521, 5421, 101, 1201, 2301, 3401] [52, 51, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 51, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD56C : T 2 3 3 6 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [421, 520, 5420, 110, 1210, 2310, 3410] [52, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 50, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 41, 31, 21, 11, 1, 50, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD56A : T 2 3 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 5 2
    [420, 521, 5421, 101, 1201, 2301, 3401] [52, 51, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0]
    [52, 51, 42, 41, 40, 31, 30, 21, 20, 11, 10, 2, 1, 0] [52, 42, 2, 51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD56 (h : Across 5 6 N y J) (g : 5≤N)
    (p : Supply 3 I 3 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD56B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD56C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD56A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS57B : T 3 4 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6020, 6121, 1221, 2021, 6301, 3401, 4501, 5001] [62, 61, 60, 51, 41, 31, 30, 40, 50, 22, 12, 11, 21, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 2, 61, 31, 41, 51, 11, 21, 1, 60, 30, 40, 50, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS57C : T 3 4 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6021, 6120, 1220, 2020, 6310, 3410, 4510, 5010] [62, 61, 60, 51, 41, 31, 30, 40, 50, 22, 12, 10, 20, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [62, 12, 22, 2, 61, 31, 41, 51, 1, 60, 30, 40, 50, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS57A : T 3 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [6020, 6121, 1221, 2021, 6301, 3401, 4501, 5001] [62, 61, 60, 51, 41, 31, 30, 40, 50, 22, 12, 11, 21, 2, 1, 0]
    [62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [62, 12, 22, 2, 61, 31, 41, 51, 11, 21, 1, 60, 30, 40, 50, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS57 (h : Across 5 7 N y J) (g : 6≤N)
    (p : Supply 3 I 5 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS57B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS57C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS57A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD57B : T 2 4 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [520, 621, 6121, 1521, 201, 2301, 3401, 4501] [62, 61, 52, 12, 11, 51, 50, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [62, 61, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [62, 12, 52, 2, 61, 11, 51, 41, 31, 21, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD57C : T 2 4 3 7 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [521, 620, 6120, 1520, 210, 2310, 3410, 4510] [62, 60, 52, 51, 12, 10, 50, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [62, 60, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 10, 2, 1, 0] [62, 12, 52, 2, 51, 41, 31, 21, 1, 60, 10, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD57A : T 2 4 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 6 2
    [520, 621, 6121, 1521, 201, 2301, 3401, 4501] [62, 61, 52, 12, 11, 51, 50, 41, 40, 31, 30, 21, 20, 2, 1, 0]
    [62, 61, 52, 51, 50, 41, 40, 31, 30, 21, 20, 12, 11, 2, 1, 0] [62, 12, 52, 2, 61, 11, 51, 41, 31, 21, 1, 50, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD57 (h : Across 5 7 N y J) (g : 6≤N)
    (p : Supply 3 I 4 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD57B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD57C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD57A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileS58B : T 3 5 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (8 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [7020, 7121, 1221, 2321, 3021, 7401, 4501, 5601, 6001] [72, 71, 70, 61, 51, 41, 40, 50, 60, 32, 22, 12, 11, 21, 31, 2, 1, 0]
    [72, 71, 70, 61, 60, 51, 50, 41, 40, 32, 31, 22, 21, 12, 11, 2, 1, 0] [72, 12, 22, 32, 2, 71, 41, 51, 61, 11, 21, 31, 1, 70, 40, 50, 60, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS58C : T 3 5 3 8 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [7021, 7120, 1220, 2320, 3020, 7410, 4510, 5610, 6010] [72, 71, 70, 61, 51, 41, 40, 50, 60, 32, 22, 12, 10, 20, 30, 2, 1, 0]
    [72, 71, 70, 61, 60, 51, 50, 41, 40, 32, 30, 22, 20, 12, 10, 2, 1, 0] [72, 12, 22, 32, 2, 71, 41, 51, 61, 1, 70, 40, 50, 60, 10, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileS58A : T 3 5 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 8 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [7020, 7121, 1221, 2321, 3021, 7401, 4501, 5601, 6001] [72, 71, 70, 61, 51, 41, 40, 50, 60, 32, 22, 12, 11, 21, 31, 2, 1, 0]
    [72, 71, 70, 61, 60, 51, 50, 41, 40, 32, 31, 22, 21, 12, 11, 2, 1, 0] [72, 12, 22, 32, 2, 71, 41, 51, 61, 11, 21, 31, 1, 70, 40, 50, 60, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeS58 (h : Across 5 8 N y J) (g : 7≤N)
    (p : Supply 3 I 6 1 3 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileS58B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileS58C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileS58A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)
set_option maxHeartbeats 1600000 in
theorem tileD58B : T 2 5 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (8 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [620, 721, 7121, 1221, 2621, 301, 3401, 4501, 5601] [72, 71, 62, 22, 12, 11, 21, 61, 60, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [72, 71, 62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [72, 12, 22, 62, 2, 71, 11, 21, 61, 51, 41, 31, 1, 60, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD58C : T 2 5 3 8 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [621, 720, 7120, 1220, 2620, 310, 3410, 4510, 5610] [72, 70, 62, 61, 22, 12, 10, 20, 60, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [72, 70, 62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 20, 12, 10, 2, 1, 0] [72, 12, 22, 62, 2, 61, 51, 41, 31, 1, 70, 10, 20, 60, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

set_option maxHeartbeats 1600000 in
theorem tileD58A : T 2 5 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 8 ::ₘ 0) := by
  exact readTile @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl) _ _ _ _ _ _ 7 2
    [620, 721, 7121, 1221, 2621, 301, 3401, 4501, 5601] [72, 71, 62, 22, 12, 11, 21, 61, 60, 51, 50, 41, 40, 31, 30, 2, 1, 0]
    [72, 71, 62, 61, 60, 51, 50, 41, 40, 31, 30, 22, 21, 12, 11, 2, 1, 0] [72, 12, 22, 62, 2, 71, 11, 21, 61, 51, 41, 31, 1, 60, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem placeD58 (h : Across 5 8 N y J) (g : 7≤N)
    (p : Supply 3 I 5 2 2 2) (r : Ready 3 y I J) : P 3 y I J := by
  rcases h.cases with ⟨rfl,L,rfl⟩|⟨rfl,L,rfl⟩|⟨eq,L,rfl⟩
  · refine useX (r:=2) tileD58B r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · refine useX (r:=2) tileD58C r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide N L g rfl (by simp) (by intro; omega)
  · subst N
    refine useX (r:=2) tileD58A r p (by decide) ?_ (by decide) (by decide +kernel)
    exact provide y L g rfl (by simp) (by intro; omega)

structure Plan (d b N : ℕ) (L : Bag) (y : ℕ) (J : Bag) : Prop where
  low : 4≤d
  top : d≤5
  sort : d≤b
  sort' : b≤N
  large : 6≤N
  upper : b≤d+3
  more : 7≤b → Bound b L
  marked : y=d ∨ y=b ∨ y=N
  tail : y ::ₘ J=d ::ₘ b ::ₘ N ::ₘ L

theorem Plan.across (h : Plan d b N L y J) : Across d b N y J :=
  ⟨h.marked,L,h.tail⟩

theorem least (h : 0<K.card) : ∃ b L, K=b ::ₘ L ∧ Bound b L := by
  induction K using Multiset.induction_on with
  | empty => simp at h
  | cons i K ih =>
    by_cases z : K=0
    · subst K
      exact ⟨i,0,rfl,by simp [Bound]⟩
    obtain ⟨b,L,rfl,q⟩ := ih (Multiset.card_pos.mpr z)
    rcases le_total i b with r|r
    · refine ⟨i,_,rfl,?_⟩
      intro j m
      rcases Multiset.mem_cons.mp m with rfl|m
      · exact r
      exact r.trans (q _ m)
    exact ⟨b,i ::ₘ L,Multiset.cons_swap ..,by simpa [Bound] using And.intro r q⟩

theorem twoFaces (u : 4≤d) (t : d≤5) (v : Bound d (y ::ₘ J))
    (m : d∈y ::ₘ J) (w : Enough 6 (y ::ₘ J)) (h : 2≤J.card)
    (r : ¬∃ N L, y ::ₘ J=d ::ₘ N ::ₘ L ∧ (y=d ∨ y=N) ∧ d+4≤N) :
    ∃ b N L, Plan d b N L y J := by
  have e := v y (Multiset.mem_cons_self _ _)
  by_cases a : y=d
  · subst y
    obtain ⟨b,K,rfl,g⟩ := least (K:=J) (by omega)
    have p := v b (by simp)
    have q : b≤d+3 := by
      by_contra z
      exact r ⟨b,K,rfl,.inl rfl,by omega⟩
    by_cases l : 6≤b
    · rw [Multiset.card_cons] at h
      obtain ⟨N,L,rfl,_⟩ := least (K:=K) (by omega)
      have f := g N (by simp)
      exact ⟨b,N,L,u,t,p,f,by omega,q,fun _ i s => g i (Multiset.mem_cons_of_mem s),.inl rfl,rfl⟩
    obtain ⟨N,j,k⟩ := w
    simp only [Multiset.mem_cons] at j
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem ((j.resolve_left (by omega)).resolve_left (by omega))
    exact ⟨b,N,L,u,t,p,by omega,k,q,fun _ i s => g i (Multiset.mem_cons_of_mem s),.inl rfl,rfl⟩
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp m).resolve_left (Ne.symm a))
  have q : y≤d+3 := by
    by_contra z
    exact r ⟨y,K,Multiset.cons_swap _ _ _,.inr rfl,by omega⟩
  rw [Multiset.card_cons] at h
  by_cases hy : y≤5
  · obtain ⟨N,j,k⟩ := w
    simp only [Multiset.mem_cons] at j
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem ((j.resolve_left (by omega)).resolve_left (by omega))
    exact ⟨y,N,L,u,t,e,by omega,k,q,by intro; omega,.inr (.inl rfl),Multiset.cons_swap ..⟩
  obtain ⟨b,L,rfl,g⟩ := least (K:=K) (by omega)
  have p := v b (by simp)
  rcases le_total y b with s|s
  · exact ⟨y,b,L,u,t,e,s,by omega,q,fun _ i m => s.trans (g i m),.inr (.inl rfl),Multiset.cons_swap ..⟩
  exact ⟨b,y,L,u,t,p,s,by omega,by omega,fun _ => g,.inr (.inr rfl),by simp [Multiset.cons_swap]⟩

theorem single (p : Plan d b N L y J)
    (h : 3 ::ₘ I=stack c 1+(M ::ₘ K)) (l : 5≤M) (en : b≤c+2)
    (r : Ready 3 y I J) : P 3 y I J := by
  have e := p.sort
  have f := p.sort'
  have g := p.large
  have top := p.upper
  have a := p.across
  rcases show d=4 ∨ d=5 by have := p.low; have := p.top; omega with rfl|rfl
  · interval_cases b
    · exact placeS44 a (by omega) (fund h (by omega) le_rfl l) r
    · exact placeS45 a (by omega) (fund h (by omega) le_rfl l) r
    · exact placeS46 a (by omega) (fund h (by omega) le_rfl l) r
    exact placeS47 a (by omega) (fund h (by omega) le_rfl l) r
  interval_cases b
  · exact placeS55 a (by omega) (fund h (by omega) le_rfl l) r
  · exact placeS56 a (by omega) (fund h (by omega) le_rfl l) r
  · exact placeS57 a (by omega) (fund h (by omega) le_rfl l) r
  exact placeS58 a (by omega) (fund h (by omega) le_rfl l) r

theorem dual (p : Plan d b N L y J)
    (h : 3 ::ₘ I=stack c k+(M ::ₘ K)) (l : 4≤M) (t : 2≤k) (w : 4≤c) (en : b≤c+3)
    (r : Ready 3 y I J) : P 3 y I J := by
  have e := p.sort
  have f := p.sort'
  have g := p.large
  have top := p.upper
  have a := p.across
  rcases show d=4 ∨ d=5 by have := p.low; have := p.top; omega with rfl|rfl
  · interval_cases b
    · exact placeD44 a (by omega) (fund h (by omega) t l) r
    · exact placeD45 a (by omega) (fund h (by omega) t l) r
    · exact placeD46 a (by omega) (fund h (by omega) t l) r
    exact placeD47 a (by omega) (fund h (by omega) t l) r
  interval_cases b
  · exact placeD55 a (by omega) (fund h (by omega) t l) r
  · exact placeD56 a (by omega) (fund h (by omega) t l) r
  · exact placeD57 a (by omega) (fund h (by omega) t l) r
  exact placeD58 a (by omega) (fund h (by omega) t l) r

open Flux.Tape.Threes

theorem oneElt (h : A.card=1) : ∃ i, A=i ::ₘ 0 := by
  obtain ⟨i,K,rfl,_⟩ := least (K:=A) (by omega)
  rw [Multiset.card_cons] at h
  exact ⟨i,by rw [Multiset.card_eq_zero.mp (show K.card=0 by omega)]⟩

theorem highPair (t : Bound 4 A) (n : A.card=2) (p : A.sum≤9) :
    (A=4 ::ₘ 4 ::ₘ 0 ∧ A.sum=8) ∨ (A=4 ::ₘ 5 ::ₘ 0 ∧ A.sum=9) := by
  obtain ⟨i,K,rfl,b⟩ := least (K:=A) (by omega)
  rw [Multiset.card_cons] at n
  obtain ⟨j,rfl⟩ := oneElt (A:=K) (by omega)
  have := t i (by simp)
  have := b j (by simp)
  simp only [Multiset.sum_cons,Multiset.sum_zero] at p ⊢
  have q : i=4 := by omega
  subst i
  rcases show j=4 ∨ j=5 by omega with rfl|rfl <;> decide

theorem rareOne (p : Plan d b N L y J) (w : 4≤c) (e : c+2<b)
    (h : 3 ::ₘ I=stack c 1+A) (u : Bound 4 A) (v : 1≤A.card)
    (sx : 1+A.sum=2*(L.card+3+A.card))
    (sy : d+b+N+L.sum=2*(c+1+A.card+(L.card+3))) : P 3 y I J := by
  obtain ⟨l,t,m,n,_,z,more,_,q⟩ := p
  have := u.sum
  have j : 7*L.card≤L.sum := Bound.sum (k:=7)
    (fun i g => by have := more (by omega) i g; omega)
  have cl : L.card=0 := by
    by_cases a : c=4
    · omega
    have := Bound.sum (k:=8) (I:=L) (fun i g => by have := more (by omega) i g; omega)
    omega
  have ql := Multiset.card_eq_zero.mp cl
  subst L
  simp only [Multiset.card_zero,Multiset.sum_zero] at sx sy
  rcases show A.card=1 ∨ A.card=2 by omega with g|g
  · obtain ⟨i,rfl⟩ := oneElt g
    simp only [Multiset.sum_cons,Multiset.sum_zero] at sx
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : c=4 ∧ i=7 ∧ d=4 ∧ b=7 ∧ N=7 := by omega
    exact listCCCCDHEHH h q
  have a := (highPair u g (by omega)).resolve_left (by rintro ⟨_,va⟩; omega)
  rw [a.1] at h
  rcases show (c=4 ∧ d=4 ∧ b=7 ∧ N=9) ∨ (c=4 ∧ d=5 ∧ b=7 ∧ N=8) ∨
      (c=5 ∧ d=5 ∧ b=8 ∧ N=9) by omega with
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact listCCCCDEFEHJ h q
  · exact listCCCCDEFFHI h q
  exact listCCCCCDEFFIJ h q

theorem rareTwo (p : Plan d b N L y J) (w : 4≤c) (e : c+3<b)
    (h : 3 ::ₘ I=stack c k+A) (u : Bound 4 A) (v : 1≤A.card)
    (sx : k+A.sum=2*(L.card+3+A.card))
    (sy : d+b+N+L.sum=2*(c+k+A.card+(L.card+3))) : P 3 y I J := by
  obtain ⟨l,t,m,n,_,z,more,_,q⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ : c=4 ∧ d=5 ∧ b=8 := by omega
  have := u.sum
  have := (more (by decide)).sum
  rcases show L.card=0 ∨ L.card=1 by omega with r|r
  · have : L=0 := Multiset.card_eq_zero.mp r
    subst L
    simp only [Multiset.card_zero,Multiset.sum_zero] at sx sy
    rcases show A.card=1 ∨ A.card=2 by omega with g|g
    · obtain ⟨i,rfl⟩ := oneElt g
      have := u i (by simp)
      simp only [Multiset.sum_cons,Multiset.sum_zero] at sx
      rcases show (i=4 ∧ k=4 ∧ N=11) ∨ (i=5 ∧ k=3 ∧ N=9) by omega with
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact listCCCCDDDDEFIL h q
      exact listCCCCDDDFFIJ h q
    obtain ⟨rfl,rfl⟩ : k=2 ∧ N=9 := by omega
    have a := (highPair u g (by omega)).resolve_right (by rintro ⟨_,va⟩; omega)
    rw [a.1] at h
    exact listCCCCDDEEFIJ h q
  obtain ⟨j,rfl⟩ := oneElt r
  have := more (by decide) j (by simp)
  have g : A.card=1 := by omega
  obtain ⟨i,rfl⟩ := oneElt g
  have := u i (by simp)
  simp only [Multiset.sum_cons,Multiset.sum_zero] at sx sy
  obtain ⟨rfl,rfl⟩ : i=4 ∧ k=6 := by omega
  rcases show (N=8 ∧ j=9) ∨ (N=9 ∧ j=8) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact listCCCCDDDDDDEFIIJ h q
  exact listCCCCDDDDDDEFIIJ h (q.trans (by decide))

theorem trim (h : Bound d A) :
    ∃ L, A=Multiset.replicate (A.count d) d+L ∧ Bound (d+1) L := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp [Bound]⟩
  | cons i A ih =>
    obtain ⟨L,u,v⟩ := ih (fun _ m => h _ (Multiset.mem_cons_of_mem m))
    rw [Multiset.count_cons]
    by_cases e : i=d
    · subst i
      exact ⟨L,by simp only [if_true,Multiset.replicate_succ,Multiset.cons_add]; rw [←u],v⟩
    refine ⟨i ::ₘ L,?_,?_⟩
    · simp only [if_neg (Ne.symm e),add_zero,Multiset.add_cons]
      rw [←u]
    have := h _ (Multiset.mem_cons_self _ _)
    simpa [Bound] using And.intro (show d+1≤ i by omega) v

theorem arrange (u : Bound 2 A) (t : 3∈A) :
    ∃ k K, 1≤k ∧ A=stack (A.count 2) k+K ∧ Bound 4 K := by
  obtain ⟨B,a,b⟩ := trim u
  obtain ⟨K,p,q⟩ := trim b
  rw [a] at t
  have m : 3∈B := (Multiset.mem_add.mp t).resolve_left (by simp [Multiset.mem_replicate])
  refine ⟨B.count 3,K,Multiset.count_pos.mpr m,?_,q⟩
  rw [stack,add_assoc,←p,←a]

theorem pickFace (hy : Bound 4 (y ::ₘ J)) (low : ∃ i∈y ::ₘ J,i≤5) :
    ∃ d, 4≤d ∧ d≤5 ∧ Bound d (y ::ₘ J) ∧ d∈y ::ₘ J := by
  obtain ⟨d,L,m,v⟩ := least (K:=y ::ₘ J) (by simp)
  rw [m] at hy low ⊢
  obtain ⟨i,h,t⟩ := low
  have g : Bound d (d ::ₘ L) := by simpa [Bound] using v
  have := g i h
  exact ⟨d,hy d (by simp),by omega,g,by simp⟩

theorem manyFaces (u : d≤5) (m : d∈y ::ₘ J) (v : Enough 6 (y ::ₘ J))
    (s : 15≤y+J.sum)
    (r : ¬∃ N L, y ::ₘ J=d ::ₘ N ::ₘ L ∧ (y=d ∨ y=N) ∧ d+4≤N) :
    2≤J.card := by
  obtain ⟨K,e⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨N,n,t⟩ := v
  rw [e] at n
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp n).resolve_left (by omega))
  have ca := congrArg Multiset.card e
  simp only [Multiset.card_cons] at ca
  by_contra hn
  have : L=0 := Multiset.card_eq_zero.mp (by omega)
  subst L
  have w : y∈d ::ₘ N ::ₘ (0:Bag) := e ▸ Multiset.mem_cons_self _ _
  have su := congrArg Multiset.sum e
  simp only [Multiset.sum_cons,Multiset.sum_zero] at su
  exact r ⟨N,0,e,by simpa using w,by omega⟩

set_option maxHeartbeats 800000 in
theorem markedMany (r : Ready 3 y I J) (hy : Bound 4 (y ::ₘ J))
    (low : ∃ i∈y ::ₘ J,i≤5) (high : Enough 6 (y ::ₘ J))
    (w : 4≤(3 ::ₘ I).count 2) (mx : Enough 4 (3 ::ₘ I)) : P 3 y I J := by
  have j : Bound 2 (3 ::ₘ I) := by simpa [Bound] using r.hi
  obtain ⟨k,A,t,h,u⟩ := arrange j (by simp)
  generalize (3 ::ₘ I).count 2=c at w h
  have v : 1≤A.card := by
    obtain ⟨M,m,g⟩ := mx
    rw [h] at m
    have l : M∈A := (Multiset.mem_add.mp m).resolve_left (by
      simp only [stack,Multiset.mem_add,Multiset.mem_replicate]; omega)
    exact Multiset.card_pos.mpr (by intro z; rw [z] at l; simp at l)
  have ca := congrArg Multiset.card h
  have su := congrArg Multiset.sum h
  simp only [stack,Multiset.card_cons,Multiset.sum_cons,Multiset.card_add,
    Multiset.sum_add,Multiset.card_replicate,Multiset.sum_replicate,smul_eq_mul] at ca su
  have sx := r.sx
  have sy := r.sy
  have := u.sum
  obtain ⟨d,g,f,m,e⟩ := pickFace hy low
  by_cases z : ∃ N L, y ::ₘ J=d ::ₘ N ::ₘ L ∧ (y=d ∨ y=N) ∧ d+4≤N
  · obtain ⟨N,L,o,a,b⟩ := z
    obtain ⟨M,K,rfl,_⟩ := least (K:=A) v
    have := u M (by simp)
    rcases show d=4 ∨ d=5 by omega with rfl|rfl
    · exact pend4 a o b (fund h (by omega) t (by omega)) r
    exact pend5 a o b (fund h (by omega) t (by omega)) r
  obtain ⟨b,N,L,p⟩ := twoFaces g f m e high (manyFaces f e high (by omega) z) z
  have cj := congrArg Multiset.card p.tail
  have sj := congrArg Multiset.sum p.tail
  simp only [Multiset.card_cons,Multiset.sum_cons] at cj sj
  by_cases l : k=1
  · subst k
    by_cases n : b≤c+2
    · obtain ⟨M,K,rfl,a⟩ := oddMember (I:=A) (by omega)
      have := u M (by simp)
      exact single p h (by omega) n r
    exact rareOne p w (by omega) h u v (by omega) (by omega)
  by_cases n : b≤c+3
  · obtain ⟨M,K,rfl,_⟩ := least (K:=A) v
    exact dual p h (u M (by simp)) (by omega) w n r
  exact rareTwo p w (by omega) h u v (by omega) (by omega)
end Threes
end Patch

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y I J ih _ hy hi hj sx sy _ lo up w he mx
  subst x
  refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.Patch.Threes.markedMany ⟨?_,hi,?_,sx,sy⟩ ?_ lo up w mx
  · intro u v K L lt hu hv hk hl
    exact ih u v K L lt hu hv
      (fun i m => Nat.le_trans (by decide : 1≤2) (hk i m))
      (fun i m => Nat.le_trans (by decide : 1≤2) (hl i m))
  · exact fun i m => Nat.le_trans (by decide : 3≤4) (hj i m)
  exact fun i m => (Multiset.mem_cons.mp m).elim (fun e => e.symm ▸ hy) (hj _)
