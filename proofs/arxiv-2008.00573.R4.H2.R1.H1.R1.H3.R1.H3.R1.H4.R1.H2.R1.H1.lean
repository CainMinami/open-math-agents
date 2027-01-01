import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Bounded inventory after removing two kinds of strips

Use gp4's square construction and the path calculus by gp10.
Keep each marked label and a high on each side. Remove pairs of
fours and sixes opposite two triangles until neither is possible.
The three threshold exclusions now leave 18 pairs of inventories
and 83 contact requests. Each has a strip closing by reflection.
-/
namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1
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
def Touch (i : V) (j : F) : Prop := ∃ q ∈ T, ∃ b c, q.rect.1 b = i ∧ q.rect.2 c = j
def Solid : Prop := ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∃ v, ∀ q ∈ T, ∀ b c, paint t z (Tile.edge q b c) = v
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Web (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Solid T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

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
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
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
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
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
  ⟨h.closed nd,close_flat T rim h.rows h.cols h.spread,⟨_,_,hr,h.rows⟩,⟨_,_,hs,h.cols⟩⟩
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

abbrev Pop := Multiset ℕ
def left (e f g : ℕ) (A : Pop) := 2 ::ₘ
  (Multiset.replicate e 4 + Multiset.replicate f 5 + Multiset.replicate g 6 + A)
def right (q t : ℕ) (B : Pop) := Multiset.replicate q 4 + Multiset.replicate t 3 + B
def Can (x y : ℕ) (X Y : Pop) := ∃ Q, Chunk X Y Q ∧ (x,y) ∈ Q

theorem sure {I J : List ℕ} {x y : ℕ} {X Y : Pop}
    (p : List ℕ) (h : check I J [(x,y)] p=true) (a : ↑I=X) (b : ↑J=Y) :
    Can x y X Y := by
  subst X Y
  exact ⟨_,check_sound (I:=I) (J:=J) (Q:=[(x,y)]) p h,by simp⟩

theorem extend {x y : ℕ} {X Y : Pop} (h : Can x y X Y) :
    Can x y (X + {4}) (Y + {4}) ∧ Can x y (X + {6}) (Y + (3 ::ₘ 3 ::ₘ 0)) := by
  obtain ⟨Q,u,v⟩ := h
  have a : Chunk ([4] : List ℕ) ([4] : List ℕ) {q | q ∈ ([] : List (ℕ × ℕ))} :=
    check_sound (I:=[4]) (J:=[4]) (Q:=[]) [4224,2] (by decide)
  have b : Chunk ([6] : List ℕ) ([3,3] : List ℕ) {q | q ∈ ([] : List (ℕ × ℕ))} :=
    check_sound (I:=[6]) (J:=[3,3]) (Q:=[]) [3265,1,3072] (by decide)
  exact ⟨⟨_,u.append a,Or.inl v⟩,⟨_,u.append b,Or.inl v⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEG_DDG_CD : Can 2 3 (left 1 0 1 (↑([] : List ℕ) : Pop)) (right 0 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 2, 4]) (J:=[3, 6, 3]) [3265, 1, 6144, 3136, 131, 0] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEG_DDG_ED : Can 4 3 (left 1 0 1 (↑([] : List ℕ) : Pop)) (right 0 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 2]) (J:=[6, 3, 3]) [6272, 2, 3264, 67, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEG_DDG_EG : Can 4 6 (left 1 0 1 (↑([] : List ℕ) : Pop)) (right 0 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 2]) (J:=[6, 3, 3]) [6272, 2, 3264, 67, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEG_DDG_GD : Can 6 3 (left 1 0 1 (↑([] : List ℕ) : Pop)) (right 0 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 2]) (J:=[3, 6, 3]) [3264, 2, 6144, 3200, 67, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEG_DDG_GG : Can 6 6 (left 1 0 1 (↑([] : List ℕ) : Pop)) (right 0 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 2]) (J:=[6, 3, 3]) [6272, 2, 3264, 67, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDEG_EE : Can 4 4 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 1 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 2, 4]) (J:=[4, 3, 3, 6]) [4288, 2, 3201, 3074, 6210, 1, 129, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDEG_GE : Can 6 4 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 1 2 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 6, 2]) (J:=[6, 3, 4, 3]) [6272, 2, 3201, 193, 4098, 3138, 1, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_CD : Can 2 3 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 4, 4, 2]) (J:=[6, 5, 3, 3, 3]) [6273, 1, 5312, 131, 3203, 3137, 6, 0, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_ED : Can 4 3 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 4, 4, 2]) (J:=[6, 5, 3, 3, 3]) [6272, 2, 5313, 129, 3203, 3136, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_EF : Can 4 5 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 4, 4, 2]) (J:=[3, 5, 6, 3, 3]) [3264, 2, 5120, 6272, 131, 3201, 3139, 6, 5, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_EG : Can 4 6 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 6, 4, 2]) (J:=[6, 5, 3, 3, 3]) [6272, 2, 5249, 193, 3201, 3136, 1, 4, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_GD : Can 6 3 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 4, 6, 2]) (J:=[6, 3, 3, 5, 3]) [6273, 1, 3200, 131, 3072, 5315, 65, 5, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_GF : Can 6 5 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 4, 2, 4]) (J:=[3, 5, 6, 3, 3]) [3265, 1, 5120, 6273, 129, 3136, 1, 3074, 131, 0] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDFG_GG : Can 6 6 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 6, 4, 2]) (J:=[6, 5, 3, 3, 3]) [6273, 1, 5248, 195, 3201, 3136, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEEG_DDDEFG_EE : Can 4 4 (left 4 0 1 (↑([] : List ℕ) : Pop)) (right 1 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[6, 2, 4, 4, 4, 4]) (J:=[5, 4, 3, 6, 3, 3]) [5312, 2, 4161, 131, 3074, 6275, 129, 3074, 4, 3072, 131, 0] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEEG_DDDEFG_GE : Can 6 4 (left 4 0 1 (↑([] : List ℕ) : Pop)) (right 1 3 (↑([5, 6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 4, 4, 4, 2]) (J:=[4, 3, 5, 6, 3, 3]) [4224, 2, 3264, 2, 5120, 6273, 129, 3202, 3136, 1, 3, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDDH_CD : Can 2 3 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 2, 4, 6]) (J:=[7, 3, 3, 3]) [7297, 1, 3136, 129, 1, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDDH_ED : Can 4 3 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 4, 2]) (J:=[7, 3, 3, 3]) [7297, 1, 3264, 131, 3072, 3136, 1, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDDH_EH : Can 4 7 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 6, 2]) (J:=[7, 3, 3, 3]) [7296, 2, 3200, 195, 3072, 3136, 1, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDDH_GD : Can 6 3 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 4, 6, 2]) (J:=[7, 3, 3, 3]) [7297, 1, 3200, 195, 3072, 3136, 1, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEG_DDDH_GH : Can 6 7 (left 2 0 1 (↑([] : List ℕ) : Pop)) (right 0 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 2, 4]) (J:=[3, 3, 7, 3]) [3264, 2, 3072, 7297, 1, 3136, 131, 0] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDEH_EE : Can 4 4 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 1 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[6, 4, 2, 4, 4]) (J:=[4, 3, 7, 3, 3]) [4288, 2, 3201, 7170, 3136, 133, 0, 3074, 129, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEEEG_DDDEH_GE : Can 6 4 (left 3 0 1 (↑([] : List ℕ) : Pop)) (right 1 3 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 4, 4, 2]) (J:=[4, 7, 3, 3, 3]) [4224, 2, 7360, 2, 3200, 3200, 3136, 1, 3, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFG_DDDDG_CD : Can 2 3 (left 0 2 1 (↑([] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 2, 6]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3232, 3136, 1, 1, 3265, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFG_DDDDG_FD : Can 5 3 (left 0 2 1 (↑([] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 6]) (J:=[3, 6, 3, 3, 3]) [3232, 2, 6144, 65, 161, 3072, 3265, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFG_DDDDG_FG : Can 5 6 (left 0 2 1 (↑([] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 6]) (J:=[3, 6, 3, 3, 3]) [3232, 2, 6144, 65, 161, 3072, 3265, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFG_DDDDG_GD : Can 6 3 (left 0 2 1 (↑([] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 5, 5, 2]) (J:=[3, 3, 6, 3, 3]) [3264, 2, 3072, 6305, 1, 3232, 3136, 1, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFG_DDDDG_GG : Can 6 6 (left 0 2 1 (↑([] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 2, 6]) (J:=[6, 3, 3, 3, 3]) [6304, 2, 3232, 3137, 4, 3, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDEG_ED : Can 4 3 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 1 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 5, 5, 2]) (J:=[6, 3, 3, 4, 3, 3]) [6273, 1, 3264, 163, 3072, 4258, 3074, 3136, 1, 4, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDEG_EE : Can 4 4 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 1 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 6, 5, 5, 2]) (J:=[4, 3, 3, 6, 3, 3]) [4224, 2, 3264, 2, 3072, 6305, 1, 3232, 3136, 1, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDEG_EG : Can 4 6 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 1 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 6, 5, 2]) (J:=[6, 3, 3, 3, 4, 3]) [6305, 1, 3200, 3264, 165, 3074, 4100, 3140, 1, 3, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDEG_FE : Can 5 4 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 1 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 6, 5, 2]) (J:=[6, 3, 3, 4, 3, 3]) [6305, 1, 3200, 3264, 165, 4096, 3074, 3138, 1, 3, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDEG_GE : Can 6 4 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 1 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 6, 5, 2, 4]) (J:=[4, 3, 6, 3, 3, 3]) [4257, 1, 3264, 6146, 161, 3072, 3136, 1, 3074, 131, 0] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_CD : Can 2 3 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 7, 4, 2]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3297, 3201, 3076, 67, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_ED : Can 4 3 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 7, 4, 2]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3296, 3202, 3138, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_EG : Can 4 6 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 7, 4, 2]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3296, 3202, 3138, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_FD : Can 5 3 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 7, 4, 2]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3296, 3202, 3138, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_FG : Can 5 6 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 7, 2]) (J:=[3, 6, 3, 3, 3]) [3232, 2, 6144, 129, 3297, 3137, 4, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_HD : Can 7 3 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[7, 4, 2, 5]) (J:=[3, 3, 6, 3, 3]) [3296, 2, 3072, 6273, 3074, 67, 3, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFH_DDDDG_HG : Can 7 6 (left 1 1 0 (↑([7] : List ℕ) : Pop)) (right 0 4 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 7, 4, 2]) (J:=[6, 3, 3, 3, 3]) [6305, 1, 3296, 3200, 3074, 67, 5, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_CD : Can 2 3 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_ED : Can 4 3 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_EH : Can 4 7 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_FD : Can 5 3 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_FH : Can 5 7 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_GD : Can 6 3 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFG_DDDDDH_GH : Can 6 7 (left 1 2 1 (↑([] : List ℕ) : Pop)) (right 0 5 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3]) [7296, 2, 3232, 163, 3072, 3137, 4, 3072, 195, 0, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_CD : Can 2 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 6, 2, 5, 5]) (J:=[6, 3, 3, 3, 3, 3, 4, 3]) [6304, 2, 3233, 3267, 3138, 1, 4, 3, 3072, 3233, 1, 4096, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_FD : Can 5 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 6, 5, 5]) (J:=[6, 3, 3, 3, 3, 3, 3, 4]) [6304, 2, 3137, 163, 3072, 193, 3072, 3074, 163, 3072, 3074, 163, 4098, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_FE : Can 5 4 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 5, 5, 5, 2, 5]) (J:=[4, 3, 3, 3, 3, 6, 3, 3]) [4288, 2, 3233, 3074, 3232, 165, 3072, 6146, 3140, 1, 4, 2, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_FG : Can 5 6 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 5, 6, 5]) (J:=[6, 3, 3, 3, 3, 3, 4, 3]) [6305, 1, 3136, 161, 3074, 163, 3072, 3074, 195, 3074, 2, 4096, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_GD : Can 6 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 6, 5, 2, 5]) (J:=[4, 3, 3, 6, 3, 3, 3, 3]) [4256, 2, 3233, 3074, 195, 6146, 3074, 161, 3074, 3137, 4, 3, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_GE : Can 6 4 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 6, 5, 5, 5, 2]) (J:=[3, 4, 6, 3, 3, 3, 3, 3]) [3232, 2, 4096, 193, 6144, 3232, 3235, 161, 3072, 3076, 3136, 1, 4, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDEG_GG : Can 6 6 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 5, 2, 6]) (J:=[4, 3, 3, 6, 3, 3, 3, 3]) [4257, 1, 3232, 3074, 161, 6146, 3074, 161, 3074, 67, 3, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFFG_DDDDDDEEG_ED : Can 4 3 (left 1 4 1 (↑([] : List ℕ) : Pop)) (right 2 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 4, 5, 5, 6, 2]) (J:=[3, 4, 3, 4, 6, 3, 3, 3, 3]) [3233, 1, 4096, 161, 3072, 4224, 2, 6305, 1, 3232, 3266, 3140, 1, 3, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFFG_DDDDDDEEG_EE : Can 4 4 (left 1 4 1 (↑([] : List ℕ) : Pop)) (right 2 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[6, 5, 5, 2, 4, 5, 5]) (J:=[4, 6, 3, 4, 3, 3, 3, 3, 3]) [4288, 2, 6305, 3074, 4258, 3137, 135, 3078, 167, 3072, 1, 3074, 165, 3072, 1, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFFG_DDDDDDEEG_EG : Can 4 6 (left 1 4 1 (↑([] : List ℕ) : Pop)) (right 2 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 6, 5, 2, 5, 5]) (J:=[6, 3, 4, 3, 3, 3, 3, 3, 4]) [6305, 1, 3200, 4288, 3074, 163, 3140, 1, 3, 3074, 161, 3072, 3074, 163, 4096, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFH_DDDDDDG_CD : Can 2 3 (left 0 3 0 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 5, 7]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6305, 1, 3136, 161, 3074, 163, 3074, 3074, 225, 3072, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFH_DDDDDDG_FD : Can 5 3 (left 0 3 0 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 7, 2]) (J:=[3, 6, 3, 3, 3, 3, 3]) [3232, 2, 6144, 161, 3233, 3297, 3076, 3140, 1, 3, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFH_DDDDDDG_FG : Can 5 6 (left 0 3 0 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 5, 5, 7]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6305, 1, 3136, 161, 3074, 163, 3072, 3074, 227, 3074, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFH_DDDDDDG_HD : Can 7 3 (left 0 3 0 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 7, 5, 2]) (J:=[3, 6, 3, 3, 3, 3, 3]) [3232, 2, 6144, 161, 3296, 3232, 3074, 3141, 6, 5, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFH_DDDDDDG_HG : Can 7 6 (left 0 3 0 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[7, 5, 5, 2, 5]) (J:=[3, 3, 6, 3, 3, 3, 3]) [3296, 2, 3072, 6305, 3074, 163, 3072, 3137, 4, 0, 161, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFH_DDDDDDEG_ED : Can 4 3 (left 1 3 0 (↑([7] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 5, 5, 2, 7]) (J:=[4, 3, 6, 3, 3, 3, 3, 3]) [4225, 1, 3233, 1, 6144, 161, 3233, 3137, 4, 3072, 225, 3074, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFH_DDDDDDEG_EE : Can 4 4 (left 1 3 0 (↑([7] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 7, 5, 5, 5, 2]) (J:=[4, 3, 6, 3, 3, 3, 3, 3]) [4225, 1, 3296, 2, 6144, 3232, 3232, 3074, 163, 3072, 3136, 1, 4, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFH_DDDDDDEG_EG : Can 4 6 (left 1 3 0 (↑([7] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 7, 5, 2, 5, 5]) (J:=[6, 3, 3, 3, 3, 3, 3, 4]) [6273, 1, 3296, 163, 3072, 3136, 1, 3074, 163, 3072, 3074, 163, 4098, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFH_DDDDDDEG_FE : Can 5 4 (left 1 3 0 (↑([7] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[7, 5, 2, 4, 5, 5]) (J:=[3, 6, 3, 3, 3, 3, 3, 4]) [3296, 2, 6144, 3233, 3137, 4, 0, 3200, 163, 3074, 3074, 161, 4096, 1] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFFH_DDDDDDEG_HE : Can 7 4 (left 1 3 0 (↑([7] : List ℕ) : Pop)) (right 1 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 7, 5, 5, 5, 2]) (J:=[4, 3, 6, 3, 3, 3, 3, 3]) [4224, 2, 3297, 1, 6144, 3232, 3232, 3074, 163, 3072, 3137, 6, 0, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_ID : Can 8 3 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 8, 5, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6272, 2, 3232, 259, 3072, 3235, 3076, 3136, 1, 3, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_IG : Can 8 6 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 4, 2, 8]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6305, 1, 3232, 3202, 3136, 1, 3076, 261, 0, 3072, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_CD : Can 2 3 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 8, 5, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6305, 1, 3200, 3328, 165, 3072, 3074, 3138, 1, 3, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_ED : Can 4 3 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 8, 5, 5, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6273, 1, 3328, 163, 3072, 3232, 3074, 3141, 6, 5, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_EG : Can 4 6 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[8, 5, 5, 4, 2]) (J:=[3, 3, 6, 3, 3, 3, 3]) [3328, 2, 3072, 6305, 3074, 3232, 3074, 131, 3138, 1, 4, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_FD : Can 5 3 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 4, 8, 5, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6305, 1, 3200, 3328, 3074, 163, 3072, 3141, 6, 5, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFFI_DDDDDDG_FG : Can 5 6 (left 1 2 0 (↑([8] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 8, 5, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6272, 2, 3232, 259, 3072, 3235, 3076, 3136, 1, 3, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFGH_DDDDDDG_GD : Can 6 3 (left 1 1 1 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[7, 5, 4, 2, 6]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6369, 1, 3232, 3200, 3074, 3137, 6, 5, 2, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCEFGH_DDDDDDG_GG : Can 6 6 (left 1 1 1 (↑([7] : List ℕ) : Pop)) (right 0 6 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[4, 5, 6, 7, 2]) (J:=[6, 3, 3, 3, 3, 3, 3]) [6273, 1, 3232, 195, 3072, 3299, 3076, 3140, 1, 4, 3, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDDH_CD : Can 2 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 0 7 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3, 3, 3]) [7329, 1, 3232, 3232, 3074, 163, 3072, 3139, 6, 5, 2, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDDH_FD : Can 5 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 0 7 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3, 3, 3]) [7329, 1, 3232, 3232, 165, 3074, 3076, 3136, 1, 4, 3, 3265, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDDH_FH : Can 5 7 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 0 7 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[6, 5, 5, 5, 5, 2]) (J:=[3, 3, 7, 3, 3, 3, 3, 3]) [3264, 2, 3072, 7329, 1, 3232, 3235, 161, 3076, 3074, 3140, 1, 4, 3] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDDH_GD : Can 6 3 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 0 7 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3, 3, 3]) [7329, 1, 3232, 3235, 161, 3076, 3074, 3140, 1, 4, 3, 3264, 2, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFFG_DDDDDDDH_GH : Can 6 7 (left 0 4 1 (↑([] : List ℕ) : Pop)) (right 0 7 (↑([7] : List ℕ) : Pop)) :=
  sure (I:=[5, 5, 5, 5, 2, 6]) (J:=[7, 3, 3, 3, 3, 3, 3, 3]) [7329, 1, 3232, 3235, 161, 3072, 3076, 3136, 1, 4, 3, 3265, 1, 3072] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFGH_DDDDDDDDG_GD : Can 6 3 (left 0 3 1 (↑([7] : List ℕ) : Pop)) (right 0 8 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[7, 5, 6, 5, 5, 2]) (J:=[3, 3, 6, 3, 3, 3, 3, 3, 3]) [3296, 2, 3072, 6305, 3074, 195, 3072, 3232, 3074, 161, 3076, 3137, 6, 5, 2] (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem winCFFFGH_DDDDDDDDG_GG : Can 6 6 (left 0 3 1 (↑([7] : List ℕ) : Pop)) (right 0 8 (↑([6] : List ℕ) : Pop)) :=
  sure (I:=[5, 2, 6, 5, 5, 7]) (J:=[3, 6, 3, 3, 3, 3, 3, 3, 3]) [3232, 2, 6144, 65, 193, 3072, 3232, 3074, 161, 3074, 3074, 225, 3074, 2, 3072] (by decide) (by decide) (by decide)


theorem sumLow {k : ℕ} {A : Pop} (h : ∀ a ∈ A, k ≤ a) : k*A.card ≤ A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a B ih =>
    have t := h a (Multiset.mem_cons_self _ _)
    specialize ih (fun z e => h z (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]
    omega

theorem least (A : Pop) : A=0 ∨ ∃ a B, A=a ::ₘ B ∧ ∀ b ∈ B, a ≤ b := by
  induction A using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | @cons a A ih =>
    right
    rcases ih with rfl|⟨b,B,rfl,h⟩
    · exact ⟨a,0,rfl,by simp⟩
    rcases Nat.le_total a b with u|u
    · exact ⟨a,_,rfl,fun z e => (Multiset.mem_cons.mp e).elim
        (fun k => k.symm ▸ u) (fun k => u.trans (h z k))⟩
    exact ⟨b,a ::ₘ B,Multiset.cons_swap _ _ _,fun z e =>
      (Multiset.mem_cons.mp e).elim (fun k => k.symm ▸ u) (h z)⟩

def Outside (e f t : ℕ) : Prop :=
  (e<2 ∨ t<4) ∧ (e<1 ∨ f<2 ∨ t<7) ∧ (f<4 ∨ t<8)

def Fits (x y e f g q t : ℕ) (A B : Pop) : Prop :=
  A.sum + 2*B.sum + 2*q = 2*e+f+4 + 6*A.card + 6*B.card ∧
  t+2+4*A.card+4*B.card = f + A.sum + 2*g + B.sum ∧
  1 ≤ g+A.card ∧ 2 ≤ t ∧ Outside e f t ∧ (x≠2 ∨ y=3) ∧
  (x=2 ∨ (x=4 ∧ 1≤e) ∨ (x=5 ∧ 1≤f) ∨ (x=6 ∧ 1≤g) ∨ x∈A) ∧
  (y=3 ∨ (y=4 ∧ 1≤q) ∨ y∈B)

def Last (x y e g q t : ℕ) (A : Pop) : Prop :=
  (e=0 ∨ q=0 ∨ (x=4 ∧ e=1) ∨ (y=4 ∧ q=1)) ∧
  (t<4 ∨ g=0 ∨ g=1 ∧ (A.card=0 ∨ x=6))

theorem limits {x y e f g q t : ℕ} {A B : Pop}
    (ha : ∀ i ∈ A, 7 ≤ i) (hb : ∀ i ∈ B, 5 ≤ i)
    (big : ∃ i ∈ B, 6 ≤ i) (fit : Fits x y e f g q t A B) :
    A.sum ≤ 6*A.card+2 ∧ A.card≤1 ∧ B.sum ≤ 3*B.card+5 := by
  obtain ⟨u,w,c,l,⟨a,b,d⟩,_⟩ := fit
  have ar := sumLow ha
  have br : 5*B.card+1 ≤ B.sum := by
    obtain ⟨z,h,hz⟩ := big
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem h
    have m := sumLow (k:=5) (A:=K) (fun i hi => hb i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega
  have bl := Multiset.card_pos_iff_exists_mem.mpr ⟨big.choose,big.choose_spec.1⟩
  by_cases h : t<4
  · have eq : f+A.sum+2*g=4*A.card+2 := by omega
    omega
  by_cases k : 8≤t
  · have : 2*e+f≤3 := by omega
    omega
  have : A.sum+f≤6*A.card+5 := by omega
  omega

theorem kindA {A : Pop} (ha : ∀ i ∈ A, 7 ≤ i)
    (ax : A.sum≤6*A.card+2) (c : A.card≤1) :
    A=0 ∨ A=(↑([7] : List ℕ) : Pop) ∨ A=(↑([8] : List ℕ) : Pop) := by
  rcases least A with rfl|⟨a,A,rfl,_⟩
  · exact .inl rfl
  have t := ha _ (Multiset.mem_cons_self _ _)
  rw [Multiset.card_cons] at c
  obtain rfl : A=0 := Multiset.card_eq_zero.mp (by omega)
  simp at ax
  rcases show a=7 ∨ a=8 by omega with rfl|rfl <;> decide

theorem kindB {B : Pop} (hb : ∀ i ∈ B, 5 ≤ i) (big : ∃ i ∈ B, 6 ≤ i)
    (bx : B.sum≤3*B.card+5) :
    B=(↑([6] : List ℕ) : Pop) ∨ B=(↑([7] : List ℕ) : Pop) ∨
    B=(↑([8] : List ℕ) : Pop) ∨ B=(↑([5,6] : List ℕ) : Pop) := by
  obtain ⟨a,h,u⟩ := big
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem h
  have g : ∀ i ∈ L, 5≤ i := fun i hi => hb i (Multiset.mem_cons_of_mem hi)
  have r := sumLow g
  rw [Multiset.sum_cons,Multiset.card_cons] at bx
  rcases least L with rfl|⟨b,L,rfl,_⟩
  · simp at bx
    rcases show a=6 ∨ a=7 ∨ a=8 by omega with rfl | rfl | rfl <;> decide
  have t := g _ (Multiset.mem_cons_self _ _)
  simp only [Multiset.card_cons,Multiset.sum_cons] at bx r
  obtain rfl : L=0 := Multiset.card_eq_zero.mp (by omega)
  simp at bx
  obtain ⟨rfl,rfl⟩ : a=6 ∧ b=5 := by omega
  decide


set_option maxHeartbeats 3600000 in
theorem base_G {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([] : List ℕ) : Pop) (↑([6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([] : List ℕ) : Pop)) (right q t (↑([6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  obtain rfl : g=1 := by omega
  rcases show f=0 ∨ f=2 ∨ f=4 by omega with rfl|rfl|rfl
  · obtain rfl : t=2 := by omega
    rcases show q=0 ∨ q=1 by omega with rfl|rfl
    · obtain rfl : e=1 := by omega
      rcases show x=2 ∨ x=4 ∨ x=6 by omega with rfl|rfl|rfl
      · obtain rfl : y=3 := by omega
        exact winCEG_DDG_CD
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCEG_DDG_ED
        · exact winCEG_DDG_EG
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCEG_DDG_GD
        · exact winCEG_DDG_GG
    · obtain ⟨rfl,rfl⟩ : e=2 ∧ y=4 := by omega
      rcases show x=4 ∨ x=6 by omega with rfl|rfl
      · exact winCEEG_DDEG_EE
      · exact winCEEG_DDEG_GE
  · obtain rfl : t=4 := by omega
    rcases show q=0 ∨ q=1 by omega with rfl|rfl
    · obtain rfl : e=0 := by omega
      rcases show x=2 ∨ x=5 ∨ x=6 by omega with rfl|rfl|rfl
      · obtain rfl : y=3 := by omega
        exact winCFFG_DDDDG_CD
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCFFG_DDDDG_FD
        · exact winCFFG_DDDDG_FG
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCFFG_DDDDG_GD
        · exact winCFFG_DDDDG_GG
    · obtain rfl : e=1 := by omega
      rcases show x=4 ∨ x=5 ∨ x=6 by omega with rfl|rfl|rfl
      · rcases show y=3 ∨ y=4 ∨ y=6 by omega with rfl|rfl|rfl
        · exact winCEFFG_DDDDEG_ED
        · exact winCEFFG_DDDDEG_EE
        · exact winCEFFG_DDDDEG_EG
      · obtain rfl : y=4 := by omega
        exact winCEFFG_DDDDEG_FE
      · obtain rfl : y=4 := by omega
        exact winCEFFG_DDDDEG_GE
  · obtain rfl : t=6 := by omega
    rcases show q=1 ∨ q=2 by omega with rfl|rfl
    · obtain rfl : e=0 := by omega
      rcases show x=2 ∨ x=5 ∨ x=6 by omega with rfl|rfl|rfl
      · obtain rfl : y=3 := by omega
        exact winCFFFFG_DDDDDDEG_CD
      · rcases show y=3 ∨ y=4 ∨ y=6 by omega with rfl|rfl|rfl
        · exact winCFFFFG_DDDDDDEG_FD
        · exact winCFFFFG_DDDDDDEG_FE
        · exact winCFFFFG_DDDDDDEG_FG
      · rcases show y=3 ∨ y=4 ∨ y=6 by omega with rfl|rfl|rfl
        · exact winCFFFFG_DDDDDDEG_GD
        · exact winCFFFFG_DDDDDDEG_GE
        · exact winCFFFFG_DDDDDDEG_GG
    · obtain ⟨rfl,rfl⟩ : e=1 ∧ x=4 := by omega
      rcases show y=3 ∨ y=4 ∨ y=6 by omega with rfl|rfl|rfl
      · exact winCEFFFFG_DDDDDDEEG_ED
      · exact winCEFFFFG_DDDDDDEEG_EE
      · exact winCEFFFFG_DDDDDDEEG_EG

set_option maxHeartbeats 3600000 in
theorem base_H {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([] : List ℕ) : Pop) (↑([7] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([] : List ℕ) : Pop)) (right q t (↑([7] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  obtain rfl : g=1 := by omega
  rcases show f=0 ∨ f=2 ∨ f=4 by omega with rfl|rfl|rfl
  · obtain rfl : t=3 := by omega
    rcases show q=0 ∨ q=1 by omega with rfl|rfl
    · obtain rfl : e=2 := by omega
      rcases show x=2 ∨ x=4 ∨ x=6 by omega with rfl|rfl|rfl
      · obtain rfl : y=3 := by omega
        exact winCEEG_DDDH_CD
      · rcases show y=3 ∨ y=7 by omega with rfl|rfl
        · exact winCEEG_DDDH_ED
        · exact winCEEG_DDDH_EH
      · rcases show y=3 ∨ y=7 by omega with rfl|rfl
        · exact winCEEG_DDDH_GD
        · exact winCEEG_DDDH_GH
    · obtain ⟨rfl,rfl⟩ : e=3 ∧ y=4 := by omega
      rcases show x=4 ∨ x=6 by omega with rfl|rfl
      · exact winCEEEG_DDDEH_EE
      · exact winCEEEG_DDDEH_GE
  · obtain ⟨rfl,rfl,rfl⟩ : q=0 ∧ e=1 ∧ t=5 := by omega
    rcases show x=2 ∨ x=4 ∨ x=5 ∨ x=6 by omega with rfl|rfl|rfl|rfl
    · obtain rfl : y=3 := by omega
      exact winCEFFG_DDDDDH_CD
    · rcases show y=3 ∨ y=7 by omega with rfl|rfl
      · exact winCEFFG_DDDDDH_ED
      · exact winCEFFG_DDDDDH_EH
    · rcases show y=3 ∨ y=7 by omega with rfl|rfl
      · exact winCEFFG_DDDDDH_FD
      · exact winCEFFG_DDDDDH_FH
    · rcases show y=3 ∨ y=7 by omega with rfl|rfl
      · exact winCEFFG_DDDDDH_GD
      · exact winCEFFG_DDDDDH_GH
  · obtain ⟨rfl,rfl,rfl⟩ : q=0 ∧ e=0 ∧ t=7 := by omega
    rcases show x=2 ∨ x=5 ∨ x=6 by omega with rfl|rfl|rfl
    · obtain rfl : y=3 := by omega
      exact winCFFFFG_DDDDDDDH_CD
    · rcases show y=3 ∨ y=7 by omega with rfl|rfl
      · exact winCFFFFG_DDDDDDDH_FD
      · exact winCFFFFG_DDDDDDDH_FH
    · rcases show y=3 ∨ y=7 by omega with rfl|rfl
      · exact winCFFFFG_DDDDDDDH_GD
      · exact winCFFFFG_DDDDDDDH_GH

set_option maxHeartbeats 3600000 in
theorem base_I {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([] : List ℕ) : Pop) (↑([8] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([] : List ℕ) : Pop)) (right q t (↑([8] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem base_FG {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([] : List ℕ) : Pop) (↑([5, 6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([] : List ℕ) : Pop)) (right q t (↑([5, 6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  obtain ⟨rfl,rfl,rfl⟩ : f=0 ∧ g=1 ∧ t=3 := by omega
  rcases show q=0 ∨ q=1 by omega with rfl|rfl
  · obtain rfl : e=3 := by omega
    rcases show x=2 ∨ x=4 ∨ x=6 by omega with rfl|rfl|rfl
    · obtain rfl : y=3 := by omega
      exact winCEEEG_DDDFG_CD
    · rcases show y=3 ∨ y=5 ∨ y=6 by omega with rfl|rfl|rfl
      · exact winCEEEG_DDDFG_ED
      · exact winCEEEG_DDDFG_EF
      · exact winCEEEG_DDDFG_EG
    · rcases show y=3 ∨ y=5 ∨ y=6 by omega with rfl|rfl|rfl
      · exact winCEEEG_DDDFG_GD
      · exact winCEEEG_DDDFG_GF
      · exact winCEEEG_DDDFG_GG
  · obtain ⟨rfl,rfl⟩ : e=4 ∧ y=4 := by omega
    rcases show x=4 ∨ x=6 by omega with rfl|rfl
    · exact winCEEEEG_DDDEFG_EE
    · exact winCEEEEG_DDDEFG_GE

set_option maxHeartbeats 3600000 in
theorem baseH_G {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([7] : List ℕ) : Pop) (↑([6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([7] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([7] : List ℕ) : Pop)) (right q t (↑([6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  rcases show f=1 ∨ f=3 by omega with rfl|rfl
  · obtain ⟨rfl,rfl⟩ : q=0 ∧ e=1 := by omega
    rcases show g=0 ∨ g=1 by omega with rfl|rfl
    · obtain rfl : t=4 := by omega
      rcases show x=2 ∨ x=4 ∨ x=5 ∨ x=7 by omega with rfl|rfl|rfl|rfl
      · obtain rfl : y=3 := by omega
        exact winCEFH_DDDDG_CD
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCEFH_DDDDG_ED
        · exact winCEFH_DDDDG_EG
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCEFH_DDDDG_FD
        · exact winCEFH_DDDDG_FG
      · rcases show y=3 ∨ y=6 by omega with rfl|rfl
        · exact winCEFH_DDDDG_HD
        · exact winCEFH_DDDDG_HG
    · obtain ⟨rfl,rfl⟩ : t=6 ∧ x=6 := by omega
      rcases show y=3 ∨ y=6 by omega with rfl|rfl
      · exact winCEFGH_DDDDDDG_GD
      · exact winCEFGH_DDDDDDG_GG
  · rcases show g=0 ∨ g=1 by omega with rfl|rfl
    · obtain rfl : t=6 := by omega
      rcases show q=0 ∨ q=1 by omega with rfl|rfl
      · obtain rfl : e=0 := by omega
        rcases show x=2 ∨ x=5 ∨ x=7 by omega with rfl|rfl|rfl
        · obtain rfl : y=3 := by omega
          exact winCFFFH_DDDDDDG_CD
        · rcases show y=3 ∨ y=6 by omega with rfl|rfl
          · exact winCFFFH_DDDDDDG_FD
          · exact winCFFFH_DDDDDDG_FG
        · rcases show y=3 ∨ y=6 by omega with rfl|rfl
          · exact winCFFFH_DDDDDDG_HD
          · exact winCFFFH_DDDDDDG_HG
      · obtain rfl : e=1 := by omega
        rcases show x=4 ∨ x=5 ∨ x=7 by omega with rfl|rfl|rfl
        · rcases show y=3 ∨ y=4 ∨ y=6 by omega with rfl|rfl|rfl
          · exact winCEFFFH_DDDDDDEG_ED
          · exact winCEFFFH_DDDDDDEG_EE
          · exact winCEFFFH_DDDDDDEG_EG
        · obtain rfl : y=4 := by omega
          exact winCEFFFH_DDDDDDEG_FE
        · obtain rfl : y=4 := by omega
          exact winCEFFFH_DDDDDDEG_HE
    · obtain ⟨rfl,rfl,rfl,rfl⟩ : q=0 ∧ e=0 ∧ t=8 ∧ x=6 := by omega
      rcases show y=3 ∨ y=6 by omega with rfl|rfl
      · exact winCFFFGH_DDDDDDDDG_GD
      · exact winCFFFGH_DDDDDDDDG_GG

set_option maxHeartbeats 3600000 in
theorem baseH_H {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([7] : List ℕ) : Pop) (↑([7] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([7] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([7] : List ℕ) : Pop)) (right q t (↑([7] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem baseH_I {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([7] : List ℕ) : Pop) (↑([8] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([7] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([7] : List ℕ) : Pop)) (right q t (↑([8] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem baseH_FG {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([7] : List ℕ) : Pop) (↑([5, 6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([7] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([7] : List ℕ) : Pop)) (right q t (↑([5, 6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem baseI_G {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([8] : List ℕ) : Pop) (↑([6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([8] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([8] : List ℕ) : Pop)) (right q t (↑([6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : f=2 ∧ g=0 ∧ q=0 ∧ e=1 ∧ t=6 := by omega
  rcases show x=2 ∨ x=4 ∨ x=5 ∨ x=8 by omega with rfl|rfl|rfl|rfl
  · obtain rfl : y=3 := by omega
    exact winCEFFI_DDDDDDG_CD
  · rcases show y=3 ∨ y=6 by omega with rfl|rfl
    · exact winCEFFI_DDDDDDG_ED
    · exact winCEFFI_DDDDDDG_EG
  · rcases show y=3 ∨ y=6 by omega with rfl|rfl
    · exact winCEFFI_DDDDDDG_FD
    · exact winCEFFI_DDDDDDG_FG
  · rcases show y=3 ∨ y=6 by omega with rfl|rfl
    · exact winCEFFI_DDDDDDG_ID
    · exact winCEFFI_DDDDDDG_IG

set_option maxHeartbeats 3600000 in
theorem baseI_H {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([8] : List ℕ) : Pop) (↑([7] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([8] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([8] : List ℕ) : Pop)) (right q t (↑([7] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem baseI_I {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([8] : List ℕ) : Pop) (↑([8] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([8] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([8] : List ℕ) : Pop)) (right q t (↑([8] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

set_option maxHeartbeats 3600000 in
theorem baseI_FG {x y e f g q t : ℕ}
    (fit : Fits x y e f g q t (↑([8] : List ℕ) : Pop) (↑([5, 6] : List ℕ) : Pop))
    (last : Last x y e g q t (↑([8] : List ℕ) : Pop)) :
    Can x y (left e f g (↑([8] : List ℕ) : Pop)) (right q t (↑([5, 6] : List ℕ) : Pop)) := by
  simp [Fits,Outside,Last] at fit last
  omega

theorem base {x y e f g q t : ℕ} {A B : Pop}
    (ha : ∀ i ∈ A, 7 ≤ i) (hb : ∀ i ∈ B, 5 ≤ i)
    (big : ∃ i ∈ B, 6≤ i) (fit : Fits x y e f g q t A B)
    (last : Last x y e g q t A) : Can x y (left e f g A) (right q t B) := by
  obtain ⟨ax,c,bx⟩ := limits ha hb big fit
  rcases kindA ha ax c with rfl|rfl|rfl <;> rcases kindB hb big bx with rfl|rfl|rfl|rfl
  · exact base_G fit last
  · exact base_H fit last
  · exact base_I fit last
  · exact base_FG fit last
  · exact baseH_G fit last
  · exact baseH_H fit last
  · exact baseH_I fit last
  · exact baseH_FG fit last
  · exact baseI_G fit last
  · exact baseI_H fit last
  · exact baseI_I fit last
  · exact baseI_FG fit last

theorem peelE (e f g q t : ℕ) (A B : Pop) :
    left (e+1) f g A = left e f g A + {4} ∧
    right (q+1) t B = right q t B + {4} := by
  simp [left,right,Multiset.replicate_succ,Multiset.cons_swap]
  constructor <;> simp only [← Multiset.singleton_add] <;> ac_rfl

theorem peelG (e f g q t : ℕ) (A B : Pop) :
    left e f (g+1) A = left e f g A + {6} ∧
    right q (t+2) B = right q t B + (3 ::ₘ 3 ::ₘ 0) := by
  simp [left,right,Multiset.replicate_succ,Multiset.cons_swap]
  constructor <;> simp only [← Multiset.singleton_add] <;> ac_rfl

set_option maxHeartbeats 1600000 in
theorem anySize (n : ℕ) {x y e f g q t : ℕ} {A B : Pop}
    (ha : ∀ i ∈ A, 7 ≤ i) (hb : ∀ i ∈ B, 5 ≤ i)
    (big : ∃ i ∈ B, 6≤ i) (fit : Fits x y e f g q t A B) (size : e+g=n) :
    Can x y (left e f g A) (right q t B) := by
  induction n using Nat.strong_induction_on generalizing e g q t with
  | h n ih =>
    by_cases l : Last x y e g q t A
    · exact base ha hb big fit l
    obtain ⟨u,w,c,r,d,m,k,v⟩ := fit
    by_cases both : ¬ (e=0 ∨ q=0 ∨ (x=4 ∧ e=1) ∨ (y=4 ∧ q=1))
    · obtain ⟨i,rfl⟩ : ∃ i, e=i+1 := ⟨e-1,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, q=j+1 := ⟨q-1,by omega⟩
      have s : Fits x y i f g j t A B := by
        refine ⟨by omega,w,c,r,?_,m,?_,?_⟩
        · unfold Outside at d ⊢
          omega
        · rcases k with h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (.inl ⟨h.1,by omega⟩)
          · exact Or.inr (.inr (.inl h))
          · exact Or.inr (.inr (.inr (.inl h)))
          exact Or.inr (.inr (.inr (.inr h)))
        rcases v with h|h|h
        · exact Or.inl h
        · exact Or.inr (.inl ⟨h.1,by omega⟩)
        exact Or.inr (.inr h)
      obtain ⟨a,b⟩ := peelE i f g j t A B
      rw [a,b]
      exact (extend (ih (i+g) (by omega) s rfl)).1
    unfold Last at l
    obtain ⟨i,rfl⟩ : ∃ i, g=i+1 := ⟨g-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, t=j+2 := ⟨t-2,by omega⟩
    have s : Fits x y e f i q j A B := by
      refine ⟨u,by omega,by omega,by omega,?_,m,?_,v⟩
      · unfold Outside at d ⊢
        omega
      rcases k with h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (.inl h)
      · exact Or.inr (.inr (.inl h))
      · exact Or.inr (.inr (.inr (.inl ⟨h.1,by omega⟩)))
      exact Or.inr (.inr (.inr (.inr h)))
    obtain ⟨a,b⟩ := peelG e f i q j A B
    rw [a,b]
    exact (extend (ih (e+i) (by omega) s rfl)).2

variable {I J : Pop}

theorem restore {x y e f g q t : ℕ} {A B : Pop}
    (X : x ::ₘ I = left e f g A) (Y : y ::ₘ J = right q t B)
    (ha : ∀ i ∈ A, 7≤ i) (hb : ∀ i ∈ B, 5≤ i)
    (mx : ∃ i ∈ x ::ₘ I, 6≤ i) (my : ∃ i ∈ y ::ₘ J, 6≤ i)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (t2 : 2≤t) (out : Outside e f t) (k : x≠2 ∨ y=3) : P x y I J := by
  have h : 1≤g+A.card := by
    rw [X] at mx
    obtain ⟨z,hz,l⟩ := mx
    simp only [left,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_replicate] at hz
    rcases hz with h|(((h|h)|h)|h)
    · omega
    · omega
    · omega
    · omega
    have := Multiset.card_pos_iff_exists_mem.mpr ⟨z,h⟩
    omega
  have big : ∃ i ∈ B, 6≤ i := by
    rw [Y] at my
    obtain ⟨z,hz,l⟩ := my
    simp only [right,Multiset.mem_add,Multiset.mem_replicate] at hz
    exact ⟨z,hz.resolve_left (by omega),l⟩
  have cx := congrArg Multiset.card X
  have cy := congrArg Multiset.card Y
  have dx := congrArg Multiset.sum X
  have dy := congrArg Multiset.sum Y
  simp [left,right] at cx cy dx dy
  have fit : Fits x y e f g q t A B := by
    refine ⟨by omega,by omega,h,t2,out,k,?_,?_⟩
    · have m : x∈left e f g A := X ▸ Multiset.mem_cons_self _ _
      simp only [left,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_replicate] at m
      rcases m with h|(((h|h)|h)|h)
      · exact Or.inl h
      · exact Or.inr (.inl (by omega))
      · exact Or.inr (.inr (.inl (by omega)))
      · exact Or.inr (.inr (.inr (.inl (by omega))))
      exact Or.inr (.inr (.inr (.inr h)))
    have m : y∈right q t B := Y ▸ Multiset.mem_cons_self _ _
    simp only [right,Multiset.mem_add,Multiset.mem_replicate] at m
    rcases m with (h|h)|h
    · exact Or.inr (.inl (by omega))
    · exact Or.inl (by omega)
    exact Or.inr (.inr h)
  have got := anySize _ ha hb big fit rfl
  rw [← X,← Y] at got
  obtain ⟨_,u,v⟩ := got
  exact u.close v

theorem peelLow (k : ℕ) (h : ∀ i ∈ I, k ≤ i) :
    ∃ K, I = Multiset.replicate (I.count k) k + K ∧ ∀ j ∈ K, k+1 ≤ j := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons i M ih =>
    have a := h _ (Multiset.mem_cons_self i M)
    obtain ⟨K,hK,u⟩ := ih (fun z hz => h _ (Multiset.mem_cons_of_mem hz))
    by_cases hi : i = k
    · subst i
      refine ⟨K,?_,u⟩
      simp only [Multiset.count_cons_self, Multiset.replicate_succ, Multiset.cons_add,hK.symm]
    refine ⟨i ::ₘ K,?_,?_⟩
    · rw [Multiset.count_cons_of_ne (Ne.symm hi),Multiset.add_cons,← hK]
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|v
    · omega
    exact u _ v


end Tape
end Flux

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1.Flux.Tape in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro x y I J hx hy hi hj sx sy c _ mx my t z k out
  have l : ∀ i ∈ x ::ₘ I, 2≤ i := by simpa using And.intro hx hi
  have r : ∀ i ∈ y ::ₘ J, 3≤ i := by simpa using And.intro hy hj
  obtain ⟨W,w,m⟩ := peelLow 2 l
  have m4 : ∀ i ∈ W, 4≤ i := by
    intro i e
    have := m i e
    by_cases h : i=3
    · subst i
      have g := Multiset.count_pos.mpr e
      rw [w,Multiset.count_add] at z
      omega
    omega
  obtain ⟨E,e,m5⟩ := peelLow 4 m4
  obtain ⟨F,f,m6⟩ := peelLow 5 m5
  obtain ⟨A,a,ha⟩ := peelLow 6 m6
  obtain ⟨Q,q,u⟩ := peelLow 3 r
  obtain ⟨B,b,hb⟩ := peelLow 4 u
  have d : W.count 4 = (x ::ₘ I).count 4 := by rw [w,c]; simp
  have h : E.count 5 = (x ::ₘ I).count 5 := by
    rw [w,c,e]
    simp [Multiset.count_add,Multiset.count_replicate]
  have X : x ::ₘ I = left (W.count 4) (E.count 5) (F.count 6) A := by
    conv_lhs => rw [w,c,e,f,a]
    simp only [left,Multiset.replicate_succ,Multiset.replicate_zero,
      Multiset.cons_add,zero_add,add_assoc]
  have Y : y ::ₘ J = right (Q.count 4) ((y ::ₘ J).count 3) B := by
    unfold right
    conv_lhs => rw [q,b]
    ac_rfl
  exact restore X Y ha hb mx my sx sy t (by rw [d,h]; exact out) k
