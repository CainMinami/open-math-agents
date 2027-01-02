import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Uniform pentagons

Each vertex of degree k above three accounts for 3k-10 trivalent
vertices and 2k-6 pentagons. Strip paths preserve or exchange two
six-slot boundaries. Grouping the nontrivalent vertices gives both
endings except for a single small group. Explicit reflected paths
cover the exceptions. This uses the strip calculus of gp10 with
the marked formulation of xa1.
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
def increasing : ℕ → List ℕ → Bool
  | _, [] => true
  | k, i :: l => decide (k ≤ i) && increasing (i+1) l
theorem increasing_ok {k : ℕ} {l : List ℕ} (h : increasing k l = true) :
    l.Nodup ∧ ∀ j ∈ l, k ≤ j := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have lo : k ≤ i := of_decide_eq_true u
    obtain ⟨nd,hb⟩ := ih v
    refine ⟨List.nodup_cons.mpr ⟨fun e => ?_,nd⟩,fun j hj => ?_⟩
    · have := hb i e
      omega
    rcases List.mem_cons.mp hj with rfl|e
    · exact lo
    have := hb j e
    omega
def fresh (B : List New) (R : List Ticket) :=
  increasing 32 ((blacks B).map New.name) &&
  (increasing 32 ((whites B).map New.name) && increasing 32 (numbers R))
theorem fresh_ok {B : List New} {R : List Ticket} (h : fresh B R = true) :
    Clear B R := by
  obtain ⟨hb,g⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨a,b⟩ := increasing_ok hb
  obtain ⟨c,d⟩ := increasing_ok hw
  exact ⟨a,b,c,d,increasing_ok hr⟩

def sufficient (m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (a : Result) :=
  decide (a.dst = m.map (Slot.sub u) ∧ Own p₀ p₁ u ∧
    fresh a.add a.emit = true ∧ (blacks a.add).map New.deg = I ∧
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
    exact offer (u:=u) (Q:={q | q ∈ Q}) run (of_decide_eq_true hl) hm (fresh_ok hv) ht V F d t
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
namespace Path
theorem rotated {l r : List Slot} {a b : Mask} {I J : List ℕ} (i : ℕ)
    (h : Path l (r.rotate i) a b I J ∅) :
    Path l r a b I J ∅ := h.turn (List.rotate_perm _ _)


theorem repeatD {l : ℕ → List Slot} {a : Mask}
    (h : ∀ n, Path (l (n+6)) (l n) a a (Multiset.replicate 18 3) (Multiset.replicate 12 5) ∅)
    (t : ℕ) :
    Path (l (6*t)) (l 0) a a (Multiset.replicate (18*t) 3) (Multiset.replicate (12*t) 5) ∅ := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    simp only [Nat.mul_succ,Multiset.replicate_add]
    rw [add_comm (Multiset.replicate (18*t) 3),add_comm (Multiset.replicate (12*t) 5)]
    exact (h _).plus ih
end Path
namespace Pent
def ring6 (a b c d e f : ℕ) : List Slot :=
  [⟨false,0,a,(5,5),(1,0)⟩,
   ⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,
   ⟨true,3,d,(2,2),(4,3)⟩,
   ⟨false,4,e,(3,3),(5,4)⟩,
   ⟨true,5,f,(4,4),(0,5)⟩]
set_option maxHeartbeats 2500000 in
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
abbrev Bag := Multiset ℕ
abbrev Rim := List Slot
abbrev D (d : ℕ) : Bag := Multiset.replicate d 3
abbrev Pents (f : ℕ) : Bag := Multiset.replicate f 5

theorem adjust {l r : Rim} {a b : Mask} {I J K L : Bag}
    (h : Path l r a b I J ∅) (e : K = I) (f : L = J) : Path l r a b K L ∅ := e ▸ f ▸ h

theorem mid {a b x : ℕ} : ((List.replicate a 3 ++ x :: List.replicate b 3 : List ℕ) : Bag) =
    {x} + D (a+b) := by
  rw [← Multiset.coe_add,coe_push]
  change D a + ({x} + D b) = {x} + D (a+b)
  unfold D
  rw [Multiset.replicate_add,add_left_comm]

def X (x : ℕ) := ({x} : Bag) + D (3*x-10)
def Y (x : ℕ) := Pents (2*x-6)
abbrev RimA := ring6 1 2 2 2 2 3
abbrev RimB := ring6 1 3 2 2 2 2
def Both (I J : Bag) := Path RimA RimA [] all8 I J ∅ ∧ Path RimA RimB [] all8 I J ∅
def Mix (I J : Bag) :=
  (Path RimA RimA all8 all8 I J ∅ ∧ Path RimB RimB all8 all8 I J ∅) ∨
  (Path RimA RimB all8 all8 I J ∅ ∧ Path RimB RimA all8 all8 I J ∅)
def Sealed (I J : Bag) := ∃ l r : Rim, Span l r true I J ∅ ∧ Span.Closing l r

variable {l m r : Rim} {a b : Mask} {I J K L : Bag} {x y d e f g : ℕ}
theorem two (u : Path l m [] b ({x}+D d) (Pents f) ∅)
    (v : Path m r b all8 ({y}+D e) (Pents g) ∅)
    (u₀ : d+e = (3*x-10)+(3*y-10)) (v₀ : f+g = (2*x-6)+(2*y-6)) :
    Path l r [] all8 (X x+X y) (Y x+Y y) ∅ := by
  apply adjust (u.plus v)
  · unfold X D
    rw [add_add_add_comm, add_add_add_comm ({x} : Bag) (Multiset.replicate d 3),
      ← Multiset.replicate_add,← Multiset.replicate_add,u₀]
  · unfold Y Pents
    rw [← Multiset.replicate_add,← Multiset.replicate_add,v₀]
theorem one (u : Path l r a b ({x}+D d) (Pents f) ∅)
    (u₀ : d = 3*x-10) (v₀ : f = 2*x-6) : Path l r a b (X x) (Y x) ∅ := by
  subst d f
  exact u
theorem weaken (h : Path l r [] all8 I J ∅) (a : Mask) :
    Path l r a all8 I J ∅ := h.restrict (List.nil_subset _) (fun _ h => h)
theorem relax (h : Path l r [2,3,4,5] all8 I J ∅) :
    Path l r all8 all8 I J ∅ := h.restrict (by decide) (fun _ h => h)
theorem cap (h : Path RimA RimB [] all8 I J ∅) : Sealed I J :=
  ⟨_,_,h.harden (by decide),close6 1 2 2 2 2 3⟩
theorem Both.add (h : Both I J) (k : Mix K L) : Both (I+K) (J+L) := by
  rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨h.1.plus p,h.2.plus q⟩
  · exact ⟨h.2.plus q,h.1.plus p⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way0Hp0 : Path (ring6 1 2 1 2 1 3) (ring6 1 3 2 2 2 2) [] all8 (({7} + D 5)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 1 2 1 3) (ring6 1 3 2 2 2 2) [] all8 ([7,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 1 2 1 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [7,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [36, 40, 41, 38, 38, 36] [120, 123, 124, 115, 116, 109]) [225, 0, 1, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=5) (x:=7)).symm rfl
theorem way0H : Path (ring6 1 2 1 2 1 3) (ring6 1 3 2 2 2 2) [] all8 ({7}+D 5) (Pents 4) ∅ := by
  exact way0Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way1Hp0 : Path (ring6 1 2 1 2 1 3) (ring6 1 2 2 2 2 3) [] all8 (({7} + D 5)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 1 2 1 3) (ring6 1 2 2 2 2 3) [] all8 ([7,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 1 2 1 3) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [7,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [36, 36, 38, 38, 41, 40] [109, 114, 115, 123, 124, 121]) [225, 3, 0, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=5) (x:=7)).symm rfl
theorem way1H : Path (ring6 1 2 1 2 1 3) (ring6 1 2 2 2 2 3) [] all8 ({7}+D 5) (Pents 4) ∅ := by
  exact way1Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way2Np0 (n : ℕ) : Path (ring6 1 2 1 2 1 3) (ring2 (n+10) 1) [] [0] (({n+13} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 1 2 1 3) (ring2 (n+10) 1) [] [0] ([n+13] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+13]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 1 2 1 3)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[n+13]) (J:=[]) (false,32) n (ring6 1 2 1 2 1 3) [417, 0, 1]
      (replacement [32, 5] [99, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way2Np1 (n : ℕ) : Path (ring2 (n+16) 1) (ring2 (n+10) 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+16) 1) (ring2 (n+10) 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=[0]) (b:=[0]) (l:=(ring2 (n+16) 1)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 16 1) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way2Np2 : Path (ring2 10 1) (ring6 1 3 2 2 2 2) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring2 10 1) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 67, 68, 65, 65, 63] [201, 204, 205, 196, 197, 190]) [5120, 5216, 5217, 97, 5216, 5122, 101, 97, 5216, 105, 5128, 97, 103, 5128, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 97, 5124, 1, 7, 99, 0, 2, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way2N (iN : ℕ) : Path (ring6 1 2 1 2 1 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iN+13)}+D (18*iN+23)) (Pents (12*iN+16)) ∅ := by
  apply adjust (((way2Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way2Np1 iN)).plus way2Np2)
  · rw [show (18*iN+23)=0+(18*iN+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+16)=0+(12*iN+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way3Np0 (n : ℕ) : Path (ring6 1 2 1 2 1 3) (ring2 (n+10) 1) [] [0] (({n+13} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 1 2 1 3) (ring2 (n+10) 1) [] [0] ([n+13] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+13]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 1 2 1 3)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[n+13]) (J:=[]) (false,32) n (ring6 1 2 1 2 1 3) [417, 3, 0]
      (replacement [32, 5] [102, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way3Np2 : Path (ring2 10 1) (ring6 1 2 2 2 2 3) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 63, 65, 65, 68, 67] [190, 195, 196, 204, 205, 202]) [5120, 5217, 5216, 101, 5221, 5126, 99, 101, 5223, 97, 5120, 105, 97, 5120, 105, 5128, 105, 5128, 105, 5128, 103, 103, 103, 103, 5124, 8, 6, 97, 3, 3, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way3N (iN : ℕ) : Path (ring6 1 2 1 2 1 3) (ring6 1 2 2 2 2 3) [] all8 ({(6*iN+13)}+D (18*iN+23)) (Pents (12*iN+16)) ∅ := by
  apply adjust (((way3Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way2Np1 iN)).plus way3Np2)
  · rw [show (18*iN+23)=0+(18*iN+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+16)=0+(12*iN+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way4Ep0 : Path (ring6 1 2 1 3 2 4) (ring6 1 3 2 2 2 2) [2, 3, 4, 5] all8 (({4} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 1 3 2 4) (ring6 1 3 2 2 2 2) [2, 3, 4, 5] all8 ([4,3,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3,3]) (J:=[5, 5]) 2
    have h := @frozen_sound (ring6 1 2 1 3 2 4) ((ring6 1 3 2 2 2 2).rotate 2) [2, 3, 4, 5] all8 [4,3,3,3] [5, 5] []
      (replacement [32, 34, 37, 35, 36, 5] [102, 111, 112, 108, 109, 99]) [129, 3, 5216, 5122, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=3) (x:=4)).symm rfl
theorem way4E : Path (ring6 1 2 1 3 2 4) (ring6 1 3 2 2 2 2) [2, 3, 4, 5] all8 ({4}+D 3) (Pents 2) ∅ := by
  exact way4Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way5Ep0 : Path (ring6 1 2 1 4 2 3) (ring6 1 2 2 2 2 3) all8 all8 (({4} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 1 4 2 3) (ring6 1 2 2 2 2 3) all8 all8 ([4,3,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3,3]) (J:=[5, 5]) 4
    have h := @frozen_sound (ring6 1 2 1 4 2 3) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [4,3,3,3] [5, 5] []
      (replacement [32, 3, 36, 35, 37, 34] [99, 108, 109, 111, 112, 104]) [133, 0, 5219, 5124, 101, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=3) (x:=4)).symm rfl
theorem way5E : Path (ring6 1 2 1 4 2 3) (ring6 1 2 2 2 2 3) all8 all8 ({4}+D 3) (Pents 2) ∅ := by
  exact way5Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way6Fp0 : Path (ring6 1 2 1 3 2 4) (ring6 1 2 2 2 2 3) [] all8 (({5} + D 6)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 1 3 2 4) (ring6 1 2 2 2 2 3) [] all8 ([3,5,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,5,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 1 3 2 4) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [3,5,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 37, 39, 39, 42, 41] [115, 117, 118, 126, 127, 124]) [97, 3, 163, 5120, 97, 5120, 99, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=1) (b:=5) (x:=5)).symm rfl
theorem way6F : Path (ring6 1 2 1 3 2 4) (ring6 1 2 2 2 2 3) [] all8 ({5}+D 6) (Pents 4) ∅ := by
  exact way6Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way7Fp0 : Path (ring6 1 2 1 4 2 3) (ring6 1 3 2 2 2 2) [] all8 (({5} + D 6)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 1 4 2 3) (ring6 1 3 2 2 2 2) [] all8 ([3,5,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,5,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 1 4 2 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [3,5,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 41, 42, 39, 39, 37] [123, 126, 127, 118, 119, 114]) [101, 0, 163, 5122, 99, 5122, 97, 5218, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=1) (b:=5) (x:=5)).symm rfl
theorem way7F : Path (ring6 1 2 1 4 2 3) (ring6 1 3 2 2 2 2) [] all8 ({5}+D 6) (Pents 4) ∅ := by
  exact way7Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way8Kp0 (n : ℕ) : Path (ring6 1 2 1 3 2 4) (ring4 (n+4) 1 2 2) [] all8 (({n+10} + D 16)) (Pents 10) ∅ := by
  have hp : Path (ring6 1 2 1 3 2 4) (ring4 (n+4) 1 2 2) [] all8 ([n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 1 3 2 4)) (m:=(ring4 (n+4) 1 2 2).rotate 2) (I:=[n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,32) n (ring6 1 2 1 3 2 4) [321, 3, 5216, 5122, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [32, 56, 59, 52] [168, 177, 178, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=16) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way8Kp1 (n : ℕ) : Path (ring4 (n+10) 1 2 2) (ring4 (n+4) 1 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+10) 1 2 2) (ring4 (n+4) 1 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+10) 1 2 2)) (m:=(ring4 (n+4) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 10 1 2 2) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [0, 58, 61, 54] [174, 183, 184, 163]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way8Kp2 : Path (ring4 4 1 2 2) (ring6 1 3 2 2 2 2) all8 all8 (D 5) (Pents 4) ∅ := by
  have hp : Path (ring4 4 1 2 2) (ring6 1 3 2 2 2 2) all8 all8 ([3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3]) (J:=[5, 5, 5, 5]) 2
    have h := @frozen_sound (ring4 4 1 2 2) ((ring6 1 3 2 2 2 2).rotate 2) all8 all8 [3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [0, 38, 39, 36, 36, 34] [114, 117, 118, 109, 110, 103]) [5120, 97, 5120, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way8K (iK : ℕ) : Path (ring6 1 2 1 3 2 4) (ring6 1 3 2 2 2 2) [] all8 ({(6*iK+10)}+D (18*iK+21)) (Pents (12*iK+14)) ∅ := by
  apply adjust (((way8Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring4 (n+4) 1 2 2)) way8Kp1 iK)).plus way8Kp2)
  · rw [show (18*iK+21)=16+(18*iK+5) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+14)=10+(12*iK+4) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way9Kp0 (n : ℕ) : Path (ring6 1 2 1 4 2 3) (ring4 (n+4) 2 2 1) [] all8 (({n+10} + D 16)) (Pents 10) ∅ := by
  have hp : Path (ring6 1 2 1 4 2 3) (ring4 (n+4) 2 2 1) [] all8 ([n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 1 4 2 3)) (m:=(ring4 (n+4) 2 2 1).rotate 2) (I:=[n+10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,32) n (ring6 1 2 1 4 2 3) [325, 0, 5219, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [32, 52, 59, 56] [156, 177, 178, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=16) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way9Kp1 (n : ℕ) : Path (ring4 (n+10) 2 2 1) (ring4 (n+4) 2 2 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+10) 2 2 1) (ring4 (n+4) 2 2 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+10) 2 2 1)) (m:=(ring4 (n+4) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 10 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way9Kp2 : Path (ring4 4 2 2 1) (ring6 1 2 2 2 2 3) all8 all8 (D 5) (Pents 4) ∅ := by
  have hp : Path (ring4 4 2 2 1) (ring6 1 2 2 2 2 3) all8 all8 ([3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3]) (J:=[5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 4 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [0, 34, 36, 36, 39, 38] [102, 108, 109, 117, 118, 115]) [5122, 99, 5122, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way9K (iK : ℕ) : Path (ring6 1 2 1 4 2 3) (ring6 1 2 2 2 2 3) [] all8 ({(6*iK+10)}+D (18*iK+21)) (Pents (12*iK+14)) ∅ := by
  apply adjust (((way9Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring4 (n+4) 2 2 1)) way9Kp1 iK)).plus way9Kp2)
  · rw [show (18*iK+21)=16+(18*iK+5) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+14)=10+(12*iK+4) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way10Lp0 (n : ℕ) : Path (ring6 1 2 1 3 2 4) (ring4 (n+10) 1 2 2) [] [0] (({n+11} + D 1)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 1 3 2 4) (ring4 (n+10) 1 2 2) [] [0] ([3,n+11] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,n+11]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 1 3 2 4)) (m:=(ring4 (n+10) 1 2 2).rotate 0) (I:=[3,n+11]) (J:=[]) (false,34) n (ring6 1 2 1 3 2 4) [97, 3, 355]
      (replacement [34, 3, 4, 5] [103, 3, 4, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=1) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way10Lp1 (n : ℕ) : Path (ring4 (n+16) 1 2 2) (ring4 (n+10) 1 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+16) 1 2 2) (ring4 (n+10) 1 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring4 (n+16) 1 2 2)) (m:=(ring4 (n+10) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 16 1 2 2) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [0, 58, 61, 54] [174, 183, 184, 163]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way10Lp2 : Path (ring4 10 1 2 2) (ring6 1 2 2 2 2 3) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring4 10 1 2 2) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 10 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [65, 64, 66, 66, 69, 68] [196, 198, 199, 207, 208, 205]) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99, 5122, 97, 5120, 99, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way10L (iL : ℕ) : Path (ring6 1 2 1 3 2 4) (ring6 1 2 2 2 2 3) [] all8 ({(6*iL+11)}+D (18*iL+24)) (Pents (12*iL+16)) ∅ := by
  apply adjust (((way10Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 1 2 2)) way10Lp1 iL)).plus way10Lp2)
  · rw [show (18*iL+24)=1+(18*iL+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+16)=0+(12*iL+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way11Lp0 (n : ℕ) : Path (ring6 1 2 1 4 2 3) (ring4 (n+10) 2 2 1) [] [0] (({n+11} + D 1)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 1 4 2 3) (ring4 (n+10) 2 2 1) [] [0] ([3,n+11] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,n+11]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 1 4 2 3)) (m:=(ring4 (n+10) 2 2 1).rotate 0) (I:=[3,n+11]) (J:=[]) (false,34) n (ring6 1 2 1 4 2 3) [101, 0, 355]
      (replacement [34, 3, 4, 5] [103, 3, 4, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=1) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way11Lp1 (n : ℕ) : Path (ring4 (n+16) 2 2 1) (ring4 (n+10) 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+16) 2 2 1) (ring4 (n+10) 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring4 (n+16) 2 2 1)) (m:=(ring4 (n+10) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 16 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way11Lp2 : Path (ring4 10 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring4 10 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring4 10 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [65, 68, 69, 66, 66, 64] [204, 207, 208, 199, 200, 195]) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99, 5120, 99, 5122, 97, 5218, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way11L (iL : ℕ) : Path (ring6 1 2 1 4 2 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iL+11)}+D (18*iL+24)) (Pents (12*iL+16)) ∅ := by
  apply adjust (((way11Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 2 2 1)) way11Lp1 iL)).plus way11Lp2)
  · rw [show (18*iL+24)=1+(18*iL+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+16)=0+(12*iL+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way12Jp0 : Path (ring6 1 2 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 (({9} + D 15)) (Pents 11) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ([9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 4) [] all8 [9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [53, 50, 32, 54, 58, 56] [160, 151, 162, 174, 175, 171]) [293, 5120, 97, 5120, 1, 97, 5216, 5122, 99, 97, 5122, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=15) (x:=9)).symm rfl
theorem way12J : Path (ring6 1 2 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ({9}+D 15) (Pents 11) ∅ := by
  exact way12Jp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way13Jp0 : Path (ring6 1 2 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (({9} + D 15)) (Pents 11) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ([9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] all8 [9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [53, 56, 58, 54, 32, 50] [171, 174, 175, 163, 150, 159]) [293, 5124, 101, 5124, 4, 97, 5219, 5124, 99, 99, 5122, 101, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5124, 103, 5126, 6, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=15) (x:=9)).symm rfl
theorem way13J : Path (ring6 1 2 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({9}+D 15) (Pents 11) ∅ := by
  exact way13Jp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way14Pp0 (n : ℕ) : Path (ring6 1 2 2 2 2 2) (ring4 (n+12) 2 2 2) [] all8 (({n+15} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 2) (ring4 (n+12) 2 2 2) [] all8 ([n+15,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+15,3,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 2)) (m:=(ring4 (n+12) 2 2 2).rotate 2) (I:=[n+15,3,3]) (J:=[5, 5]) (false,32) n (ring6 1 2 2 2 2 2) [485, 5120, 97, 5120, 1, 97]
      (replacement [32, 33, 37, 35] [99, 111, 112, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=2) (x:=n+15)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way14Pp1 (n : ℕ) : Path (ring4 (n+18) 2 2 2) (ring4 (n+12) 2 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+18) 2 2 2) (ring4 (n+12) 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+18) 2 2 2)) (m:=(ring4 (n+12) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 18 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way14Pp2 : Path (ring4 12 2 2 2) (ring6 1 3 2 2 2 2) all8 all8 (D 31) (Pents 21) ∅ := by
  have hp : Path (ring4 12 2 2 2) (ring6 1 3 2 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 12 2 2 2) ((ring6 1 3 2 2 2 2).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [77, 74, 0, 78, 82, 80] [232, 223, 234, 246, 247, 243]) [5218, 5122, 99, 97, 5122, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99, 5216, 5122, 99, 97, 5122, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way14P (iP : ℕ) : Path (ring6 1 2 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ({(6*iP+15)}+D (18*iP+33)) (Pents (12*iP+23)) ∅ := by
  apply adjust (((way14Pp0 (6*iP)).plus (Path.repeatD (l:=fun n => (ring4 (n+12) 2 2 2)) way14Pp1 iP)).plus way14Pp2)
  · rw [show (18*iP+33)=2+(18*iP+31) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iP+23)=2+(12*iP+21) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way15Pp0 (n : ℕ) : Path (ring6 1 2 2 2 2 2) (ring4 (n+12) 2 2 2) [] all8 (({n+15} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 2) (ring4 (n+12) 2 2 2) [] all8 ([n+15,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+15,3,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 2)) (m:=(ring4 (n+12) 2 2 2).rotate 2) (I:=[n+15,3,3]) (J:=[5, 5]) (false,32) n (ring6 1 2 2 2 2 2) [485, 5124, 101, 5124, 4, 97]
      (replacement [32, 35, 37, 33] [108, 111, 112, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=2) (x:=n+15)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way15Pp2 : Path (ring4 12 2 2 2) (ring6 1 2 2 2 2 3) all8 all8 (D 31) (Pents 21) ∅ := by
  have hp : Path (ring4 12 2 2 2) (ring6 1 2 2 2 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring4 12 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [77, 80, 82, 78, 0, 74] [243, 246, 247, 235, 222, 231]) [5217, 5124, 99, 99, 5122, 101, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5124, 103, 5126, 6, 97, 99, 5120, 101, 5124, 99, 99, 5122, 4, 99, 5219, 5124, 99, 99, 5122, 101, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5124, 103, 5126, 6, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way15P (iP : ℕ) : Path (ring6 1 2 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({(6*iP+15)}+D (18*iP+33)) (Pents (12*iP+23)) ∅ := by
  apply adjust (((way15Pp0 (6*iP)).plus (Path.repeatD (l:=fun n => (ring4 (n+12) 2 2 2)) way14Pp1 iP)).plus way15Pp2)
  · rw [show (18*iP+33)=2+(18*iP+31) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iP+23)=2+(12*iP+21) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way16Ep0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 3 2 4) [] [2, 3, 4, 5] (({4} + D 1)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 3 2 4) [] [2, 3, 4, 5] ([3,4] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,4]) (J:=[5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 1 3 2 4).rotate 4) [] [2, 3, 4, 5] [3,4] [5, 5] []
      (replacement [4, 5, 32, 33, 34, 35] [4, 96, 99, 102, 105, 106]) [101, 5120, 129, 5120] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=1) (b:=0) (x:=4)).symm rfl
theorem way16E : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 3 2 4) [] [2, 3, 4, 5] ({4}+D 1) (Pents 2) ∅ := by
  exact way16Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way17Ep0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 (({4} + D 4)) (Pents 3) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ([4,3,3,3,3] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3,3,3]) (J:=[5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 2).rotate 2) [] all8 [4,3,3,3,3] [5, 5, 5] []
      (replacement [34, 35, 39, 37, 38, 33] [105, 117, 118, 114, 115, 102]) [133, 5120, 97, 5120, 97, 5120, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=4) (x:=4)).symm rfl
theorem way17E : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({4}+D 4) (Pents 3) ∅ := by
  exact way17Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way18Ep0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [2, 3, 4, 5] (({4} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [2, 3, 4, 5] ([4,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3]) (J:=[5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] [2, 3, 4, 5] [4,3,3] [5, 5] []
      (replacement [4, 5, 32, 33, 36, 35] [4, 96, 99, 108, 109, 106]) [133, 5120, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=2) (x:=4)).symm rfl
theorem way18E : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [2, 3, 4, 5] ({4}+D 2) (Pents 2) ∅ := by
  exact way18Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way19Ep0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [2, 3, 4, 5] all8 (({4} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [2, 3, 4, 5] all8 ([4,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3]) (J:=[5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [2, 3, 4, 5] all8 [4,3,3] [5, 5] []
      (replacement [4, 5, 32, 33, 36, 35] [4, 96, 99, 108, 109, 106]) [133, 5120, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=2) (x:=4)).symm rfl
theorem way19E : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [2, 3, 4, 5] all8 ({4}+D 2) (Pents 2) ∅ := by
  exact way19Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way20Ep0 : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) all8 all8 (({4} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) all8 all8 ([4,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[4,3,3]) (J:=[5, 5]) 2
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) all8 all8 [4,3,3] [5, 5] []
      (replacement [2, 35, 36, 33, 32, 1] [105, 108, 109, 100, 97, 1]) [133, 5124, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=2) (x:=4)).symm rfl
theorem way20E : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) all8 all8 ({4}+D 2) (Pents 2) ∅ := by
  exact way20Ep0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way21Fp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 4 2 3) [] all8 (({5} + D 4)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 4 2 3) [] all8 ([3,3,5,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,5,3,3]) (J:=[5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 1 4 2 3).rotate 2) [] all8 [3,3,5,3,3] [5, 5, 5, 5] []
      (replacement [38, 35, 36, 40, 40, 39] [115, 108, 120, 121, 122, 118]) [101, 5120, 97, 5120, 161, 0, 97, 5122, 5216] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=2) (b:=2) (x:=5)).symm rfl
theorem way21F : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 4 2 3) [] all8 ({5}+D 4) (Pents 4) ∅ := by
  exact way21Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way22Fp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 (({5} + D 7)) (Pents 5) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ([5,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[5,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 2).rotate 2) [] all8 [5,3,3,3,3,3,3,3] [5, 5, 5, 5, 5] []
      (replacement [39, 37, 44, 42, 43, 40] [118, 132, 133, 129, 130, 121]) [165, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 101, 5124, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=7) (x:=5)).symm rfl
theorem way22F : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({5}+D 7) (Pents 5) ∅ := by
  exact way22Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way23Fp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 (({5} + D 5)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ([5,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[5,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [5,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 40, 41, 37, 32, 33] [120, 123, 124, 112, 99, 114]) [165, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=5) (x:=5)).symm rfl
theorem way23F : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({5}+D 5) (Pents 4) ∅ := by
  exact way23Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way24Fp0 : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (({5} + D 5)) (Pents 4) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ([5,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[5,3,3,3,3,3]) (J:=[5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [5,3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 33, 32, 37, 41, 40] [115, 100, 111, 123, 124, 121]) [165, 5124, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=5) (x:=5)).symm rfl
theorem way24F : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({5}+D 5) (Pents 4) ∅ := by
  exact way24Fp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way25Gp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (({6} + D 8)) (Pents 6) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ([3,3,3,6,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,6,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [3,3,3,6,3,3,3,3,3] [5, 5, 5, 5, 5, 5] []
      (replacement [42, 41, 43, 43, 46, 45] [127, 129, 130, 138, 139, 136]) [101, 5120, 97, 5120, 97, 0, 193, 1, 5120, 5216, 99, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=5) (x:=6)).symm rfl
theorem way25G : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({6}+D 8) (Pents 6) ∅ := by
  exact way25Gp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way26Gp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 (({6} + D 8)) (Pents 6) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ([3,3,3,6,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,6,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [3,3,3,6,3,3,3,3,3] [5, 5, 5, 5, 5, 5] []
      (replacement [41, 45, 46, 43, 43, 41] [135, 138, 139, 130, 131, 124]) [101, 5120, 97, 5120, 97, 0, 193, 1, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=5) (x:=6)).symm rfl
theorem way26G : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({6}+D 8) (Pents 6) ∅ := by
  exact way26Gp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way27Gp0 : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (({6} + D 8)) (Pents 6) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ([3,3,3,6,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,6,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [3,3,3,6,3,3,3,3,3] [5, 5, 5, 5, 5, 5] []
      (replacement [41, 41, 43, 43, 46, 45] [124, 129, 130, 138, 139, 136]) [101, 5124, 101, 5124, 101, 3, 193, 0, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=5) (x:=6)).symm rfl
theorem way27G : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({6}+D 8) (Pents 6) ∅ := by
  exact way27Gp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way28Hp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 (({7} + D 17)) (Pents 12) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ([3,3,3,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 1 2 1 3).rotate 0) [] all8 [3,3,3,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [59, 54, 55, 49, 57, 60] [178, 165, 168, 171, 180, 183]) [101, 5120, 97, 5120, 97, 0, 225, 1, 5120, 5216, 5216, 101, 5216, 103, 5126, 97, 101, 5216, 5122, 97, 5120, 97, 5120, 97, 0, 97, 97, 97, 5124, 1] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=14) (x:=7)).symm rfl
theorem way28H : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ({7}+D 17) (Pents 12) ∅ := by
  exact way28Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way29Hp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 (({7} + D 13)) (Pents 9) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ([7,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 2).rotate 2) [] all8 [7,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [49, 47, 54, 52, 53, 50] [148, 162, 163, 159, 160, 151]) [229, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 101, 5124, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=13) (x:=7)).symm rfl
theorem way29H : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({7}+D 13) (Pents 9) ∅ := by
  exact way29Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way30Hp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 (({7} + D 11)) (Pents 8) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ([7,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [7,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [48, 50, 51, 47, 32, 43] [150, 153, 154, 142, 129, 144]) [229, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=11) (x:=7)).symm rfl
theorem way30H : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({7}+D 11) (Pents 8) ∅ := by
  exact way30Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way31Hp0 : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (({7} + D 11)) (Pents 8) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ([7,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [7,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [48, 43, 32, 47, 51, 50] [145, 130, 141, 153, 154, 151]) [229, 5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=11) (x:=7)).symm rfl
theorem way31H : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({7}+D 11) (Pents 8) ∅ := by
  exact way31Hp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way32Ip0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 (({8} + D 20)) (Pents 14) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ([3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 1 2 1 3).rotate 2) [] all8 [3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [42, 60, 65, 55, 43, 42] [180, 195, 198, 166, 131, 127]) [101, 5120, 97, 5120, 97, 0, 257, 1, 5120, 5216, 5216, 5216, 103, 5216, 105, 5128, 97, 103, 5216, 5122, 97, 5120, 97, 5120, 101, 97, 97, 97, 5124, 97, 5120, 1, 9, 101, 0] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=17) (x:=8)).symm rfl
theorem way32I : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ({8}+D 20) (Pents 14) ∅ := by
  exact way32Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way33Ip0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 (({8} + D 16)) (Pents 11) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 2).rotate 2) [] all8 [8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [54, 55, 59, 57, 58, 53] [165, 177, 178, 174, 175, 162]) [261, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=16) (x:=8)).symm rfl
theorem way33I : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({8}+D 16) (Pents 11) ∅ := by
  exact way33Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way34Ip0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (({8} + D 14)) (Pents 10) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[8,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [51, 47, 32, 53, 56, 55] [154, 142, 159, 168, 169, 166]) [261, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=14) (x:=8)).symm rfl
theorem way34I : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({8}+D 14) (Pents 10) ∅ := by
  exact way34Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way35Ip0 : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 (({8} + D 14)) (Pents 10) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[8,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [51, 55, 56, 53, 32, 47] [165, 168, 169, 160, 141, 153]) [261, 5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=14) (x:=8)).symm rfl
theorem way35I : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ({8}+D 14) (Pents 10) ∅ := by
  exact way35Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way36Ip0 : Path (ring6 1 2 2 2 2 3) (ring6 2 2 2 4 2 4) [] all8 (({8} + D 5)) (Pents 5) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 2 2 2 4 2 4) [] all8 ([3,3,3,8,3,3] : List ℕ) ([5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,8,3,3]) (J:=[5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 2 2 2 4 2 4).rotate 2) [] all8 [3,3,3,8,3,3] [5, 5, 5, 5, 5] []
      (replacement [41, 40, 42, 42, 38, 41] [125, 126, 127, 128, 123, 124]) [101, 5120, 97, 5120, 97, 0, 257, 1, 5120, 5216, 5219] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=3) (b:=2) (x:=8)).symm rfl
theorem way36I : Path (ring6 1 2 2 2 2 3) (ring6 2 2 2 4 2 4) [] all8 ({8}+D 5) (Pents 5) ∅ := by
  exact way36Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way37Jp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 (({9} + D 19)) (Pents 13) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ([3,3,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 2).rotate 4) [] all8 [3,3,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [55, 50, 36, 62, 64, 59] [166, 151, 186, 192, 193, 178]) [101, 5120, 97, 5120, 289, 0, 97, 5122, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 101, 97, 5124, 1, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=2) (b:=17) (x:=9)).symm rfl
theorem way37J : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({9}+D 19) (Pents 13) ∅ := by
  exact way37Jp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way38Jp0 : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 (({9} + D 17)) (Pents 12) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ([9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [58, 60, 61, 57, 32, 53] [180, 183, 184, 172, 159, 174]) [293, 5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=17) (x:=9)).symm rfl
theorem way38J : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({9}+D 17) (Pents 12) ∅ := by
  exact way38Jp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way39Jp0 : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (({9} + D 17)) (Pents 12) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ([9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [58, 53, 32, 57, 61, 60] [175, 160, 171, 183, 184, 181]) [293, 5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=17) (x:=9)).symm rfl
theorem way39J : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({9}+D 17) (Pents 12) ∅ := by
  exact way39Jp0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way40Kp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring4 (n+8) 2 2 1) [] all8 (({n+10} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring4 (n+8) 2 2 1) [] all8 ([3,n+10,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,n+10,3,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring4 (n+8) 2 2 1).rotate 2) (I:=[3,n+10,3,3]) (J:=[5, 5]) (false,34) n (ring6 1 2 2 2 2 3) [101, 5120, 321, 5120, 97, 0, 99]
      (replacement [34, 35, 38, 33] [105, 114, 115, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=1) (b:=2) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way40Kp1 (n : ℕ) : Path (ring4 (n+14) 2 2 1) (ring4 (n+8) 2 2 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+14) 2 2 1) (ring4 (n+8) 2 2 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+14) 2 2 1)) (m:=(ring4 (n+8) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 14 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way40Kp2 : Path (ring4 8 2 2 1) (ring6 1 2 1 3 2 4) all8 all8 (D 16) (Pents 12) ∅ := by
  have hp : Path (ring4 8 2 2 1) (ring6 1 2 1 3 2 4) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 8 2 2 1) ((ring6 1 2 1 3 2 4).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [57, 55, 54, 51, 0, 58] [172, 168, 163, 154, 174, 175]) [5122, 99, 5122, 97, 5216, 5122, 99, 97, 5216, 103, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 5124, 1, 99, 5124] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way40K (iK : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 3 2 4) [] all8 ({(6*iK+10)}+D (18*iK+19)) (Pents (12*iK+14)) ∅ := by
  apply adjust (((way40Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring4 (n+8) 2 2 1)) way40Kp1 iK)).plus way40Kp2)
  · rw [show (18*iK+19)=3+(18*iK+16) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+14)=2+(12*iK+12) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way41Kp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 (n+9) 1 2 2 2 2) [] [0] (({n+10} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 (n+9) 1 2 2 2 2) [] [0] ([n+10] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+10]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+9) 1 2 2 2 2).rotate 0) (I:=[n+10]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [325]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way41Kp1 (n : ℕ) : Path (ring6 (n+15) 1 2 2 2 2) (ring6 (n+9) 1 2 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+15) 1 2 2 2 2) (ring6 (n+9) 1 2 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+15) 1 2 2 2 2)) (m:=(ring6 (n+9) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 15 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way41Kp2 : Path (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 (D 22) (Pents 15) ∅ := by
  have hp : Path (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 64, 68, 66, 67, 62] [192, 204, 205, 201, 202, 189]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way41K (iK : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({(6*iK+10)}+D (18*iK+22)) (Pents (12*iK+15)) ∅ := by
  apply adjust (((way41Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring6 (n+9) 1 2 2 2 2)) way41Kp1 iK)).plus way41Kp2)
  · rw [show (18*iK+22)=0+(18*iK+22) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+15)=0+(12*iK+15) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way42Kp2 : Path (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 3) [0] all8 (D 20) (Pents 14) ∅ := by
  have hp : Path (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [60, 56, 0, 62, 65, 64] [181, 169, 186, 195, 196, 193]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way42K (iK : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({(6*iK+10)}+D (18*iK+20)) (Pents (12*iK+14)) ∅ := by
  apply adjust (((way41Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring6 (n+9) 1 2 2 2 2)) way41Kp1 iK)).plus way42Kp2)
  · rw [show (18*iK+20)=0+(18*iK+20) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+14)=0+(12*iK+14) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way43Kp0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 (n+9) 2 2 2 2 1) [] [0] (({n+10} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 (n+9) 2 2 2 2 1) [] [0] ([n+10] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+10]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+9) 2 2 2 2 1).rotate 0) (I:=[n+10]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [325]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way43Kp1 (n : ℕ) : Path (ring6 (n+15) 2 2 2 2 1) (ring6 (n+9) 2 2 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+15) 2 2 2 2 1) (ring6 (n+9) 2 2 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+15) 2 2 2 2 1)) (m:=(ring6 (n+9) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 15 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way43Kp2 : Path (ring6 9 2 2 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 (D 20) (Pents 14) ∅ := by
  have hp : Path (ring6 9 2 2 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 9 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [60, 64, 65, 62, 0, 56] [192, 195, 196, 187, 168, 180]) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way43K (iK : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ({(6*iK+10)}+D (18*iK+20)) (Pents (12*iK+14)) ∅ := by
  apply adjust (((way43Kp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring6 (n+9) 2 2 2 2 1)) way43Kp1 iK)).plus way43Kp2)
  · rw [show (18*iK+20)=0+(18*iK+20) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iK+14)=0+(12*iK+14) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way44Lp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring4 (n+9) 1 2 2) [] all8 (({n+11} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring4 (n+9) 1 2 2) [] all8 ([3,3,n+11,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,n+11,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring4 (n+9) 1 2 2).rotate 2) (I:=[3,3,n+11,3]) (J:=[5, 5]) (false,36) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 353, 0, 97]
      (replacement [36, 33, 38, 35] [111, 114, 115, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=2) (b:=1) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way44Lp1 (n : ℕ) : Path (ring4 (n+15) 1 2 2) (ring4 (n+9) 1 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+15) 1 2 2) (ring4 (n+9) 1 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+15) 1 2 2)) (m:=(ring4 (n+9) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 15 1 2 2) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [0, 58, 61, 54] [174, 183, 184, 163]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way44Lp2 : Path (ring4 9 1 2 2) (ring6 1 2 1 4 2 3) all8 all8 (D 19) (Pents 14) ∅ := by
  have hp : Path (ring4 9 1 2 2) (ring6 1 2 1 4 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring4 9 1 2 2) ((ring6 1 2 1 4 2 3).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [61, 54, 0, 63, 63, 62] [184, 163, 189, 190, 191, 187]) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99, 5122, 5216] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way44L (iL : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 4 2 3) [] all8 ({(6*iL+11)}+D (18*iL+22)) (Pents (12*iL+16)) ∅ := by
  apply adjust (((way44Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring4 (n+9) 1 2 2)) way44Lp1 iL)).plus way44Lp2)
  · rw [show (18*iL+22)=3+(18*iL+19) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+16)=2+(12*iL+14) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way45Lp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 (n+10) 1 2 2 2 2) [] [0] (({n+11} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 (n+10) 1 2 2 2 2) [] [0] ([n+11] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+11]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+10) 1 2 2 2 2).rotate 0) (I:=[n+11]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [357]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way45Lp1 (n : ℕ) : Path (ring6 (n+16) 1 2 2 2 2) (ring6 (n+10) 1 2 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+16) 1 2 2 2 2) (ring6 (n+10) 1 2 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+16) 1 2 2 2 2)) (m:=(ring6 (n+10) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 16 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way45Lp2 : Path (ring6 10 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 (D 25) (Pents 17) ∅ := by
  have hp : Path (ring6 10 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 10 1 2 2 2 2) ((ring6 1 2 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [68, 66, 73, 71, 72, 69] [205, 219, 220, 216, 217, 208]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 101, 5124, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way45L (iL : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({(6*iL+11)}+D (18*iL+25)) (Pents (12*iL+17)) ∅ := by
  apply adjust (((way45Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring6 (n+10) 1 2 2 2 2)) way45Lp1 iL)).plus way45Lp2)
  · rw [show (18*iL+25)=0+(18*iL+25) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+17)=0+(12*iL+17) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way46Lp2 : Path (ring6 10 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring6 10 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 10 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [67, 69, 70, 66, 0, 62] [207, 210, 211, 199, 186, 201]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way46L (iL : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iL+11)}+D (18*iL+23)) (Pents (12*iL+16)) ∅ := by
  apply adjust (((way45Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring6 (n+10) 1 2 2 2 2)) way45Lp1 iL)).plus way46Lp2)
  · rw [show (18*iL+23)=0+(18*iL+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+16)=0+(12*iL+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way47Lp0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 (n+10) 2 2 2 2 1) [] [0] (({n+11} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 (n+10) 2 2 2 2 1) [] [0] ([n+11] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+11]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+10) 2 2 2 2 1).rotate 0) (I:=[n+11]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [357]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way47Lp1 (n : ℕ) : Path (ring6 (n+16) 2 2 2 2 1) (ring6 (n+10) 2 2 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+16) 2 2 2 2 1) (ring6 (n+10) 2 2 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+16) 2 2 2 2 1)) (m:=(ring6 (n+10) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 16 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way47Lp2 : Path (ring6 10 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring6 10 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 10 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [67, 62, 0, 66, 70, 69] [202, 187, 198, 210, 211, 208]) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way47L (iL : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({(6*iL+11)}+D (18*iL+23)) (Pents (12*iL+16)) ∅ := by
  apply adjust (((way47Lp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring6 (n+10) 2 2 2 2 1)) way47Lp1 iL)).plus way47Lp2)
  · rw [show (18*iL+23)=0+(18*iL+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iL+16)=0+(12*iL+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way48Mp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring2 (n+10) 1) [] all8 (({n+12} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring2 (n+10) 1) [] all8 ([3,3,3,n+12] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,n+12]) (J:=[5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,n+12]) (J:=[5, 5]) (false,38) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 97, 0, 385, 1]
      (replacement [38, 35] [115, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=3) (b:=0) (x:=n+12)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way48Mp1 (n : ℕ) : Path (ring2 (n+16) 1) (ring2 (n+10) 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+16) 1) (ring2 (n+10) 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+16) 1)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 16 1) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way48Mp2 : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [64, 63, 65, 65, 68, 67] [193, 195, 196, 204, 205, 202]) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3, 5120, 5216, 99, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way48M (iM : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({(6*iM+12)}+D (18*iM+26)) (Pents (12*iM+18)) ∅ := by
  apply adjust (((way48Mp0 (6*iM)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way48Mp1 iM)).plus way48Mp2)
  · rw [show (18*iM+26)=3+(18*iM+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iM+18)=2+(12*iM+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way49Mp2 : Path (ring2 10 1) (ring6 1 3 2 2 2 2) all8 all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 3 2 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring2 10 1) ((ring6 1 3 2 2 2 2).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 67, 68, 65, 65, 63] [201, 204, 205, 196, 197, 190]) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way49M (iM : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iM+12)}+D (18*iM+26)) (Pents (12*iM+18)) ∅ := by
  apply adjust (((way48Mp0 (6*iM)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way48Mp1 iM)).plus way49Mp2)
  · rw [show (18*iM+26)=3+(18*iM+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iM+18)=2+(12*iM+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way50Mp0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring2 (n+10) 1) [] all8 (({n+12} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring2 (n+10) 1) [] all8 ([3,3,3,n+12] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,n+12]) (J:=[5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,n+12]) (J:=[5, 5]) (false,38) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 5124, 101, 3, 385, 0]
      (replacement [38, 35] [117, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=3) (b:=0) (x:=n+12)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way50Mp2 : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 63, 65, 65, 68, 67] [190, 195, 196, 204, 205, 202]) [5120, 5217, 5217, 5216, 103, 5223, 5128, 105, 99, 103, 5225, 5130, 107, 5130, 101, 105, 105, 5124, 107, 5130, 10, 99, 103, 103, 5124, 8, 6, 97, 3, 2, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way50M (iM : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({(6*iM+12)}+D (18*iM+26)) (Pents (12*iM+18)) ∅ := by
  apply adjust (((way50Mp0 (6*iM)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way48Mp1 iM)).plus way50Mp2)
  · rw [show (18*iM+26)=3+(18*iM+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iM+18)=2+(12*iM+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way51Np0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring2 (n+11) 1) [] all8 (({n+13} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring2 (n+11) 1) [] all8 ([3,3,3,n+13] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,n+13]) (J:=[5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring2 (n+11) 1).rotate 0) (I:=[3,3,3,n+13]) (J:=[5, 5]) (false,38) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 97, 0, 417, 1]
      (replacement [38, 35] [115, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=3) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way51Np1 (n : ℕ) : Path (ring2 (n+17) 1) (ring2 (n+11) 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+17) 1) (ring2 (n+11) 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+17) 1)) (m:=(ring2 (n+11) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 17 1) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way51Np2 : Path (ring2 11 1) (ring6 1 2 1 2 1 3) all8 all8 (D 32) (Pents 22) ∅ := by
  have hp : Path (ring2 11 1) (ring6 1 2 1 2 1 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring2 11 1) ((ring6 1 2 1 2 1 3).rotate 0) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [81, 76, 77, 71, 79, 82] [244, 231, 234, 237, 246, 249]) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3, 5120, 5216, 5216, 101, 5216, 103, 5126, 97, 101, 5216, 5122, 97, 5120, 97, 5120, 97, 0, 97, 97, 97, 5124, 1] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way51N (iN : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ({(6*iN+13)}+D (18*iN+35)) (Pents (12*iN+24)) ∅ := by
  apply adjust (((way51Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring2 (n+11) 1)) way51Np1 iN)).plus way51Np2)
  · rw [show (18*iN+35)=3+(18*iN+32) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+24)=2+(12*iN+22) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way52Np0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 (n+12) 1 2 2 2 2) [] [0] (({n+13} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 (n+12) 1 2 2 2 2) [] [0] ([n+13] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+13]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+12) 1 2 2 2 2).rotate 0) (I:=[n+13]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [421]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way52Np1 (n : ℕ) : Path (ring6 (n+18) 1 2 2 2 2) (ring6 (n+12) 1 2 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+18) 1 2 2 2 2) (ring6 (n+12) 1 2 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+18) 1 2 2 2 2)) (m:=(ring6 (n+12) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 18 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way52Np2 : Path (ring6 12 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 (D 31) (Pents 21) ∅ := by
  have hp : Path (ring6 12 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 12 1 2 2 2 2) ((ring6 1 2 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [78, 76, 83, 81, 82, 79] [235, 249, 250, 246, 247, 238]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 101, 5124, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way52N (iN : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({(6*iN+13)}+D (18*iN+31)) (Pents (12*iN+21)) ∅ := by
  apply adjust (((way52Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring6 (n+12) 1 2 2 2 2)) way52Np1 iN)).plus way52Np2)
  · rw [show (18*iN+31)=0+(18*iN+31) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+21)=0+(12*iN+21) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way53Np2 : Path (ring6 12 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 (D 29) (Pents 20) ∅ := by
  have hp : Path (ring6 12 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 12 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [77, 79, 80, 76, 0, 72] [237, 240, 241, 229, 216, 231]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way53N (iN : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iN+13)}+D (18*iN+29)) (Pents (12*iN+20)) ∅ := by
  apply adjust (((way52Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring6 (n+12) 1 2 2 2 2)) way52Np1 iN)).plus way53Np2)
  · rw [show (18*iN+29)=0+(18*iN+29) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+20)=0+(12*iN+20) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way54Np0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 (n+12) 2 2 2 2 1) [] [0] (({n+13} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 (n+12) 2 2 2 2 1) [] [0] ([n+13] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+13]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+12) 2 2 2 2 1).rotate 0) (I:=[n+13]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [421]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way54Np1 (n : ℕ) : Path (ring6 (n+18) 2 2 2 2 1) (ring6 (n+12) 2 2 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+18) 2 2 2 2 1) (ring6 (n+12) 2 2 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+18) 2 2 2 2 1)) (m:=(ring6 (n+12) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 18 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way54Np2 : Path (ring6 12 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 (D 29) (Pents 20) ∅ := by
  have hp : Path (ring6 12 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 12 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [77, 72, 0, 76, 80, 79] [232, 217, 228, 240, 241, 238]) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way54N (iN : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({(6*iN+13)}+D (18*iN+29)) (Pents (12*iN+20)) ∅ := by
  apply adjust (((way54Np0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring6 (n+12) 2 2 2 2 1)) way54Np1 iN)).plus way54Np2)
  · rw [show (18*iN+29)=0+(18*iN+29) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iN+20)=0+(12*iN+20) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way55Op0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring2 (n+12) 1) [] all8 (({n+14} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring2 (n+12) 1) [] all8 ([3,3,3,n+14] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,n+14]) (J:=[5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring2 (n+12) 1).rotate 0) (I:=[3,3,3,n+14]) (J:=[5, 5]) (false,38) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 97, 0, 449, 1]
      (replacement [38, 35] [115, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=3) (b:=0) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way55Op1 (n : ℕ) : Path (ring2 (n+18) 1) (ring2 (n+12) 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+18) 1) (ring2 (n+12) 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+18) 1)) (m:=(ring2 (n+12) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 18 1) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way55Op2 : Path (ring2 12 1) (ring6 1 2 1 2 1 3) all8 all8 (D 35) (Pents 24) ∅ := by
  have hp : Path (ring2 12 1) (ring6 1 2 1 2 1 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring2 12 1) ((ring6 1 2 1 2 1 3).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [64, 82, 87, 77, 65, 64] [246, 261, 264, 232, 197, 193]) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3, 5120, 5216, 5216, 5216, 103, 5216, 105, 5128, 97, 103, 5216, 5122, 97, 5120, 97, 5120, 101, 97, 97, 97, 5124, 97, 5120, 1, 9, 101, 0] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way55O (iO : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 1 2 1 3) [] all8 ({(6*iO+14)}+D (18*iO+38)) (Pents (12*iO+26)) ∅ := by
  apply adjust (((way55Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring2 (n+12) 1)) way55Op1 iO)).plus way55Op2)
  · rw [show (18*iO+38)=3+(18*iO+35) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+26)=2+(12*iO+24) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way56Op0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 (n+13) 1 2 2 2 2) [] [0] (({n+14} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 (n+13) 1 2 2 2 2) [] [0] ([n+14] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+14]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+13) 1 2 2 2 2).rotate 0) (I:=[n+14]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [453]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way56Op1 (n : ℕ) : Path (ring6 (n+19) 1 2 2 2 2) (ring6 (n+13) 1 2 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+19) 1 2 2 2 2) (ring6 (n+13) 1 2 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+19) 1 2 2 2 2)) (m:=(ring6 (n+13) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 19 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way56Op2 : Path (ring6 13 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 (D 34) (Pents 23) ∅ := by
  have hp : Path (ring6 13 1 2 2 2 2) (ring6 1 2 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 13 1 2 2 2 2) ((ring6 1 2 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [83, 84, 88, 86, 87, 82] [252, 264, 265, 261, 262, 249]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way56O (iO : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({(6*iO+14)}+D (18*iO+34)) (Pents (12*iO+23)) ∅ := by
  apply adjust (((way56Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring6 (n+13) 1 2 2 2 2)) way56Op1 iO)).plus way56Op2)
  · rw [show (18*iO+34)=0+(18*iO+34) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+23)=0+(12*iO+23) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way57Op2 : Path (ring6 13 1 2 2 2 2) (ring6 1 2 2 2 2 3) [0] all8 (D 32) (Pents 22) ∅ := by
  have hp : Path (ring6 13 1 2 2 2 2) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 13 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [80, 76, 0, 82, 85, 84] [241, 229, 246, 255, 256, 253]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way57O (iO : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({(6*iO+14)}+D (18*iO+32)) (Pents (12*iO+22)) ∅ := by
  apply adjust (((way56Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring6 (n+13) 1 2 2 2 2)) way56Op1 iO)).plus way57Op2)
  · rw [show (18*iO+32)=0+(18*iO+32) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+22)=0+(12*iO+22) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way58Op0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 (n+13) 2 2 2 2 1) [] [0] (({n+14} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 (n+13) 2 2 2 2 1) [] [0] ([n+14] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+14]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+13) 2 2 2 2 1).rotate 0) (I:=[n+14]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [453]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way58Op1 (n : ℕ) : Path (ring6 (n+19) 2 2 2 2 1) (ring6 (n+13) 2 2 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+19) 2 2 2 2 1) (ring6 (n+13) 2 2 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+19) 2 2 2 2 1)) (m:=(ring6 (n+13) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 19 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way58Op2 : Path (ring6 13 2 2 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 (D 32) (Pents 22) ∅ := by
  have hp : Path (ring6 13 2 2 2 2 1) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 13 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [80, 84, 85, 82, 0, 76] [252, 255, 256, 247, 228, 240]) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way58O (iO : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] all8 ({(6*iO+14)}+D (18*iO+32)) (Pents (12*iO+22)) ∅ := by
  apply adjust (((way58Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring6 (n+13) 2 2 2 2 1)) way58Op1 iO)).plus way58Op2)
  · rw [show (18*iO+32)=0+(18*iO+32) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+22)=0+(12*iO+22) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way59Op2 : Path (ring2 12 1) (ring6 2 2 2 4 2 4) all8 all8 (D 20) (Pents 15) ∅ := by
  have hp : Path (ring2 12 1) (ring6 2 2 2 4 2 4) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring2 12 1) ((ring6 2 2 2 4 2 4).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 62, 64, 64, 0, 63] [191, 192, 193, 194, 189, 190]) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3, 5120, 5216, 5219] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way59O (iO : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 2 2 2 4 2 4) [] all8 ({(6*iO+14)}+D (18*iO+23)) (Pents (12*iO+17)) ∅ := by
  apply adjust (((way55Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring2 (n+12) 1)) way55Op1 iO)).plus way59Op2)
  · rw [show (18*iO+23)=3+(18*iO+20) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+17)=2+(12*iO+15) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way60Pp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring4 (n+13) 1 2 2) [] all8 (({n+15} + D 3)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring4 (n+13) 1 2 2) [] all8 ([3,3,n+15,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,n+15,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring4 (n+13) 1 2 2).rotate 2) (I:=[3,3,n+15,3]) (J:=[5, 5]) (false,36) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 481, 0, 97]
      (replacement [36, 33, 38, 35] [111, 114, 115, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=2) (b:=1) (x:=n+15)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way60Pp1 (n : ℕ) : Path (ring4 (n+19) 1 2 2) (ring4 (n+13) 1 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+19) 1 2 2) (ring4 (n+13) 1 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+19) 1 2 2)) (m:=(ring4 (n+13) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 19 1 2 2) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [0, 58, 61, 54] [174, 183, 184, 163]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way60Pp2 : Path (ring4 13 1 2 2) (ring6 1 2 2 2 2 2) all8 all8 (D 34) (Pents 23) ∅ := by
  have hp : Path (ring4 13 1 2 2) (ring6 1 2 2 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 13 1 2 2) ((ring6 1 2 2 2 2 2).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [78, 73, 0, 85, 87, 82] [235, 220, 255, 261, 262, 247]) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99, 5122, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 101, 97, 5124, 1, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way60P (iP : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 2) [] all8 ({(6*iP+15)}+D (18*iP+37)) (Pents (12*iP+25)) ∅ := by
  apply adjust (((way60Pp0 (6*iP)).plus (Path.repeatD (l:=fun n => (ring4 (n+13) 1 2 2)) way60Pp1 iP)).plus way60Pp2)
  · rw [show (18*iP+37)=3+(18*iP+34) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iP+25)=2+(12*iP+23) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way61Pp0 (n : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 (n+14) 1 2 2 2 2) [] [0] (({n+15} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) (ring6 (n+14) 1 2 2 2 2) [] [0] ([n+15] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+15]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+14) 1 2 2 2 2).rotate 0) (I:=[n+15]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [485]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+15)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way61Pp1 (n : ℕ) : Path (ring6 (n+20) 1 2 2 2 2) (ring6 (n+14) 1 2 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+20) 1 2 2 2 2) (ring6 (n+14) 1 2 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+20) 1 2 2 2 2)) (m:=(ring6 (n+14) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 20 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way61Pp2 : Path (ring6 14 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 (D 35) (Pents 24) ∅ := by
  have hp : Path (ring6 14 1 2 2 2 2) (ring6 1 3 2 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 14 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [87, 89, 90, 86, 0, 82] [267, 270, 271, 259, 246, 261]) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way61P (iP : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] all8 ({(6*iP+15)}+D (18*iP+35)) (Pents (12*iP+24)) ∅ := by
  apply adjust (((way61Pp0 (6*iP)).plus (Path.repeatD (l:=fun n => (ring6 (n+14) 1 2 2 2 2)) way61Pp1 iP)).plus way61Pp2)
  · rw [show (18*iP+35)=0+(18*iP+35) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iP+24)=0+(12*iP+24) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way62Pp0 (n : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 (n+14) 2 2 2 2 1) [] [0] (({n+15} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) (ring6 (n+14) 2 2 2 2 1) [] [0] ([n+15] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+15]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+14) 2 2 2 2 1).rotate 0) (I:=[n+15]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [485]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+15)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way62Pp1 (n : ℕ) : Path (ring6 (n+20) 2 2 2 2 1) (ring6 (n+14) 2 2 2 2 1) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring6 (n+20) 2 2 2 2 1) (ring6 (n+14) 2 2 2 2 1) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    exact flex (a:=[0]) (b:=[0]) (l:=(ring6 (n+20) 2 2 2 2 1)) (m:=(ring6 (n+14) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 20 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way62Pp2 : Path (ring6 14 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 (D 35) (Pents 24) ∅ := by
  have hp : Path (ring6 14 2 2 2 2 1) (ring6 1 2 2 2 2 3) [0] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 14 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [0] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [87, 82, 0, 86, 90, 89] [262, 247, 258, 270, 271, 268]) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way62P (iP : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({(6*iP+15)}+D (18*iP+35)) (Pents (12*iP+24)) ∅ := by
  apply adjust (((way62Pp0 (6*iP)).plus (Path.repeatD (l:=fun n => (ring6 (n+14) 2 2 2 2 1)) way62Pp1 iP)).plus way62Pp2)
  · rw [show (18*iP+35)=0+(18*iP+35) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iP+24)=0+(12*iP+24) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way63Ip0 : Path (ring6 2 2 2 4 2 4) (ring6 1 3 2 2 2 2) [] all8 (({8} + D 23)) (Pents 15) ∅ := by
  have hp : Path (ring6 2 2 2 4 2 4) (ring6 1 3 2 2 2 2) [] all8 ([3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring6 2 2 2 4 2 4) ((ring6 1 3 2 2 2 2).rotate 2) [] all8 [3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [65, 69, 70, 67, 67, 65] [207, 210, 211, 202, 203, 196]) [5216, 5122, 97, 99, 97, 5216, 5122, 97, 101, 97, 5126, 257, 5120, 97, 5120, 97, 5120, 97, 97, 99, 97, 5122, 97, 5120, 5124, 97, 0, 97, 5, 99, 0, 2, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=8) (b:=15) (x:=8)).symm rfl
theorem way63I : Path (ring6 2 2 2 4 2 4) (ring6 1 3 2 2 2 2) [] all8 ({8}+D 23) (Pents 15) ∅ := by
  exact way63Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way64Ip0 : Path (ring6 2 2 2 4 2 4) (ring6 1 2 2 2 2 3) [] all8 (({8} + D 23)) (Pents 15) ∅ := by
  have hp : Path (ring6 2 2 2 4 2 4) (ring6 1 2 2 2 2 3) [] all8 ([3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 2 2 2 4 2 4) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [65, 65, 67, 67, 70, 69] [196, 201, 202, 210, 211, 208]) [5217, 5126, 103, 99, 101, 5223, 5128, 105, 99, 103, 5122, 265, 5128, 105, 5128, 105, 5128, 105, 103, 101, 103, 5126, 105, 5128, 5126, 105, 7, 101, 0, 97, 3, 3, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=8) (b:=15) (x:=8)).symm rfl
theorem way64I : Path (ring6 2 2 2 4 2 4) (ring6 1 2 2 2 2 3) [] all8 ({8}+D 23) (Pents 15) ∅ := by
  exact way64Ip0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way65Op0 (n : ℕ) : Path (ring6 2 2 2 4 2 4) (ring2 (n+10) 1) [] all8 (({n+14} + D 18)) (Pents 11) ∅ := by
  have hp : Path (ring6 2 2 2 4 2 4) (ring2 (n+10) 1) [] all8 ([3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 2 2 2 4 2 4)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,43) n (ring6 2 2 2 4 2 4) [5216, 5122, 97, 99, 97, 5216, 5122, 97, 101, 97, 5126, 449, 5120, 97, 5120, 97, 5120, 97, 97, 99, 97, 5122, 97, 5120, 5124, 97, 0, 97, 5, 99, 0, 2]
      (replacement [43, 55] [189, 166]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=8) (b:=10) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way65Op2 : Path (ring2 10 1) (ring6 1 3 2 2 2 2) all8 all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 3 2 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring2 10 1) ((ring6 1 3 2 2 2 2).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 67, 68, 65, 65, 63] [201, 204, 205, 196, 197, 190]) [5120, 5216, 5217, 97, 5216, 5122, 101, 97, 5216, 105, 5128, 97, 103, 5128, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 97, 5124, 1, 7, 99, 0, 2, 5120, 5216, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way65O (iO : ℕ) : Path (ring6 2 2 2 4 2 4) (ring6 1 3 2 2 2 2) [] all8 ({(6*iO+14)}+D (18*iO+41)) (Pents (12*iO+27)) ∅ := by
  apply adjust (((way65Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way48Mp1 iO)).plus way65Op2)
  · rw [show (18*iO+41)=18+(18*iO+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+27)=11+(12*iO+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way66Op0 (n : ℕ) : Path (ring6 2 2 2 4 2 4) (ring2 (n+10) 1) [] all8 (({n+14} + D 18)) (Pents 11) ∅ := by
  have hp : Path (ring6 2 2 2 4 2 4) (ring2 (n+10) 1) [] all8 ([3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring6 2 2 2 4 2 4)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,43) n (ring6 2 2 2 4 2 4) [5217, 5126, 103, 99, 101, 5223, 5128, 105, 99, 103, 5122, 457, 5128, 105, 5128, 105, 5128, 105, 103, 101, 103, 5126, 105, 5128, 5126, 105, 7, 101, 0, 97, 3, 3]
      (replacement [43, 55] [165, 189]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=8) (b:=10) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem way66Op2 : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 (D 23) (Pents 16) ∅ := by
  have hp : Path (ring2 10 1) (ring6 1 2 2 2 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 63, 65, 65, 68, 67] [190, 195, 196, 204, 205, 202]) [5120, 5217, 5216, 101, 5221, 5126, 99, 101, 5223, 97, 5120, 105, 97, 5120, 105, 5128, 105, 5128, 105, 5128, 103, 103, 103, 103, 5124, 8, 6, 97, 3, 3, 5120, 5217, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
theorem way66O (iO : ℕ) : Path (ring6 2 2 2 4 2 4) (ring6 1 2 2 2 2 3) [] all8 ({(6*iO+14)}+D (18*iO+41)) (Pents (12*iO+27)) ∅ := by
  apply adjust (((way66Op0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring2 (n+10) 1)) way48Mp1 iO)).plus way66Op2)
  · rw [show (18*iO+41)=18+(18*iO+23) by omega]
    simp only [D,Multiset.replicate_add,add_assoc]
  · rw [show (12*iO+27)=11+(12*iO+16) by omega]
    simp only [Pents,Multiset.replicate_add,add_assoc]
theorem mixE : Mix (X 4) (Y 4) :=
  Or.inl ⟨one (d:=2) (f:=2) (relax way19E) (by omega) (by omega),
    one (d:=2) (f:=2) way20E (by omega) (by omega)⟩
theorem mixF : Mix (X 5) (Y 5) :=
  Or.inr ⟨one (d:=5) (f:=4) (weaken way23F all8) (by omega) (by omega),
    one (d:=5) (f:=4) (weaken way24F all8) (by omega) (by omega)⟩
theorem sealF : Sealed (X 5) (Y 5) :=
  cap (one (d:=5) (f:=4) way23F (by omega) (by omega))
theorem mixK (i : ℕ) : Mix (X (6*i+10)) (Y (6*i+10)) :=
  Or.inl ⟨one (d:=(18*i+20)) (f:=(12*i+14)) (weaken (way42K i) all8) (by omega) (by omega),
    one (d:=(18*i+20)) (f:=(12*i+14)) (weaken (way43K i) all8) (by omega) (by omega)⟩
theorem mixL (i : ℕ) : Mix (X (6*i+11)) (Y (6*i+11)) :=
  Or.inr ⟨one (d:=(18*i+23)) (f:=(12*i+16)) (weaken (way46L i) all8) (by omega) (by omega),
    one (d:=(18*i+23)) (f:=(12*i+16)) (weaken (way47L i) all8) (by omega) (by omega)⟩
theorem sealL (i : ℕ) : Sealed (X (6*i+11)) (Y (6*i+11)) :=
  cap (one (d:=(18*i+23)) (f:=(12*i+16)) (way46L i) (by omega) (by omega))
theorem mixH : Mix (X 7) (Y 7) :=
  Or.inr ⟨one (d:=11) (f:=8) (weaken way30H all8) (by omega) (by omega),
    one (d:=11) (f:=8) (weaken way31H all8) (by omega) (by omega)⟩
theorem sealH : Sealed (X 7) (Y 7) :=
  cap (one (d:=11) (f:=8) way30H (by omega) (by omega))
theorem mixI : Mix (X 8) (Y 8) :=
  Or.inl ⟨one (d:=14) (f:=10) (weaken way34I all8) (by omega) (by omega),
    one (d:=14) (f:=10) (weaken way35I all8) (by omega) (by omega)⟩
theorem mixN (i : ℕ) : Mix (X (6*i+13)) (Y (6*i+13)) :=
  Or.inr ⟨one (d:=(18*i+29)) (f:=(12*i+20)) (weaken (way53N i) all8) (by omega) (by omega),
    one (d:=(18*i+29)) (f:=(12*i+20)) (weaken (way54N i) all8) (by omega) (by omega)⟩
theorem sealN (i : ℕ) : Sealed (X (6*i+13)) (Y (6*i+13)) :=
  cap (one (d:=(18*i+29)) (f:=(12*i+20)) (way53N i) (by omega) (by omega))
theorem mixO (i : ℕ) : Mix (X (6*i+14)) (Y (6*i+14)) :=
  Or.inl ⟨one (d:=(18*i+32)) (f:=(12*i+22)) (weaken (way57O i) all8) (by omega) (by omega),
    one (d:=(18*i+32)) (f:=(12*i+22)) (weaken (way58O i) all8) (by omega) (by omega)⟩
theorem mixJ : Mix (X 9) (Y 9) :=
  Or.inr ⟨one (d:=17) (f:=12) (weaken way38J all8) (by omega) (by omega),
    one (d:=17) (f:=12) (weaken way39J all8) (by omega) (by omega)⟩
theorem sealJ : Sealed (X 9) (Y 9) :=
  cap (one (d:=17) (f:=12) way38J (by omega) (by omega))
theorem mixP (i : ℕ) : Mix (X (6*i+15)) (Y (6*i+15)) :=
  Or.inr ⟨one (d:=(18*i+35)) (f:=(12*i+24)) (weaken (way61P i) all8) (by omega) (by omega),
    one (d:=(18*i+35)) (f:=(12*i+24)) (weaken (way62P i) all8) (by omega) (by omega)⟩
theorem sealP (i : ℕ) : Sealed (X (6*i+15)) (Y (6*i+15)) :=
  cap (one (d:=(18*i+35)) (f:=(12*i+24)) (way61P i) (by omega) (by omega))
theorem mixG : Mix (X 6) (Y 6) :=
  Or.inr ⟨one (d:=8) (f:=6) (weaken way26G all8) (by omega) (by omega),
    one (d:=8) (f:=6) (weaken way27G all8) (by omega) (by omega)⟩
theorem bothG : Both (X 6) (Y 6) :=
  ⟨one (d:=8) (f:=6) way25G (by omega) (by omega),
    one (d:=8) (f:=6) way26G (by omega) (by omega)⟩
theorem mixM (i : ℕ) : Mix (X (6*i+12)) (Y (6*i+12)) :=
  Or.inr ⟨one (d:=(18*i+26)) (f:=(12*i+18)) (weaken (way49M i) all8) (by omega) (by omega),
    one (d:=(18*i+26)) (f:=(12*i+18)) (weaken (way50M i) all8) (by omega) (by omega)⟩
theorem bothM (i : ℕ) : Both (X (6*i+12)) (Y (6*i+12)) :=
  ⟨one (d:=(18*i+26)) (f:=(12*i+18)) (way48M i) (by omega) (by omega),
    one (d:=(18*i+26)) (f:=(12*i+18)) (way49M i) (by omega) (by omega)⟩
theorem bothEE : Both (X 4+X 4) (Y 4+Y 4) :=
  ⟨two (d:=2) (f:=2) (e:=2) (g:=2) way18E way19E (by omega) (by omega),
   two (d:=1) (f:=2) (e:=3) (g:=2) way16E way4E (by omega) (by omega)⟩
theorem bothEJ : Both (X 4+X 9) (Y 4+Y 9) :=
  ⟨two (d:=4) (f:=3) (e:=15) (g:=11) way17E (weaken way13J all8) (by omega) (by omega),
   two (d:=4) (f:=3) (e:=15) (g:=11) way17E (weaken way12J all8) (by omega) (by omega)⟩
theorem bothEP (j : ℕ) : Both (X 4+X (6*j+15)) (Y 4+Y (6*j+15)) :=
  ⟨two (d:=4) (f:=3) (e:=(18*j+33)) (g:=(12*j+23)) way17E (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=4) (f:=3) (e:=(18*j+33)) (g:=(12*j+23)) way17E (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothFE : Both (X 5+X 4) (Y 5+Y 4) :=
  ⟨two (d:=4) (f:=4) (e:=3) (g:=2) way21F way5E (by omega) (by omega),
   two (d:=5) (f:=4) (e:=2) (g:=2) way23F way20E (by omega) (by omega)⟩
theorem bothFF : Both (X 5+X 5) (Y 5+Y 5) :=
  ⟨two (d:=5) (f:=4) (e:=5) (g:=4) way23F (weaken way24F all8) (by omega) (by omega),
   two (d:=4) (f:=4) (e:=6) (g:=4) way21F (weaken way7F all8) (by omega) (by omega)⟩
theorem bothFJ : Both (X 5+X 9) (Y 5+Y 9) :=
  ⟨two (d:=7) (f:=5) (e:=15) (g:=11) way22F (weaken way13J all8) (by omega) (by omega),
   two (d:=7) (f:=5) (e:=15) (g:=11) way22F (weaken way12J all8) (by omega) (by omega)⟩
theorem bothFP (j : ℕ) : Both (X 5+X (6*j+15)) (Y 5+Y (6*j+15)) :=
  ⟨two (d:=7) (f:=5) (e:=(18*j+33)) (g:=(12*j+23)) way22F (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=7) (f:=5) (e:=(18*j+33)) (g:=(12*j+23)) way22F (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothKE (i : ℕ) : Both (X (6*i+10)+X 4) (Y (6*i+10)+Y 4) :=
  ⟨two (d:=(18*i+20)) (f:=(12*i+14)) (e:=2) (g:=2) (way42K i) (relax way19E) (by omega) (by omega),
   two (d:=(18*i+19)) (f:=(12*i+14)) (e:=3) (g:=2) (way40K i) (relax way4E) (by omega) (by omega)⟩
theorem bothKF (i : ℕ) : Both (X (6*i+10)+X 5) (Y (6*i+10)+Y 5) :=
  ⟨two (d:=(18*i+19)) (f:=(12*i+14)) (e:=6) (g:=4) (way40K i) (weaken way6F all8) (by omega) (by omega),
   two (d:=(18*i+20)) (f:=(12*i+14)) (e:=5) (g:=4) (way42K i) (weaken way23F all8) (by omega) (by omega)⟩
theorem bothKK (i j : ℕ) : Both (X (6*i+10)+X (6*j+10)) (Y (6*i+10)+Y (6*j+10)) :=
  ⟨two (d:=(18*i+20)) (f:=(12*i+14)) (e:=(18*j+20)) (g:=(12*j+14)) (way42K i) (weaken (way42K j) all8) (by omega) (by omega),
   two (d:=(18*i+19)) (f:=(12*i+14)) (e:=(18*j+21)) (g:=(12*j+14)) (way40K i) (weaken (way8K j) all8) (by omega) (by omega)⟩
theorem bothKJ (i : ℕ) : Both (X (6*i+10)+X 9) (Y (6*i+10)+Y 9) :=
  ⟨two (d:=(18*i+22)) (f:=(12*i+15)) (e:=15) (g:=11) (way41K i) (weaken way13J all8) (by omega) (by omega),
   two (d:=(18*i+22)) (f:=(12*i+15)) (e:=15) (g:=11) (way41K i) (weaken way12J all8) (by omega) (by omega)⟩
theorem bothKP (i j : ℕ) : Both (X (6*i+10)+X (6*j+15)) (Y (6*i+10)+Y (6*j+15)) :=
  ⟨two (d:=(18*i+22)) (f:=(12*i+15)) (e:=(18*j+33)) (g:=(12*j+23)) (way41K i) (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=(18*i+22)) (f:=(12*i+15)) (e:=(18*j+33)) (g:=(12*j+23)) (way41K i) (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothLE (i : ℕ) : Both (X (6*i+11)+X 4) (Y (6*i+11)+Y 4) :=
  ⟨two (d:=(18*i+22)) (f:=(12*i+16)) (e:=3) (g:=2) (way44L i) way5E (by omega) (by omega),
   two (d:=(18*i+23)) (f:=(12*i+16)) (e:=2) (g:=2) (way46L i) way20E (by omega) (by omega)⟩
theorem bothLF (i : ℕ) : Both (X (6*i+11)+X 5) (Y (6*i+11)+Y 5) :=
  ⟨two (d:=(18*i+23)) (f:=(12*i+16)) (e:=5) (g:=4) (way46L i) (weaken way24F all8) (by omega) (by omega),
   two (d:=(18*i+22)) (f:=(12*i+16)) (e:=6) (g:=4) (way44L i) (weaken way7F all8) (by omega) (by omega)⟩
theorem bothLK (i j : ℕ) : Both (X (6*i+11)+X (6*j+10)) (Y (6*i+11)+Y (6*j+10)) :=
  ⟨two (d:=(18*i+22)) (f:=(12*i+16)) (e:=(18*j+21)) (g:=(12*j+14)) (way44L i) (weaken (way9K j) all8) (by omega) (by omega),
   two (d:=(18*i+23)) (f:=(12*i+16)) (e:=(18*j+20)) (g:=(12*j+14)) (way46L i) (weaken (way43K j) all8) (by omega) (by omega)⟩
theorem bothLL (i j : ℕ) : Both (X (6*i+11)+X (6*j+11)) (Y (6*i+11)+Y (6*j+11)) :=
  ⟨two (d:=(18*i+23)) (f:=(12*i+16)) (e:=(18*j+23)) (g:=(12*j+16)) (way46L i) (weaken (way47L j) all8) (by omega) (by omega),
   two (d:=(18*i+22)) (f:=(12*i+16)) (e:=(18*j+24)) (g:=(12*j+16)) (way44L i) (weaken (way11L j) all8) (by omega) (by omega)⟩
theorem bothLJ (i : ℕ) : Both (X (6*i+11)+X 9) (Y (6*i+11)+Y 9) :=
  ⟨two (d:=(18*i+25)) (f:=(12*i+17)) (e:=15) (g:=11) (way45L i) (weaken way13J all8) (by omega) (by omega),
   two (d:=(18*i+25)) (f:=(12*i+17)) (e:=15) (g:=11) (way45L i) (weaken way12J all8) (by omega) (by omega)⟩
theorem bothLP (i j : ℕ) : Both (X (6*i+11)+X (6*j+15)) (Y (6*i+11)+Y (6*j+15)) :=
  ⟨two (d:=(18*i+25)) (f:=(12*i+17)) (e:=(18*j+33)) (g:=(12*j+23)) (way45L i) (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=(18*i+25)) (f:=(12*i+17)) (e:=(18*j+33)) (g:=(12*j+23)) (way45L i) (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothHH : Both (X 7+X 7) (Y 7+Y 7) :=
  ⟨two (d:=17) (f:=12) (e:=5) (g:=4) way28H (weaken way1H all8) (by omega) (by omega),
   two (d:=17) (f:=12) (e:=5) (g:=4) way28H (weaken way0H all8) (by omega) (by omega)⟩
theorem bothHN (j : ℕ) : Both (X 7+X (6*j+13)) (Y 7+Y (6*j+13)) :=
  ⟨two (d:=17) (f:=12) (e:=(18*j+23)) (g:=(12*j+16)) way28H (weaken (way3N j) all8) (by omega) (by omega),
   two (d:=17) (f:=12) (e:=(18*j+23)) (g:=(12*j+16)) way28H (weaken (way2N j) all8) (by omega) (by omega)⟩
theorem bothHJ : Both (X 7+X 9) (Y 7+Y 9) :=
  ⟨two (d:=13) (f:=9) (e:=15) (g:=11) way29H (weaken way13J all8) (by omega) (by omega),
   two (d:=13) (f:=9) (e:=15) (g:=11) way29H (weaken way12J all8) (by omega) (by omega)⟩
theorem bothHP (j : ℕ) : Both (X 7+X (6*j+15)) (Y 7+Y (6*j+15)) :=
  ⟨two (d:=13) (f:=9) (e:=(18*j+33)) (g:=(12*j+23)) way29H (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=13) (f:=9) (e:=(18*j+33)) (g:=(12*j+23)) way29H (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothIH : Both (X 8+X 7) (Y 8+Y 7) :=
  ⟨two (d:=20) (f:=14) (e:=5) (g:=4) way32I (weaken way1H all8) (by omega) (by omega),
   two (d:=20) (f:=14) (e:=5) (g:=4) way32I (weaken way0H all8) (by omega) (by omega)⟩
theorem bothII : Both (X 8+X 8) (Y 8+Y 8) :=
  ⟨two (d:=14) (f:=10) (e:=14) (g:=10) way34I (weaken way34I all8) (by omega) (by omega),
   two (d:=5) (f:=5) (e:=23) (g:=15) way36I (weaken way63I all8) (by omega) (by omega)⟩
theorem bothIN (j : ℕ) : Both (X 8+X (6*j+13)) (Y 8+Y (6*j+13)) :=
  ⟨two (d:=20) (f:=14) (e:=(18*j+23)) (g:=(12*j+16)) way32I (weaken (way3N j) all8) (by omega) (by omega),
   two (d:=20) (f:=14) (e:=(18*j+23)) (g:=(12*j+16)) way32I (weaken (way2N j) all8) (by omega) (by omega)⟩
theorem bothIJ : Both (X 8+X 9) (Y 8+Y 9) :=
  ⟨two (d:=16) (f:=11) (e:=15) (g:=11) way33I (weaken way13J all8) (by omega) (by omega),
   two (d:=16) (f:=11) (e:=15) (g:=11) way33I (weaken way12J all8) (by omega) (by omega)⟩
theorem bothIP (j : ℕ) : Both (X 8+X (6*j+15)) (Y 8+Y (6*j+15)) :=
  ⟨two (d:=16) (f:=11) (e:=(18*j+33)) (g:=(12*j+23)) way33I (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=16) (f:=11) (e:=(18*j+33)) (g:=(12*j+23)) way33I (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothNH (i : ℕ) : Both (X (6*i+13)+X 7) (Y (6*i+13)+Y 7) :=
  ⟨two (d:=(18*i+35)) (f:=(12*i+24)) (e:=5) (g:=4) (way51N i) (weaken way1H all8) (by omega) (by omega),
   two (d:=(18*i+35)) (f:=(12*i+24)) (e:=5) (g:=4) (way51N i) (weaken way0H all8) (by omega) (by omega)⟩
theorem bothNN (i j : ℕ) : Both (X (6*i+13)+X (6*j+13)) (Y (6*i+13)+Y (6*j+13)) :=
  ⟨two (d:=(18*i+35)) (f:=(12*i+24)) (e:=(18*j+23)) (g:=(12*j+16)) (way51N i) (weaken (way3N j) all8) (by omega) (by omega),
   two (d:=(18*i+35)) (f:=(12*i+24)) (e:=(18*j+23)) (g:=(12*j+16)) (way51N i) (weaken (way2N j) all8) (by omega) (by omega)⟩
theorem bothNJ (i : ℕ) : Both (X (6*i+13)+X 9) (Y (6*i+13)+Y 9) :=
  ⟨two (d:=(18*i+31)) (f:=(12*i+21)) (e:=15) (g:=11) (way52N i) (weaken way13J all8) (by omega) (by omega),
   two (d:=(18*i+31)) (f:=(12*i+21)) (e:=15) (g:=11) (way52N i) (weaken way12J all8) (by omega) (by omega)⟩
theorem bothNP (i j : ℕ) : Both (X (6*i+13)+X (6*j+15)) (Y (6*i+13)+Y (6*j+15)) :=
  ⟨two (d:=(18*i+31)) (f:=(12*i+21)) (e:=(18*j+33)) (g:=(12*j+23)) (way52N i) (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=(18*i+31)) (f:=(12*i+21)) (e:=(18*j+33)) (g:=(12*j+23)) (way52N i) (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothOH (i : ℕ) : Both (X (6*i+14)+X 7) (Y (6*i+14)+Y 7) :=
  ⟨two (d:=(18*i+38)) (f:=(12*i+26)) (e:=5) (g:=4) (way55O i) (weaken way1H all8) (by omega) (by omega),
   two (d:=(18*i+38)) (f:=(12*i+26)) (e:=5) (g:=4) (way55O i) (weaken way0H all8) (by omega) (by omega)⟩
theorem bothOI (i : ℕ) : Both (X (6*i+14)+X 8) (Y (6*i+14)+Y 8) :=
  ⟨two (d:=(18*i+32)) (f:=(12*i+22)) (e:=14) (g:=10) (way57O i) (weaken way34I all8) (by omega) (by omega),
   two (d:=(18*i+23)) (f:=(12*i+17)) (e:=23) (g:=15) (way59O i) (weaken way63I all8) (by omega) (by omega)⟩
theorem bothON (i j : ℕ) : Both (X (6*i+14)+X (6*j+13)) (Y (6*i+14)+Y (6*j+13)) :=
  ⟨two (d:=(18*i+38)) (f:=(12*i+26)) (e:=(18*j+23)) (g:=(12*j+16)) (way55O i) (weaken (way3N j) all8) (by omega) (by omega),
   two (d:=(18*i+38)) (f:=(12*i+26)) (e:=(18*j+23)) (g:=(12*j+16)) (way55O i) (weaken (way2N j) all8) (by omega) (by omega)⟩
theorem bothOO (i j : ℕ) : Both (X (6*i+14)+X (6*j+14)) (Y (6*i+14)+Y (6*j+14)) :=
  ⟨two (d:=(18*i+32)) (f:=(12*i+22)) (e:=(18*j+32)) (g:=(12*j+22)) (way57O i) (weaken (way57O j) all8) (by omega) (by omega),
   two (d:=(18*i+23)) (f:=(12*i+17)) (e:=(18*j+41)) (g:=(12*j+27)) (way59O i) (weaken (way65O j) all8) (by omega) (by omega)⟩
theorem bothOJ (i : ℕ) : Both (X (6*i+14)+X 9) (Y (6*i+14)+Y 9) :=
  ⟨two (d:=(18*i+34)) (f:=(12*i+23)) (e:=15) (g:=11) (way56O i) (weaken way13J all8) (by omega) (by omega),
   two (d:=(18*i+34)) (f:=(12*i+23)) (e:=15) (g:=11) (way56O i) (weaken way12J all8) (by omega) (by omega)⟩
theorem bothOP (i j : ℕ) : Both (X (6*i+14)+X (6*j+15)) (Y (6*i+14)+Y (6*j+15)) :=
  ⟨two (d:=(18*i+34)) (f:=(12*i+23)) (e:=(18*j+33)) (g:=(12*j+23)) (way56O i) (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=(18*i+34)) (f:=(12*i+23)) (e:=(18*j+33)) (g:=(12*j+23)) (way56O i) (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothJJ : Both (X 9+X 9) (Y 9+Y 9) :=
  ⟨two (d:=19) (f:=13) (e:=15) (g:=11) way37J (weaken way13J all8) (by omega) (by omega),
   two (d:=19) (f:=13) (e:=15) (g:=11) way37J (weaken way12J all8) (by omega) (by omega)⟩
theorem bothJP (j : ℕ) : Both (X 9+X (6*j+15)) (Y 9+Y (6*j+15)) :=
  ⟨two (d:=19) (f:=13) (e:=(18*j+33)) (g:=(12*j+23)) way37J (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=19) (f:=13) (e:=(18*j+33)) (g:=(12*j+23)) way37J (weaken (way14P j) all8) (by omega) (by omega)⟩
theorem bothPJ (i : ℕ) : Both (X (6*i+15)+X 9) (Y (6*i+15)+Y 9) :=
  ⟨two (d:=(18*i+37)) (f:=(12*i+25)) (e:=15) (g:=11) (way60P i) (weaken way13J all8) (by omega) (by omega),
   two (d:=(18*i+37)) (f:=(12*i+25)) (e:=15) (g:=11) (way60P i) (weaken way12J all8) (by omega) (by omega)⟩
theorem bothPP (i j : ℕ) : Both (X (6*i+15)+X (6*j+15)) (Y (6*i+15)+Y (6*j+15)) :=
  ⟨two (d:=(18*i+37)) (f:=(12*i+25)) (e:=(18*j+33)) (g:=(12*j+23)) (way60P i) (weaken (way15P j) all8) (by omega) (by omega),
   two (d:=(18*i+37)) (f:=(12*i+25)) (e:=(18*j+33)) (g:=(12*j+23)) (way60P i) (weaken (way14P j) all8) (by omega) (by omega)⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altEIp0 : Path (ring6 1 2 2 3 1 3) (ring6 1 3 1 3 2 2) [] all8 (([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4] : List ℕ)) (Pents 12) ∅ := by
  have hp : Path (ring6 1 2 2 3 1 3) (ring6 1 3 1 3 2 2) [] all8 ([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 2 2 3 1 3) ((ring6 1 3 1 3 2 2).rotate 4) [] all8 [8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [45, 45, 55, 59, 60, 53] [136, 165, 177, 180, 183, 160]) [259, 97, 5124, 1, 99, 5120, 99, 5122, 97, 5219, 97, 5120, 101, 5217, 5222, 105, 5128, 105, 97, 5126, 97, 5124, 105, 99, 5122, 1, 101, 5126, 129, 0] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealEI : Sealed (X 4+X 8) (Y 4+Y 8) := by
  have h : Path (ring6 1 2 2 3 1 3) (ring6 1 3 1 3 2 2) [] all8 (X 4+X 8) (Y 4+Y 8) ∅ := by
    apply adjust altEIp0
    all_goals
      simp only [X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,coe_push,coe_empty,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 1 2 2 3 1 3⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altEOp0 (n : ℕ) : Path (ring6 1 2 2 3 1 3) (ring4 (n+12) 2 2 1) [] [0, 1, 2] (({n+14} + D 2)) (Pents 1) ∅ := by
  have hp : Path (ring6 1 2 2 3 1 3) (ring4 (n+12) 2 2 1) [] [0, 1, 2] ([n+14,3,3] : List ℕ) ([5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+14,3,3]) (J:=[5]) 2
    exact flex (a:=[]) (b:=[0, 1, 2]) (l:=(ring6 1 2 2 3 1 3)) (m:=(ring4 (n+12) 2 2 1).rotate 2) (I:=[n+14,3,3]) (J:=[5]) (false,32) n (ring6 1 2 2 3 1 3) [451, 97, 5124, 1, 99]
      (replacement [32, 34, 36, 3] [102, 108, 109, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=2) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altEOp1 (n : ℕ) : Path (ring4 (n+18) 2 2 1) (ring4 (n+12) 2 2 1) [0, 1, 2] [0, 1, 2] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+18) 2 2 1) (ring4 (n+12) 2 2 1) [0, 1, 2] [0, 1, 2] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0, 1, 2]) (b:=[0, 1, 2]) (l:=(ring4 (n+18) 2 2 1)) (m:=(ring4 (n+12) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 18 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altEOp2 : Path (ring4 12 2 2 1) (ring6 1 3 1 3 2 2) [0, 1, 2] all8 (({4} + D 32)) (Pents 23) ∅ := by
  have hp : Path (ring4 12 2 2 1) (ring6 1 3 1 3 2 2) [0, 1, 2] all8 ([3,3,3,3,3,3,3,3,3,3,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 12 2 2 1) ((ring6 1 3 1 3 2 2).rotate 4) [0, 1, 2] all8 [3,3,3,3,3,3,3,3,3,3,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [0, 83, 84, 85, 86, 81] [249, 252, 255, 258, 259, 244]) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5220, 5122, 97, 99, 5126, 97, 97, 5126, 135, 97, 5120, 103, 5126, 97, 97, 5120, 6, 101, 5218, 5122, 103, 97, 5120, 103, 5126, 97, 97, 99, 5122, 1, 99, 5124, 101, 5124, 97, 97, 5120, 4, 99, 5216, 101, 5122, 101, 5122, 97, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=10) (b:=22) (x:=4)).symm rfl
set_option maxHeartbeats 1600000 in
theorem sealEO (iO : ℕ) : Sealed (X 4+X (6*iO+14)) (Y 4+Y (6*iO+14)) := by
  have h : Path (ring6 1 2 2 3 1 3) (ring6 1 3 1 3 2 2) [] all8 (X 4+X (6*iO+14)) (Y 4+Y (6*iO+14)) ∅ := by
    apply adjust (((altEOp0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring4 (n+12) 2 2 1)) altEOp1 iO)).plus altEOp2)
    all_goals
      simp only [show 3*(6*iO+14)-10 = 18*iO+32 by omega,show 2*(6*iO+14)-6 = 12*iO+22 by omega,X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 1 2 2 3 1 3⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altFHp0 : Path (ring6 1 3 2 1 3 2) (ring6 1 2 3 1 2 3) [] all8 (([7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3] : List ℕ)) (Pents 12) ∅ := by
  have hp : Path (ring6 1 3 2 1 3 2) (ring6 1 2 3 1 2 3) [] all8 ([7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring6 1 3 2 1 3 2) ((ring6 1 2 3 1 2 3).rotate 4) [] all8 [7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [56, 54, 57, 55, 61, 60] [169, 171, 174, 183, 184, 181]) [5122, 229, 99, 5120, 4, 99, 5219, 97, 5122, 5124, 99, 97, 5124, 97, 99, 5217, 5126, 97, 97, 99, 5126, 97, 5120, 5124, 99, 161, 0, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealFH : Sealed (X 5+X 7) (Y 5+Y 7) := by
  have h : Path (ring6 1 3 2 1 3 2) (ring6 1 2 3 1 2 3) [] all8 (X 5+X 7) (Y 5+Y 7) ∅ := by
    apply adjust altFHp0
    all_goals
      simp only [X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,coe_push,coe_empty,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 1 3 2 1 3 2⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altFNp0 (n : ℕ) : Path (ring2 2 2) (ring2 (n+11) 3) [] all8 (({n+13} + D 0)) (Pents 1) ∅ := by
  have hp : Path (ring2 2 2) (ring2 (n+11) 3) [] all8 ([n+13] : List ℕ) ([5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+13]) (J:=[5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring2 2 2)) (m:=(ring2 (n+11) 3).rotate 0) (I:=[n+13]) (J:=[5]) (false,32) n (ring2 2 2) [5536, 2]
      (replacement [32, 32] [99, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altFNp1 (n : ℕ) : Path (ring2 (n+17) 3) (ring2 (n+11) 3) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+17) 3) (ring2 (n+11) 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+17) 3)) (m:=(ring2 (n+11) 3).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 17 3) [5216, 5216, 5216, 5219, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5130, 97, 105, 5130, 97, 5120, 97, 5120, 103, 97, 97, 5126, 1, 9, 101, 0, 4, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altFNp2 : Path (ring2 11 3) (ring2 2 2) all8 all8 (({5} + D 34)) (Pents 23) ∅ := by
  have hp : Path (ring2 11 3) (ring2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring2 11 3) ((ring2 2 2).rotate 0) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [89, 88] [268, 267]) [5217, 5217, 5221, 97, 5220, 105, 5122, 97, 103, 5126, 97, 5120, 105, 97, 5120, 97, 103, 5128, 105, 5124, 103, 0, 161, 101, 5124, 1, 5, 5216, 5122, 101, 5216, 103, 5220, 5122, 105, 97, 5120, 97, 103, 5128, 105, 97, 5120, 105, 97, 5126, 105, 5128, 97, 5124, 103, 0, 6, 101, 0, 3, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=15) (b:=19) (x:=5)).symm rfl
set_option maxHeartbeats 1600000 in
theorem sealFN (iN : ℕ) : Sealed (X 5+X (6*iN+13)) (Y 5+Y (6*iN+13)) := by
  have h : Path (ring2 2 2) (ring2 2 2) [] all8 (X 5+X (6*iN+13)) (Y 5+Y (6*iN+13)) ∅ := by
    apply adjust (((altFNp0 (6*iN)).plus (Path.repeatD (l:=fun n => (ring2 (n+11) 3)) altFNp1 iN)).plus altFNp2)
    all_goals
      simp only [show 3*(6*iN+13)-10 = 18*iN+29 by omega,show 2*(6*iN+13)-6 = 12*iN+20 by omega,X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close2 2 2⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altHLp0 (n : ℕ) : Path (ring6 2 1 2 3 3 1) (ring4 (n+10) 2 2 2) [] [0, 3] (({n+11} + D 0)) (Pents 1) ∅ := by
  have hp : Path (ring6 2 1 2 3 3 1) (ring4 (n+10) 2 2 2) [] [0, 3] ([n+11] : List ℕ) ([5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+11]) (J:=[5]) 0
    exact flex (a:=[]) (b:=[0, 3]) (l:=(ring6 2 1 2 3 3 1)) (m:=(ring4 (n+10) 2 2 2).rotate 0) (I:=[n+11]) (J:=[5]) (false,34) n (ring6 2 1 2 3 3 1) [5120, 4, 353]
      (replacement [34, 3, 4, 32] [103, 3, 99, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altHLp1 (n : ℕ) : Path (ring4 (n+16) 2 2 2) (ring4 (n+10) 2 2 2) [0, 3] [0, 3] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+16) 2 2 2) (ring4 (n+10) 2 2 2) [0, 3] [0, 3] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+16) 2 2 2)) (m:=(ring4 (n+10) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 16 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altHLp2 : Path (ring4 10 2 2 2) (ring6 2 1 3 3 2 1) [0, 3] all8 (({7} + D 34)) (Pents 23) ∅ := by
  have hp : Path (ring4 10 2 2 2) (ring6 2 1 3 3 2 1) [0, 3] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 10 2 2 2) ((ring6 2 1 3 3 2 1).rotate 4) [0, 3] all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [86, 81, 70, 87, 88, 84] [259, 246, 261, 264, 265, 258]) [5216, 5122, 97, 99, 5122, 101, 5124, 101, 97, 5216, 103, 5122, 103, 5124, 103, 5126, 97, 97, 5120, 6, 97, 99, 5120, 101, 5124, 97, 97, 5124, 1, 97, 5217, 5124, 101, 97, 5122, 97, 5120, 97, 227, 5216, 5122, 103, 97, 5120, 103, 5126, 97, 97, 99, 5122, 1, 99, 5124, 101, 97, 5122, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=23) (b:=11) (x:=7)).symm rfl
set_option maxHeartbeats 1600000 in
theorem sealHL (iL : ℕ) : Sealed (X 7+X (6*iL+11)) (Y 7+Y (6*iL+11)) := by
  have h : Path (ring6 2 1 2 3 3 1) (ring6 2 1 3 3 2 1) [] all8 (X 7+X (6*iL+11)) (Y 7+Y (6*iL+11)) ∅ := by
    apply adjust (((altHLp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 2 2 2)) altHLp1 iL)).plus altHLp2)
    all_goals
      simp only [show 3*(6*iL+11)-10 = 18*iL+23 by omega,show 2*(6*iL+11)-6 = 12*iL+16 by omega,X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 2 1 2 3 3 1⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altIp0 : Path (ring6 2 2 2 2 2 2) (ring6 2 2 2 2 2 2) [] all8 (({8} + D 14)) (Pents 10) ∅ := by
  have hp : Path (ring6 2 2 2 2 2 2) (ring6 2 2 2 2 2 2) [] all8 ([8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[8,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring6 2 2 2 2 2 2) ((ring6 2 2 2 2 2 2).rotate 0) [] all8 [8,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [56, 52, 32, 50, 55, 54] [169, 157, 150, 165, 166, 168]) [5377, 5126, 103, 5126, 103, 5, 97, 99, 5120, 101, 5124, 97, 97, 5124, 1, 97, 5216, 101, 5124, 97, 5122, 101, 5124, 101, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=0) (b:=14) (x:=8)).symm rfl
theorem sealI : Sealed (X 8) (Y 8) :=
  ⟨_,_,altIp0.harden (by decide),close6 2 2 2 2 2 2⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altIKp0 (n : ℕ) : Path (ring6 1 3 2 1 3 2) (ring4 (n+8) 2 2 2) [] all8 (({n+10} + D 2)) (Pents 2) ∅ := by
  have hp : Path (ring6 1 3 2 1 3 2) (ring4 (n+8) 2 2 2) [] all8 ([3,n+10,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,n+10,3]) (J:=[5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 1 3 2 1 3 2)) (m:=(ring4 (n+8) 2 2 2).rotate 2) (I:=[3,n+10,3]) (J:=[5, 5]) (false,34) n (ring6 1 3 2 1 3 2) [101, 5122, 325, 5122, 1, 97]
      (replacement [34, 33, 37, 35] [103, 111, 112, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=1) (b:=1) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altIKp1 (n : ℕ) : Path (ring4 (n+14) 2 2 2) (ring4 (n+8) 2 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+14) 2 2 2) (ring4 (n+8) 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+14) 2 2 2)) (m:=(ring4 (n+8) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 14 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altIKp2 : Path (ring4 8 2 2 2) (ring6 1 2 3 1 2 3) all8 all8 (({8} + D 32)) (Pents 22) ∅ := by
  have hp : Path (ring4 8 2 2 2) (ring6 1 2 3 1 2 3) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 4
    have h := @frozen_sound (ring4 8 2 2 2) ((ring6 1 2 3 1 2 3).rotate 4) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [83, 81, 49, 41, 85, 84] [250, 246, 148, 255, 256, 253]) [5217, 5124, 97, 97, 5120, 101, 5124, 97, 99, 5219, 5126, 103, 5126, 103, 5126, 97, 97, 257, 5124, 1, 99, 5220, 5122, 103, 97, 5120, 103, 5126, 103, 97, 5220, 5122, 105, 97, 5120, 105, 5128, 99, 103, 5120, 1, 99, 97, 5126, 103, 5126, 97, 97, 99, 5122, 1, 99, 5124, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact adjust hp (mid (a:=11) (b:=21) (x:=8)).symm rfl
set_option maxHeartbeats 1600000 in
theorem sealIK (iK : ℕ) : Sealed (X 8+X (6*iK+10)) (Y 8+Y (6*iK+10)) := by
  have h : Path (ring6 1 3 2 1 3 2) (ring6 1 2 3 1 2 3) [] all8 (X 8+X (6*iK+10)) (Y 8+Y (6*iK+10)) ∅ := by
    apply adjust (((altIKp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring4 (n+8) 2 2 2)) altIKp1 iK)).plus altIKp2)
    all_goals
      simp only [show 3*(6*iK+10)-10 = 18*iK+20 by omega,show 2*(6*iK+10)-6 = 12*iK+14 by omega,X,Y,D,Pents,Nat.reduceMul,Nat.reduceSub,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 1 3 2 1 3 2⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKp0 (n : ℕ) : Path (ring2 2 2) (ring2 (n+9) 1) [] all8 (({n+10} + D 1)) (Pents 1) ∅ := by
  have hp : Path (ring2 2 2) (ring2 (n+9) 1) [] all8 ([3,n+10] : List ℕ) ([5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,n+10]) (J:=[5]) 0
    exact flex (a:=[]) (b:=all8) (l:=(ring2 2 2)) (m:=(ring2 (n+9) 1).rotate 0) (I:=[3,n+10]) (J:=[5]) (false,34) n (ring2 2 2) [5216, 2, 321]
      (replacement [34, 32] [103, 102]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=1) (b:=0) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKp1 (n : ℕ) : Path (ring2 (n+15) 1) (ring2 (n+9) 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring2 (n+15) 1) (ring2 (n+9) 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+15) 1)) (m:=(ring2 (n+9) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 15 1) [5120, 5216, 5216, 5217, 97, 5216, 5122, 97, 101, 97, 5216, 5122, 97, 5120, 103, 97, 97, 5126, 97, 5120, 1, 101, 97, 97, 5124, 1, 7, 99, 0, 3]
      (replacement [0, 34] [102, 183]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKp2 : Path (ring2 9 1) (ring2 2 2) all8 all8 (D 19) (Pents 13) ∅ := by
  have hp : Path (ring2 9 1) (ring2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring2 9 1) ((ring2 2 2).rotate 0) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [63, 62] [190, 189]) [5120, 5217, 5218, 5219, 5126, 103, 97, 97, 5221, 5128, 105, 97, 97, 5120, 105, 5128, 105, 99, 5124, 97, 103, 99, 5128, 1, 103, 5122, 97, 0, 5, 3, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealK (iK : ℕ) : Sealed (X (6*iK+10)) (Y (6*iK+10)) := by
  have h : Path (ring2 2 2) (ring2 2 2) [] all8 (X (6*iK+10)) (Y (6*iK+10)) ∅ := by
    apply adjust (((altKp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring2 (n+9) 1)) altKp1 iK)).plus altKp2)
    all_goals
      simp only [show 3*(6*iK+10)-10 = 18*iK+20 by omega,show 2*(6*iK+10)-6 = 12*iK+14 by omega,X,Y,D,Pents,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close2 2 2⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKOp0 (n : ℕ) : Path (ring6 1 2 1 3 2 3) (ring4 (n+8) 2 2 2) [] [0] (({n+10} + D 0)) (Pents 0) ∅ := by
  have hp : Path (ring6 1 2 1 3 2 3) (ring4 (n+8) 2 2 2) [] [0] ([n+10] : List ℕ) ([] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+10]) (J:=[]) 0
    exact flex (a:=[]) (b:=[0]) (l:=(ring6 1 2 1 3 2 3)) (m:=(ring4 (n+8) 2 2 2).rotate 0) (I:=[n+10]) (J:=[]) (false,32) n (ring6 1 2 1 3 2 3) [325, 0]
      (replacement [32, 3, 4, 5] [99, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+10)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKOp1 (n : ℕ) : Path (ring4 (n+14) 2 2 2) (ring4 (n+8) 2 2 2) [0] [0] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+14) 2 2 2) (ring4 (n+8) 2 2 2) [0] [0] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=[0]) (l:=(ring4 (n+14) 2 2 2)) (m:=(ring4 (n+8) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 14 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKOp2 (n : ℕ) : Path (ring4 8 2 2 2) (ring4 (n+7) 2 2 2) [0] all8 (({n+14} + D 35)) (Pents 24) ∅ := by
  have hp : Path (ring4 8 2 2 2) (ring4 (n+7) 2 2 2) [0] all8 ([3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0]) (b:=all8) (l:=(ring4 8 2 2 2)) (m:=(ring4 (n+7) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,n+14,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,44) n (ring4 8 2 2 2) [5219, 5124, 101, 97, 5122, 97, 5120, 97, 99, 5219, 5126, 103, 449, 5124, 103, 5126, 97, 97, 5126, 1, 99, 5221, 5126, 97, 97, 5120, 103, 5126, 97, 101, 5217, 97, 5120, 5126, 99, 101, 5128, 97, 97, 5120, 8, 103, 97, 5126, 97, 101, 5122, 103, 5124, 1, 101, 99, 5120, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [44, 89, 91, 86] [267, 273, 274, 259]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=8) (b:=27) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKOp3 (n : ℕ) : Path (ring4 (n+13) 2 2 2) (ring4 (n+7) 2 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+13) 2 2 2) (ring4 (n+7) 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+13) 2 2 2)) (m:=(ring4 (n+7) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 13 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altKOp4 : Path (ring4 7 2 2 2) (ring6 1 3 2 3 1 2) all8 all8 (D 17) (Pents 12) ∅ := by
  have hp : Path (ring4 7 2 2 2) (ring6 1 3 2 3 1 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    have h := @frozen_sound (ring4 7 2 2 2) ((ring6 1 3 2 3 1 2).rotate 2) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [55, 57, 59, 58, 56, 54] [171, 177, 178, 175, 169, 165]) [5219, 5124, 101, 5124, 97, 97, 5124, 101, 97, 5219, 5126, 97, 97, 5120, 103, 97, 5120, 5124, 99, 5, 99, 97, 5124, 97, 99, 5122, 5122, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealKO (iK iO : ℕ) : Sealed (X (6*iK+10)+X (6*iO+14)) (Y (6*iK+10)+Y (6*iO+14)) := by
  have h : Path (ring6 1 2 1 3 2 3) (ring6 1 3 2 3 1 2) [] all8 (X (6*iK+10)+X (6*iO+14)) (Y (6*iK+10)+Y (6*iO+14)) ∅ := by
    apply adjust (((((altKOp0 (6*iK)).plus (Path.repeatD (l:=fun n => (ring4 (n+8) 2 2 2)) altKOp1 iK)).plus (altKOp2 (6*iO))).plus (Path.repeatD (l:=fun n => (ring4 (n+7) 2 2 2)) altKOp3 iO)).plus altKOp4)
    all_goals
      simp only [show 3*(6*iK+10)-10 = 18*iK+20 by omega,show 2*(6*iK+10)-6 = 12*iK+14 by omega,show 3*(6*iO+14)-10 = 18*iO+32 by omega,show 2*(6*iO+14)-6 = 12*iO+22 by omega,X,Y,D,Pents,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 1 2 1 3 2 3⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altLNp0 (n : ℕ) : Path (ring4 2 2 3 1) (ring4 (n+10) 1 2 3) [] [0, 3] (({n+11} + D 0)) (Pents 1) ∅ := by
  have hp : Path (ring4 2 2 3 1) (ring4 (n+10) 1 2 3) [] [0, 3] ([n+11] : List ℕ) ([5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+11]) (J:=[5]) 0
    exact flex (a:=[]) (b:=[0, 3]) (l:=(ring4 2 2 3 1)) (m:=(ring4 (n+10) 1 2 3).rotate 0) (I:=[n+11]) (J:=[5]) (false,33) n (ring4 2 2 3 1) [5122, 353]
      (replacement [33, 1, 2, 32] [100, 1, 96, 99]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=0) (x:=n+11)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altLNp1 (n : ℕ) : Path (ring4 (n+16) 1 2 3) (ring4 (n+10) 1 2 3) [0, 3] [0, 3] (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+16) 1 2 3) (ring4 (n+10) 1 2 3) [0, 3] [0, 3] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+16) 1 2 3)) (m:=(ring4 (n+10) 1 2 3).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 16 1 2 3) [5120, 97, 5216, 5122, 99, 97, 5216, 103, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 5124, 1, 99, 97, 5122, 1, 99, 5120, 99]
      (replacement [0, 57, 61, 60] [171, 183, 184, 181]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altLNp2 (n : ℕ) : Path (ring4 10 1 2 3) (ring4 (n+9) 2 2 1) [0, 3] all8 (({n+13} + D 34)) (Pents 23) ∅ := by
  have hp : Path (ring4 10 1 2 3) (ring4 (n+9) 2 2 1) [0, 3] all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,n+13,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,n+13,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[0, 3]) (b:=all8) (l:=(ring4 10 1 2 3)) (m:=(ring4 (n+9) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,n+13,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,68) n (ring4 10 1 2 3) [5120, 97, 5219, 97, 5120, 101, 5221, 5126, 99, 99, 5126, 97, 97, 5126, 103, 97, 5120, 103, 5126, 99, 101, 101, 5122, 1, 5120, 97, 0, 99, 5120, 99, 5122, 97, 5218, 5218, 103, 5122, 423, 97, 5120, 103, 97, 5124, 97, 5120, 103, 97, 5120, 103, 97, 5120, 5124, 99, 5, 101, 99, 5124, 1, 99]
      (replacement [68, 87, 89, 81] [261, 267, 268, 244]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=22) (b:=12) (x:=n+13)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altLNp3 (n : ℕ) : Path (ring4 (n+15) 2 2 1) (ring4 (n+9) 2 2 1) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+15) 2 2 1) (ring4 (n+9) 2 2 1) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+15) 2 2 1)) (m:=(ring4 (n+9) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 15 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altLNp4 : Path (ring4 9 2 2 1) (ring4 2 1 3 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 9 2 2 1) (ring4 2 1 3 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring4 9 2 2 1) ((ring4 2 1 3 2).rotate 0) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [61, 53, 0, 58] [184, 160, 174, 183]) [5122, 99, 5122, 97, 5216, 5122, 101, 99, 5221, 5126, 97, 97, 5120, 103, 97, 5124, 103, 97, 5120, 103, 97, 5120, 5124, 97, 0, 99, 5124, 97, 0, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealLN (iL iN : ℕ) : Sealed (X (6*iL+11)+X (6*iN+13)) (Y (6*iL+11)+Y (6*iN+13)) := by
  have h : Path (ring4 2 2 3 1) (ring4 2 1 3 2) [] all8 (X (6*iL+11)+X (6*iN+13)) (Y (6*iL+11)+Y (6*iN+13)) ∅ := by
    apply adjust (((((altLNp0 (6*iL)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 1 2 3)) altLNp1 iL)).plus (altLNp2 (6*iN))).plus (Path.repeatD (l:=fun n => (ring4 (n+9) 2 2 1)) altLNp3 iN)).plus altLNp4)
    all_goals
      simp only [show 3*(6*iL+11)-10 = 18*iL+23 by omega,show 2*(6*iL+11)-6 = 12*iL+16 by omega,show 3*(6*iN+13)-10 = 18*iN+29 by omega,show 2*(6*iN+13)-6 = 12*iN+20 by omega,X,Y,D,Pents,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close4 2 2 3 1⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altOp0 (n : ℕ) : Path (ring6 2 2 2 2 2 2) (ring4 (n+10) 2 2 2) [] all8 (({n+14} + D 8)) (Pents 6) ∅ := by
  have hp : Path (ring6 2 2 2 2 2 2) (ring4 (n+10) 2 2 2) [] all8 ([n+14,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[n+14,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=[]) (b:=all8) (l:=(ring6 2 2 2 2 2 2)) (m:=(ring4 (n+10) 2 2 2).rotate 2) (I:=[n+14,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5]) (false,32) n (ring6 2 2 2 2 2 2) [5569, 5126, 103, 5126, 97, 99, 0, 101, 5120, 97, 5120, 99, 5124, 97, 0, 99]
      (replacement [32, 44, 47, 42] [132, 141, 142, 127]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact adjust hp (mid (a:=0) (b:=8) (x:=n+14)).symm rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altOp1 (n : ℕ) : Path (ring4 (n+16) 2 2 2) (ring4 (n+10) 2 2 2) all8 all8 (D 18) (Pents 12) ∅ := by
  have hp : Path (ring4 (n+16) 2 2 2) (ring4 (n+10) 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 2
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+16) 2 2 2)) (m:=(ring4 (n+10) 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 16 2 2 2) [5216, 5122, 97, 5120, 99, 97, 5124, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99]
      (replacement [0, 59, 61, 56] [177, 183, 184, 169]) rfl (by decide) (by decide) rfl rfl (by decide) (fresh_ok (by decide)) rfl rfl
  exact hp
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5500 in
theorem altOp2 : Path (ring4 10 2 2 2) (ring6 2 2 2 2 2 2) all8 all8 (D 24) (Pents 16) ∅ := by
  have hp : Path (ring4 10 2 2 2) (ring6 2 2 2 2 2 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    apply Path.rotated (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) 0
    have h := @frozen_sound (ring4 10 2 2 2) ((ring6 2 2 2 2 2 2).rotate 0) all8 all8 [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [70, 68, 69, 64, 0, 66] [211, 207, 208, 193, 198, 210]) [5216, 5122, 101, 97, 5120, 101, 5124, 97, 99, 5218, 103, 5126, 97, 5122, 99, 99, 5126, 5124, 97, 0, 101, 97, 5124, 97, 5120, 101, 99, 5124, 1, 99, 5216, 101, 5122, 101, 5122, 97, 5120, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact hp
set_option maxHeartbeats 1600000 in
theorem sealO (iO : ℕ) : Sealed (X (6*iO+14)) (Y (6*iO+14)) := by
  have h : Path (ring6 2 2 2 2 2 2) (ring6 2 2 2 2 2 2) [] all8 (X (6*iO+14)) (Y (6*iO+14)) ∅ := by
    apply adjust (((altOp0 (6*iO)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 2 2 2)) altOp1 iO)).plus altOp2)
    all_goals
      simp only [show 3*(6*iO+14)-10 = 18*iO+32 by omega,show 2*(6*iO+14)-6 = 12*iO+22 by omega,X,Y,D,Pents,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
      apply Multiset.ext.mpr
      intro u
      simp only [Multiset.count_add]
      omega
  exact ⟨_,_,h.harden (by decide),close6 2 2 2 2 2 2⟩
theorem sealHE : Sealed (X 7+X 4) (Y 7+Y 4) :=
  cap (two (d:=11) (f:=8) (e:=2) (g:=2) way30H way20E (by omega) (by omega))
theorem sealNE (iN : ℕ) : Sealed (X (6*iN+13)+X 4) (Y (6*iN+13)+Y 4) :=
  cap (two (d:=(18*iN+29)) (f:=(12*iN+20)) (e:=2) (g:=2) (way53N iN) way20E (by omega) (by omega))
theorem sealFI : Sealed (X 5+X 8) (Y 5+Y 8) :=
  cap (two (d:=5) (f:=4) (e:=14) (g:=10) way23F (weaken way35I all8) (by omega) (by omega))
theorem sealFO (iO : ℕ) : Sealed (X 5+X (6*iO+14)) (Y 5+Y (6*iO+14)) :=
  cap (two (d:=5) (f:=4) (e:=(18*iO+32)) (g:=(12*iO+22)) way23F (weaken (way58O iO) all8) (by omega) (by omega))
theorem sealKH (iK : ℕ) : Sealed (X (6*iK+10)+X 7) (Y (6*iK+10)+Y 7) :=
  cap (two (d:=(18*iK+20)) (f:=(12*iK+14)) (e:=11) (g:=8) (way42K iK) (weaken way30H all8) (by omega) (by omega))
theorem sealKN (iK iN : ℕ) : Sealed (X (6*iK+10)+X (6*iN+13)) (Y (6*iK+10)+Y (6*iN+13)) :=
  cap (two (d:=(18*iK+20)) (f:=(12*iK+14)) (e:=(18*iN+29)) (g:=(12*iN+20)) (way42K iK) (weaken (way53N iN) all8) (by omega) (by omega))
theorem sealLI (iL : ℕ) : Sealed (X (6*iL+11)+X 8) (Y (6*iL+11)+Y 8) :=
  cap (two (d:=(18*iL+23)) (f:=(12*iL+16)) (e:=14) (g:=10) (way46L iL) (weaken way35I all8) (by omega) (by omega))
theorem sealLO (iL iO : ℕ) : Sealed (X (6*iL+11)+X (6*iO+14)) (Y (6*iL+11)+Y (6*iO+14)) :=
  cap (two (d:=(18*iL+23)) (f:=(12*iL+16)) (e:=(18*iO+32)) (g:=(12*iO+22)) (way46L iL) (weaken (way58O iO) all8) (by omega) (by omega))
def First (x : ℕ) : Prop :=
  x=4 ∨ x=5 ∨ (∃ i : ℕ, x=(6*i+10)) ∨ (∃ i : ℕ, x=(6*i+11))
def Second (x : ℕ) : Prop :=
  x=7 ∨ x=8 ∨ (∃ i : ℕ, x=(6*i+13)) ∨ (∃ i : ℕ, x=(6*i+14))
def Third (x : ℕ) : Prop :=
  x=9 ∨ (∃ i : ℕ, x=(6*i+15))
def Single (x : ℕ) : Prop :=
  x=6 ∨ (∃ i : ℕ, x=(6*i+12))
def Lite (x : ℕ) := First x ∨ Second x ∨ Third x
def Ordinary (x : ℕ) := Lite x ∨ Single x
theorem classify (hx : 4 ≤ x) : Ordinary x := by
  let i := (x-10)/6
  have u : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=6*i+10 ∨ x=6*i+11 ∨
      x=6*i+12 ∨ x=6*i+13 ∨ x=6*i+14 ∨ x=6*i+15 := by unfold i; omega
  unfold Ordinary Lite First Second Third Single
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|e|e|e|e|e|e
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · rw [e]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))
  · rw [e]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))))
  · rw [e]; exact Or.inr (Or.inr ⟨i,rfl⟩)
  · rw [e]; exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))))
  · rw [e]; exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))))
  · rw [e]; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))
theorem cont (h : Ordinary x) : Mix (X x) (Y x) := by
  rcases h with ((rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩))|(rfl|⟨i,rfl⟩)
  · exact mixE
  · exact mixF
  · exact mixK i
  · exact mixL i
  · exact mixH
  · exact mixI
  · exact mixN i
  · exact mixO i
  · exact mixJ
  · exact mixP i
  · exact mixG
  · exact mixM i
theorem loner (h : Single x) : Both (X x) (Y x) := by
  rcases h with rfl|⟨i,rfl⟩
  · exact bothG
  · exact bothM i
theorem finishLite (h : Lite x) : x=4 ∨ Sealed (X x) (Y x) := by
  rcases h with (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (sealF)
  · exact Or.inr (sealK i)
  · exact Or.inr (sealL i)
  · exact Or.inr (sealH)
  · exact Or.inr (sealI)
  · exact Or.inr (sealN i)
  · exact Or.inr (sealO i)
  · exact Or.inr (sealJ)
  · exact Or.inr (sealP i)
theorem ff (h : First x) (k : First y) :
    Both (X x+X y) (Y x+Y y) := by
  rcases h with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases k with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact bothEE
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothFE
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothKE j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothLE j
  · exact bothFE
  · exact bothFF
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothKF j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothLF j
  · exact bothKE i
  · exact bothKF i
  · exact bothKK i j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothLK j i
  · exact bothLE i
  · exact bothLF i
  · exact bothLK i j
  · exact bothLL i j
theorem ss (h : Second x) (k : Second y) :
    Both (X x+X y) (Y x+Y y) := by
  rcases h with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases k with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact bothHH
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothIH
  · exact bothHN j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothOH j
  · exact bothIH
  · exact bothII
  · exact bothIN j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothOI j
  · exact bothNH i
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothIN i
  · exact bothNN i j
  · rw [add_comm (X _), add_comm (Y _)]
    exact bothON j i
  · exact bothOH i
  · exact bothOI i
  · exact bothON i j
  · exact bothOO i j
theorem lt (h : Lite x) (k : Third y) :
    Both (X x+X y) (Y x+Y y) := by
  rcases h with (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩) <;> rcases k with rfl|⟨j,rfl⟩
  · exact bothEJ
  · exact bothEP j
  · exact bothFJ
  · exact bothFP j
  · exact bothKJ i
  · exact bothKP i j
  · exact bothLJ i
  · exact bothLP i j
  · exact bothHJ
  · exact bothHP j
  · exact bothIJ
  · exact bothIP j
  · exact bothNJ i
  · exact bothNP i j
  · exact bothOJ i
  · exact bothOP i j
  · exact bothJJ
  · exact bothJP j
  · exact bothPJ i
  · exact bothPP i j
theorem cross (h : First x) (k : Second y) :
    Sealed (X x+X y) (Y x+Y y) := by
  rcases h with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases k with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [add_comm (X _), add_comm (Y _)]
    exact sealHE
  · exact sealEI
  · rw [add_comm (X _), add_comm (Y _)]
    exact sealNE j
  · exact sealEO j
  · exact sealFH
  · exact sealFI
  · exact sealFN j
  · exact sealFO j
  · exact sealKH i
  · rw [add_comm (X _), add_comm (Y _)]
    exact sealIK i
  · exact sealKN i j
  · exact sealKO i j
  · rw [add_comm (X _), add_comm (Y _)]
    exact sealHL i
  · exact sealLI i
  · exact sealLN i j
  · exact sealLO i j
inductive Packed : Bag → Bag → Prop
  | empty : Packed 0 0
  | one {x : ℕ} (h : Lite x) : Packed (X x) (Y x)
  | two {x y : ℕ} (h : First x) (k : Second y) : Packed (X x+X y) (Y x+Y y)
  | full {I J : Bag} (h : Both I J) : Packed I J

theorem Packed.more (h : Packed I J) (a : Ordinary x) : Packed (I+X x) (J+Y x) := by
  have k := cont a
  cases h with
  | full b => exact .full (b.add k)
  | empty =>
    rw [zero_add,zero_add]
    exact a.elim Packed.one (fun q => .full (loner q))
  | @one y b =>
    rcases a with c|c
    · rcases c with p|p|p
      · rcases b with q|q|q
        · exact .full (ff q p)
        · rw [add_comm (X y),add_comm (Y y)]
          exact .two p q
        · rw [add_comm (X y),add_comm (Y y)]
          exact .full (lt (Or.inl p) q)
      · rcases b with q|q|q
        · exact .two q p
        · exact .full (ss q p)
        · rw [add_comm (X y),add_comm (Y y)]
          exact .full (lt (Or.inr (Or.inl p)) q)
      · exact .full (lt b p)
    · rw [add_comm (X y),add_comm (Y y)]
      exact .full ((loner c).add (cont (Or.inl b)))
  | @two y z p q =>
    have u := cont (Or.inl (Or.inl p))
    have v := cont (Or.inl (Or.inr (Or.inl q)))
    rcases a with (a|a|a)|a
    · rw [add_right_comm (X y),add_right_comm (Y y)]
      exact .full ((ff p a).add v)
    · rw [add_assoc,add_assoc,add_comm (X y),add_comm (Y y)]
      exact .full ((ss q a).add u)
    · rw [add_right_comm (X y),add_right_comm (Y y)]
      exact .full ((lt (Or.inl p) a).add v)
    · rw [add_comm _ (X x),add_comm _ (Y x),← add_assoc,← add_assoc]
      exact .full (((loner a).add u).add v)

theorem Packed.finish (h : Packed I J) (big : ∃ x ∈ I, 6 ≤ x) : Sealed I J := by
  cases h with
  | empty => simp at big
  | one h =>
    rcases finishLite h with rfl|t
    · simp [X,D,Multiset.replicate_succ] at big
    exact t
  | two p q => exact cross p q
  | full p => exact cap p.2

theorem arrange (L : Bag) (h : ∀ i ∈ L, 3 ≤ i) :
    ∃ (d e f : ℕ) (U : Bag), L+D e = U+D d ∧
      3*L.sum+d = 10*L.card+e ∧ L.sum+3*e = 5*f+3*d ∧ Packed U (Pents f) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,rfl,by simp,by simp,Packed.empty⟩
  | cons i L ih =>
    obtain ⟨d,e,f,U,eq,s,t,a⟩ := ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
    have hi := h i (Multiset.mem_cons_self _ _)
    simp only [← Multiset.singleton_add,Multiset.sum_add,Multiset.card_add,Multiset.sum_singleton,Multiset.card_singleton]
    by_cases q : i=3
    · subst i
      refine ⟨d+1,e,f,U,?_,by omega,by omega,a⟩
      rw [add_assoc,eq,add_left_comm]
      unfold D
      rw [Multiset.replicate_succ,Multiset.singleton_add]
    have g := classify (x:=i) (by omega)
    refine ⟨d,e+(3*i-10),f+(2*i-6),U+X i,?_,by omega,by omega,?_⟩
    · unfold D X
      rw [Multiset.replicate_add,← add_assoc,add_assoc ({i} : Bag) L,eq]
      unfold D
      ac_rfl
    · unfold Pents
      rw [Multiset.replicate_add]
      exact a.more g

theorem complete {x : ℕ} (h : ∀ i ∈ x ::ₘ I, 3 ≤ i)
    (big : ∃ i ∈ x ::ₘ I, 6 ≤ i)
    (s : (x ::ₘ I).sum=2*((x ::ₘ I).card+(5 ::ₘ J).card))
    (r : (x ::ₘ I).sum=(5 ::ₘ J).sum)
    (j : ∀ i ∈ J, i=5) : P x 5 I J := by
  have t : ∀ i ∈ 5 ::ₘ J, i=5 := fun i hi => (Multiset.mem_cons.mp hi).elim id (j i)
  have q := Multiset.eq_replicate_of_mem t
  have u : (5 ::ₘ J).sum = (5 ::ₘ J).card*5 := by
    exact (congrArg Multiset.sum q).trans (by simp [Multiset.sum_replicate]; omega)
  obtain ⟨d,e,f,U,eq,m,n,a⟩ := arrange _ h
  have de : d=e := by omega
  have ff : (5 ::ₘ J).card=f := by omega
  rw [de] at eq
  have ue := add_right_cancel eq
  rw [← ue,← ff] at a
  change Packed (x ::ₘ I) (Multiset.replicate (5 ::ₘ J).card 5) at a
  rw [← q] at a
  obtain ⟨l,r,v,w⟩ := a.finish big
  exact v.uniform w (by have := h x (Multiset.mem_cons_self _ _); omega) j
end Pent
end Tape
end Flux

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro x I J h g s t j
  exact Flux.Tape.Pent.complete h g s t j
