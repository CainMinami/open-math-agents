import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1

/-!
# Marked quadrangles and pentagons with vertex degrees two through five

This proof uses the bounded inventory method of gp4, the strip reader by
gp10, the rectangle formulation of xa1 (#400782), and the flag method
of r3 (#397520) following Cameron and Lyons. Here there are 17 strips
for induction on the inventory, 45 ordinary seed cases and two direct
rectangle constructions.
-/

namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H1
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
structure Act where
  src : List Slot
  dst : List Slot
  add : List New
  emit : List Ticket
  legal : Sound src dst add emit

structure Result where
  dst : List Slot
  add : List New
  emit : List Ticket
  deriving DecidableEq

def play : List Slot → List (ℕ × Act) → Option Result
  | l, [] => some ⟨l,[],[]⟩
  | l, (i,q) :: qs =>
    let h := l.rotate i
    if h.take q.src.length = q.src then
      (play (q.dst ++ h.drop q.src.length) qs).map fun k =>
        ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit⟩
    else none

theorem play_sound {l : List Slot} {p : List (ℕ × Act)} {a : Result} (h : play l p = some a) :
    Sound l a.dst a.add a.emit := by
  induction p generalizing l a with
  | nil =>
    simp only [play,Option.some.injEq] at h
    subst a
    exact Sound.nil _
  | cons op tail ih =>
    rcases op with ⟨i,q⟩
    rw [play] at h
    split at h
    · rename_i he
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      have run : Sound (q.src ++ (l.rotate i).drop q.src.length)
          (q.dst ++ (l.rotate i).drop q.src.length) q.add q.emit := Sound.frame q.legal _
      have e := List.take_append_drop q.src.length (l.rotate i)
      rw [he] at e
      rw [e] at run
      exact Sound.append (Sound.perm run (List.rotate_perm ..) (.refl _)) (ih hb)
    · contradiction
def Act.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩], [(x,i,s),(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 n3 (e3.1,σ e3.2)⟩
def Act.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 (e2.1,σ e2.2)⟩
def Act.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩],
      [], [(x,i,s)],
   fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2)⟩
def Act.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ) : Act :=
  ⟨[⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩],
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(x,i,t)],
   fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) n0 n1⟩
def Act.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩],
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩], [(y,i,t),(y,j,u),(x,j,w)],
   fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2) n2 n3⟩
def Act.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 n3 (e3.1,σ e3.2)⟩
def Act.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [], [(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 (e2.1,σ e2.2)⟩
def Act.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩],
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,i,u)],
   fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) n1 n2⟩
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
  | _, l, [] => some ⟨l,[],[]⟩
  | n, l, i :: tail =>
    let h := l.rotate (i%32)
    match decode n i h with
    | none => none
    | some q =>
      if h.take q.src.length = q.src then
        (replay (n+1) (normalize (q.dst ++ h.drop q.src.length)) tail).map fun k =>
          ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit⟩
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
namespace Box
abbrev State := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def seeds : List State := [(1, 0, 2, 0, 0, 0, 2), (1, 0, 4, 0, 0, 2, 2), (1, 1, 1, 1, 0, 1, 2), (1, 2, 0, 2, 0, 2, 2), (1, 2, 1, 2, 0, 3, 2), (1, 2, 3, 0, 0, 0, 4), (1, 2, 4, 0, 0, 1, 4), (1, 3, 0, 3, 0, 4, 2), (1, 3, 1, 1, 0, 0, 4), (1, 4, 0, 2, 0, 1, 4), (1, 4, 1, 2, 0, 2, 4), (1, 5, 0, 3, 0, 3, 4), (1, 6, 0, 2, 0, 0, 6), (1, 6, 1, 2, 0, 1, 6), (1, 7, 0, 3, 0, 2, 6), (1, 8, 1, 2, 0, 0, 8), (1, 9, 0, 3, 0, 1, 8), (1, 11, 0, 3, 0, 0, 10), (2, 0, 0, 2, 0, 1, 2), (2, 0, 1, 2, 0, 2, 2), (2, 0, 5, 0, 0, 1, 4), (2, 1, 0, 3, 0, 3, 2), (2, 1, 1, 3, 0, 4, 2), (2, 1, 2, 1, 0, 0, 4), (2, 2, 0, 2, 0, 0, 4), (2, 2, 0, 4, 0, 5, 2), (2, 2, 1, 2, 0, 1, 4), (2, 3, 0, 3, 0, 2, 4), (2, 4, 1, 2, 0, 0, 6), (2, 5, 0, 3, 0, 1, 6), (2, 7, 0, 3, 0, 0, 8), (3, 0, 0, 4, 0, 4, 2), (3, 0, 1, 2, 0, 0, 4), (3, 0, 1, 4, 0, 5, 2), (3, 0, 2, 2, 0, 1, 4), (3, 1, 0, 3, 0, 1, 4), (3, 1, 0, 5, 0, 6, 2), (3, 2, 2, 2, 0, 0, 6), (3, 3, 0, 3, 0, 0, 6), (4, 1, 1, 3, 0, 0, 6), (4, 2, 0, 4, 0, 1, 6), (5, 0, 0, 4, 0, 0, 6), (5, 0, 1, 4, 0, 1, 6), (5, 2, 1, 4, 0, 0, 8), (6, 1, 0, 5, 0, 0, 8)]
def groups : List State := [(0, 0, 1, 0, 0, 1, 0), (0, 2, 1, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 2), (2, 0, 0, 2, 0, 1, 2), (3, 0, 1, 2, 0, 0, 4), (5, 0, 0, 4, 0, 0, 6), (0, 2, 0, 2, 0, 4, 0), (0, 4, 0, 2, 0, 3, 2), (0, 6, 0, 2, 0, 2, 4), (0, 8, 0, 2, 0, 1, 6), (0, 10, 0, 2, 0, 0, 8), (1, 1, 0, 3, 0, 5, 0), (1, 2, 0, 2, 0, 2, 2), (1, 4, 0, 2, 0, 1, 4), (1, 6, 0, 2, 0, 0, 6), (2, 0, 0, 4, 0, 6, 0), (2, 2, 0, 2, 0, 0, 4)]

def good (c d e f t q g : ℕ) : Prop :=
  1 ≤ c ∧ 1 ≤ g ∧ t=0 ∧
    (c,d,e,f,t,q,g) ≠ (1, 0, 3, 0, 0, 1, 2) ∧ (c,d,e,f,t,q,g) ≠ (1, 1, 0, 1, 0, 0, 2)

def shift (c d e f t q g : ℕ) (s : State) : Prop :=
  let (i,j,l,k,m,u,n) := s
  ((i = 0 ∨ i < c) ∧ (j = 0 ∨ j < d) ∧ (l = 0 ∨ l < e) ∧ (k = 0 ∨ k < f) ∧ (m = 0 ∨ m < t) ∧ (u = 0 ∨ u < q) ∧ (n = 0 ∨ n < g)) ∧
    good (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n)


open Flux Flux.Band Flux.Tape

def left (c d e f _t _q _g : ℕ) : Multiset ℕ :=
  Multiset.replicate c 2 + Multiset.replicate d 3 + Multiset.replicate e 4 + Multiset.replicate f 5
def right (_c _d _e _f t q g : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate q 4 + Multiset.replicate g 5
def Full (X Y : Multiset ℕ) :=
  ∀ x ∈ X, ∀ y ∈ Y, ∃ Q, Chunk X Y Q ∧ (x,y) ∈ Q
def Sol (cc d e f t q gg : ℕ) := Full (left cc d e f t q gg) (right cc d e f t q gg)

theorem complete1 {cc d e f t q gg : ℕ} {I J : List ℕ} {Q : List (ℕ × ℕ)}
    (h : Chunk (I : Multiset ℕ) (J : Multiset ℕ) {z | z ∈ Q})
    (u : left cc d e f t q gg = (I : Multiset ℕ)) (v : right cc d e f t q gg = (J : Multiset ℕ))
    (c : ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ Q) :
    Sol cc d e f t q gg := by
  unfold Sol
  rw [u,v]
  exact fun x hx y hy => ⟨_,h,c x (Multiset.mem_coe.mp hx) y (Multiset.mem_coe.mp hy)⟩

theorem complete2 {cc d e f t q gg : ℕ} {I J K L : List ℕ} {Q R : List (ℕ × ℕ)}
    (h : Chunk (I : Multiset ℕ) (J : Multiset ℕ) {z | z ∈ Q})
    (g : Chunk (K : Multiset ℕ) (L : Multiset ℕ) {z | z ∈ R})
    (u : left cc d e f t q gg = (I : Multiset ℕ)) (v : right cc d e f t q gg = (J : Multiset ℕ))
    (w : (K : Multiset ℕ) = (I : Multiset ℕ)) (z : (L : Multiset ℕ) = (J : Multiset ℕ))
    (c : ∀ x ∈ I, ∀ y ∈ J, (x,y) ∈ Q ∨ (x,y) ∈ R) :
    Sol cc d e f t q gg := by
  unfold Sol
  rw [u,v]
  rw [w,z] at g
  intro x hx y hy
  rcases c x (Multiset.mem_coe.mp hx) y (Multiset.mem_coe.mp hy) with l|r
  · exact ⟨_,h,l⟩
  · exact ⟨_,g,r⟩

set_option maxHeartbeats 1600000 in
theorem pay0 : ∃ Q, Chunk (left 0 0 1 0 0 1 0) (right 0 0 1 0 0 1 0) Q := by
  rw [show left 0 0 1 0 0 1 0 = (↑([4] : List ℕ)) by decide,
      show right 0 0 1 0 0 1 0 = (↑([4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4]) (J:=[4]) (Q:=[]) [4224, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay1 : ∃ Q, Chunk (left 0 2 1 0 0 0 2) (right 0 2 1 0 0 0 2) Q := by
  rw [show left 0 2 1 0 0 0 2 = (↑([3, 4, 3] : List ℕ)) by decide,
      show right 0 2 1 0 0 0 2 = (↑([5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 4, 3]) (J:=[5, 5]) (Q:=[]) [5216, 2, 129, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay2 : ∃ Q, Chunk (left 1 0 2 0 0 0 2) (right 1 0 2 0 0 0 2) Q := by
  rw [show left 1 0 2 0 0 0 2 = (↑([4, 2, 4] : List ℕ)) by decide,
      show right 1 0 2 0 0 0 2 = (↑([5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 2, 4]) (J:=[5, 5]) (Q:=[]) [5249, 1, 5184, 131, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay3 : ∃ Q, Chunk (left 2 0 0 2 0 1 2) (right 2 0 0 2 0 1 2) Q := by
  rw [show left 2 0 0 2 0 1 2 = (↑([5, 2, 5, 2] : List ℕ)) by decide,
      show right 2 0 0 2 0 1 2 = (↑([5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 2]) (J:=[5, 4, 5]) (Q:=[]) [5281, 1, 4160, 161, 5120, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay4 : ∃ Q, Chunk (left 3 0 1 2 0 0 4) (right 3 0 1 2 0 0 4) Q := by
  rw [show left 3 0 1 2 0 0 4 = (↑([5, 2, 4, 2, 5, 2] : List ℕ)) by decide,
      show right 3 0 1 2 0 0 4 = (↑([5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 4, 2, 5, 2]) (J:=[5, 5, 5, 5]) (Q:=[]) [5281, 1, 5184, 129, 5120, 65, 163, 5120, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay5 : ∃ Q, Chunk (left 5 0 0 4 0 0 6) (right 5 0 0 4 0 0 6) Q := by
  rw [show left 5 0 0 4 0 0 6 = (↑([5, 2, 5, 2, 5, 2, 5, 2, 2] : List ℕ)) by decide,
      show right 5 0 0 4 0 0 6 = (↑([5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 2, 5, 2, 5, 2, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[]) [5281, 1, 5184, 161, 5120, 65, 163, 5120, 5185, 165, 65, 5, 5122, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay6 : ∃ Q, Chunk (left 0 2 0 2 0 4 0) (right 0 2 0 2 0 4 0) Q := by
  rw [show left 0 2 0 2 0 4 0 = (↑([5, 3, 3, 5] : List ℕ)) by decide,
      show right 0 2 0 2 0 4 0 = (↑([4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 3, 3, 5]) (J:=[4, 4, 4, 4]) (Q:=[]) [4257, 1, 4193, 4098, 97, 161, 4096, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay7 : ∃ Q, Chunk (left 0 4 0 2 0 3 2) (right 0 4 0 2 0 3 2) Q := by
  rw [show left 0 4 0 2 0 3 2 = (↑([3, 5, 3, 3, 3, 5] : List ℕ)) by decide,
      show right 0 4 0 2 0 3 2 = (↑([5, 4, 5, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 5]) (J:=[5, 4, 5, 4, 4]) (Q:=[]) [5216, 2, 161, 4096, 5217, 97, 4096, 97, 161, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay8 : ∃ Q, Chunk (left 0 6 0 2 0 2 4) (right 0 6 0 2 0 2 4) Q := by
  rw [show left 0 6 0 2 0 2 4 = (↑([3, 5, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 0 6 0 2 0 2 4 = (↑([5, 5, 4, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 4, 5, 4, 5]) (Q:=[]) [5217, 1, 161, 5120, 4192, 99, 5219, 4100, 101, 3, 161, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay9 : ∃ Q, Chunk (left 0 8 0 2 0 1 6) (right 0 8 0 2 0 1 6) Q := by
  rw [show left 0 8 0 2 0 1 6 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 5] : List ℕ)) by decide,
      show right 0 8 0 2 0 1 6 = (↑([5, 5, 5, 5, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 5]) (J:=[5, 5, 5, 5, 5, 4, 5]) (Q:=[]) [5216, 2, 161, 5120, 5216, 99, 5217, 97, 5120, 101, 97, 4096, 101, 5124, 165, 3, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay10 : ∃ Q, Chunk (left 0 10 0 2 0 0 8) (right 0 10 0 2 0 0 8) Q := by
  rw [show left 0 10 0 2 0 0 8 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 0 10 0 2 0 0 8 = (↑([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[]) [5216, 2, 161, 5120, 5216, 5217, 97, 97, 5124, 101, 97, 5120, 101, 5124, 101, 3, 161, 0, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay11 : ∃ Q, Chunk (left 1 1 0 3 0 5 0) (right 1 1 0 3 0 5 0) Q := by
  rw [show left 1 1 0 3 0 5 0 = (↑([5, 5, 3, 2, 5] : List ℕ)) by decide,
      show right 1 1 0 3 0 5 0 = (↑([4, 4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 3, 2, 5]) (J:=[4, 4, 4, 4, 4]) (Q:=[]) [4256, 2, 4256, 4098, 97, 4163, 4, 161, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay12 : ∃ Q, Chunk (left 1 2 0 2 0 2 2) (right 1 2 0 2 0 2 2) Q := by
  rw [show left 1 2 0 2 0 2 2 = (↑([3, 5, 2, 3, 5] : List ℕ)) by decide,
      show right 1 2 0 2 0 2 2 = (↑([5, 5, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 3, 5]) (J:=[5, 5, 4, 4]) (Q:=[]) [5217, 1, 161, 5120, 4160, 97, 161, 4096, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay13 : ∃ Q, Chunk (left 1 4 0 2 0 1 4) (right 1 4 0 2 0 1 4) Q := by
  rw [show left 1 4 0 2 0 1 4 = (↑([3, 5, 2, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 1 4 0 2 0 1 4 = (↑([5, 5, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 3, 3, 5, 3]) (J:=[5, 5, 5, 4, 5]) (Q:=[]) [5217, 1, 161, 5120, 5184, 99, 97, 4096, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay14 : ∃ Q, Chunk (left 1 6 0 2 0 0 6) (right 1 6 0 2 0 0 6) Q := by
  rw [show left 1 6 0 2 0 0 6 = (↑([3, 5, 3, 3, 2, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 1 6 0 2 0 0 6 = (↑([5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 2, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[]) [5216, 2, 161, 5120, 5217, 97, 5186, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay15 : ∃ Q, Chunk (left 2 0 0 4 0 6 0) (right 2 0 0 4 0 6 0) Q := by
  rw [show left 2 0 0 4 0 6 0 = (↑([5, 5, 2, 5, 2, 5] : List ℕ)) by decide,
      show right 2 0 0 4 0 6 0 = (↑([4, 4, 4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 2, 5, 2, 5]) (J:=[4, 4, 4, 4, 4, 4]) (Q:=[]) [4257, 1, 4256, 4098, 65, 163, 4098, 4098, 65, 163, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay16 : ∃ Q, Chunk (left 2 2 0 2 0 0 4) (right 2 2 0 2 0 0 4) Q := by
  rw [show left 2 2 0 2 0 0 4 = (↑([3, 5, 2, 2, 5, 3] : List ℕ)) by decide,
      show right 2 2 0 2 0 0 4 = (↑([5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 2, 5, 3]) (J:=[5, 5, 5, 5]) (Q:=[]) [5217, 1, 161, 5120, 5184, 67, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 3200000 in
theorem seed0 : Sol 1 0 2 0 0 0 2 :=
  complete1
    (check_sound (I:=[4, 2, 4]) (J:=[5, 5]) (Q:=[(2, 5), (4, 5)]) [5249, 1, 5184, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed1 : Sol 1 0 4 0 0 2 2 :=
  complete2
    (check_sound (I:=[4, 2, 4, 4, 4]) (J:=[5, 5, 4, 4]) (Q:=[(2, 5), (4, 4), (4, 5)]) [5249, 1, 5184, 129, 0, 4224, 2, 4225, 1] (by decide))
    (check_sound (I:=[4, 4, 4, 2, 4]) (J:=[5, 4, 5, 4]) (Q:=[(2, 4)]) [5249, 1, 4224, 131, 5122, 4162, 1, 129, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed2 : Sol 1 1 1 1 0 1 2 :=
  complete1
    (check_sound (I:=[5, 3, 2, 4]) (J:=[5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5281, 1, 5217, 4163, 4, 131, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed3 : Sol 1 2 0 2 0 2 2 :=
  complete1
    (check_sound (I:=[3, 5, 2, 3, 5]) (J:=[5, 5, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 5120, 4160, 97, 161, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed4 : Sol 1 2 1 2 0 3 2 :=
  complete1
    (check_sound (I:=[3, 4, 5, 2, 3, 5]) (J:=[5, 4, 5, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 129, 4096, 161, 5120, 4160, 99, 161, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed5 : Sol 1 2 3 0 0 0 4 :=
  complete1
    (check_sound (I:=[3, 4, 3, 4, 2, 4]) (J:=[5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5)]) [5217, 1, 129, 5120, 97, 5248, 2, 5185, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed6 : Sol 1 2 4 0 0 1 4 :=
  complete1
    (check_sound (I:=[3, 4, 4, 4, 2, 3, 4]) (J:=[5, 5, 4, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5)]) [5217, 1, 129, 5120, 129, 4224, 5122, 65, 99, 5120, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed7 : Sol 1 3 0 3 0 4 2 :=
  complete1
    (check_sound (I:=[5, 2, 5, 3, 3, 5, 3]) (J:=[4, 5, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [4256, 2, 5185, 2, 161, 4096, 4193, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed8 : Sol 1 3 1 1 0 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 2, 3, 3, 4]) (J:=[5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5216, 2, 161, 5120, 5184, 99, 97, 5120, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed9 : Sol 1 4 0 2 0 1 4 :=
  complete1
    (check_sound (I:=[5, 3, 2, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5281, 1, 4192, 5185, 101, 5124, 99, 0, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed10 : Sol 1 4 1 2 0 2 4 :=
  complete1
    (check_sound (I:=[4, 3, 5, 3, 3, 3, 2, 5]) (J:=[4, 5, 5, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [4224, 2, 5217, 1, 161, 5120, 5216, 99, 5219, 4100, 69, 163, 0, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed11 : Sol 1 5 0 3 0 3 4 :=
  complete1
    (check_sound (I:=[5, 2, 5, 3, 3, 3, 3, 5, 3]) (J:=[4, 5, 4, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [4256, 2, 5185, 2, 161, 4096, 5217, 97, 5120, 99, 97, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed12 : Sol 1 6 0 2 0 0 6 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 2, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5216, 2, 161, 5120, 5217, 97, 5186, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed13 : Sol 1 6 1 2 0 1 6 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 4, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5217, 1, 161, 5120, 5217, 97, 5218, 101, 5124, 97, 131, 5124, 165, 4163, 6, 1, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed14 : Sol 1 7 0 3 0 2 6 :=
  complete1
    (check_sound (I:=[5, 2, 5, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[4, 5, 5, 5, 4, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [4256, 2, 5185, 2, 161, 5120, 5216, 99, 4193, 97, 5120, 101, 5124, 161, 97, 0, 2, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed15 : Sol 1 8 1 2 0 0 8 :=
  complete1
    (check_sound (I:=[4, 5, 3, 3, 3, 3, 2, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5248, 2, 5281, 97, 5120, 99, 5219, 5124, 99, 67, 101, 5120, 101, 97, 5120, 1, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed16 : Sol 1 9 0 3 0 1 8 :=
  complete1
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 5120, 5217, 5219, 97, 97, 5120, 101, 97, 5122, 101, 5124, 97, 161, 0, 4098, 163, 5122, 67, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed17 : Sol 1 11 0 3 0 0 10 :=
  complete1
    (check_sound (I:=[3, 5, 2, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5216, 2, 161, 5120, 5185, 99, 161, 5120, 97, 5120, 99, 5218, 101, 5122, 101, 97, 5120, 101, 5219, 5, 1, 161, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed18 : Sol 2 0 0 2 0 1 2 :=
  complete1
    (check_sound (I:=[5, 2, 5, 2]) (J:=[5, 4, 5]) (Q:=[(2, 4), (2, 5), (5, 4), (5, 5)]) [5281, 1, 4160, 161, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed19 : Sol 2 0 1 2 0 2 2 :=
  complete1
    (check_sound (I:=[4, 5, 2, 5, 2]) (J:=[4, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [4224, 2, 5281, 1, 4160, 161, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed20 : Sol 2 0 5 0 0 1 4 :=
  complete1
    (check_sound (I:=[4, 4, 4, 4, 2, 2, 4]) (J:=[5, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5)]) [5249, 1, 5248, 131, 5122, 4226, 69, 69, 5, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed21 : Sol 2 1 0 3 0 3 2 :=
  complete1
    (check_sound (I:=[5, 2, 5, 2, 5, 3]) (J:=[4, 5, 5, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [4256, 2, 5185, 2, 161, 5120, 4160, 161, 97, 4096, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed22 : Sol 2 1 1 3 0 4 2 :=
  complete1
    (check_sound (I:=[5, 2, 3, 5, 5, 2, 4]) (J:=[5, 4, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5280, 2, 4161, 99, 4098, 163, 1, 4096, 161, 4096, 5184, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed23 : Sol 2 1 2 1 0 0 4 :=
  complete1
    (check_sound (I:=[3, 4, 5, 2, 2, 4]) (J:=[5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5216, 2, 129, 5120, 161, 5184, 1, 5185, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed24 : Sol 2 2 0 2 0 0 4 :=
  complete1
    (check_sound (I:=[3, 5, 2, 2, 5, 3]) (J:=[5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5217, 1, 161, 5120, 5184, 67, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed25 : Sol 2 2 0 4 0 5 2 :=
  complete1
    (check_sound (I:=[3, 5, 3, 2, 5, 5, 2, 5]) (J:=[5, 5, 4, 4, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5217, 1, 161, 5120, 4192, 4162, 161, 0, 4259, 3, 4098, 67, 163, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed26 : Sol 2 2 1 2 0 1 4 :=
  complete1
    (check_sound (I:=[3, 5, 3, 2, 4, 5, 2]) (J:=[5, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 5217, 65, 131, 4096, 161, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed27 : Sol 2 3 0 3 0 2 4 :=
  complete1
    (check_sound (I:=[5, 2, 5, 2, 3, 3, 5, 3]) (J:=[4, 5, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [4256, 2, 5185, 2, 161, 5120, 5184, 97, 97, 4098, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed28 : Sol 2 4 1 2 0 0 6 :=
  complete1
    (check_sound (I:=[4, 5, 3, 3, 2, 3, 5, 3, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5249, 1, 5280, 99, 5122, 97, 5186, 97, 5120, 161, 5120, 97, 65, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed29 : Sol 2 5 0 3 0 1 6 :=
  complete1
    (check_sound (I:=[5, 2, 5, 3, 3, 3, 2, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5281, 1, 4160, 161, 5120, 97, 5120, 99, 5219, 65, 101, 5122, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed30 : Sol 2 7 0 3 0 0 8 :=
  complete1
    (check_sound (I:=[3, 5, 2, 3, 3, 5, 3, 3, 3, 2, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5216, 2, 161, 5120, 5185, 99, 97, 5282, 4, 2, 5216, 5122, 97, 97, 5185, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed31 : Sol 3 0 0 4 0 4 2 :=
  complete1
    (check_sound (I:=[5, 2, 5, 2, 5, 5, 2]) (J:=[4, 5, 4, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (5, 4), (5, 5)]) [4257, 1, 5184, 1, 161, 4096, 4160, 163, 1, 5120, 161, 4160, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed32 : Sol 3 0 1 2 0 0 4 :=
  complete1
    (check_sound (I:=[5, 2, 4, 2, 5, 2]) (J:=[5, 5, 5, 5]) (Q:=[(2, 5), (4, 5), (5, 5)]) [5281, 1, 5184, 129, 5120, 65, 163, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed33 : Sol 3 0 1 4 0 5 2 :=
  complete1
    (check_sound (I:=[4, 5, 5, 2, 2, 5, 5, 2]) (J:=[5, 4, 4, 4, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5248, 2, 4257, 161, 4096, 4161, 69, 4, 4096, 163, 1, 5120, 161, 4160, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed34 : Sol 3 0 2 2 0 1 4 :=
  complete1
    (check_sound (I:=[4, 2, 5, 5, 2, 2, 4]) (J:=[5, 4, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5249, 1, 4161, 163, 1, 5120, 161, 5184, 1, 5185, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed35 : Sol 3 1 0 3 0 1 4 :=
  complete1
    (check_sound (I:=[5, 5, 2, 2, 3, 5, 2]) (J:=[5, 5, 4, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5281, 1, 5281, 4160, 65, 101, 5124, 1, 163, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed36 : Sol 3 1 0 5 0 6 2 :=
  complete1
    (check_sound (I:=[5, 2, 3, 5, 5, 2, 5, 5, 2]) (J:=[5, 4, 4, 4, 4, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5281, 1, 4161, 99, 4098, 163, 1, 4096, 161, 4096, 4161, 163, 1, 5120, 161, 4160, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed37 : Sol 3 2 2 2 0 0 6 :=
  complete1
    (check_sound (I:=[3, 4, 3, 5, 2, 4, 2, 5, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5217, 1, 129, 5120, 97, 5281, 5184, 3, 129, 5120, 65, 163, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed38 : Sol 3 3 0 3 0 0 6 :=
  complete1
    (check_sound (I:=[3, 5, 2, 3, 5, 3, 5, 2, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5217, 1, 161, 5120, 5184, 99, 161, 5120, 97, 5120, 5282, 67, 4, 65, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed39 : Sol 4 1 1 3 0 0 6 :=
  complete1
    (check_sound (I:=[4, 5, 5, 2, 2, 5, 3, 2, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5248, 2, 5281, 161, 5120, 5187, 69, 4, 5280, 5122, 97, 65, 69, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed40 : Sol 4 2 0 4 0 1 6 :=
  complete1
    (check_sound (I:=[3, 5, 3, 5, 5, 2, 2, 2, 5, 2]) (J:=[5, 5, 4, 5, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 4192, 163, 5283, 5124, 69, 4, 5184, 1, 65, 163, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed41 : Sol 5 0 0 4 0 0 6 :=
  complete1
    (check_sound (I:=[5, 2, 5, 2, 5, 2, 5, 2, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (5, 5)]) [5281, 1, 5184, 161, 5120, 65, 163, 5120, 5185, 165, 65, 5, 5122, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed42 : Sol 5 0 1 4 0 1 6 :=
  complete1
    (check_sound (I:=[5, 5, 5, 2, 5, 2, 2, 4, 2, 2]) (J:=[5, 5, 5, 5, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5)]) [5280, 2, 5281, 5280, 5187, 167, 65, 7, 5124, 5184, 4102, 133, 67, 65, 7, 3, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed43 : Sol 5 2 1 4 0 0 8 :=
  complete1
    (check_sound (I:=[3, 4, 3, 5, 2, 5, 2, 5, 2, 2, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 5), (5, 5)]) [5216, 2, 129, 5120, 97, 5281, 1, 5185, 163, 5122, 67, 163, 5122, 5184, 69, 4, 161, 5122, 67, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed44 : Sol 6 1 0 5 0 0 8 :=
  complete1
    (check_sound (I:=[3, 5, 2, 5, 5, 5, 2, 2, 2, 2, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (5, 5)]) [5217, 1, 161, 5120, 5185, 163, 161, 5120, 5283, 5124, 5187, 71, 71, 6, 0, 67, 163, 5186, 4, 1] (by decide))
    (by decide) (by decide) (by decide)

def payOK (z : State) : Prop := ∃ Q, Chunk (left z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) (right z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) Q
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem payAll : ∀ z ∈ groups, payOK z := by
  simp only [groups,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
  exact ⟨pay0,pay1,pay2,pay3,pay4,pay5,pay6,pay7,pay8,pay9,pay10,pay11,pay12,pay13,pay14,pay15,pay16⟩

def seedOK (z : State) : Prop := Sol z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem seedAll : ∀ z ∈ seeds, seedOK z := by
  simp only [seeds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
  exact ⟨seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18,seed19,seed20,seed21,seed22,seed23,seed24,seed25,seed26,seed27,seed28,seed29,seed30,seed31,seed32,seed33,seed34,seed35,seed36,seed37,seed38,seed39,seed40,seed41,seed42,seed43,seed44⟩

def fits (c d e f t q g : ℕ) (s : State) : Prop :=
  let (i,j,l,k,m,u,n) := s
  ((i = 0 ∨ i < c) ∧ (j = 0 ∨ j < d) ∧ (l = 0 ∨ l < e) ∧ (k = 0 ∨ k < f) ∧ (m = 0 ∨ m < t) ∧ (u = 0 ∨ u < q) ∧ (n = 0 ∨ n < g))
theorem rewriteAll {c d e f t q g i j l k m u n : ℕ} (c0 : c = i) (d0 : d = j) (e0 : e = l) (f0 : f = k) (t0 : t = m) (q0 : q = u) (g0 : g = n) :
    (c,d,e,f,t,q,g) = (i,j,l,k,m,u,n) := by subst_vars; rfl
theorem boundrow6d {c d e t q g bc be bt bq bg : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (c0 : c ≤ bc) (e0 : e ≤ be) (t0 : t ≤ bt) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 6*bc+4*w+2*be+bt < 2*bq+5*bg+4) : w ≤ d := by omega
theorem boundrow3d {c d e f q g bc be bf bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*w+2*be+bf < 2*bq+4*bg+3) : w ≤ d := by omega
theorem boundrow3e {c d e f q g bc bd bf bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*bd+2*w+bf < 2*bq+4*bg+2) : w ≤ e := by omega
theorem boundrow3q {c d e f q g bc bd be bf bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*bd+2*be+bf < 2*w+4*bg+2) : q ≤ w := by omega
theorem boundrow3g {c d e f q g bc bd be bf bq : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (w : ℕ) (lt : 4*bc+3*bd+2*be+bf < 2*bq+4*w+4) : g ≤ w := by omega
theorem boundrow5c {c d e f t q bd be bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (d0 : d ≤ bd) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*w+bd+4*bt+2*bq < 2*be+5*bf+4) : w ≤ c := by omega
theorem boundrow5d {c d e f t q bc be bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+w+4*bt+2*bq < 2*be+5*bf+1) : w ≤ d := by omega
theorem boundrow5e {c d e f t q bc bd bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+bd+4*bt+2*bq < 2*w+5*bf+2) : e ≤ w := by omega
theorem boundrow5f {c d e f t q bc bd be bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+bd+4*bt+2*bq < 2*be+5*w+5) : f ≤ w := by omega
theorem boundrow1c {c d e f t q g bd be bf bt bq bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*w+2*bd+2*be+2*bf < bt+2*bq+3*bg+2) : w ≤ c := by omega
theorem boundrow1d {c d e f t q g bc be bf bt bq bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+2*w+2*be+2*bf < bt+2*bq+3*bg+2) : w ≤ d := by omega
theorem boundrow1q {c d e f t q g bc bd be bf bt bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+2*bd+2*be+2*bf < bt+2*w+3*bg+2) : q ≤ w := by omega
theorem boundrow1g {c d e f t q g bc bd be bf bt bq : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*bc+2*bd+2*be+2*bf < bt+2*bq+3*w+3) : g ≤ w := by omega
theorem boundrow2X {c d f t g bc bd bf bt bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : bg ≤ g) (lt : 2*bc+bd+bt < bf+bg) : False := by omega
theorem boundrow2c {c d f t g bd bf bt bg : ℕ} (r : f+g = 2*c+d+t)
    (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*w+bd+bt < bf+bg+2) : w ≤ c := by omega
theorem boundrow2d {c d f t g bc bf bt bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+w+bt < bf+bg+1) : w ≤ d := by omega
theorem boundrow2f {c d f t g bc bd bt bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+bd+bt < w+bg+1) : f ≤ w := by omega
theorem boundrow2g {c d f t g bc bd bf bt : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (w : ℕ) (lt : 2*bc+bd+bt < bf+w+1) : g ≤ w := by omega
theorem boundrow4c {c e f t q g be bf bt bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*w+3*bt+2*bq+bg < 2*be+4*bf+2) : w ≤ c := by omega
theorem boundrow4e {c e f t q g bc bf bt bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*bq+bg < 2*w+4*bf+2) : e ≤ w := by omega
theorem boundrow4f {c e f t q g bc be bt bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*bq+bg < 2*be+4*w+4) : f ≤ w := by omega
theorem boundrow4q {c e f t q g bc be bf bt bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*w+bg < 2*be+4*bf+2) : w ≤ q := by omega
theorem boundrow4g {c e f t q g bc be bf bt bq : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bc+3*bt+2*bq+w < 2*be+4*bf+1) : w ≤ g := by omega
theorem boundrow7X {d e f t q g bd be bf bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (lt : bd+2*be+3*bf < 2*bt+2*bq+2*bg) : False := by omega
theorem boundrow7d {d e f t q g be bf bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : w+2*be+3*bf < 2*bt+2*bq+2*bg+1) : w ≤ d := by omega
theorem boundrow7e {d e f t q g bd bf bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*w+3*bf < 2*bt+2*bq+2*bg+2) : w ≤ e := by omega
theorem boundrow7f {d e f t q g bd be bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*be+3*w < 2*bt+2*bq+2*bg+3) : w ≤ f := by omega
theorem boundrow7q {d e f t q g bd be bf bt bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*be+3*bf < 2*bt+2*w+2*bg+2) : q ≤ w := by omega
theorem boundrow7g {d e f t q g bd be bf bt bq : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : bd+2*be+3*bf < 2*bt+2*bq+2*w+2) : g ≤ w := by omega
theorem boundrow0d {d e f t q g be bf bt bq bg : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bt+2*bq+2*bg < w+2*be+3*bf+1) : d ≤ w := by omega
theorem boundrow0e {d e f t q g bd bf bt bq bg : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (d0 : bd ≤ d) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bt+2*bq+2*bg < bd+2*w+3*bf+2) : e ≤ w := by omega
theorem boundrow0f {d e f t q g bd be bt bq bg : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bt+2*bq+2*bg < bd+2*be+3*w+3) : f ≤ w := by omega
theorem boundrow0q {d e f t q g bd be bf bt bg : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bt+2*w+2*bg < bd+2*be+3*bf+2) : w ≤ q := by omega
theorem boundrow0g {d e f t q g bd be bf bt bq : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bt+2*bq+2*w < bd+2*be+3*bf+2) : w ≤ g := by omega
theorem boundrow11X {c e f t q g bc be bf bt bq bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (lt : 2*be+4*bf < 2*bc+3*bt+2*bq+bg) : False := by omega
theorem boundrow11c {c e f t q g be bf bt bq bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*be+4*bf < 2*w+3*bt+2*bq+bg+2) : c ≤ w := by omega
theorem boundrow11e {c e f t q g bc bf bt bq bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*w+4*bf < 2*bc+3*bt+2*bq+bg+2) : w ≤ e := by omega
theorem boundrow11f {c e f t q g bc be bt bq bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*be+4*w < 2*bc+3*bt+2*bq+bg+4) : w ≤ f := by omega
theorem boundrow11q {c e f t q g bc be bf bt bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : bg ≤ g) (w : ℕ) (lt : 2*be+4*bf < 2*bc+3*bt+2*w+bg+2) : q ≤ w := by omega
theorem boundrow11g {c e f t q g bc be bf bt bq : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+4*bf < 2*bc+3*bt+2*bq+w+1) : g ≤ w := by omega
theorem boundrow9c {c d f t g bd bf bt bg : ℕ} (r : 2*c+d+t = f+g)
    (d0 : bd ≤ d) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : g ≤ bg) (w : ℕ) (lt : bf+bg < 2*w+bd+bt+2) : c ≤ w := by omega
theorem boundrow9d {c d f t g bc bf bt bg : ℕ} (r : 2*c+d+t = f+g)
    (c0 : bc ≤ c) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : g ≤ bg) (w : ℕ) (lt : bf+bg < 2*bc+w+bt+1) : d ≤ w := by omega
theorem boundrow9f {c d f t g bc bd bt bg : ℕ} (r : 2*c+d+t = f+g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (t0 : bt ≤ t) (g0 : g ≤ bg) (w : ℕ) (lt : w+bg < 2*bc+bd+bt+1) : w ≤ f := by omega
theorem boundrow9g {c d f t g bc bd bf bt : ℕ} (r : 2*c+d+t = f+g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : f ≤ bf) (t0 : bt ≤ t) (w : ℕ) (lt : bf+w < 2*bc+bd+bt+1) : w ≤ g := by omega
theorem boundrow8c {c d e f t q g bd be bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*w+2*bd+2*be+2*bf+2) : c ≤ w := by omega
theorem boundrow8d {c d e f t q g bc be bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*bc+2*w+2*be+2*bf+2) : d ≤ w := by omega
theorem boundrow8f {c d e f t q g bc bd be bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*bc+2*bd+2*be+2*w+2) : f ≤ w := by omega
theorem boundrow8q {c d e f t q g bc bd be bf bt bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*w+3*bg < 2*bc+2*bd+2*be+2*bf+2) : w ≤ q := by omega
theorem boundrow8g {c d e f t q g bc bd be bf bt bq : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : bt+2*bq+3*w < 2*bc+2*bd+2*be+2*bf+3) : w ≤ g := by omega
theorem boundrow12X {c d e f t q bc bd be bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (lt : 2*be+5*bf < 4*bc+bd+4*bt+2*bq) : False := by omega
theorem boundrow12c {c d e f t q bd be bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*bf < 4*w+bd+4*bt+2*bq+4) : c ≤ w := by omega
theorem boundrow12d {c d e f t q bc be bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*bf < 4*bc+w+4*bt+2*bq+1) : d ≤ w := by omega
theorem boundrow12e {c d e f t q bc bd bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*w+5*bf < 4*bc+bd+4*bt+2*bq+2) : w ≤ e := by omega
theorem boundrow12f {c d e f t q bc bd be bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*w < 4*bc+bd+4*bt+2*bq+5) : w ≤ f := by omega
theorem boundrow12q {c d e f t q bc bd be bf bt : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (w : ℕ) (lt : 2*be+5*bf < 4*bc+bd+4*bt+2*w+2) : q ≤ w := by omega
theorem boundrow10X {c d e f q g bc bd be bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (lt : 2*bq+4*bg < 4*bc+3*bd+2*be+bf) : False := by omega
theorem boundrow10d {c d e f q g bc be bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*bc+3*w+2*be+bf+3) : d ≤ w := by omega
theorem boundrow10e {c d e f q g bc bd bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*bc+3*bd+2*w+bf+2) : e ≤ w := by omega
theorem boundrow10q {c d e f q g bc bd be bf bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (g0 : g ≤ bg) (w : ℕ) (lt : 2*w+4*bg < 4*bc+3*bd+2*be+bf+2) : w ≤ q := by omega
theorem boundrow10g {c d e f q g bc bd be bf bq : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bq+4*w < 4*bc+3*bd+2*be+bf+4) : w ≤ g := by omega
theorem boundrow13g {c d e t q g bc bd be bt bq : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : bt ≤ t) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bq+5*w < 6*bc+4*bd+2*be+bt+5) : w ≤ g := by omega
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem cover (c d e f t q g : ℕ) (h : good c d e f t q g)
    (r : d+2*e+3*f=2*(t+q+g)) (s : t+2*q+3*g=2*(c+d+e+f)) :
    (c,d,e,f,t,q,g) ∈ seeds ∨ ∃ z ∈ groups, fits c d e f t q g z := by
  have row6 : 2*q+5*g = 6*c+4*d+2*e+t := by linarith only [r,s]
  have row3 : 2*q+4*g = 4*c+3*d+2*e+f := by linarith only [r,s]
  have row5 : 2*e+5*f = 4*c+d+4*t+2*q := by linarith only [r,s]
  have row1 : t+2*q+3*g = 2*c+2*d+2*e+2*f := by linarith only [r,s]
  have row2 : f+g = 2*c+d+t := by linarith only [r,s]
  have row4 : 2*e+4*f = 2*c+3*t+2*q+g := by linarith only [r,s]
  have row7 : 2*t+2*q+2*g = d+2*e+3*f := by linarith only [r,s]
  have row0 : d+2*e+3*f = 2*t+2*q+2*g := by linarith only [r,s]
  have row11 : 2*c+3*t+2*q+g = 2*e+4*f := by linarith only [r,s]
  have row9 : 2*c+d+t = f+g := by linarith only [r,s]
  have row8 : 2*c+2*d+2*e+2*f = t+2*q+3*g := by linarith only [r,s]
  have row12 : 4*c+d+4*t+2*q = 2*e+5*f := by linarith only [r,s]
  have row10 : 4*c+3*d+2*e+f = 2*q+4*g := by linarith only [r,s]
  have row13 : 6*c+4*d+2*e+t = 2*q+5*g := by linarith only [r,s]
  have cl1 : 1 ≤ c := h.1
  have dl0 : 0 ≤ d := Nat.zero_le _
  have el0 : 0 ≤ e := Nat.zero_le _
  have fl0 : 0 ≤ f := Nat.zero_le _
  have tl0 : 0 ≤ t := Nat.zero_le _
  have ql0 : 0 ≤ q := Nat.zero_le _
  have gl1 : 1 ≤ g := h.2.1
  have tu0 : t ≤ 0 := h.2.2.1.le
  rcases le_or_gt f 2 with fu2|fl3
  · rcases le_or_gt e 1 with eu1|el2
    · have cu4 := boundrow11c row11 eu1 fu2 tl0 ql0 gl1 4 (by decide)
      have fl1 := boundrow11f row11 cl1 eu1 tl0 ql0 gl1 1 (by decide)
      have qu3 := boundrow11q row11 cl1 eu1 fu2 tl0 gl1 3 (by decide)
      have gu8 := boundrow11g row11 cl1 eu1 fu2 tl0 ql0 8 (by decide)
      have cu3 := boundrow12c row12 dl0 eu1 fu2 tl0 ql0 3 (by decide)
      have du8 := boundrow12d row12 cl1 eu1 fu2 tl0 ql0 8 (by decide)
      rcases le_or_gt d 0 with du0|dl1
      · have gu4 := boundrow7g row7 du0 eu1 fu2 tl0 ql0 4 (by decide)
        rcases le_or_gt e 0 with eu0|el1
        · have qu2 := boundrow7q row7 du0 eu0 fu2 tl0 gl1 2 (by decide)
          have gu3 := boundrow7g row7 du0 eu0 fu2 tl0 ql0 3 (by decide)
          have cu2 := boundrow9c row9 dl0 fu2 tl0 gu3 2 (by decide)
          have gu2 := boundrow3g row3 cu2 du0 eu0 fu2 ql0 2 (by decide)
          rcases le_or_gt q 0 with qu0|ql1
          · have fu1 := boundrow0f row0 dl0 el0 tu0 qu0 gu2 1 (by decide)
            have gl2 := boundrow0g row0 dl0 el0 fl1 tu0 qu0 2 (by decide)
            exact False.elim (boundrow7X row7 du0 eu0 fu1 tl0 ql0 gl2 (by decide))
          · have fl2 := boundrow7f row7 du0 eu0 tl0 ql1 gl1 2 (by decide)
            have cl2 := boundrow2c row2 du0 fl2 tu0 gl1 2 (by decide)
            have gl2 := boundrow9g row9 cl2 dl0 fu2 tl0 2 (by decide)
            have qu1 := boundrow3q row3 cu2 du0 eu0 fu2 gl2 1 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
        · rcases le_or_gt q 0 with qu0|ql1
          · have gl3 := boundrow0g row0 dl0 el1 fl1 tu0 qu0 3 (by decide)
            have fl2 := boundrow7f row7 du0 eu1 tl0 ql0 gl3 2 (by decide)
            have cl2 := boundrow1c row1 du0 eu1 fu2 tl0 ql0 gl3 2 (by decide)
            have gl4 := boundrow8g row8 cl2 dl0 el1 fl2 tu0 qu0 4 (by decide)
            have cl3 := boundrow2c row2 du0 fl2 tu0 gl4 3 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
          · have gu3 := boundrow7g row7 du0 eu1 fu2 tl0 ql1 3 (by decide)
            have cu2 := boundrow9c row9 dl0 fu2 tl0 gu3 2 (by decide)
            have gu2 := boundrow3g row3 cu2 du0 eu1 fu2 ql1 2 (by decide)
            rcases le_or_gt c 1 with cu1|cl2
            · have qu2 := boundrow1q row1 cu1 du0 eu1 fu2 tl0 gl1 2 (by decide)
              have fu1 := boundrow2f row2 cu1 du0 tu0 gl1 1 (by decide)
              have gu1 := boundrow2g row2 cu1 du0 fl1 tu0 1 (by decide)
              have qu1 := boundrow3q row3 cu1 du0 eu1 fu1 gl1 1 (by decide)
              exact False.elim (boundrow10X row10 cl1 dl0 el1 fl1 qu1 gu1 (by decide))
            · have fl2 := boundrow9f row9 cl2 dl0 tl0 gu2 2 (by decide)
              have gl2 := boundrow9g row9 cl2 dl0 fu2 tl0 2 (by decide)
              have qu2 := boundrow3q row3 cu2 du0 eu1 fu2 gl2 2 (by decide)
              have ql2 := boundrow10q row10 cl2 dl0 el1 fl2 gu2 2 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu2 gl2)]; decide)
      · have cu2 := boundrow12c row12 dl1 eu1 fu2 tl0 ql0 2 (by decide)
        rcases le_or_gt e 0 with eu0|el1
        · have gu7 := boundrow7g row7 du8 eu0 fu2 tl0 ql0 7 (by decide)
          have du7 := boundrow9d row9 cl1 fu2 tl0 gu7 7 (by decide)
          have qu2 := boundrow11q row11 cl1 eu0 fu2 tl0 gl1 2 (by decide)
          have gu6 := boundrow11g row11 cl1 eu0 fu2 tl0 ql0 6 (by decide)
          have du6 := boundrow12d row12 cl1 eu0 fu2 tl0 ql0 6 (by decide)
          have gl2 := boundrow13g row13 cl1 dl1 el0 tl0 qu2 2 (by decide)
          rcases le_or_gt q 0 with qu0|ql1
          · rcases le_or_gt c 1 with cu1|cl2
            · rcases le_or_gt d 1 with du1|dl2
              · have gu3 := boundrow7g row7 du1 eu0 fu2 tl0 ql0 3 (by decide)
                have gu2 := boundrow1g row1 cu1 du1 eu0 fu2 tl0 ql0 2 (by decide)
                have fu1 := boundrow8f row8 cl1 dl1 el0 tu0 qu0 gu2 1 (by decide)
                exact False.elim (h.2.2.2.2 (rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu2 gl2)))
              · have gl3 := boundrow0g row0 dl2 el0 fl1 tu0 qu0 3 (by decide)
                have fl2 := boundrow11f row11 cl1 eu0 tl0 ql0 gl3 2 (by decide)
                have dl6 := boundrow5d row5 cu1 el0 fl2 tu0 qu0 6 (by decide)
                have gl6 := boundrow13g row13 cl1 dl6 el0 tl0 qu0 6 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du6 dl6) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
            · have gl3 := boundrow8g row8 cl2 dl1 el0 fl1 tu0 qu0 3 (by decide)
              have du4 := boundrow9d row9 cl2 fu2 tl0 gu6 4 (by decide)
              have gu5 := boundrow3g row3 cu2 du4 eu0 fu2 ql0 5 (by decide)
              have du3 := boundrow10d row10 cl2 el0 fl1 qu0 gu5 3 (by decide)
              have fl2 := boundrow11f row11 cl2 eu0 tl0 ql0 gl3 2 (by decide)
              have gu4 := boundrow11g row11 cl2 eu0 fu2 tl0 ql0 4 (by decide)
              have dl2 := boundrow5d row5 cu2 el0 fl2 tu0 qu0 2 (by decide)
              have du2 := boundrow12d row12 cl2 eu0 fu2 tl0 ql0 2 (by decide)
              have gl4 := boundrow13g row13 cl2 dl2 el0 tl0 qu0 4 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
          · have gu5 := boundrow7g row7 du6 eu0 fu2 tl0 ql1 5 (by decide)
            have du5 := boundrow9d row9 cl1 fu2 tl0 gu5 5 (by decide)
            have fl2 := boundrow11f row11 cl1 eu0 tl0 ql1 gl2 2 (by decide)
            have gu4 := boundrow11g row11 cl1 eu0 fu2 tl0 ql1 4 (by decide)
            have cu1 := boundrow12c row12 dl1 eu0 fu2 tl0 ql1 1 (by decide)
            have du4 := boundrow12d row12 cl1 eu0 fu2 tl0 ql1 4 (by decide)
            have dl2 := boundrow6d row6 cu1 eu0 tu0 ql1 gl2 2 (by decide)
            rcases le_or_gt q 1 with qu1|ql2
            · have gl3 := boundrow0g row0 dl2 el0 fl2 tu0 qu1 3 (by decide)
              have dl3 := boundrow1d row1 cu1 eu0 fu2 tl0 ql1 gl3 3 (by decide)
              have gl4 := boundrow8g row8 cl1 dl3 el0 fl2 tu0 qu1 4 (by decide)
              have dl4 := boundrow2d row2 cu1 fl2 tu0 gl4 4 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
            · have gu3 := boundrow7g row7 du4 eu0 fu2 tl0 ql2 3 (by decide)
              have du3 := boundrow8d row8 cl1 el0 fl2 tu0 qu2 gu3 3 (by decide)
              have gu2 := boundrow3g row3 cu1 du3 eu0 fu2 ql2 2 (by decide)
              have du2 := boundrow10d row10 cl1 el0 fl2 qu2 gu2 2 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu2 gl2)]; decide)
        · have gl2 := boundrow13g row13 cl1 dl1 el1 tl0 qu3 2 (by decide)
          rcases le_or_gt q 0 with qu0|ql1
          · have gl3 := boundrow0g row0 dl1 el1 fl1 tu0 qu0 3 (by decide)
            rcases le_or_gt c 1 with cu1|cl2
            · have dl2 := boundrow2d row2 cu1 fl1 tu0 gl3 2 (by decide)
              have gl4 := boundrow10g row10 cl1 dl2 el1 fl1 qu0 4 (by decide)
              have dl3 := boundrow5d row5 cu1 el1 fl1 tu0 qu0 3 (by decide)
              rcases le_or_gt f 1 with fu1|fl2
              · have gu6 := boundrow7g row7 du8 eu1 fu1 tl0 ql0 6 (by decide)
                have du6 := boundrow8d row8 cl1 el1 fl1 tu0 qu0 gu6 6 (by decide)
                have du5 := boundrow9d row9 cl1 fu1 tl0 gu6 5 (by decide)
                have gu5 := boundrow3g row3 cu1 du5 eu1 fu1 ql0 5 (by decide)
                have du4 := boundrow10d row10 cl1 el1 fl1 qu0 gu5 4 (by decide)
                have gu4 := boundrow11g row11 cl1 eu1 fu1 tl0 ql0 4 (by decide)
                have du3 := boundrow12d row12 cl1 eu1 fu1 tl0 ql0 3 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
              · have gl6 := boundrow0g row0 dl3 el1 fl2 tu0 qu0 6 (by decide)
                have dl4 := boundrow7d row7 eu1 fu2 tl0 ql0 gl6 4 (by decide)
                have dl5 := boundrow1d row1 cu1 eu1 fu2 tl0 ql0 gl6 5 (by decide)
                have dl6 := boundrow2d row2 cu1 fl2 tu0 gl6 6 (by decide)
                have gl7 := boundrow10g row10 cl1 dl6 el1 fl2 qu0 7 (by decide)
                have gl8 := boundrow4g row4 cu1 el1 fl2 tu0 qu0 8 (by decide)
                have dl8 := boundrow5d row5 cu1 el1 fl2 tu0 qu0 8 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du8 dl8) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu8 gl8)]; decide)
            · have gl4 := boundrow8g row8 cl2 dl1 el1 fl1 tu0 qu0 4 (by decide)
              have du6 := boundrow9d row9 cl2 fu2 tl0 gu8 6 (by decide)
              have dl2 := boundrow3d row3 cu2 eu1 fu2 ql0 gl4 2 (by decide)
              have gu7 := boundrow3g row3 cu2 du6 eu1 fu2 ql0 7 (by decide)
              have du5 := boundrow10d row10 cl2 el1 fl1 qu0 gu7 5 (by decide)
              have gl5 := boundrow10g row10 cl2 dl2 el1 fl1 qu0 5 (by decide)
              have fl2 := boundrow11f row11 cl2 eu1 tl0 ql0 gl5 2 (by decide)
              have gu6 := boundrow11g row11 cl2 eu1 fu2 tl0 ql0 6 (by decide)
              have dl4 := boundrow5d row5 cu2 el1 fl2 tu0 qu0 4 (by decide)
              have du4 := boundrow12d row12 cl2 eu1 fu2 tl0 ql0 4 (by decide)
              have gl6 := boundrow13g row13 cl2 dl4 el1 tl0 qu0 6 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
          · have gu7 := boundrow7g row7 du8 eu1 fu2 tl0 ql1 7 (by decide)
            have du7 := boundrow9d row9 cl1 fu2 tl0 gu7 7 (by decide)
            have gu6 := boundrow11g row11 cl1 eu1 fu2 tl0 ql1 6 (by decide)
            have du6 := boundrow12d row12 cl1 eu1 fu2 tl0 ql1 6 (by decide)
            rcases le_or_gt c 1 with cu1|cl2
            · rcases le_or_gt d 1 with du1|dl2
              · have qu2 := boundrow7q row7 du1 eu1 fu2 tl0 gl2 2 (by decide)
                have gu3 := boundrow7g row7 du1 eu1 fu2 tl0 ql1 3 (by decide)
                have gu2 := boundrow1g row1 cu1 du1 eu1 fu2 tl0 ql1 2 (by decide)
                have fu1 := boundrow2f row2 cu1 du1 tu0 gl2 1 (by decide)
                have qu1 := boundrow3q row3 cu1 du1 eu1 fu1 gl2 1 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
              · have fl2 := boundrow12f row12 cl1 dl2 eu1 tl0 ql1 2 (by decide)
                rcases le_or_gt q 1 with qu1|ql2
                · have gl4 := boundrow0g row0 dl2 el1 fl2 tu0 qu1 4 (by decide)
                  have dl3 := boundrow1d row1 cu1 eu1 fu2 tl0 ql1 gl4 3 (by decide)
                  have dl4 := boundrow2d row2 cu1 fl2 tu0 gl4 4 (by decide)
                  have gl5 := boundrow10g row10 cl1 dl4 el1 fl2 qu1 5 (by decide)
                  have gl6 := boundrow4g row4 cu1 el1 fl2 tu0 qu1 6 (by decide)
                  have dl6 := boundrow5d row5 cu1 el1 fl2 tu0 qu1 6 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du6 dl6) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
                · have gu5 := boundrow7g row7 du6 eu1 fu2 tl0 ql2 5 (by decide)
                  have du5 := boundrow9d row9 cl1 fu2 tl0 gu5 5 (by decide)
                  have gu4 := boundrow3g row3 cu1 du5 eu1 fu2 ql2 4 (by decide)
                  have du4 := boundrow10d row10 cl1 el1 fl2 qu3 gu4 4 (by decide)
                  rcases le_or_gt d 2 with du2|dl3
                  · have gu3 := boundrow7g row7 du2 eu1 fu2 tl0 ql2 3 (by decide)
                    have gu2 := boundrow1g row1 cu1 du2 eu1 fu2 tl0 ql2 2 (by decide)
                    have ql3 := boundrow8q row8 cl1 dl2 el1 fl2 tu0 gu2 3 (by decide)
                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu2 gl2)]; decide)
                  · have gl3 := boundrow0g row0 dl3 el1 fl2 tu0 qu3 3 (by decide)
                    have qu2 := boundrow11q row11 cl1 eu1 fu2 tl0 gl3 2 (by decide)
                    have dl4 := boundrow5d row5 cu1 el1 fl2 tu0 qu2 4 (by decide)
                    have gl4 := boundrow13g row13 cl1 dl4 el1 tl0 qu2 4 (by decide)
                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu4 gl4)]; decide)
            · have du4 := boundrow9d row9 cl2 fu2 tl0 gu6 4 (by decide)
              have gl3 := boundrow9g row9 cl2 dl1 fu2 tl0 3 (by decide)
              have gu5 := boundrow3g row3 cu2 du4 eu1 fu2 ql1 5 (by decide)
              have fl2 := boundrow11f row11 cl2 eu1 tl0 ql1 gl3 2 (by decide)
              have qu1 := boundrow11q row11 cl2 eu1 fu2 tl0 gl3 1 (by decide)
              have gu4 := boundrow11g row11 cl2 eu1 fu2 tl0 ql1 4 (by decide)
              have dl2 := boundrow5d row5 cu2 el1 fl2 tu0 qu1 2 (by decide)
              have du2 := boundrow12d row12 cl2 eu1 fu2 tl0 ql1 2 (by decide)
              have gl4 := boundrow13g row13 cl2 dl2 el1 tl0 qu1 4 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
    · rcases le_or_gt q 1 with qu1|ql2
      · have gl2 := boundrow8g row8 cl1 dl0 el2 fl0 tu0 qu1 2 (by decide)
        rcases le_or_gt g 2 with gu2|gl3
        · have du2 := boundrow0d row0 el2 fl0 tu0 qu1 gu2 2 (by decide)
          have eu3 := boundrow0e row0 dl0 fl0 tu0 qu1 gu2 3 (by decide)
          have fu0 := boundrow0f row0 dl0 el2 tu0 qu1 gu2 0 (by decide)
          have cu2 := boundrow8c row8 dl0 el2 fl0 tu0 qu1 gu2 2 (by decide)
          have du1 := boundrow8d row8 cl1 el2 fl0 tu0 qu1 gu2 1 (by decide)
          have cu1 := boundrow9c row9 dl0 fu0 tl0 gu2 1 (by decide)
          have du0 := boundrow9d row9 cl1 fu0 tl0 gu2 0 (by decide)
          rcases le_or_gt q 0 with qu0|ql1
          · have eu2 := boundrow0e row0 dl0 fl0 tu0 qu0 gu2 2 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu2 gl2)]; decide)
          · have el3 := boundrow7e row7 du0 fu0 tl0 ql1 gl2 3 (by decide)
            exact False.elim (h.2.2.2.1 (rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)))
        · rcases le_or_gt d 2 with du2|dl3
          · rcases le_or_gt c 1 with cu1|cl2
            · have dl1 := boundrow2d row2 cu1 fl0 tu0 gl3 1 (by decide)
              have fu1 := boundrow2f row2 cu1 du2 tu0 gl3 1 (by decide)
              have gu4 := boundrow2g row2 cu1 du2 fl0 tu0 4 (by decide)
              have eu4 := boundrow4e row4 cu1 fl0 tu0 qu1 gu4 4 (by decide)
              have fu0 := boundrow5f row5 cu1 du2 el2 tu0 qu1 0 (by decide)
              have el3 := boundrow12e row12 cl1 dl1 fu0 tl0 ql0 3 (by decide)
              rcases le_or_gt q 0 with qu0|ql1
              · have eu3 := boundrow0e row0 dl1 fl0 tu0 qu0 gu4 3 (by decide)
                have gl4 := boundrow0g row0 dl1 el3 fl0 tu0 qu0 4 (by decide)
                have dl2 := boundrow7d row7 eu3 fu0 tl0 ql0 gl4 2 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
              · have el4 := boundrow11e row11 cl1 fu0 tl0 ql1 gl3 4 (by decide)
                have dl2 := boundrow5d row5 cu1 el4 fl0 tu0 qu1 2 (by decide)
                have gl4 := boundrow13g row13 cl1 dl2 el4 tl0 qu1 4 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu4 el4) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
            · rcases le_or_gt e 2 with eu2|el3
              · have gu6 := boundrow7g row7 du2 eu2 fu2 tl0 ql0 6 (by decide)
                have cu4 := boundrow9c row9 dl0 fu2 tl0 gu6 4 (by decide)
                have fl1 := boundrow11f row11 cl2 eu2 tl0 ql0 gl3 1 (by decide)
                have cu3 := boundrow12c row12 dl0 eu2 fu2 tl0 ql0 3 (by decide)
                rcases le_or_gt d 0 with du0|dl1
                · have gu5 := boundrow7g row7 du0 eu2 fu2 tl0 ql0 5 (by decide)
                  have gu4 := boundrow1g row1 cu3 du0 eu2 fu2 tl0 ql0 4 (by decide)
                  rcases le_or_gt q 0 with qu0|ql1
                  · have fu1 := boundrow0f row0 dl0 el2 tu0 qu0 gu4 1 (by decide)
                    have gl4 := boundrow0g row0 dl0 el2 fl1 tu0 qu0 4 (by decide)
                    exact False.elim (boundrow7X row7 du0 eu2 fu1 tl0 ql0 gl4 (by decide))
                  · have fl2 := boundrow7f row7 du0 eu2 tl0 ql1 gl3 2 (by decide)
                    have gl4 := boundrow8g row8 cl2 dl0 el2 fl2 tu0 qu1 4 (by decide)
                    have cl3 := boundrow2c row2 du0 fl2 tu0 gl4 3 (by decide)
                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                · have gl4 := boundrow8g row8 cl2 dl1 el2 fl1 tu0 qu1 4 (by decide)
                  rcases le_or_gt q 0 with qu0|ql1
                  · rcases le_or_gt d 1 with du1|dl2
                    · have gu5 := boundrow7g row7 du1 eu2 fu2 tl0 ql0 5 (by decide)
                      have fu1 := boundrow4f row4 cu3 el2 tu0 qu0 gu5 1 (by decide)
                      have cu2 := boundrow11c row11 eu2 fu1 tl0 ql0 gl4 2 (by decide)
                      have gu4 := boundrow11g row11 cl2 eu2 fu1 tl0 ql0 4 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                    · have gl5 := boundrow0g row0 dl2 el2 fl1 tu0 qu0 5 (by decide)
                      have fl2 := boundrow7f row7 du2 eu2 tl0 ql0 gl5 2 (by decide)
                      have gl6 := boundrow8g row8 cl2 dl2 el2 fl2 tu0 qu0 6 (by decide)
                      have cl3 := boundrow2c row2 du2 fl2 tu0 gl6 3 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
                  · have fl2 := boundrow7f row7 du2 eu2 tl0 ql1 gl4 2 (by decide)
                    have gu5 := boundrow7g row7 du2 eu2 fu2 tl0 ql1 5 (by decide)
                    have cl3 := boundrow4c row4 el2 fl2 tu0 qu1 gu5 3 (by decide)
                    have gu4 := boundrow11g row11 cl3 eu2 fu2 tl0 ql1 4 (by decide)
                    exact False.elim (boundrow12X row12 cl3 dl1 eu2 fu2 tl0 ql1 (by decide))
              · have gl4 := boundrow13g row13 cl2 dl0 el3 tl0 qu1 4 (by decide)
                exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
          · have gl4 := boundrow8g row8 cl1 dl3 el2 fl0 tu0 qu1 4 (by decide)
            exact .inr ⟨(0, 2, 1, 0, 0, 0, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
      · exact .inr ⟨(0, 0, 1, 0, 0, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
  · rcases le_or_gt q 1 with qu1|ql2
    · have gl4 := boundrow0g row0 dl0 el0 fl3 tu0 qu1 4 (by decide)
      rcases le_or_gt c 1 with cu1|cl2
      · have dl5 := boundrow2d row2 cu1 fl3 tu0 gl4 5 (by decide)
        have gl5 := boundrow10g row10 cl1 dl5 el0 fl3 qu1 5 (by decide)
        have gl8 := boundrow4g row4 cu1 el0 fl3 tu0 qu1 8 (by decide)
        have dl9 := boundrow5d row5 cu1 el0 fl3 tu0 qu1 9 (by decide)
        rcases le_or_gt e 1 with eu1|el2
        · rcases le_or_gt g 8 with gu8|gl9
          · have du9 := boundrow0d row0 el0 fl3 tu0 qu1 gu8 9 (by decide)
            have eu0 := boundrow0e row0 dl9 fl3 tu0 qu1 gu8 0 (by decide)
            have fu3 := boundrow0f row0 dl9 el0 tu0 qu1 gu8 3 (by decide)
            have ql1 := boundrow0q row0 dl9 el0 fl3 tu0 gu8 1 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du9 dl9) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu8 gl8)]; decide)
          · have dl10 := boundrow2d row2 cu1 fl3 tu0 gl9 10 (by decide)
            rcases le_or_gt d 10 with du10|dl11
            · have fu3 := boundrow2f row2 cu1 du10 tu0 gl9 3 (by decide)
              have gu9 := boundrow2g row2 cu1 du10 fl3 tu0 9 (by decide)
              have eu0 := boundrow10e row10 cl1 dl10 fl3 qu1 gu9 0 (by decide)
              have ql1 := boundrow10q row10 cl1 dl10 el0 fl3 gu9 1 (by decide)
              exact False.elim (boundrow11X row11 cl1 eu0 fu3 tl0 ql1 gl9 (by decide))
            · have gl10 := boundrow8g row8 cl1 dl11 el0 fl3 tu0 qu1 10 (by decide)
              exact .inr ⟨(0, 10, 0, 2, 0, 0, 8),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl11), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl10)⟩⟩
        · have gl10 := boundrow0g row0 dl9 el2 fl3 tu0 qu1 10 (by decide)
          have gl12 := boundrow4g row4 cu1 el2 fl3 tu0 qu1 12 (by decide)
          have dl13 := boundrow5d row5 cu1 el2 fl3 tu0 qu1 13 (by decide)
          exact .inr ⟨(0, 2, 1, 0, 0, 0, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl13), .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl12)⟩⟩
      · rcases le_or_gt e 2 with eu2|el3
        · rcases le_or_gt e 1 with eu1|el2
          · rcases le_or_gt g 6 with gu6|gl7
            · have du5 := boundrow0d row0 el0 fl3 tu0 qu1 gu6 5 (by decide)
              have fu4 := boundrow0f row0 dl0 el0 tu0 qu1 gu6 4 (by decide)
              have cu5 := boundrow9c row9 dl0 fu4 tl0 gu6 5 (by decide)
              rcases le_or_gt c 2 with cu2|cl3
              · have dl3 := boundrow2d row2 cu2 fl3 tu0 gl4 3 (by decide)
                have gl5 := boundrow10g row10 cl2 dl3 el0 fl3 qu1 5 (by decide)
                have eu0 := boundrow4e row4 cu2 fl3 tu0 qu1 gu6 0 (by decide)
                have fu3 := boundrow4f row4 cu2 el0 tu0 qu1 gu6 3 (by decide)
                have ql1 := boundrow4q row4 cu2 el0 fl3 tu0 gu6 1 (by decide)
                have gl6 := boundrow4g row4 cu2 el0 fl3 tu0 qu1 6 (by decide)
                have dl5 := boundrow5d row5 cu2 el0 fl3 tu0 qu1 5 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du5 dl5) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
              · have du4 := boundrow8d row8 cl3 el0 fl3 tu0 qu1 gu6 4 (by decide)
                have du3 := boundrow10d row10 cl3 el0 fl3 qu1 gu6 3 (by decide)
                rcases le_or_gt d 2 with du2|dl3
                · rcases le_or_gt d 0 with du0|dl1
                  · have cl4 := boundrow2c row2 du0 fl3 tu0 gl4 4 (by decide)
                    have gl5 := boundrow10g row10 cl4 dl0 el0 fl3 qu1 5 (by decide)
                    rcases le_or_gt e 0 with eu0|el1
                    · have fl4 := boundrow7f row7 du0 eu0 tl0 ql0 gl5 4 (by decide)
                      have cl5 := boundrow2c row2 du0 fl4 tu0 gl5 5 (by decide)
                      have gl6 := boundrow9g row9 cl5 dl0 fu4 tl0 6 (by decide)
                      have qu0 := boundrow3q row3 cu5 du0 eu0 fu4 gl6 0 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu5 cl5) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
                    · rcases le_or_gt q 0 with qu0|ql1
                      · have fu3 := boundrow0f row0 dl0 el1 tu0 qu0 gu6 3 (by decide)
                        have gl6 := boundrow0g row0 dl0 el1 fl3 tu0 qu0 6 (by decide)
                        exact False.elim (boundrow7X row7 du0 eu1 fu3 tl0 ql0 gl6 (by decide))
                      · have fl4 := boundrow7f row7 du0 eu1 tl0 ql1 gl5 4 (by decide)
                        have gl6 := boundrow8g row8 cl4 dl0 el1 fl4 tu0 qu1 6 (by decide)
                        have cl5 := boundrow2c row2 du0 fl4 tu0 gl6 5 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu5 cl5) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
                  · have cu4 := boundrow9c row9 dl1 fu4 tl0 gu6 4 (by decide)
                    rcases le_or_gt e 0 with eu0|el1
                    · rcases le_or_gt q 0 with qu0|ql1
                      · have fu3 := boundrow0f row0 dl1 el0 tu0 qu0 gu6 3 (by decide)
                        have gl5 := boundrow0g row0 dl1 el0 fl3 tu0 qu0 5 (by decide)
                        have gu5 := boundrow7g row7 du2 eu0 fu3 tl0 ql0 5 (by decide)
                        have cu3 := boundrow8c row8 dl1 el0 fl3 tu0 qu0 gu5 3 (by decide)
                        have du1 := boundrow8d row8 cl3 el0 fl3 tu0 qu0 gu5 1 (by decide)
                        exact False.elim (boundrow2X row2 cu3 du1 fl3 tu0 gl5 (by decide))
                      · rcases le_or_gt d 1 with du1|dl2
                        · have gu5 := boundrow7g row7 du1 eu0 fu4 tl0 ql1 5 (by decide)
                          have fu3 := boundrow4f row4 cu4 el0 tu0 qu1 gu5 3 (by decide)
                          have cu3 := boundrow11c row11 eu0 fu3 tl0 ql1 gl4 3 (by decide)
                          have gu4 := boundrow11g row11 cl3 eu0 fu3 tl0 ql1 4 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                        · have gl5 := boundrow0g row0 dl2 el0 fl3 tu0 qu1 5 (by decide)
                          have fl4 := boundrow7f row7 du2 eu0 tl0 ql1 gl5 4 (by decide)
                          have gl6 := boundrow8g row8 cl3 dl2 el0 fl4 tu0 qu1 6 (by decide)
                          have cl4 := boundrow2c row2 du2 fl4 tu0 gl6 4 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
                    · have fu3 := boundrow0f row0 dl1 el1 tu0 qu1 gu6 3 (by decide)
                      have gl5 := boundrow0g row0 dl1 el1 fl3 tu0 qu1 5 (by decide)
                      have cl4 := boundrow5c row5 du2 el1 fl3 tu0 qu1 4 (by decide)
                      have du1 := boundrow12d row12 cl4 eu1 fu3 tl0 ql0 1 (by decide)
                      have qu0 := boundrow12q row12 cl4 dl1 eu1 fu3 tl0 0 (by decide)
                      have gl6 := boundrow13g row13 cl4 dl1 el1 tl0 qu0 6 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
                · have fu3 := boundrow0f row0 dl3 el0 tu0 qu1 gu6 3 (by decide)
                  have gl5 := boundrow0g row0 dl3 el0 fl3 tu0 qu1 5 (by decide)
                  have gl6 := boundrow8g row8 cl3 dl3 el0 fl3 tu0 qu1 6 (by decide)
                  have cu3 := boundrow9c row9 dl3 fu3 tl0 gu6 3 (by decide)
                  exact .inr ⟨(2, 2, 0, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
            · rcases le_or_gt d 6 with du6|dl7
              · rcases le_or_gt c 2 with cu2|cl3
                · have dl6 := boundrow2d row2 cu2 fl3 tu0 gl7 6 (by decide)
                  have fu3 := boundrow2f row2 cu2 du6 tu0 gl7 3 (by decide)
                  have gu7 := boundrow2g row2 cu2 du6 fl3 tu0 7 (by decide)
                  have eu0 := boundrow10e row10 cl2 dl6 fl3 qu1 gu7 0 (by decide)
                  have ql1 := boundrow10q row10 cl2 dl6 el0 fl3 gu7 1 (by decide)
                  exact False.elim (boundrow11X row11 cl2 eu0 fu3 tl0 ql1 gl7 (by decide))
                · rcases le_or_gt d 2 with du2|dl3
                  · have fl4 := boundrow7f row7 du2 eu1 tl0 ql0 gl7 4 (by decide)
                    have cl5 := boundrow2c row2 du2 fl4 tu0 gl7 5 (by decide)
                    rcases le_or_gt f 4 with fu4|fl5
                    · have gu8 := boundrow7g row7 du2 eu1 fu4 tl0 ql0 8 (by decide)
                      have cu5 := boundrow11c row11 eu1 fu4 tl0 ql0 gl7 5 (by decide)
                      have el1 := boundrow11e row11 cl5 fu4 tl0 ql0 gl7 1 (by decide)
                      have qu0 := boundrow11q row11 cl5 eu1 fu4 tl0 gl7 0 (by decide)
                      have dl2 := boundrow5d row5 cu5 el1 fl4 tu0 qu0 2 (by decide)
                      have gl8 := boundrow13g row13 cl5 dl2 el1 tl0 qu0 8 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu5 cl5) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu8 gl8)]; decide)
                    · have cl6 := boundrow5c row5 du2 el0 fl5 tu0 qu1 6 (by decide)
                      exact .inr ⟨(5, 0, 0, 4, 0, 0, 6),by decide,⟨.inr (Nat.le_trans (by decide) cl6), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
                  · exact .inr ⟨(2, 2, 0, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
              · have gl8 := boundrow8g row8 cl2 dl7 el0 fl3 tu0 qu1 8 (by decide)
                exact .inr ⟨(1, 6, 0, 2, 0, 0, 6),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl7), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl8)⟩⟩
          · have gl6 := boundrow0g row0 dl0 el2 fl3 tu0 qu1 6 (by decide)
            rcases le_or_gt d 2 with du2|dl3
            · have cl4 := boundrow2c row2 du2 fl3 tu0 gl6 4 (by decide)
              exact .inr ⟨(3, 0, 1, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl4), .inl rfl, .inr (Nat.le_trans (by decide) el2), .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
            · have gl7 := boundrow0g row0 dl3 el2 fl3 tu0 qu1 7 (by decide)
              exact .inr ⟨(0, 2, 1, 0, 0, 0, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
        · have gl7 := boundrow0g row0 dl0 el3 fl3 tu0 qu1 7 (by decide)
          exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
    · rcases le_or_gt e 1 with eu1|el2
      · rcases le_or_gt c 2 with cu2|cl3
        · rcases le_or_gt c 1 with cu1|cl2
          · have dl2 := boundrow2d row2 cu1 fl3 tu0 gl1 2 (by decide)
            rcases le_or_gt d 2 with du2|dl3
            · have fu3 := boundrow2f row2 cu1 du2 tu0 gl1 3 (by decide)
              have gu1 := boundrow2g row2 cu1 du2 fl3 tu0 1 (by decide)
              have qu5 := boundrow3q row3 cu1 du2 eu1 fu3 gl1 5 (by decide)
              have eu0 := boundrow10e row10 cl1 dl2 fl3 qu5 gu1 0 (by decide)
              have ql5 := boundrow10q row10 cl1 dl2 el0 fl3 gu1 5 (by decide)
              exact False.elim (boundrow11X row11 cl1 eu0 fu3 tl0 ql5 gl1 (by decide))
            · rcases le_or_gt q 4 with qu4|ql5
              · have gl2 := boundrow0g row0 dl3 el0 fl3 tu0 qu4 2 (by decide)
                rcases le_or_gt g 6 with gu6|gl7
                · have du11 := boundrow0d row0 el0 fl3 tu0 qu4 gu6 11 (by decide)
                  have fu5 := boundrow0f row0 dl3 el0 tu0 qu4 gu6 5 (by decide)
                  have du8 := boundrow10d row10 cl1 el0 fl3 qu4 gu6 8 (by decide)
                  have fu4 := boundrow4f row4 cu1 el0 tu0 qu4 gu6 4 (by decide)
                  rcases le_or_gt q 2 with qu2|ql3
                  · have du7 := boundrow0d row0 el0 fl3 tu0 qu2 gu6 7 (by decide)
                    have gl4 := boundrow0g row0 dl3 el0 fl3 tu0 qu2 4 (by decide)
                    have dl5 := boundrow2d row2 cu1 fl3 tu0 gl4 5 (by decide)
                    have gl5 := boundrow10g row10 cl1 dl5 el0 fl3 qu2 5 (by decide)
                    have eu0 := boundrow4e row4 cu1 fl3 tu0 qu2 gu6 0 (by decide)
                    have fu3 := boundrow4f row4 cu1 el0 tu0 qu2 gu6 3 (by decide)
                    have gl6 := boundrow4g row4 cu1 el0 fl3 tu0 qu2 6 (by decide)
                    have dl7 := boundrow5d row5 cu1 el0 fl3 tu0 qu2 7 (by decide)
                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du7 dl7) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu6 gl6)]; decide)
                  · rcases le_or_gt g 4 with gu4|gl5
                    · have du7 := boundrow0d row0 el0 fl3 tu0 qu4 gu4 7 (by decide)
                      have du5 := boundrow10d row10 cl1 el0 fl3 qu4 gu4 5 (by decide)
                      have fu3 := boundrow4f row4 cu1 el0 tu0 qu4 gu4 3 (by decide)
                      rcases le_or_gt g 2 with gu2|gl3
                      · have du3 := boundrow0d row0 el0 fl3 tu0 qu4 gu2 3 (by decide)
                        have eu0 := boundrow0e row0 dl3 fl3 tu0 qu4 gu2 0 (by decide)
                        have ql4 := boundrow0q row0 dl3 el0 fl3 tu0 gu2 4 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu2 gl2)]; decide)
                      · have dl4 := boundrow2d row2 cu1 fl3 tu0 gl3 4 (by decide)
                        rcases le_or_gt q 3 with qu3|ql4
                        · have eu0 := boundrow0e row0 dl4 fl3 tu0 qu3 gu4 0 (by decide)
                          have gl4 := boundrow0g row0 dl4 el0 fl3 tu0 qu3 4 (by decide)
                          have dl5 := boundrow7d row7 eu0 fu3 tl0 ql3 gl4 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du5 dl5) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu4 gl4)]; decide)
                        · have el1 := boundrow11e row11 cl1 fu3 tl0 ql4 gl3 1 (by decide)
                          have dl5 := boundrow5d row5 cu1 el1 fl3 tu0 qu4 5 (by decide)
                          have gl4 := boundrow13g row13 cl1 dl5 el1 tl0 qu4 4 (by decide)
                          exact .inr ⟨(0, 4, 0, 2, 0, 3, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl5), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql4), .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have dl5 := boundrow1d row1 cu1 eu1 fu4 tl0 ql3 gl5 5 (by decide)
                      have dl6 := boundrow2d row2 cu1 fl3 tu0 gl5 6 (by decide)
                      rcases le_or_gt q 3 with qu3|ql4
                      · have du7 := boundrow10d row10 cl1 el0 fl3 qu3 gu6 7 (by decide)
                        have fu3 := boundrow4f row4 cu1 el0 tu0 qu3 gu6 3 (by decide)
                        have el1 := boundrow11e row11 cl1 fu3 tl0 ql3 gl5 1 (by decide)
                        have dl7 := boundrow5d row5 cu1 el1 fl3 tu0 qu3 7 (by decide)
                        have gl6 := boundrow13g row13 cl1 dl7 el1 tl0 qu3 6 (by decide)
                        exact .inr ⟨(0, 6, 0, 2, 0, 2, 4),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl7), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl6)⟩⟩
                      · have fl4 := boundrow11f row11 cl1 eu1 tl0 ql4 gl5 4 (by decide)
                        have dl8 := boundrow5d row5 cu1 el0 fl4 tu0 qu4 8 (by decide)
                        have eu0 := boundrow5e row5 cu1 du8 fl4 tu0 qu4 0 (by decide)
                        have gl6 := boundrow13g row13 cl1 dl8 el0 tl0 qu4 6 (by decide)
                        exact .inr ⟨(0, 4, 0, 2, 0, 3, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl8), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql4), .inr (Nat.le_trans (by decide) gl6)⟩⟩
                · have dl8 := boundrow2d row2 cu1 fl3 tu0 gl7 8 (by decide)
                  rcases le_or_gt q 2 with qu2|ql3
                  · rcases le_or_gt d 8 with du8|dl9
                    · have fu3 := boundrow2f row2 cu1 du8 tu0 gl7 3 (by decide)
                      have gu7 := boundrow2g row2 cu1 du8 fl3 tu0 7 (by decide)
                      have el1 := boundrow3e row3 cu1 du8 fu3 ql2 gl7 1 (by decide)
                      exact False.elim (boundrow10X row10 cl1 dl8 el1 fl3 qu2 gu7 (by decide))
                    · have gl8 := boundrow8g row8 cl1 dl9 el0 fl3 tu0 qu2 8 (by decide)
                      exact .inr ⟨(0, 8, 0, 2, 0, 1, 6),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl9), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl8)⟩⟩
                  · have fl4 := boundrow11f row11 cl1 eu1 tl0 ql3 gl7 4 (by decide)
                    have dl9 := boundrow6d row6 cu1 eu1 tu0 ql3 gl7 9 (by decide)
                    exact .inr ⟨(0, 6, 0, 2, 0, 2, 4),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl9), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl7)⟩⟩
              · exact .inr ⟨(0, 2, 0, 2, 0, 4, 0),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql5), .inl rfl⟩⟩
          · rcases le_or_gt g 6 with gu6|gl7
            · rcases le_or_gt g 4 with gu4|gl5
              · rcases le_or_gt d 2 with du2|dl3
                · have fu5 := boundrow2f row2 cu2 du2 tu0 gl1 5 (by decide)
                  have gu3 := boundrow2g row2 cu2 du2 fl3 tu0 3 (by decide)
                  have ql3 := boundrow4q row4 cu2 el0 fl3 tu0 gu3 3 (by decide)
                  rcases le_or_gt d 1 with du1|dl2
                  · have qu7 := boundrow1q row1 cu2 du1 eu1 fu5 tl0 gl1 7 (by decide)
                    have fu4 := boundrow2f row2 cu2 du1 tu0 gl1 4 (by decide)
                    have gu2 := boundrow2g row2 cu2 du1 fl3 tu0 2 (by decide)
                    have qu6 := boundrow3q row3 cu2 du1 eu1 fu4 gl1 6 (by decide)
                    rcases le_or_gt d 0 with du0|dl1
                    · have qu5 := boundrow1q row1 cu2 du0 eu1 fu4 tl0 gl1 5 (by decide)
                      have fu3 := boundrow2f row2 cu2 du0 tu0 gl1 3 (by decide)
                      have gu1 := boundrow2g row2 cu2 du0 fl3 tu0 1 (by decide)
                      have qu4 := boundrow3q row3 cu2 du0 eu1 fu3 gl1 4 (by decide)
                      have eu0 := boundrow10e row10 cl2 dl0 fl3 qu4 gu1 0 (by decide)
                      have ql4 := boundrow10q row10 cl2 dl0 el0 fl3 gu1 4 (by decide)
                      exact False.elim (boundrow11X row11 cl2 eu0 fu3 tl0 ql4 gl1 (by decide))
                    · rcases le_or_gt e 0 with eu0|el1
                      · have qu5 := boundrow7q row7 du1 eu0 fu4 tl0 gl1 5 (by decide)
                        have fu3 := boundrow5f row5 cu2 du1 el0 tu0 qu5 3 (by decide)
                        have qu3 := boundrow12q row12 cl2 dl1 eu0 fu3 tl0 3 (by decide)
                        have gl2 := boundrow13g row13 cl2 dl1 el0 tl0 qu3 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu2 gl2)]; decide)
                      · have ql4 := boundrow0q row0 dl1 el1 fl3 tu0 gu2 4 (by decide)
                        have fu3 := boundrow5f row5 cu2 du1 el1 tu0 qu6 3 (by decide)
                        have qu4 := boundrow12q row12 cl2 dl1 eu1 fu3 tl0 4 (by decide)
                        have gl2 := boundrow13g row13 cl2 dl1 el1 tl0 qu4 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu2 gl2)]; decide)
                  · rcases le_or_gt f 3 with fu3|fl4
                    · have qu5 := boundrow7q row7 du2 eu1 fu3 tl0 gl1 5 (by decide)
                      have gl2 := boundrow8g row8 cl2 dl2 el0 fl3 tu0 qu5 2 (by decide)
                      have gl3 := boundrow9g row9 cl2 dl2 fu3 tl0 3 (by decide)
                      have el1 := boundrow3e row3 cu2 du2 fu3 ql3 gl3 1 (by decide)
                      have qu3 := boundrow3q row3 cu2 du2 eu1 fu3 gl3 3 (by decide)
                      exact False.elim (boundrow10X row10 cl2 dl2 el1 fl3 qu3 gu3 (by decide))
                    · have ql4 := boundrow0q row0 dl2 el0 fl4 tu0 gu3 4 (by decide)
                      have gu2 := boundrow2g row2 cu2 du2 fl4 tu0 2 (by decide)
                      have ql5 := boundrow10q row10 cl2 dl2 el0 fl4 gu2 5 (by decide)
                      rcases le_or_gt q 5 with qu5|ql6
                      · have eu0 := boundrow0e row0 dl2 fl4 tu0 qu5 gu2 0 (by decide)
                        have fu4 := boundrow0f row0 dl2 el0 tu0 qu5 gu2 4 (by decide)
                        have gl2 := boundrow0g row0 dl2 el0 fl4 tu0 qu5 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu5 ql5) (Nat.le_antisymm gu2 gl2)]; decide)
                      · exact .inr ⟨(1, 1, 0, 3, 0, 5, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql6), .inl rfl⟩⟩
                · rcases le_or_gt q 4 with qu4|ql5
                  · have du7 := boundrow0d row0 el0 fl3 tu0 qu4 gu4 7 (by decide)
                    have fu4 := boundrow0f row0 dl3 el0 tu0 qu4 gu4 4 (by decide)
                    have gl2 := boundrow0g row0 dl3 el0 fl3 tu0 qu4 2 (by decide)
                    have gl3 := boundrow8g row8 cl2 dl3 el0 fl3 tu0 qu4 3 (by decide)
                    have gl4 := boundrow13g row13 cl2 dl3 el0 tl0 qu4 4 (by decide)
                    rcases le_or_gt q 2 with qu2|ql3
                    · have du3 := boundrow0d row0 el0 fl3 tu0 qu2 gu4 3 (by decide)
                      have eu0 := boundrow0e row0 dl3 fl3 tu0 qu2 gu4 0 (by decide)
                      have fu3 := boundrow0f row0 dl3 el0 tu0 qu2 gu4 3 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu4 gl4)]; decide)
                    · exact .inr ⟨(1, 2, 0, 2, 0, 2, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl4)⟩⟩
                  · have fl4 := boundrow11f row11 cl2 eu1 tl0 ql5 gl1 4 (by decide)
                    exact .inr ⟨(0, 2, 0, 2, 0, 4, 0),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql5), .inl rfl⟩⟩
              · have dl4 := boundrow2d row2 cu2 fl3 tu0 gl5 4 (by decide)
                rcases le_or_gt q 2 with qu2|ql3
                · have du7 := boundrow0d row0 el0 fl3 tu0 qu2 gu6 7 (by decide)
                  have fu4 := boundrow0f row0 dl4 el0 tu0 qu2 gu6 4 (by decide)
                  have fu3 := boundrow4f row4 cu2 el0 tu0 qu2 gu6 3 (by decide)
                  have el1 := boundrow11e row11 cl2 fu3 tl0 ql2 gl5 1 (by decide)
                  have dl5 := boundrow5d row5 cu2 el1 fl3 tu0 qu2 5 (by decide)
                  have gl6 := boundrow13g row13 cl2 dl5 el1 tl0 qu2 6 (by decide)
                  exact .inr ⟨(1, 4, 0, 2, 0, 1, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl5), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl6)⟩⟩
                · have fl4 := boundrow11f row11 cl2 eu1 tl0 ql3 gl5 4 (by decide)
                  have dl5 := boundrow6d row6 cu2 eu1 tu0 ql3 gl5 5 (by decide)
                  exact .inr ⟨(1, 2, 0, 2, 0, 2, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl5), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl5)⟩⟩
            · have dl6 := boundrow2d row2 cu2 fl3 tu0 gl7 6 (by decide)
              have fl4 := boundrow11f row11 cl2 eu1 tl0 ql2 gl7 4 (by decide)
              have dl7 := boundrow6d row6 cu2 eu1 tu0 ql2 gl7 7 (by decide)
              exact .inr ⟨(1, 4, 0, 2, 0, 1, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl7), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl7)⟩⟩
        · rcases le_or_gt g 2 with gu2|gl3
          · have ql3 := boundrow0q row0 dl0 el0 fl3 tu0 gu2 3 (by decide)
            have fl4 := boundrow9f row9 cl3 dl0 tl0 gu2 4 (by decide)
            have ql4 := boundrow10q row10 cl3 dl0 el0 fl4 gu2 4 (by decide)
            rcases le_or_gt d 1 with du1|dl2
            · rcases le_or_gt f 4 with fu4|fl5
              · have qu6 := boundrow7q row7 du1 eu1 fu4 tl0 gl1 6 (by decide)
                have cu3 := boundrow9c row9 dl0 fu4 tl0 gu2 3 (by decide)
                have du0 := boundrow9d row9 cl3 fu4 tl0 gu2 0 (by decide)
                have gl2 := boundrow9g row9 cl3 dl0 fu4 tl0 2 (by decide)
                have qu5 := boundrow3q row3 cu3 du0 eu1 fu4 gl2 5 (by decide)
                rcases le_or_gt e 0 with eu0|el1
                · have qu4 := boundrow7q row7 du0 eu0 fu4 tl0 gl2 4 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu2 gl2)]; decide)
                · have ql5 := boundrow0q row0 dl0 el1 fl4 tu0 gu2 5 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu5 ql5) (Nat.le_antisymm gu2 gl2)]; decide)
              · have ql6 := boundrow0q row0 dl0 el0 fl5 tu0 gu2 6 (by decide)
                rcases le_or_gt q 6 with qu6|ql7
                · have eu0 := boundrow0e row0 dl0 fl5 tu0 qu6 gu2 0 (by decide)
                  have fu5 := boundrow0f row0 dl0 el0 tu0 qu6 gu2 5 (by decide)
                  have gl2 := boundrow0g row0 dl0 el0 fl5 tu0 qu6 2 (by decide)
                  have dl1 := boundrow7d row7 eu0 fu5 tl0 ql6 gl2 1 (by decide)
                  have cu3 := boundrow8c row8 dl1 el0 fl5 tu0 qu6 gu2 3 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu0 tl0) (Nat.le_antisymm qu6 ql6) (Nat.le_antisymm gu2 gl2)]; decide)
                · exact .inr ⟨(2, 0, 0, 4, 0, 6, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inr (Nat.le_trans (by decide) ql7), .inl rfl⟩⟩
            · have ql5 := boundrow0q row0 dl2 el0 fl4 tu0 gu2 5 (by decide)
              have fl6 := boundrow9f row9 cl3 dl2 tl0 gu2 6 (by decide)
              have ql8 := boundrow10q row10 cl3 dl2 el0 fl6 gu2 8 (by decide)
              exact .inr ⟨(1, 1, 0, 3, 0, 5, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inl rfl, .inr (Nat.le_trans (by decide) ql8), .inl rfl⟩⟩
          · exact .inr ⟨(2, 0, 0, 2, 0, 1, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl3)⟩⟩
      · exact .inr ⟨(0, 0, 1, 0, 0, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem addBack : ∀ z ∈ groups,
    let (i,j,l,k,m,u,n) := z
    (j=0 → k=0 → m=0 → (1+i,0,3+l,0,0,1+u,2+n) ∈ seeds) ∧
    (l=0 → m=0 → u=0 → (1+i,1+j,0,1+k,0,0,2+n) ∈ seeds) := by
  simp [groups]
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem remains {a b : ℕ} (h : b=0 ∨ b<a) :
    b ≤ a ∧ (a-b=0 → a=0 ∧ b=0) ∧ (0 < a → 0 < a-b) := by omega

theorem plusOf {a b n : ℕ} (h : b=0 ∨ b<a) (r : a-b=n) : a=n+b := by omega

set_option maxHeartbeats 1200000 in
theorem smaller {c d e f t q g i j l k m u n : ℕ}
    (h : good c d e f t q g)
    (hz : (i,j,l,k,m,u,n) ∈ groups)
    (fit : fits c d e f t q g (i,j,l,k,m,u,n)) :
    (c,d,e,f,t,q,g) ∈ seeds ∨ shift c d e f t q g (i,j,l,k,m,u,n) := by
  obtain ⟨hc,hg,ht,_,_⟩ := h
  have hfit := fit
  obtain ⟨ci,dj,el,fk,tm,qu,gn⟩ := hfit
  obtain ⟨b1,b2⟩ := addBack _ hz
  by_cases bad : (c-i,d-j,e-l,f-k,t-m,q-u,g-n) = (1,0,3,0,0,1,2)
  · simp only [Prod.mk.injEq] at bad
    obtain ⟨a,b,o,p,r,s,t'⟩ := bad
    obtain ⟨rfl,rfl⟩ := (remains dj).2.1 b
    obtain ⟨rfl,rfl⟩ := (remains fk).2.1 p
    obtain ⟨rfl,rfl⟩ := (remains tm).2.1 r
    rw [plusOf ci a,plusOf el o,plusOf qu s,plusOf gn t']
    exact .inl (b1 rfl rfl rfl)
  by_cases bad' : (c-i,d-j,e-l,f-k,t-m,q-u,g-n) = (1,1,0,1,0,0,2)
  · simp only [Prod.mk.injEq] at bad'
    obtain ⟨a,b,o,p,r,s,t'⟩ := bad'
    obtain ⟨rfl,rfl⟩ := (remains el).2.1 o
    obtain ⟨rfl,rfl⟩ := (remains tm).2.1 r
    obtain ⟨rfl,rfl⟩ := (remains qu).2.1 s
    rw [plusOf ci a,plusOf dj b,plusOf fk p,plusOf gn t']
    exact .inl (b2 rfl rfl rfl)
  exact .inr ⟨fit,(remains ci).2.2 hc,(remains gn).2.2 hg,by simp [ht],bad,bad'⟩

set_option maxHeartbeats 1200000 in
theorem extend {c d e f t q g i j l k m u n : ℕ}
    (pay : ∃ Q, Chunk (left i j l k m u n) (right i j l k m u n) Q)
    (step : shift c d e f t q g (i,j,l,k,m,u,n))
    (small : Sol (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n)) : Sol c d e f t q g := by
  obtain ⟨Q,h⟩ := pay
  obtain ⟨⟨ci,dj,el,fk,tm,qu,gn⟩,_⟩ := step
  have split (a b : ℕ) (z : b=0 ∨ b<a) (x : ℕ) :
      Multiset.replicate a x = Multiset.replicate (a-b) x + Multiset.replicate b x :=
    by rw [← Multiset.replicate_add, Nat.sub_add_cancel (by omega)]
  have X : left c d e f t q g =
      left (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n) + left i j l k m u n := by
    unfold left
    rw [split c i ci, split d j dj, split e l el, split f k fk]
    ac_rfl
  have Y : right c d e f t q g =
      right (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n) + right i j l k m u n := by
    unfold right
    rw [split t m tm, split q u qu, split g n gn]
    ac_rfl
  intro x hx y hy
  have a : x ∈ left (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n) := by
    simp only [left, Multiset.mem_add,Multiset.mem_replicate] at hx ⊢
    clear * - hx ci dj el fk
    omega
  have b : y ∈ right (c-i) (d-j) (e-l) (f-k) (t-m) (q-u) (g-n) := by
    simp only [right,Multiset.mem_add,Multiset.mem_replicate] at hy ⊢
    clear * - hy tm qu gn
    omega
  obtain ⟨D,v,hv⟩ := small x a y b
  rw [X,Y]
  exact ⟨_,v.append h,Or.inl hv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sums : ∀ z ∈ groups,
    let (c,d,e,f,t,q,g) := z
    0 < c+d+e+f ∧ d+2*e+3*f = 2*(t+q+g) ∧ t+2*q+3*g = 2*(c+d+e+f) := by decide

set_option maxHeartbeats 1400000 in
theorem solve (N : ℕ) : ∀ c d e f t q g, c+d+e+f ≤ N → good c d e f t q g →
    d+2*e+3*f = 2*(t+q+g) → t+2*q+3*g = 2*(c+d+e+f) → Sol c d e f t q g := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c d e f t q g le h r s
    rcases cover c d e f t q g h r s with a | ⟨⟨i,j,l,k,m,u,n⟩,hg,fit⟩
    · exact seedAll _ a
    rcases smaller h hg fit with base|step
    · exact seedAll _ base
    apply extend (i:=i) (j:=j) (l:=l) (k:=k) (m:=m) (u:=u) (n:=n) (payAll _ hg) step
    obtain ⟨⟨ci,dj,el,fk,tm,qu,gn⟩,ha⟩ := step
    obtain ⟨l0,l1,l2⟩ := sums _ hg
    have bci := (remains ci).1
    have bdj := (remains dj).1
    have bel := (remains el).1
    have bfk := (remains fk).1
    have btm := (remains tm).1
    have bqu := (remains qu).1
    have bgn := (remains gn).1
    clear ci dj el fk tm qu gn h fit
    exact ih (c-i+(d-j)+(e-l)+(f-k)) (by omega) _ _ _ _ _ _ _ le_rfl ha (by omega) (by omega)

end Box
namespace G
open Finset Equiv Equiv.Perm
variable {x y : ℕ} {I J : Multiset ℕ}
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

theorem tree {X K : Type} [BEq K] [LawfulBEq K] (k : X → K) (adj : X → X → Bool)
    (S : List X) (z : X → Bool) (hz : ∀ p q, adj p q → k p = k q → z p = z q)
    (check : (S.foldr (fun p (v : Bool × List X) =>
      (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2))
        (true,[])).1 = true) :
    ∀ p ∈ S, ∀ q ∈ S, k p = k q → z p = z q := by
  let step := fun p (v : Bool × List X) =>
    (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2)
  have tail (A : List X) : (A.foldr step (true,[])).2 = A := by
    induction A with
    | nil => rfl
    | cons a A ih => exact congrArg (a :: ·) ih
  change (S.foldr step (true,[])).1 = true at check
  induction S with
  | nil => simp
  | cons a A ih =>
    rw [List.foldr_cons] at check
    change ((A.foldr step (true,[])).1 && ((A.foldr step (true,[])).2.all (fun q => k a != k q) ||
      (A.foldr step (true,[])).2.any (fun q => k a == k q && adj a q))) = true at check
    simp only [tail,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      bne_iff_ne,beq_iff_eq] at check
    specialize ih check.1
    have top (q) (hq : q ∈ A) (e : k a = k q) : z a = z q := by
      obtain ⟨b,hb,eb,ha⟩ := check.2.resolve_left (fun h => h q hq e)
      exact (hz a b ha eb).trans (ih b hb q hq (eb.symm.trans e))
    intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact top _ hq' e
    · exact (top _ hp' e.symm).symm
    exact ih _ hp' _ hq' e

theorem boolChain {a b c : Bool} (h : b ≠ a) (g : c ≠ b) : a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem exSingle {V F : Type} (L : List (Rect V F)) (i : Fin L.length)
    (h : ((L.get i).1 false,(L.get i).2 false) = ((L.get i).1 true,(L.get i).2 true)) :
    O L := by
  let p := (i,false,false)
  let q := (i,true,true)
  refine ⟨Equiv.swap p q,Equiv.swap_apply_self _ _,?_,?_⟩
  · intro a
    by_cases hp : a = p
    · subst a; rw [Equiv.swap_apply_left]; exact h.symm
    by_cases hq : a = q
    · subst a; rw [Equiv.swap_apply_right]; exact h
    rw [Equiv.swap_apply_of_ne_of_ne hp hq]
  rintro ⟨s,hs,ht,hb⟩
  have he := hb p (by simp [p,q])
  rw [Equiv.swap_apply_left] at he
  exact he (boolChain (hs i false false) (ht i false true)).symm

theorem readFull (x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (edges c s r : List ℕ)
    (check :
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u n
    let j := v m
    let d := fun u => (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    univ.val.map d = x ::ₘ A ∧ univ.val.map t = y ::ₘ B ∧
    d i = x ∧ t j = y ∧ (i,j) ∈ C ∧ O L ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0)) * ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : P x y A B := by
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    dsimp only at check
    obtain ⟨hd,ht,hi,hj,hc,ho,he,hcov,htree,h₁,h₂,h₃⟩ := check
    refine ⟨Option (Fin n),Option (Fin m),inferInstance,inferInstance,inferInstance,inferInstance,
      L,fun u v => (u,v) ∈ C,u n,v m,?_,?_,?_,?_,hc,?_,ho⟩
    · simpa only [wt] using hd
    · simpa only [wt] using ht
    · simpa only [wt] using hi
    · simpa only [wt] using hj
    refine ⟨fun u v => Nat.even_iff.mpr (by simpa only [wt] using he u v),hcov,?_,?_,?_⟩
    · intro z hz i j l hp hq
      refine tree Prod.fst _ S (fun p => z p.1 p.2) ?_ h₁ (i,j) ((htree _ hp).1) (i,l) ((htree _ hq).1) rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      subst e
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hf with rfl|rfl <;>
        first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
    · intro z hz j i l hp hq
      refine tree Prod.snd _ R (fun p => z p.1 p.2) ?_ h₂ (i,j) ((htree _ hp).2) (l,j) ((htree _ hq).2) rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      subst f
      rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;>
        first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
    · intro z hz i j k l hp hq
      refine tree (fun _ => ()) _ C (fun p => z p.1 p.2) ?_ h₃ (i,j) hp (k,l) hq rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      trans z (r.1 false) (r.2 false)
      · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
          first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true
      symm
      rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
        first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base424 : P 2 4 (4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [321, 1001, 2102, 2200, 2020, 1312, 1011] [32, 31, 22, 20, 12, 11, 10, 2, 1, 0]
    [32, 31, 22, 20, 12, 11, 10, 2, 1, 0] [32, 12, 22, 2, 31, 11, 1, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base425 : P 2 5 (4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [302, 1012, 2110, 2211, 2001, 1320, 1022] [32, 30, 21, 20, 12, 10, 11, 2, 1, 0]
    [32, 30, 21, 20, 12, 11, 10, 2, 1, 0] [32, 12, 2, 21, 11, 1, 30, 10, 20, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base444 : P 4 4 (2 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [3021, 1301, 2102, 2200, 2320, 1012, 1311] [32, 31, 30, 22, 20, 12, 10, 11, 2, 1]
    [32, 31, 30, 22, 20, 12, 11, 10, 2, 1] [32, 22, 12, 2, 31, 11, 1, 30, 20, 10] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base445 : P 4 5 (2 ::ₘ 4 ::ₘ 4 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [3002, 1312, 2110, 2211, 2301, 1020, 1322] [32, 31, 30, 21, 20, 12, 11, 10, 2, 0]
    [32, 31, 30, 21, 20, 12, 11, 10, 2, 0] [32, 12, 2, 31, 21, 11, 30, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨3,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base525 : P 2 5 (3 ::ₘ 5 ::ₘ 0) (5 ::ₘ 0) := by
  refine readFull _ _ _ _ 2 1
    [210, 1000, 1111, 2110, 1001] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨2,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base535 : P 3 5 (2 ::ₘ 5 ::ₘ 0) (5 ::ₘ 0) := by
  refine readFull _ _ _ _ 2 1
    [2010, 1200, 1111, 110, 1201] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨2,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base555 : P 5 5 (2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  refine readFull _ _ _ _ 2 1
    [1001, 2111, 2200, 201, 2110] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨2,by decide +kernel⟩ (by decide +kernel)

open Box
theorem normal (M : Multiset ℕ) (h : ∀ u ∈ M, 2 ≤ u ∧ u ≤ 5) :
    M = left (M.count 2) (M.count 3) (M.count 4) (M.count 5) 0 0 0 := by
  induction M using Multiset.induction_on with
  | empty => simp [left]
  | @cons i M ih =>
    specialize ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
    have v := h _ (Multiset.mem_cons_self i M)
    unfold left at ih ⊢
    conv_lhs => rw [ih]
    rcases show i=2 ∨ i=3 ∨ i=4 ∨ i=5 from by omega with rfl|rfl|rfl|rfl <;>
      simp only [Multiset.count_cons] <;> norm_num

theorem reroute {a b : ℕ} {K L X Y : Multiset ℕ}
    (p : P a b K L) (eq : a ::ₘ I = X) (eq' : b ::ₘ J = Y)
    (j : a ::ₘ K = X) (j' : b ::ₘ L = Y) : P a b I J := by
  rw [(Multiset.cons_inj_right _).mp (eq.trans j.symm),
    (Multiset.cons_inj_right _).mp (eq'.trans j'.symm)]
  exact p


theorem finish0 (u : x ::ₘ I = left 1 0 3 0 0 1 2) (v : y ::ₘ J = right 1 0 3 0 0 1 2) : P x y I J := by
  have X := Multiset.mem_cons_self x I
  have Y := Multiset.mem_cons_self y J
  rw [u] at X
  rw [v] at Y
  simp only [left,right,Multiset.mem_add,Multiset.mem_replicate] at X Y
  rcases show x=2 ∨ x=4 from by omega with rfl|rfl <;>
    rcases show y=4 ∨ y=5 from by omega with rfl|rfl
  · exact reroute base424 u v (by decide) (by decide)
  · exact reroute base425 u v (by decide) (by decide)
  · exact reroute base444 u v (by decide) (by decide)
  · exact reroute base445 u v (by decide) (by decide)

theorem finish1 (u : x ::ₘ I = left 1 1 0 1 0 0 2) (v : y ::ₘ J = right 1 1 0 1 0 0 2) : P x y I J := by
  have X := Multiset.mem_cons_self x I
  have Y := Multiset.mem_cons_self y J
  rw [u] at X
  rw [v] at Y
  simp only [left,right,Multiset.mem_add,Multiset.mem_replicate] at X Y
  rcases show x=2 ∨ x=3 ∨ x=5 from by omega with rfl|rfl|rfl <;>
    rcases show y=5 from by omega with rfl
  · exact reroute base525 u v (by decide) (by decide)
  · exact reroute base535 u v (by decide) (by decide)
  · exact reroute base555 u v (by decide) (by decide)

set_option maxHeartbeats 1200000 in
theorem box4 (hx : 2 ≤ x) (hy : 4 ≤ y)
    (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, 4 ≤ j)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (hc : 2 ∈ x ::ₘ I) (ht : 5 ∈ y ::ₘ J)
    (u : ∀ z ∈ x ::ₘ I, z ≤ 5) (v : ∀ z ∈ y ::ₘ J, z ≤ 5) :
    P x y I J := by
  have lx : ∀ z ∈ x ::ₘ I, 2 ≤ z := by
    intro z h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hx
    exact hi _ h
  have ly : ∀ z ∈ y ::ₘ J, 4 ≤ z := by
    intro z h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hy
    exact hj _ h
  have X0 := normal _ (fun z h => ⟨lx _ h,u z h⟩)
  have Y0 := normal _ (fun z h => ⟨le_trans (by decide) (ly _ h),v z h⟩)
  rw [Multiset.count_eq_zero_of_notMem (show 2 ∉ y ::ₘ J from fun h => by have := ly _ h; omega)] at Y0
  simp only [left,Multiset.replicate_zero,zero_add] at Y0
  generalize ec : (x ::ₘ I).count 2 = c at X0
  generalize ed : (x ::ₘ I).count 3 = d at X0
  generalize ee : (x ::ₘ I).count 4 = e at X0
  generalize ef : (x ::ₘ I).count 5 = f at X0
  generalize et : (y ::ₘ J).count 3 = t at Y0
  generalize eq : (y ::ₘ J).count 4 = q at Y0
  generalize eg : (y ::ₘ J).count 5 = g at Y0
  have X : x ::ₘ I = left c d e f t q g := X0
  have Y : y ::ₘ J = right c d e f t q g := Y0
  have a : 0 < c := ec ▸ Multiset.count_pos.mpr hc
  have b : 0 < g := eg ▸ Multiset.count_pos.mpr ht
  have ht0 : t = 0 := et.symm.trans (Multiset.count_eq_zero_of_notMem (fun h => by have := ly _ h; omega))
  have cx := congrArg Multiset.card X
  have cy := congrArg Multiset.card Y
  have ux := congrArg Multiset.sum X
  have uy := congrArg Multiset.sum Y
  simp [left,right] at cx cy ux uy
  have r : d+2*e+3*f=2*(t+q+g) := by omega
  have s : t+2*q+3*g=2*(c+d+e+f) := by omega
  by_cases z : (c,d,e,f,t,q,g) = (1,0,3,0,0,1,2)
  · simp only [Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact finish0 X Y
  by_cases w : (c,d,e,f,t,q,g) = (1,1,0,1,0,0,2)
  · simp only [Prod.mk.injEq] at w
    rcases w with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact finish1 X Y
  have h : Full (x ::ₘ I) (y ::ₘ J) := by
    rw [X,Y]
    exact solve (c+d+e+f) c d e f t q g le_rfl ⟨a,b,ht0,z,w⟩ r s
  obtain ⟨Q,k,m⟩ := h _ (Multiset.mem_cons_self _ _) _ (Multiset.mem_cons_self _ _)
  exact k.close m

end G

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H1

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H1.G in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro x y I J _ hx hy hi hj sx sy cx cy mx my
  obtain ⟨b,hb,lb⟩ := cy
  have eq := Nat.le_antisymm (my b hb) lb
  exact box4 hx hy hi hj sx sy cx (eq ▸ hb) mx my
