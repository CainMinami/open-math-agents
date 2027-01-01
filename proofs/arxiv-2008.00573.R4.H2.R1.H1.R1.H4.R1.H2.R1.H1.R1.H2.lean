import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-!
# One digon, triangles and a marked odd degree

Pair the ordinary odd degrees and sort the even ones by the
parity of their half-excess over six. They yield strips ending
at one of three cuts, according to the total excess modulo four.
Reserve a large odd degree or a large even degree and a seven
or nine. The reserved strip makes the prescribed contact. Each
four extra units on the large degree pay for one more two.

This adapts gp10's triangular proof and verifier, based on gp4's
Flux, gp1's strips and xa1's marked formulation.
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
def item (p : ℕ × ℕ) : Bag := {2*(p.1+p.2)+6}+Multiset.replicate p.2 4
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

def highBag (A : Bag) := A.map (fun v => 2*v+6)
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
decreasing_by subst_vars; simp <;> omega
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

def MarkLaunch (l : List Slot) (I J : Bag) (Q : Demand) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∃ hi : ℕ, ∃ z : Env V F, Fit all8 z hi ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Start T (z.cut l) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q

theorem startTag {l : List Slot} {I J : Bag} (h : Launch l I J) :
    MarkLaunch l I J ∅ := by
  intro V F _ _ _ _ d t M N hm hn ex ey
  obtain ⟨hi,z,f,T,R,r,s,u,n,b,h,k⟩ := h V F d t M N hm hn ex ey
  exact ⟨hi,z,f,T,R,r,s,u,n,b,h,k,by simp [Covers]⟩

theorem MarkLaunch.more {l m : List Slot} {I J K L : Bag}
    {Q W : Demand} (h : MarkLaunch l I J Q) (g : Path l m all8 all8 K L W) : MarkLaunch m (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ _ _ d t M N hm hn ex ey
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,x,hx,T,R,r,s,u,nd,bR,hr,hs,C1⟩ := h V F d t a p ha hb ea eb
  obtain ⟨hi,mh,z,fz,s2⟩ := g V F d t c e hc he ec ee mid x hx
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',C2⟩ := s2 x (fun _ _ => ⟨rfl,rfl,rfl⟩)
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun i x => x.1.1.2 = i) hs hs'
  have fw : Fit all8 w hi := by
    unfold Fit at *
    exact ⟨fun i a => (hw i a).2.2.symm ▸ fz.1 i a,
      fun i a j b e => fz.2 i a j b (((hw i a).2.2.symm.trans e).trans (hw j b).2.2)⟩
  refine ⟨hi,w,fw,T++U,R+S,v,f,?_,?_,?_,hv,hf,C1.append C2⟩
  · rw [ev,ef]; exact u.next u'
  · rw [Multiset.nodup_add]
    exact ⟨nd,nd',Multiset.disjoint_left.mpr fun {i} h k => (Nat.not_lt.mpr (bS i k).1) (bR i h)⟩
  · intro i h
    rcases Multiset.mem_add.mp h with h|h
    · exact lt_of_lt_of_le (bR i h) mh
    · exact (bS i h).2
theorem MarkLaunch.close {l : List Slot} {x y : ℕ} {I J : Bag}
    {Q : Demand} (h : MarkLaunch l (x ::ₘ I) (y ::ₘ J) Q) (hc : Stop l)
    (hq : (x,y) ∈ Q) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have vx : Nonempty (Fin (x ::ₘ I).toList.length) := ⟨⟨0,by simp⟩⟩
  have vy : Nonempty (Fin (y ::ₘ J).toList.length) := ⟨⟨0,by simp⟩⟩
  obtain ⟨hi,z,_,T,R,r,s,u,nd,bR,hr,hs,c⟩ := h _ _ d t _ _ univ.nodup univ.nodup ed et
  obtain ⟨U,S,g,ns,bS⟩ := hc z hi
  have nd' : (R+S).Nodup := Multiset.nodup_add.mpr ⟨nd,ns,Multiset.disjoint_left.mpr
    fun {i} a b => (Nat.not_lt.mpr (bS i b)) (bR i a)⟩
  have web := Start.web (d:=d) (t:=t) (r:=r) (s:=s) u g nd'
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  have ex : univ.val.map d = d i ::ₘ I := ed.trans (by rw [ei])
  have ey : univ.val.map t = t j ::ₘ J := et.trans (by rw [ej])
  obtain ⟨q,hq,a,b,r,s⟩ := touch
  exact ei ▸ ej ▸ web.marked ⟨q,List.mem_append_left _ hq,a,b,r,s⟩ ex ey

def wanted (x : ℕ) : Demand := {q | q ∈ ([(x,2)] : List (ℕ × ℕ))}
theorem paid (z : ℕ) (s : z ≤ 5) {l m : List Slot} {a b : Mask} {I J : List ℕ} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (ok : hits [(z,2)] (record L p).add (record L p).emit)
    (extra : ∀ i ∈ (record L p).add, (i.white,i.name) = x → 6 ≤ i.deg)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J) :
    Path l m a b I J (wanted z) := by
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
  refine offer (u:=u) run low own (clear_raised d valid) ?_
  intro pt hp
  obtain ⟨v,hv,f,hf,hx,hy,t⟩ := ok pt hp
  have m : pt=(z,2) := by simpa [wanted] using hp
  subst pt
  change v.deg = z at hx
  change f.deg = 2 at hy
  rw [blacks,List.mem_filter] at hv
  rw [whites,List.mem_filter] at hf
  have q (i : New) (hi : i ∈ (record L p).add) (lt : i.deg ≤ 5) :
      (New.raiseBy d i).deg = i.deg := by
    have n : (i.white,i.name) ≠ x := by
      intro eq
      have := extra i hi eq
      omega
    simp [New.raiseBy,d,inflate,n]
  refine ⟨New.raiseBy d v,List.mem_filter.mpr ⟨List.mem_map_of_mem hv.1,hv.2⟩,
    New.raiseBy d f,List.mem_filter.mpr ⟨List.mem_map_of_mem hf.1,hf.2⟩,
    (q v hv.1 (by omega)).trans hx,(q f hf.1 (by omega)).trans hy,t⟩

def Still (x : ℕ) (l : List Slot) (I : Bag) :=
  MarkLaunch l I (2 ::ₘ Multiset.replicate (2*I.card) 3) (wanted x)
def Trail (x : ℕ) (l m : List Slot) (I : Bag) :=
  Path l m all8 all8 I (2 ::ₘ Multiset.replicate (2*I.card) 3) (wanted x)
def Closed (x : ℕ) (I : Bag) := ∃ l, Stop l ∧ Still x l I

theorem Closed.real {x : ℕ} {I J : Bag} (h : Closed x (x ::ₘ I))
    (hy : ∀ j ∈ J, j=3) (len : 2*(I.card+1) = J.card) : P x 2 I J := by
  obtain ⟨l,s,k⟩ := h
  unfold Still at k
  rw [Multiset.card_cons,len,← Multiset.eq_replicate_of_mem hy] at k
  exact k.close s (by simp [wanted])

theorem Still.join {x : ℕ} {l m : List Slot} {I J : Bag}
    (h : Still x l I) (k : Step l m J) : Still x m (I+J) := by
  unfold Still at *
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add,← Multiset.cons_add]
  simpa only [Set.union_empty] using h.more k

theorem Ready.trail {x : ℕ} {l m : List Slot} {I J : Bag}
    (h : Ready l I) (k : Trail x l m J) : Still x m (I+J) := by
  unfold Still
  unfold Ready at h
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add,← Multiset.add_cons]
  simpa only [Set.empty_union] using (startTag h).more k

theorem Trail.before {x : ℕ} {l m s : List Slot} {I J : Bag}
    (h : Trail x m s J) (k : Step l m I) : Trail x l s (I+J) := by
  unfold Trail at *
  unfold Step Open3 at k
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add,← Multiset.add_cons]
  simpa only [Set.empty_union] using k.append h

def Finish (x : ℕ) (I : Bag) :=
  ∃ l, (l=A0 ∨ l=B 0) ∧ Trail x A0 l I ∧ Still x l I
def Exit (x : ℕ) (l : List Slot) (I : Bag) :=
  ∃ m, Stop m ∧ Trail x l m I
def PairExit (x : ℕ) (I : Bag) := Exit x (gate 2) I ∧ Exit x (B 1) I

theorem ending {x : ℕ} {l : List Slot} {I J : Bag}
    (h : Stage A0 l I) {m : List Slot} (k : Trail x l m J)
    (s : m=A0 ∨ m=B 0) : Finish x (I+J) :=
  ⟨m,s,k.before h.1,h.2.trail k⟩

theorem castTrail {x : ℕ} {l m : List Slot} {I J K : Bag}
    (h : Path l m all8 all8 I J (wanted x)) (a : I=K)
    (b : J=2 ::ₘ Multiset.replicate (2*I.card) 3) : Trail x l m K := by
  unfold Trail
  rwa [← a,← b]
set_option maxHeartbeats 1600000 in
theorem stripDLCClast : Path (gate 5) A0 all8 all8 ([3] : List ℕ) ([2, 3, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 5) (A0.rotate 0) all8 all8 [3] [2, 3, 3] [(3,2)]
    (replacement [0, 35] [105, 106]) [2145, 3072, 2, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripDLCC (n : ℕ) : Finish 3 ({3} + {4*n+11} + Multiset.replicate (n+0) 2) := by
  have lead := (beginA (4*n+5)).more (payA 5 n)
  have q : Trail 3 (gate 5) A0 ([3] : List ℕ) :=
    castTrail stripDLCClast rfl (by decide)
  have h := ending lead q (Or.inl rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_succ,← Multiset.singleton_add]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripDNCEClast : Path (gate 5) A0 all8 all8 ([3] : List ℕ) ([2, 3, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 5) (A0.rotate 0) all8 all8 [3] [2, 3, 3] [(3,2)]
    (replacement [0, 35] [105, 106]) [2145, 3072, 2, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDNCECfirst (n : ℕ) : Path (gate 2) (gate (n+5)) all8 all8 ([n+13,2] : List ℕ)
    ([3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(gate 2)) (m:=gate (n+5)) (a:=all8) (b:=all8) (I:=[n+13,2]) (J:=[3, 3, 3, 3])
    (false,32) n (gate 2) [3489, 3074, 3138, 1, 2, 3072] (replacement [32, 37] [111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDNCEC (n : ℕ) : Exit 3 (gate 2) ({3} + {4*n+13} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDNCECfirst (4*n)).append (payA 5 n)).append stripDNCEClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDNCFCBClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDNCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+4)) all8 all8 ([n+13,3] : List ℕ)
    ([3, 3, 2, 3, 3] : List ℕ) (wanted 3) :=
  paid 3 (by decide) (l:=(B 1)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[n+13,3]) (J:=[3, 3, 2, 3, 3])
    (false,32) n (B 1) [417, 3074, 3074, 2145, 3076, 1, 2, 3072] (replacement [32, 39] [117, 118])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDNCFCBC (n : ℕ) : Exit 3 (B 1) ({3} + {4*n+13} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDNCFCBCfirst (4*n)).append (payA 4 n)).append stripDNCFCBClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDHKCClast : Path (gate 4) (B 0) all8 all8 ([7, 3] : List ℕ) ([3, 3, 3, 2, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 4) ((B 0).rotate 0) all8 all8 [7, 3] [3, 3, 3, 2, 3] [(3,2)]
    (replacement [32, 37, 0, 33] [111, 112, 99, 100]) [3297, 3074, 3170, 2050, 5, 3074] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripDHKCC (n : ℕ) : Finish 3 ({3} + {4*n+10} + {7} + Multiset.replicate (n+0) 2) := by
  have lead := (beginA (4*n+4)).more (payA 4 n)
  have q : Trail 3 (gate 4) (B 0) ([7, 3] : List ℕ) :=
    castTrail stripDHKCClast rfl (by decide)
  have h := ending lead q (Or.inr rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripDHMCEClast : Path (gate 4) (B 0) all8 all8 ([7, 3] : List ℕ) ([3, 3, 3, 2, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 4) ((B 0).rotate 0) all8 all8 [7, 3] [3, 3, 3, 2, 3] [(3,2)]
    (replacement [32, 37, 0, 33] [111, 112, 99, 100]) [3297, 3074, 3170, 2050, 5, 3074] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDHMCECfirst (n : ℕ) : Path (gate 2) (gate (n+4)) all8 all8 ([n+12,2] : List ℕ)
    ([3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(gate 2)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[n+12,2]) (J:=[3, 3, 3, 3])
    (false,32) n (gate 2) [3457, 3074, 3138, 1, 2, 3072] (replacement [32, 37] [111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDHMCEC (n : ℕ) : Exit 3 (gate 2) ({3} + {4*n+12} + {7} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDHMCECfirst (4*n)).append (payA 4 n)).append stripDHMCEClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨(B 0),stopDB,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDHMCFCBClast : Path (gate 5) A0 all8 all8 ([3] : List ℕ) ([2, 3, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 5) (A0.rotate 0) all8 all8 [3] [2, 3, 3] [(3,2)]
    (replacement [0, 35] [105, 106]) [2145, 3072, 2, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDHMCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+5)) all8 all8 ([7,n+12,2] : List ℕ)
    ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(B 1)) (m:=gate (n+5)) (a:=all8) (b:=all8) (I:=[7,n+12,2]) (J:=[3, 3, 3, 3, 3, 3])
    (false,35) n (B 1) [225, 3072, 3074, 3457, 3076, 3140, 1, 4, 3, 3072] (replacement [35, 41] [123, 124])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDHMCFCBC (n : ℕ) : Exit 3 (B 1) ({3} + {4*n+12} + {7} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDHMCFCBCfirst (4*n)).append (payA 5 n)).append stripDHMCFCBClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDJKCEClast : Path (gate 2) A0 all8 all8 ([9, 3] : List ℕ) ([3, 3, 2, 3, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 2) (A0.rotate 0) all8 all8 [9, 3] [3, 3, 2, 3, 3] [(3,2)]
    (replacement [32, 38] [114, 115]) [3361, 3074, 2145, 3076, 1, 1, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDJKCECfirst (n : ℕ) : Path (gate 2) (gate (n+2)) all8 all8 ([n+10,2] : List ℕ)
    ([3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(gate 2)) (m:=gate (n+2)) (a:=all8) (b:=all8) (I:=[n+10,2]) (J:=[3, 3, 3, 3])
    (false,32) n (gate 2) [3393, 3074, 3138, 1, 2, 3072] (replacement [32, 37] [111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDJKCEC (n : ℕ) : Exit 3 (gate 2) ({3} + {4*n+10} + {9} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDJKCECfirst (4*n)).append (payA 2 n)).append stripDJKCEClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDJKCFCBClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripDJKCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+4)) all8 all8 ([9,3,n+10] : List ℕ)
    ([3, 3, 3, 2, 3, 3, 3] : List ℕ) (wanted 3) :=
  paid 3 (by decide) (l:=(B 1)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[9,3,n+10]) (J:=[3, 3, 3, 2, 3, 3, 3])
    (false,40) n (B 1) [289, 3074, 3074, 3171, 2052, 0, 3, 3072, 3392, 2, 3072] (replacement [40, 42] [126, 127])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripDJKCFCBC (n : ℕ) : Exit 3 (B 1) ({3} + {4*n+10} + {9} + Multiset.replicate (n+1) 2) := by
  have h := ((stripDJKCFCBCfirst (4*n)).append (payA 4 n)).append stripDJKCFCBClast
  simp only [Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripDJMCCClast : Path (gate 6) A0 all8 all8 ([2, 9, 3] : List ℕ) ([3, 3, 3, 3, 2, 3, 3] : List ℕ) (wanted 3) := by
  have h := @frozen_sound (gate 6) (A0.rotate 0) all8 all8 [2, 9, 3] [3, 3, 3, 3, 2, 3, 3] [(3,2)]
    (replacement [35, 41] [123, 124]) [3137, 2, 3072, 3360, 3074, 2147, 3072, 4, 3, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripDJMCCC (n : ℕ) : Finish 3 ({3} + {4*n+12} + {9} + Multiset.replicate (n+1) 2) := by
  have lead := (beginA (4*n+6)).more (payA 6 n)
  have q : Trail 3 (gate 6) A0 ([2, 9, 3] : List ℕ) :=
    castTrail stripDJMCCClast rfl (by decide)
  have h := ending lead q (Or.inl rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_succ,← Multiset.singleton_add]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripFLCEClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFLCECfirst (n : ℕ) : Path (gate 2) (gate (n+4)) all8 all8 ([5,n+11] : List ℕ)
    ([2, 3, 3, 3, 3] : List ℕ) (wanted 5) :=
  paid 5 (by decide) (l:=(gate 2)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[5,n+11]) (J:=[2, 3, 3, 3, 3])
    (false,35) n (gate 2) [2209, 3072, 3074, 355, 3074, 2, 3072] (replacement [35, 38] [114, 115])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFLCEC (n : ℕ) : Exit 5 (gate 2) ({5} + {4*n+11} + Multiset.replicate (n+1) 2) := by
  have h := ((stripFLCECfirst (4*n)).append (payA 4 n)).append stripFLCEClast
  simp only [Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripFLCFCBClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFLCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+4)) all8 all8 ([5,n+11] : List ℕ)
    ([2, 3, 3, 3, 3] : List ℕ) (wanted 5) :=
  paid 5 (by decide) (l:=(B 1)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[5,n+11]) (J:=[2, 3, 3, 3, 3])
    (false,36) n (B 1) [161, 2048, 3072, 3074, 353, 3072, 1, 3072] (replacement [36, 39] [117, 118])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFLCFCBC (n : ℕ) : Exit 5 (B 1) ({5} + {4*n+11} + Multiset.replicate (n+1) 2) := by
  have h := ((stripFLCFCBCfirst (4*n)).append (payA 4 n)).append stripFLCFCBClast
  simp only [Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripFNCCClast : Path (gate 7) A0 all8 all8 ([5, 2] : List ℕ) ([2, 3, 3, 3, 3] : List ℕ) (wanted 5) := by
  have h := @frozen_sound (gate 7) (A0.rotate 0) all8 all8 [5, 2] [2, 3, 3, 3, 3] [(5,2)]
    (replacement [0, 38] [114, 115]) [2209, 3072, 3074, 3137, 4, 0, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripFNCCC (n : ℕ) : Finish 5 ({5} + {4*n+13} + Multiset.replicate (n+1) 2) := by
  have lead := (beginA (4*n+7)).more (payA 7 n)
  have q : Trail 5 (gate 7) A0 ([5, 2] : List ℕ) :=
    castTrail stripFNCCClast rfl (by decide)
  have h := ending lead q (Or.inl rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_succ,← Multiset.singleton_add]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripFHKCEClast : Path (gate 2) A0 all8 all8 ([5, 7] : List ℕ) ([2, 3, 3, 3, 3] : List ℕ) (wanted 5) := by
  have h := @frozen_sound (gate 2) (A0.rotate 0) all8 all8 [5, 7] [2, 3, 3, 3, 3] [(5,2)]
    (replacement [35, 38] [114, 115]) [2209, 3072, 3074, 227, 3074, 2, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFHKCECfirst (n : ℕ) : Path (gate 2) (gate (n+2)) all8 all8 ([n+10,2] : List ℕ)
    ([3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(gate 2)) (m:=gate (n+2)) (a:=all8) (b:=all8) (I:=[n+10,2]) (J:=[3, 3, 3, 3])
    (false,32) n (gate 2) [3393, 3074, 3138, 1, 2, 3072] (replacement [32, 37] [111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFHKCEC (n : ℕ) : Exit 5 (gate 2) ({5} + {4*n+10} + {7} + Multiset.replicate (n+1) 2) := by
  have h := ((stripFHKCECfirst (4*n)).append (payA 2 n)).append stripFHKCEClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripFHKCFCBClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFHKCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+4)) all8 all8 ([5,7,n+10] : List ℕ)
    ([2, 3, 3, 3, 3, 3, 3] : List ℕ) (wanted 5) :=
  paid 5 (by decide) (l:=(B 1)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[5,7,n+10]) (J:=[2, 3, 3, 3, 3, 3, 3])
    (false,40) n (B 1) [161, 2048, 3072, 3074, 225, 3072, 1, 3072, 3393, 1, 3072] (replacement [40, 42] [126, 127])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFHKCFCBC (n : ℕ) : Exit 5 (B 1) ({5} + {4*n+10} + {7} + Multiset.replicate (n+1) 2) := by
  have h := ((stripFHKCFCBCfirst (4*n)).append (payA 4 n)).append stripFHKCFCBClast
  simp only [Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripFHMCCClast : Path (gate 6) A0 all8 all8 ([7, 5, 2] : List ℕ) ([3, 3, 2, 3, 3, 3, 3] : List ℕ) (wanted 5) := by
  have h := @frozen_sound (gate 6) (A0.rotate 0) all8 all8 [7, 5, 2] [3, 3, 2, 3, 3, 3, 3] [(5,2)]
    (replacement [0, 41] [123, 124]) [3297, 3074, 2210, 3074, 3076, 3136, 1, 4, 3, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripFHMCCC (n : ℕ) : Finish 5 ({5} + {4*n+12} + {7} + Multiset.replicate (n+1) 2) := by
  have lead := (beginA (4*n+6)).more (payA 6 n)
  have q : Trail 5 (gate 6) A0 ([7, 5, 2] : List ℕ) :=
    castTrail stripFHMCCClast rfl (by decide)
  have h := ending lead q (Or.inl rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_succ,← Multiset.singleton_add]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripFJKCCClast : Path (gate 4) A0 all8 all8 ([5, 9, 2] : List ℕ) ([2, 3, 3, 3, 3, 3, 3] : List ℕ) (wanted 5) := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [5, 9, 2] [2, 3, 3, 3, 3, 3, 3] [(5,2)]
    (replacement [35, 41] [123, 124]) [2209, 3072, 3074, 3361, 3076, 3137, 6, 5, 1, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
theorem stripFJKCCC (n : ℕ) : Finish 5 ({5} + {4*n+10} + {9} + Multiset.replicate (n+1) 2) := by
  have lead := (beginA (4*n+4)).more (payA 4 n)
  have q : Trail 5 (gate 4) A0 ([5, 9, 2] : List ℕ) :=
    castTrail stripFJKCCClast rfl (by decide)
  have h := ending lead q (Or.inl rfl)
  convert h using 1
  simp only [coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_succ,← Multiset.singleton_add]
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add]
  omega

set_option maxHeartbeats 1600000 in
theorem stripFJMCCEClast : Path (gate 4) A0 all8 all8 ([5, 9, 2] : List ℕ) ([2, 3, 3, 3, 3, 3, 3] : List ℕ) (wanted 5) := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [5, 9, 2] [2, 3, 3, 3, 3, 3, 3] [(5,2)]
    (replacement [35, 41] [123, 124]) [2209, 3072, 3074, 3361, 3076, 3137, 6, 5, 1, 3072] (by decide)
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFJMCCECfirst (n : ℕ) : Path (gate 2) (gate (n+4)) all8 all8 ([n+12,2] : List ℕ)
    ([3, 3, 3, 3] : List ℕ) ∅ :=
  flex (l:=(gate 2)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[n+12,2]) (J:=[3, 3, 3, 3])
    (false,32) n (gate 2) [3457, 3074, 3138, 1, 2, 3072] (replacement [32, 37] [111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFJMCCEC (n : ℕ) : Exit 5 (gate 2) ({5} + {4*n+12} + {9} + Multiset.replicate (n+2) 2) := by
  have h := ((stripFJMCCECfirst (4*n)).append (payA 4 n)).append stripFJMCCEClast
  simp only [Set.empty_union,Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega

set_option maxHeartbeats 1600000 in
theorem stripFJMCCFCBClast : Path (gate 4) A0 all8 all8 ([2] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (gate 4) (A0.rotate 0) all8 all8 [2] [3, 3] []
    (replacement [0, 34] [102, 103]) [3137, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact Path.turn h (List.rotate_perm _ _)
set_option maxHeartbeats 2200000 in
theorem stripFJMCCFCBCfirst (n : ℕ) : Path (B 1) (gate (n+4)) all8 all8 ([5,9,n+12,2] : List ℕ)
    ([2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) (wanted 5) :=
  paid 5 (by decide) (l:=(B 1)) (m:=gate (n+4)) (a:=all8) (b:=all8) (I:=[5,9,n+12,2]) (J:=[2, 3, 3, 3, 3, 3, 3, 3, 3])
    (false,40) n (B 1) [161, 2048, 3072, 3074, 289, 3072, 1, 3072, 3457, 3074, 3136, 1, 1, 3072] (replacement [40, 45] [135, 136])
    (by decide) (by decide) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem stripFJMCCFCBC (n : ℕ) : Exit 5 (B 1) ({5} + {4*n+12} + {9} + Multiset.replicate (n+2) 2) := by
  have h := ((stripFJMCCFCBCfirst (4*n)).append (payA 4 n)).append stripFJMCCFCBClast
  simp only [Set.union_empty] at h
  refine ⟨A0,stopCC,castTrail h ?_ ?_⟩
  · simp only [coe_push,coe_empty,add_zero,Multiset.replicate_succ,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
      Nat.mul_add,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add]
    omega


def Pose (M : Bag) := M=0 ∨ Ready A0 M
def Base (I : Bag) :=
  ∃ M N, I=M+N ∧ Pose M ∧ Opt Z N
def Raised (I : Bag) := Ready (gate 2) I ∨ Ready (B 1) I
def Packed (I : Bag) :=
  (∃ n, I.sum=6*I.card+4*n ∧ Base (put I n)) ∨
  (∃ n, I.sum=6*I.card+4*n+2 ∧ Raised (put I n))

theorem Pose.stage {M N : Bag} {l : List Slot} (p : Pose M) (h : Stage A0 l N) :
    Ready l (M+N) := by
  rcases p with rfl|p
  · rw [zero_add]
    exact h.2
  exact p.join h.1

theorem makePose {M N : Bag} (g : Go M) (z : Opt Z N) : Pose (M+N) := by
  rcases z with rfl|z
  · rw [add_zero]
    rcases g with rfl|g
    · exact Or.inl rfl
    exact Or.inr g.2
  rw [add_comm]
  right
  rcases g with rfl|g
  · rw [add_zero]
    exact z.2.2
  exact z.2.2.join g.1

theorem Rise {I : Bag} (p : Rem I 1) : Raised I := by
  obtain ⟨M,N,L,rfl,g,z,⟨k,_⟩|⟨_,e⟩⟩ := p
  · contradiction
  exact .inr ((makePose g z).stage e.1)

theorem BaseOf {I : Bag} (p : Rem I 0) : Pose I := by
  obtain ⟨M,N,L,rfl,g,z,⟨_,rfl⟩|⟨k,_⟩⟩ := p
  · rw [add_zero]
    exact makePose g z
  contradiction

def special (v : ℕ) : Bag := {2*(2*v+1)+6}+Multiset.replicate v 2
theorem riseOdd (v : ℕ) : Stage A0 (gate 2) (special v) := by
  unfold special
  rw [show 2*(2*v+1) = 4*v+2 by omega]
  exact (beginA (4*v+2)).more (payA 2 v)

theorem mergeOdd {I : Bag} (p : Rem I 1) (v : ℕ) :
    Base (I+special v+{2}) := by
  obtain ⟨M,N,L,rfl,g,z,⟨k,_⟩|⟨_,e⟩⟩ := p
  · contradiction
  have r := (oddStart v).join e.2
  refine ⟨special v+(L+{2})+M,N,by ac_rfl,.inr ?_,z⟩
  rcases g with rfl|g
  · rw [add_zero]; exact r
  exact r.join g.1

theorem pack (A I : Bag) (h : OddHigh I) (par : I.sum%2=0) :
    Packed (highBag A+I) := by
  obtain ⟨n,r,t,p⟩ := foldOdd I h par
  have small := p.small
  by_cases a : A.sum%2=0
  · have g := p.addGo (bundle A (A.sum/2) (by omega))
    have e : put (highBag A+I) (A.sum/2+n) = evenPack A (A.sum/2) + put I n := by
      unfold evenPack put
      rw [Multiset.replicate_add]
      ac_rfl
    have s := sumHigh A
    have c : (highBag A).card = A.card := by simp [highBag]
    rcases show r=0 ∨ r=1 by omega with rfl|rfl
    · refine .inl ⟨A.sum/2+n,?_,?_⟩
      · rw [Multiset.sum_add,Multiset.card_add]
        exact show (highBag A).sum+I.sum=6*((highBag A).card+I.card)+4*(A.sum/2+n) by omega
      rw [e]
      exact ⟨_,0,(add_zero _).symm,BaseOf g,.inl rfl⟩
    refine .inr ⟨A.sum/2+n,?_,?_⟩
    · rw [Multiset.sum_add,Multiset.card_add]; omega
    rw [e]
    exact Rise g
  obtain ⟨v,D,rfl⟩ := oddOne (A:=A) (by omega)
  rw [Multiset.sum_cons] at a
  have g := p.addGo (bundle D (D.sum/2) (by omega))
  have s := sumHigh D
  have c : (highBag D).card = D.card := by simp [highBag]
  let m := D.sum/2+n+v
  have w : highBag ((2*v+1) ::ₘ D) = {2*(2*v+1)+6} + highBag D := by
    simp only [highBag,Multiset.map_cons,Multiset.singleton_add]
  have e : put (highBag ((2*v+1) ::ₘ D)+I) m =
      evenPack D (D.sum/2)+put I n+special v := by
    unfold evenPack special put m
    rw [w,Multiset.replicate_add,Multiset.replicate_add]
    ac_rfl
  rcases show r=0 ∨ r=1 by omega with rfl|rfl
  · refine .inr ⟨m,?_,?_⟩
    · simp only [w,Multiset.sum_add,Multiset.sum_singleton,Multiset.card_add,Multiset.card_singleton]
      unfold m
      omega
    rw [e]
    exact .inl ((BaseOf g).stage (riseOdd v))
  refine .inl ⟨m+1,?_,?_⟩
  · simp only [w,Multiset.sum_add,Multiset.sum_singleton,Multiset.card_add,Multiset.card_singleton]
    unfold m
    omega
  have q : ∀ K : Bag, put K (m+1) = put K m + {2} := by
    intro K
    rw [put,put,Multiset.replicate_succ,← Multiset.singleton_add]
    ac_rfl
  rw [q,e]
  exact mergeOdd g v

theorem absorb {x : ℕ} {I M : Bag} (p : Base M) (f : Finish x I) :
    Closed x (M+I) := by
  obtain ⟨A,N,rfl,g,z⟩ := p
  obtain ⟨l,s,h,k⟩ := f
  have u : Still x l (A+I) := by
    rcases g with rfl|g
    · rw [zero_add]; exact k
    exact g.trail h
  rw [show A+N+I=A+I+N by ac_rfl]
  rcases z with rfl|z
  · rw [add_zero]
    exact ⟨l,by rcases s with rfl|rfl; exact stopCC; exact stopDB,u⟩
  rcases s with rfl|rfl
  · exact ⟨_,stopDB,u.join z.1.1⟩
  exact ⟨_,stopCC,u.join z.2.1⟩

theorem absorb2 {x : ℕ} {I M : Bag} (p : Raised M) (f : PairExit x I) :
    Closed x (M+I) := by
  rcases p with p|p
  · obtain ⟨m,s,k⟩ := f.1
    exact ⟨m,s,p.trail k⟩
  obtain ⟨m,s,k⟩ := f.2
  exact ⟨m,s,p.trail k⟩

theorem splitHigh (H : Bag) (h : ∀ i ∈ H, 7 ≤ i) :
    ∃ A I, H = highBag A + I ∧ OddHigh I := by
  induction H using Multiset.induction_on with
  | empty =>
    refine ⟨0,0,by simp [highBag],?_⟩
    simp [OddHigh]
  | @cons i H ih =>
    obtain ⟨A,I,e,g⟩ := ih (fun i p => h i (Multiset.mem_cons_of_mem p))
    have m := h i (Multiset.mem_cons_self _ _)
    by_cases v : i%2=0
    · refine ⟨(i/2-3) ::ₘ A,I,?_,g⟩
      rw [e,highBag,highBag,Multiset.map_cons,Multiset.cons_add,show 2*(i/2-3)+6=i by omega]
    refine ⟨A,i ::ₘ I,by rw [e,Multiset.add_cons],?_⟩
    intro j p
    rcases Multiset.mem_cons.mp p with rfl|p
    · exact ⟨m,by omega⟩
    exact g _ p

theorem splitLow (I : Bag) (h : ∀ i ∈ I, i=2 ∨ 7 ≤ i) :
    ∃ H c, I = put H c ∧ (∀ i ∈ H, 7 ≤ i) := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [put],by simp⟩
  | @cons i I ih =>
    obtain ⟨H,c,e,g⟩ := ih (fun i p => h i (Multiset.mem_cons_of_mem p))
    rcases h i (Multiset.mem_cons_self _ _) with rfl|v
    · exact ⟨H,c+1,by rw [e,put,put,Multiset.replicate_succ,Multiset.add_cons],g⟩
    refine ⟨i ::ₘ H,c,by rw [e,put,put,Multiset.cons_add],?_⟩
    intro j p
    rcases Multiset.mem_cons.mp p with rfl|p
    · exact v
    exact g _ p

theorem packAll {H : Bag} (h : ∀ i ∈ H, 7 ≤ i) (par : H.sum%2=0) : Packed H := by
  obtain ⟨A,I,rfl,g⟩ := splitHigh H h
  rw [Multiset.sum_add,sumHigh] at par
  exact pack A I g (by omega)

theorem combine {H K : Bag} {x c : ℕ} (h : ∀ i ∈ H, 7 ≤ i)
    (s : K.sum+H.sum=6*(K.card+H.card)+2+4*c)
    (z : (K.sum=6*K.card+2 ∧ Finish x K) ∨
      (K.sum=6*K.card ∧ PairExit x K)) : Closed x (K+put H c) := by
  have par : H.sum%2=0 := by rcases z with ⟨v,_⟩|⟨v,_⟩ <;> omega
  rcases packAll h par with ⟨n,t,p⟩|⟨n,t,p⟩
  · rcases z with ⟨e,f⟩|⟨e,f⟩
    · rw [show c=n by omega,add_comm]
      exact absorb p f
    omega
  rcases z with ⟨e,f⟩|⟨e,f⟩
  · omega
  rw [show c=n by omega,add_comm]
  exact absorb2 p f

theorem oddMem {H : Bag} (h : H.sum%2=1) : ∃ i ∈ H, i%2=1 := by
  obtain ⟨v,L,rfl⟩ := oddOne (A:=H) h
  exact ⟨_,Multiset.mem_cons_self _ _,by omega⟩

theorem runDL (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+5) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+11} + put H c) := by
  have l : n+0 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+11} + Multiset.replicate (n+0) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripDLCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runDNC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+13} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+13} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripDNCEC n,stripDNCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runDHK (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+5) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+10} + {7} + put H c) := by
  have l : n+0 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+10} + {7} + Multiset.replicate (n+0) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripDHKCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runDHMC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+12} + {7} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+12} + {7} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripDHMCEC n,stripDHMCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runDJKC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+10} + {9} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+10} + {9} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripDJKCEC n,stripDJKCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runDJMC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+9) + H.sum = 6*H.card + 5 + 4*c) :
    Closed 3 ({3} + {4*n+12} + {9} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 3 (({3} + {4*n+12} + {9} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripDJMCCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFLC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+5) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+11} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+11} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripFLCEC n,stripFLCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFNC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+13} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+13} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripFNCCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFHKC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+5) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+10} + {7} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+10} + {7} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripFHKCEC n,stripFHKCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFHMC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+12} + {7} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+12} + {7} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripFHMCCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFJKC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+7) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+10} + {9} + put H c) := by
  have l : n+1 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+10} + {9} + Multiset.replicate (n+1) 2) + put H d) := by
    refine combine h ?_ (Or.inl ⟨?_,stripFJKCCC n⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem runFJMCC (H : Bag) (n c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (s : (4*n+9) + H.sum = 6*H.card + 3 + 4*c) :
    Closed 5 ({5} + {4*n+12} + {9} + put H c) := by
  have l : n+2 ≤ c := by
    have q : 7*H.card ≤ H.sum := by
      clear s
      induction H using Multiset.induction_on with
      | empty => simp
      | @cons i H ih =>
        have := h i (Multiset.mem_cons_self _ _)
        have := ih (fun i q => h i (Multiset.mem_cons_of_mem q))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have f : Closed 5 (({5} + {4*n+12} + {9} + Multiset.replicate (n+2) 2) + put H d) := by
    refine combine h ?_ (Or.inr ⟨?_,⟨stripFJMCCEC n,stripFJMCCFCBC n⟩⟩)
    · simp [Multiset.sum_replicate]; omega
    · simp [Multiset.sum_replicate]; omega
  rw [e,put,Multiset.replicate_add]
  unfold put at f
  convert f using 1
  ac_rfl

theorem handle30 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=1)
    (s : i+0+H.sum=6*H.card+11+4*c) :
    Closed 3 ({3} + {i} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+11) ∨ (∃ n : ℕ, i=4*n+13) by
    by_cases k : i%4=3
    · exact Or.inl ⟨(i-11)/4,by omega⟩
    exact Or.inr ⟨(i-13)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runDL H n c h (by omega)
  exact runDNC H n c h (by omega)

theorem handle31 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=0)
    (s : i+1+H.sum=6*H.card+11+4*c) :
    Closed 3 ({3} + {i} + {7} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+10) ∨ (∃ n : ℕ, i=4*n+12) by
    by_cases k : i%4=2
    · exact Or.inl ⟨(i-10)/4,by omega⟩
    exact Or.inr ⟨(i-12)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runDHK H n c h (by omega)
  exact runDHMC H n c h (by omega)

theorem handle33 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=0)
    (s : i+3+H.sum=6*H.card+11+4*c) :
    Closed 3 ({3} + {i} + {9} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+10) ∨ (∃ n : ℕ, i=4*n+12) by
    by_cases k : i%4=2
    · exact Or.inl ⟨(i-10)/4,by omega⟩
    exact Or.inr ⟨(i-12)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runDJKC H n c h (by omega)
  exact runDJMC H n c h (by omega)

theorem handle50 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=1)
    (s : i+0+H.sum=6*H.card+9+4*c) :
    Closed 5 ({5} + {i} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+11) ∨ (∃ n : ℕ, i=4*n+13) by
    by_cases k : i%4=3
    · exact Or.inl ⟨(i-11)/4,by omega⟩
    exact Or.inr ⟨(i-13)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runFLC H n c h (by omega)
  exact runFNC H n c h (by omega)

theorem handle51 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=0)
    (s : i+1+H.sum=6*H.card+9+4*c) :
    Closed 5 ({5} + {i} + {7} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+10) ∨ (∃ n : ℕ, i=4*n+12) by
    by_cases k : i%4=2
    · exact Or.inl ⟨(i-10)/4,by omega⟩
    exact Or.inr ⟨(i-12)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runFHKC H n c h (by omega)
  exact runFHMC H n c h (by omega)

theorem handle53 (H : Bag) (i c : ℕ) (h : ∀ i ∈ H, 7 ≤ i)
    (m : 10 ≤ i) (o : i%2=0)
    (s : i+3+H.sum=6*H.card+9+4*c) :
    Closed 5 ({5} + {i} + {9} + put H c) := by
  rcases show (∃ n : ℕ, i=4*n+10) ∨ (∃ n : ℕ, i=4*n+12) by
    by_cases k : i%4=2
    · exact Or.inl ⟨(i-10)/4,by omega⟩
    exact Or.inr ⟨(i-12)/4,by omega⟩
    with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact runFJKC H n c h (by omega)
  exact runFJMCC H n c h (by omega)

set_option maxHeartbeats 1800000 in
theorem core {x : ℕ} (hx : x=3 ∨ x=5)
    (H : Bag) (c : ℕ) (h : ∀ i ∈ H, 7 ≤ i) (big : ∃ i ∈ H, 10 ≤ i)
    (s : x + H.sum=6*H.card + 8 + 4*c) : Closed x ({x}+put H c) := by
  by_cases o : ∃ i ∈ H, 10 ≤ i ∧ i%2=1
  · obtain ⟨i,hi,m,u⟩ := o
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hi
    have g : ∀ j ∈ K, 7 ≤ j := fun j e => h j (Multiset.mem_cons_of_mem e)
    rw [Multiset.sum_cons,Multiset.card_cons] at s
    rw [show {x}+put (i ::ₘ K) c={x}+{i}+put K c by simp only [put,← Multiset.singleton_add]; ac_rfl]
    rcases hx with rfl|rfl
    · exact handle30 K i c g m u (by omega)
    exact handle50 K i c g m u (by omega)
  obtain ⟨i,hi,m⟩ := big
  have e : i%2=0 := by
    by_contra t
    exact o ⟨i,hi,m,by omega⟩
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.sum_cons,Multiset.card_cons] at s
  obtain ⟨j,hj,w⟩ := oddMem (H:=K) (by omega)
  have lo := h j (Multiset.mem_cons_of_mem hj)
  have l : j<10 := by
    by_contra t
    exact o ⟨j,Multiset.mem_cons_of_mem hj,by omega,w⟩
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hj
  rw [Multiset.sum_cons,Multiset.card_cons] at s
  have g : ∀ a ∈ R, 7 ≤ a := fun a q => h a (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem q))
  have eq : {x}+put (i ::ₘ j ::ₘ R) c = {x}+{i}+{j}+put R c := by
    simp only [put,← Multiset.singleton_add]
    ac_rfl
  rw [eq]
  rcases hx with rfl|rfl <;> rcases show j=7 ∨ j=9 by omega with rfl|rfl
  · exact handle31 R i c g m e (by omega)
  · exact handle33 R i c g m e (by omega)
  · exact handle51 R i c g m e (by omega)
  exact handle53 R i c g m e (by omega)

theorem solution {x : ℕ} {I J : Bag} (hx : x=3 ∨ x=5)
    (large : ∃ i ∈ I, 10 ≤ i) (h : ∀ i ∈ I, i=2 ∨ 7 ≤ i)
    (hy : ∀ j ∈ J, j=3) (sx : x+I.sum=2*(I.card+J.card+2))
    (sy : 2+J.sum=x+I.sum) : P x 2 I J := by
  have v : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hy]
    simp
  refine Closed.real ?_ hy (by omega)
  obtain ⟨H,c,rfl,g⟩ := splitLow I h
  obtain ⟨i,hi,m⟩ := large
  have big : ∃ j ∈ H, 10 ≤ j := by
    refine ⟨i,?_,m⟩
    rcases Multiset.mem_add.mp hi with u|u
    · exact u
    rw [Multiset.mem_replicate] at u
    omega
  simp [put,Multiset.sum_replicate] at sx sy
  rw [← Multiset.singleton_add]
  exact core hx H c g big (by omega)
end Triangle
end Tape
end Flux

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro x I J hx _ large h hy sx sy
  exact Flux.Tape.Triangle.solution hx large h hy sx sy
