import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# A bounded step of the marked tight induction

The construction uses certified square strips for 102 degree inventories,
each with all its specified contacts. We may attach any of 31 unmarked
strips. The arithmetic proof checks a tree of cuts on seven multiplicities.
A cut uses linear consequences of the two degree identities to bound other
multiplicities. At a terminal, use a listed inventory, a smaller inventory
and a strip, or one of the direct constructions.

Adapted from the square-strip reader and composition lemmas of gp10, the
marked gluing and bounded degree method of gp4, gp11's spherical reader
and leaf lemma, xa1's formulation in #400782, and the parity certificate
of r3 in #397520. See also the flag characterization by Cameron-Lyons.
-/

namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H1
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

def seeds : List State := [(1, 0, 0, 2, 1, 1, 1), (1, 0, 0, 4, 2, 4, 0), (1, 0, 0, 6, 6, 1, 2), (1, 0, 0, 8, 9, 0, 3), (1, 0, 0, 12, 14, 0, 4), (1, 0, 1, 2, 1, 2, 1), (1, 0, 1, 2, 2, 0, 2), (1, 0, 1, 4, 2, 5, 0), (1, 0, 1, 4, 4, 1, 2), (1, 0, 1, 6, 7, 0, 3), (1, 0, 1, 8, 9, 1, 3), (1, 0, 2, 2, 2, 1, 2), (1, 0, 2, 4, 5, 0, 3), (1, 0, 2, 6, 7, 1, 3), (1, 0, 3, 2, 3, 0, 3), (1, 0, 3, 4, 5, 1, 3), (1, 0, 4, 2, 3, 1, 3), (1, 0, 5, 0, 1, 1, 3), (1, 0, 6, 0, 2, 0, 4), (1, 0, 7, 0, 2, 1, 4), (1, 0, 8, 0, 3, 0, 5), (1, 1, 0, 3, 1, 3, 1), (1, 1, 0, 3, 2, 1, 2), (1, 1, 0, 5, 2, 6, 0), (1, 1, 0, 5, 5, 0, 3), (1, 1, 0, 7, 7, 1, 3), (1, 1, 0, 9, 10, 0, 4), (1, 1, 1, 3, 1, 4, 1), (1, 1, 1, 3, 2, 2, 2), (1, 1, 1, 3, 3, 0, 3), (1, 1, 1, 5, 2, 7, 0), (1, 1, 1, 5, 5, 1, 3), (1, 1, 1, 7, 8, 0, 4), (1, 1, 1, 9, 10, 1, 4), (1, 1, 2, 1, 1, 0, 3), (1, 1, 2, 3, 3, 1, 3), (1, 1, 2, 5, 6, 0, 4), (1, 1, 2, 7, 8, 1, 4), (1, 1, 3, 1, 1, 1, 3), (1, 1, 3, 3, 4, 0, 4), (1, 1, 3, 5, 6, 1, 4), (1, 1, 4, 1, 2, 0, 4), (1, 1, 4, 3, 4, 1, 4), (1, 1, 5, 1, 2, 1, 4), (1, 2, 0, 2, 1, 0, 3), (1, 2, 0, 4, 1, 5, 1), (1, 2, 0, 6, 2, 8, 0), (1, 2, 1, 2, 1, 1, 3), (1, 2, 1, 4, 1, 6, 1), (1, 2, 1, 6, 2, 9, 0), (1, 2, 5, 0, 1, 0, 5), (1, 2, 6, 0, 1, 1, 5), (1, 2, 7, 0, 2, 0, 6), (1, 2, 8, 0, 2, 1, 6), (1, 3, 0, 3, 1, 2, 3), (1, 3, 1, 3, 1, 3, 3), (1, 4, 0, 4, 1, 4, 3), (1, 4, 1, 2, 1, 0, 5), (1, 5, 0, 3, 1, 1, 5), (1, 5, 1, 3, 1, 2, 5), (1, 6, 0, 4, 1, 3, 5), (1, 7, 0, 3, 1, 0, 7), (1, 7, 1, 3, 1, 1, 7), (1, 8, 0, 4, 1, 2, 7), (1, 9, 1, 3, 1, 0, 9), (1, 10, 0, 4, 1, 1, 9), (2, 0, 0, 4, 1, 4, 1), (2, 0, 0, 6, 2, 7, 0), (2, 0, 1, 4, 1, 5, 1), (2, 0, 1, 4, 3, 1, 3), (2, 0, 1, 6, 2, 8, 0), (2, 0, 2, 2, 1, 1, 3), (2, 1, 0, 3, 1, 1, 3), (2, 1, 0, 5, 1, 6, 1), (2, 1, 0, 5, 4, 0, 4), (2, 1, 0, 7, 2, 9, 0), (2, 1, 1, 3, 1, 2, 3), (2, 1, 1, 3, 2, 0, 4), (2, 1, 1, 5, 1, 7, 1), (2, 1, 1, 5, 4, 1, 4), (2, 1, 1, 7, 2, 10, 0), (2, 1, 2, 3, 2, 1, 4), (2, 2, 0, 4, 1, 3, 3), (2, 2, 1, 4, 1, 4, 3), (2, 2, 2, 2, 1, 0, 5), (2, 3, 0, 3, 1, 0, 5), (2, 3, 1, 3, 1, 1, 5), (2, 4, 0, 4, 1, 2, 5), (2, 5, 1, 3, 1, 0, 7), (2, 6, 0, 4, 1, 1, 7), (3, 0, 1, 4, 2, 1, 4), (3, 1, 0, 5, 3, 0, 5), (3, 1, 1, 3, 1, 0, 5), (3, 1, 1, 5, 3, 1, 5), (3, 1, 2, 3, 1, 1, 5), (3, 2, 0, 4, 1, 1, 5), (4, 0, 1, 4, 1, 1, 5), (4, 1, 0, 5, 2, 0, 6), (4, 1, 1, 5, 2, 1, 6), (4, 2, 1, 4, 1, 0, 7), (5, 1, 0, 5, 1, 0, 7), (5, 1, 1, 5, 1, 1, 7)]
def groups : List State := [(0, 0, 1, 0, 0, 1, 0), (0, 1, 0, 1, 1, 0, 1), (0, 0, 0, 2, 2, 1, 0), (0, 2, 1, 0, 0, 0, 2), (1, 0, 2, 0, 0, 0, 2), (1, 0, 0, 2, 1, 1, 1), (2, 0, 0, 2, 0, 1, 2), (1, 0, 1, 2, 2, 0, 2), (2, 0, 1, 2, 1, 0, 3), (3, 0, 1, 2, 0, 0, 4), (1, 0, 0, 4, 4, 0, 2), (2, 0, 0, 4, 3, 0, 3), (3, 0, 0, 4, 2, 0, 4), (4, 0, 0, 4, 1, 0, 5), (5, 0, 0, 4, 0, 0, 6), (0, 0, 0, 8, 10, 0, 2), (0, 0, 1, 6, 8, 0, 2), (0, 0, 2, 4, 6, 0, 2), (0, 0, 3, 2, 4, 0, 2), (0, 0, 4, 0, 2, 0, 2), (0, 2, 0, 2, 0, 4, 0), (0, 4, 0, 2, 0, 3, 2), (0, 6, 0, 2, 0, 2, 4), (0, 8, 0, 2, 0, 1, 6), (0, 10, 0, 2, 0, 0, 8), (1, 1, 0, 3, 0, 5, 0), (1, 2, 0, 2, 0, 2, 2), (1, 4, 0, 2, 0, 1, 4), (1, 6, 0, 2, 0, 0, 6), (2, 0, 0, 4, 0, 6, 0), (2, 2, 0, 2, 0, 0, 4)]

def good (c d e f t q g : ℕ) : Prop :=
  1 ≤ c ∧ 1 ≤ t ∧ (c=1 ∨ 0<d ∨ 0<q) ∧
    (c,d,e,f,t,q,g) ≠ (1, 0, 4, 0, 1, 0, 3) ∧ (c,d,e,f,t,q,g) ≠ (1, 0, 0, 4, 4, 0, 2)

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
def Sol (c d e f t q g : ℕ) := Full (left c d e f t q g) (right c d e f t q g)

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
theorem pay1 : ∃ Q, Chunk (left 0 1 0 1 1 0 1) (right 0 1 0 1 1 0 1) Q := by
  rw [show left 0 1 0 1 1 0 1 = (↑([3, 5] : List ℕ)) by decide,
      show right 0 1 0 1 1 0 1 = (↑([5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5]) (J:=[5, 3]) (Q:=[]) [5216, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay2 : ∃ Q, Chunk (left 0 0 0 2 2 1 0) (right 0 0 0 2 2 1 0) Q := by
  rw [show left 0 0 0 2 2 1 0 = (↑([5, 5] : List ℕ)) by decide,
      show right 0 0 0 2 2 1 0 = (↑([3, 4, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5]) (J:=[3, 4, 3]) (Q:=[]) [3232, 2, 4096, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay3 : ∃ Q, Chunk (left 0 2 1 0 0 0 2) (right 0 2 1 0 0 0 2) Q := by
  rw [show left 0 2 1 0 0 0 2 = (↑([3, 4, 3] : List ℕ)) by decide,
      show right 0 2 1 0 0 0 2 = (↑([5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 4, 3]) (J:=[5, 5]) (Q:=[]) [5216, 2, 129, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay4 : ∃ Q, Chunk (left 1 0 2 0 0 0 2) (right 1 0 2 0 0 0 2) Q := by
  rw [show left 1 0 2 0 0 0 2 = (↑([4, 2, 4] : List ℕ)) by decide,
      show right 1 0 2 0 0 0 2 = (↑([5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 2, 4]) (J:=[5, 5]) (Q:=[]) [5249, 1, 5184, 131, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay5 : ∃ Q, Chunk (left 1 0 0 2 1 1 1) (right 1 0 0 2 1 1 1) Q := by
  rw [show left 1 0 0 2 1 1 1 = (↑([5, 5, 2] : List ℕ)) by decide,
      show right 1 0 0 2 1 1 1 = (↑([3, 5, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 2]) (J:=[3, 5, 4]) (Q:=[]) [3232, 2, 5120, 161, 4161, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay6 : ∃ Q, Chunk (left 2 0 0 2 0 1 2) (right 2 0 0 2 0 1 2) Q := by
  rw [show left 2 0 0 2 0 1 2 = (↑([5, 2, 5, 2] : List ℕ)) by decide,
      show right 2 0 0 2 0 1 2 = (↑([5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 2]) (J:=[5, 4, 5]) (Q:=[]) [5281, 1, 4160, 161, 5120, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay7 : ∃ Q, Chunk (left 1 0 1 2 2 0 2) (right 1 0 1 2 2 0 2) Q := by
  rw [show left 1 0 1 2 2 0 2 = (↑([5, 4, 2, 5] : List ℕ)) by decide,
      show right 1 0 1 2 2 0 2 = (↑([3, 5, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 4, 2, 5]) (J:=[3, 5, 5, 3]) (Q:=[]) [3232, 2, 5120, 129, 5185, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay8 : ∃ Q, Chunk (left 2 0 1 2 1 0 3) (right 2 0 1 2 1 0 3) Q := by
  rw [show left 2 0 1 2 1 0 3 = (↑([4, 2, 5, 2, 5] : List ℕ)) by decide,
      show right 2 0 1 2 1 0 3 = (↑([5, 5, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 2, 5, 2, 5]) (J:=[5, 5, 5, 3]) (Q:=[]) [5249, 1, 5184, 161, 0, 5185, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay9 : ∃ Q, Chunk (left 3 0 1 2 0 0 4) (right 3 0 1 2 0 0 4) Q := by
  rw [show left 3 0 1 2 0 0 4 = (↑([5, 2, 4, 2, 5, 2] : List ℕ)) by decide,
      show right 3 0 1 2 0 0 4 = (↑([5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 4, 2, 5, 2]) (J:=[5, 5, 5, 5]) (Q:=[]) [5281, 1, 5184, 129, 5120, 65, 163, 5120, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay10 : ∃ Q, Chunk (left 1 0 0 4 4 0 2) (right 1 0 0 4 4 0 2) Q := by
  rw [show left 1 0 0 4 4 0 2 = (↑([5, 5, 5, 2, 5] : List ℕ)) by decide,
      show right 1 0 0 4 4 0 2 = (↑([3, 5, 5, 3, 3, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 5, 2, 5]) (J:=[3, 5, 5, 3, 3, 3]) (Q:=[]) [3232, 2, 5120, 161, 5281, 3074, 3136, 1, 1, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay11 : ∃ Q, Chunk (left 2 0 0 4 3 0 3) (right 2 0 0 4 3 0 3) Q := by
  rw [show left 2 0 0 4 3 0 3 = (↑([5, 2, 5, 5, 2, 5] : List ℕ)) by decide,
      show right 2 0 0 4 3 0 3 = (↑([5, 5, 3, 5, 3, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 5, 2, 5]) (J:=[5, 5, 3, 5, 3, 3]) (Q:=[]) [5281, 1, 5184, 161, 3072, 161, 5122, 3138, 1, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay12 : ∃ Q, Chunk (left 3 0 0 4 2 0 4) (right 3 0 0 4 2 0 4) Q := by
  rw [show left 3 0 0 4 2 0 4 = (↑([5, 2, 5, 2, 5, 2, 5] : List ℕ)) by decide,
      show right 3 0 0 4 2 0 4 = (↑([5, 3, 5, 5, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 2, 5, 2, 5]) (J:=[5, 3, 5, 5, 5, 3]) (Q:=[]) [5281, 1, 3136, 161, 5120, 1, 5184, 163, 1, 5185, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay13 : ∃ Q, Chunk (left 4 0 0 4 1 0 5) (right 4 0 0 4 1 0 5) Q := by
  rw [show left 4 0 0 4 1 0 5 = (↑([5, 2, 5, 5, 2, 2, 5, 2] : List ℕ)) by decide,
      show right 4 0 0 4 1 0 5 = (↑([5, 5, 3, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 5, 2, 2, 5, 2]) (J:=[5, 5, 3, 5, 5, 5]) (Q:=[]) [5281, 1, 5184, 161, 3072, 161, 5122, 5186, 1, 67, 163, 5122, 67, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay14 : ∃ Q, Chunk (left 5 0 0 4 0 0 6) (right 5 0 0 4 0 0 6) Q := by
  rw [show left 5 0 0 4 0 0 6 = (↑([5, 2, 5, 2, 5, 2, 5, 2, 2] : List ℕ)) by decide,
      show right 5 0 0 4 0 0 6 = (↑([5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 2, 5, 2, 5, 2, 5, 2, 2]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[]) [5281, 1, 5184, 161, 5120, 65, 163, 5120, 5185, 165, 65, 5, 5122, 65, 3] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay15 : ∃ Q, Chunk (left 0 0 0 8 10 0 2) (right 0 0 0 8 10 0 2) Q := by
  rw [show left 0 0 0 8 10 0 2 = (↑([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide,
      show right 0 0 0 8 10 0 2 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 5, 5, 5, 5, 5, 5]) (J:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[]) [3232, 2, 5120, 161, 3233, 3074, 3232, 165, 3072, 3074, 3074, 165, 3076, 165, 3074, 1, 5122, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay16 : ∃ Q, Chunk (left 0 0 1 6 8 0 2) (right 0 0 1 6 8 0 2) Q := by
  rw [show left 0 0 1 6 8 0 2 = (↑([5, 5, 5, 4, 5, 5, 5] : List ℕ)) by decide,
      show right 0 0 1 6 8 0 2 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 5, 4, 5, 5, 5]) (J:=[3, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[]) [3232, 2, 5120, 161, 3232, 3074, 3200, 3074, 161, 3072, 161, 3072, 1, 5120, 2, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay17 : ∃ Q, Chunk (left 0 0 2 4 6 0 2) (right 0 0 2 4 6 0 2) Q := by
  rw [show left 0 0 2 4 6 0 2 = (↑([4, 5, 5, 4, 5, 5] : List ℕ)) by decide,
      show right 0 0 2 4 6 0 2 = (↑([5, 3, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 5, 5, 4, 5, 5]) (J:=[5, 3, 3, 3, 3, 3, 5, 3]) (Q:=[]) [5248, 2, 3232, 163, 3072, 3074, 3200, 3074, 161, 0, 5120, 1, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay18 : ∃ Q, Chunk (left 0 0 3 2 4 0 2) (right 0 0 3 2 4 0 2) Q := by
  rw [show left 0 0 3 2 4 0 2 = (↑([4, 4, 5, 4, 5] : List ℕ)) by decide,
      show right 0 0 3 2 4 0 2 = (↑([5, 3, 3, 3, 5, 3] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 4, 5, 4, 5]) (J:=[5, 3, 3, 3, 5, 3]) (Q:=[]) [5248, 2, 3200, 163, 3072, 3074, 131, 5120, 1, 161, 3072] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay19 : ∃ Q, Chunk (left 0 0 4 0 2 0 2) (right 0 0 4 0 2 0 2) Q := by
  rw [show left 0 0 4 0 2 0 2 = (↑([4, 4, 4, 4] : List ℕ)) by decide,
      show right 0 0 4 0 2 0 2 = (↑([5, 3, 3, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[4, 4, 4, 4]) (J:=[5, 3, 3, 5]) (Q:=[]) [5248, 2, 3200, 131, 3072, 5122, 129, 0] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay20 : ∃ Q, Chunk (left 0 2 0 2 0 4 0) (right 0 2 0 2 0 4 0) Q := by
  rw [show left 0 2 0 2 0 4 0 = (↑([5, 3, 3, 5] : List ℕ)) by decide,
      show right 0 2 0 2 0 4 0 = (↑([4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 3, 3, 5]) (J:=[4, 4, 4, 4]) (Q:=[]) [4257, 1, 4193, 4098, 97, 161, 4096, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay21 : ∃ Q, Chunk (left 0 4 0 2 0 3 2) (right 0 4 0 2 0 3 2) Q := by
  rw [show left 0 4 0 2 0 3 2 = (↑([3, 5, 3, 3, 3, 5] : List ℕ)) by decide,
      show right 0 4 0 2 0 3 2 = (↑([5, 4, 5, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 5]) (J:=[5, 4, 5, 4, 4]) (Q:=[]) [5216, 2, 161, 4096, 5217, 97, 4096, 97, 161, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay22 : ∃ Q, Chunk (left 0 6 0 2 0 2 4) (right 0 6 0 2 0 2 4) Q := by
  rw [show left 0 6 0 2 0 2 4 = (↑([3, 5, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 0 6 0 2 0 2 4 = (↑([5, 5, 4, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 4, 5, 4, 5]) (Q:=[]) [5217, 1, 161, 5120, 4192, 99, 5219, 4100, 101, 3, 161, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay23 : ∃ Q, Chunk (left 0 8 0 2 0 1 6) (right 0 8 0 2 0 1 6) Q := by
  rw [show left 0 8 0 2 0 1 6 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 5] : List ℕ)) by decide,
      show right 0 8 0 2 0 1 6 = (↑([5, 5, 5, 5, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 5]) (J:=[5, 5, 5, 5, 5, 4, 5]) (Q:=[]) [5216, 2, 161, 5120, 5216, 99, 5217, 97, 5120, 101, 97, 4096, 101, 5124, 165, 3, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay24 : ∃ Q, Chunk (left 0 10 0 2 0 0 8) (right 0 10 0 2 0 0 8) Q := by
  rw [show left 0 10 0 2 0 0 8 = (↑([3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 0 10 0 2 0 0 8 = (↑([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[]) [5216, 2, 161, 5120, 5216, 5217, 97, 97, 5124, 101, 97, 5120, 101, 5124, 101, 3, 161, 0, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay25 : ∃ Q, Chunk (left 1 1 0 3 0 5 0) (right 1 1 0 3 0 5 0) Q := by
  rw [show left 1 1 0 3 0 5 0 = (↑([5, 5, 3, 2, 5] : List ℕ)) by decide,
      show right 1 1 0 3 0 5 0 = (↑([4, 4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 3, 2, 5]) (J:=[4, 4, 4, 4, 4]) (Q:=[]) [4256, 2, 4256, 4098, 97, 4163, 4, 161, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay26 : ∃ Q, Chunk (left 1 2 0 2 0 2 2) (right 1 2 0 2 0 2 2) Q := by
  rw [show left 1 2 0 2 0 2 2 = (↑([3, 5, 2, 3, 5] : List ℕ)) by decide,
      show right 1 2 0 2 0 2 2 = (↑([5, 5, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 3, 5]) (J:=[5, 5, 4, 4]) (Q:=[]) [5217, 1, 161, 5120, 4160, 97, 161, 4096, 1] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay27 : ∃ Q, Chunk (left 1 4 0 2 0 1 4) (right 1 4 0 2 0 1 4) Q := by
  rw [show left 1 4 0 2 0 1 4 = (↑([3, 5, 2, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 1 4 0 2 0 1 4 = (↑([5, 5, 5, 4, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 3, 3, 5, 3]) (J:=[5, 5, 5, 4, 5]) (Q:=[]) [5217, 1, 161, 5120, 5184, 99, 97, 4096, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay28 : ∃ Q, Chunk (left 1 6 0 2 0 0 6) (right 1 6 0 2 0 0 6) Q := by
  rw [show left 1 6 0 2 0 0 6 = (↑([3, 5, 3, 3, 2, 3, 3, 5, 3] : List ℕ)) by decide,
      show right 1 6 0 2 0 0 6 = (↑([5, 5, 5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 3, 3, 2, 3, 3, 5, 3]) (J:=[5, 5, 5, 5, 5, 5]) (Q:=[]) [5216, 2, 161, 5120, 5217, 97, 5186, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay29 : ∃ Q, Chunk (left 2 0 0 4 0 6 0) (right 2 0 0 4 0 6 0) Q := by
  rw [show left 2 0 0 4 0 6 0 = (↑([5, 5, 2, 5, 2, 5] : List ℕ)) by decide,
      show right 2 0 0 4 0 6 0 = (↑([4, 4, 4, 4, 4, 4] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[5, 5, 2, 5, 2, 5]) (J:=[4, 4, 4, 4, 4, 4]) (Q:=[]) [4257, 1, 4256, 4098, 65, 163, 4098, 4098, 65, 163, 4098, 2] (by decide))⟩
set_option maxHeartbeats 1600000 in
theorem pay30 : ∃ Q, Chunk (left 2 2 0 2 0 0 4) (right 2 2 0 2 0 0 4) Q := by
  rw [show left 2 2 0 2 0 0 4 = (↑([3, 5, 2, 2, 5, 3] : List ℕ)) by decide,
      show right 2 2 0 2 0 0 4 = (↑([5, 5, 5, 5] : List ℕ)) by decide]
  exact ⟨_,(check_sound (I:=[3, 5, 2, 2, 5, 3]) (J:=[5, 5, 5, 5]) (Q:=[]) [5217, 1, 161, 5120, 5184, 67, 163, 1, 5120, 97] (by decide))⟩
set_option maxHeartbeats 3200000 in
theorem seed0 : Sol 1 0 0 2 1 1 1 :=
  complete2
    (check_sound (I:=[5, 5, 2]) (J:=[3, 5, 4]) (Q:=[(2, 4), (2, 5), (5, 3), (5, 4), (5, 5)]) [3232, 2, 5120, 161, 4161, 2] (by decide))
    (check_sound (I:=[5, 5, 2]) (J:=[4, 3, 5]) (Q:=[(2, 3)]) [4257, 1, 3232, 5185, 4, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed1 : Sol 1 0 0 4 2 4 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 2, 5]) (J:=[4, 3, 4, 3, 4, 4]) (Q:=[(2, 3), (2, 4), (5, 3), (5, 4)]) [4257, 1, 3233, 4098, 163, 3074, 4160, 1, 161, 4098, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed2 : Sol 1 0 0 6 6 1 2 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 5]) (J:=[3, 5, 3, 3, 5, 3, 3, 3, 4]) (Q:=[(2, 3), (2, 5), (5, 3), (5, 4), (5, 5)]) [3232, 2, 5120, 161, 3233, 3074, 5185, 4, 163, 3074, 163, 3074, 3074, 161, 4096, 1] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 5, 2, 5]) (J:=[3, 5, 4, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 4)]) [3233, 1, 5120, 161, 4257, 3074, 3235, 161, 3072, 3138, 5124, 5, 3, 2, 161, 3072] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed3 : Sol 1 0 0 8 9 0 3 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 5, 5, 5, 5, 2]) (J:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 5, 5, 3]) (Q:=[(2, 3), (2, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 161, 3232, 3074, 3235, 3076, 165, 3072, 3235, 1, 3074, 5284, 6, 2, 5282, 4, 3138, 1, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed4 : Sol 1 0 0 12 14 0 4 :=
  complete1
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (J:=[3, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (5, 3), (5, 5)]) [3233, 1, 5120, 161, 3232, 3074, 5187, 4, 3233, 163, 3, 3072, 5122, 161, 3072, 161, 3074, 3233, 3232, 3078, 3076, 163, 5, 3076, 3074, 165, 0, 5120, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed5 : Sol 1 0 1 2 1 2 1 :=
  complete2
    (check_sound (I:=[5, 4, 2, 5]) (J:=[5, 3, 4, 4]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 3201, 4160, 1, 163, 4096, 1] (by decide))
    (check_sound (I:=[5, 2, 4, 5]) (J:=[5, 4, 3, 4]) (Q:=[(2, 5)]) [5280, 2, 4161, 131, 3074, 163, 4098, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed6 : Sol 1 0 1 2 2 0 2 :=
  complete1
    (check_sound (I:=[5, 4, 5, 2]) (J:=[3, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 129, 3233, 5185, 1, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed7 : Sol 1 0 1 4 2 5 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 4, 5, 2]) (J:=[3, 4, 4, 4, 4, 4, 3]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (5, 3), (5, 4)]) [3232, 2, 4096, 161, 4096, 4256, 131, 4256, 4098, 3074, 65, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed8 : Sol 1 0 1 4 4 1 2 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 4, 5]) (J:=[3, 5, 3, 3, 5, 3, 4]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [3232, 2, 5120, 161, 3232, 3074, 5184, 1, 131, 3072, 4259, 3, 1] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 4, 2]) (J:=[3, 5, 3, 3, 5, 4, 3]) (Q:=[(2, 4)]) [3233, 1, 5120, 161, 3233, 3074, 5280, 133, 4098, 3074, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed9 : Sol 1 0 1 6 7 0 3 :=
  complete1
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 4, 5]) (J:=[3, 5, 5, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 161, 5281, 3074, 3138, 161, 3076, 165, 3072, 3076, 133, 5124, 3074, 165, 0, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed10 : Sol 1 0 1 8 9 1 3 :=
  complete2
    (check_sound (I:=[5, 4, 5, 5, 5, 2, 5, 5, 5, 5]) (J:=[4, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4256, 2, 5249, 5122, 3233, 163, 163, 3076, 3138, 1, 3076, 165, 3076, 3074, 161, 3076, 3074, 163, 3, 5122, 2, 161, 3072] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 5, 5, 5, 4, 5, 2]) (J:=[3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 4]) (Q:=[(2, 4)]) [3233, 1, 5120, 161, 3233, 3074, 3232, 165, 3072, 3233, 3078, 3076, 167, 3078, 5124, 6, 129, 5120, 161, 4096, 65, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed11 : Sol 1 0 2 2 2 1 2 :=
  complete2
    (check_sound (I:=[4, 4, 5, 2, 5]) (J:=[5, 4, 5, 3, 3]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5248, 2, 4225, 5283, 3, 3138, 1, 1, 161, 3072] (by decide))
    (check_sound (I:=[4, 5, 4, 5, 2]) (J:=[4, 3, 5, 3, 5]) (Q:=[(2, 5)]) [4225, 1, 3232, 2, 5120, 129, 3233, 5184, 1, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed12 : Sol 1 0 2 4 5 0 3 :=
  complete1
    (check_sound (I:=[5, 2, 5, 5, 4, 4, 5]) (J:=[5, 3, 5, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5281, 1, 3136, 161, 5122, 2, 3232, 131, 3072, 3074, 129, 5122, 2, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed13 : Sol 1 0 2 6 7 1 3 :=
  complete2
    (check_sound (I:=[4, 4, 5, 2, 5, 5, 5, 5, 5]) (J:=[5, 4, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5248, 2, 4225, 161, 5120, 3136, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3072, 1, 5122, 1, 161, 3072] (by decide))
    (check_sound (I:=[4, 2, 5, 5, 5, 4, 5, 5, 5]) (J:=[5, 4, 5, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 4)]) [5249, 1, 4160, 163, 1, 5120, 161, 3232, 3201, 3076, 3076, 161, 3076, 165, 3076, 4, 5122, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed14 : Sol 1 0 3 2 3 0 3 :=
  complete1
    (check_sound (I:=[5, 5, 4, 4, 2, 4]) (J:=[3, 5, 5, 3, 3, 5]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 161, 5249, 3074, 3200, 69, 5, 5120, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed15 : Sol 1 0 3 4 5 1 3 :=
  complete2
    (check_sound (I:=[5, 4, 4, 4, 5, 2, 5, 5]) (J:=[3, 4, 5, 3, 5, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [3233, 1, 4096, 129, 5120, 129, 3200, 5122, 161, 3072, 3139, 163, 0, 5122, 2, 161, 3072] (by decide))
    (check_sound (I:=[4, 2, 5, 4, 5, 5, 4, 5]) (J:=[5, 4, 5, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 4)]) [5249, 1, 4160, 161, 0, 5120, 129, 3233, 3232, 3076, 4, 3072, 129, 5122, 2, 161, 3072] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed16 : Sol 1 0 4 2 3 1 3 :=
  complete2
    (check_sound (I:=[4, 2, 5, 4, 4, 4, 5]) (J:=[5, 4, 5, 3, 3, 5, 3]) (Q:=[(2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5248, 2, 4160, 161, 0, 5120, 129, 3201, 3074, 5249, 3, 1, 161, 3072] (by decide))
    (check_sound (I:=[4, 5, 5, 4, 4, 4, 2]) (J:=[4, 3, 5, 3, 5, 3, 5]) (Q:=[(2, 3)]) [4224, 2, 3233, 1, 5120, 161, 3201, 5122, 3203, 5251, 69, 3, 0, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed17 : Sol 1 0 5 0 1 1 3 :=
  complete2
    (check_sound (I:=[4, 4, 4, 2, 4, 4]) (J:=[5, 5, 4, 3, 5]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (4, 5)]) [5248, 2, 5248, 131, 4098, 3136, 133, 0, 5120, 131, 1] (by decide))
    (check_sound (I:=[4, 4, 4, 4, 4, 2]) (J:=[5, 4, 5, 5, 3]) (Q:=[(2, 5)]) [5248, 2, 4225, 129, 5120, 5251, 129, 3074, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed18 : Sol 1 0 6 0 2 0 4 :=
  complete1
    (check_sound (I:=[4, 4, 4, 4, 4, 2, 4]) (J:=[5, 3, 5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5)]) [5248, 2, 3200, 131, 5122, 5122, 129, 129, 3138, 1, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed19 : Sol 1 0 7 0 2 1 4 :=
  complete2
    (check_sound (I:=[4, 4, 4, 2, 4, 4, 4, 4]) (J:=[5, 5, 5, 4, 3, 3, 5]) (Q:=[(2, 4), (2, 5), (4, 3), (4, 4), (4, 5)]) [5248, 2, 5248, 131, 5122, 4162, 133, 129, 3076, 3074, 133, 0, 5122, 131, 1] (by decide))
    (check_sound (I:=[4, 4, 4, 4, 4, 2, 4, 4]) (J:=[5, 3, 5, 5, 3, 5, 4]) (Q:=[(2, 3)]) [5248, 2, 3200, 131, 5120, 5122, 129, 129, 3137, 4, 5120, 131, 1, 4224, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed20 : Sol 1 0 8 0 3 0 5 :=
  complete1
    (check_sound (I:=[4, 4, 4, 4, 4, 4, 4, 2, 4]) (J:=[5, 5, 5, 3, 5, 3, 3, 5]) (Q:=[(2, 3), (2, 5), (4, 3), (4, 5)]) [5249, 1, 5249, 129, 5120, 3201, 129, 5124, 3204, 135, 3078, 71, 7, 5, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed21 : Sol 1 1 0 3 1 3 1 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 3]) (J:=[4, 4, 5, 4, 3]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 4256, 5122, 4256, 67, 101, 3076, 1, 2] (by decide))
    (check_sound (I:=[5, 5, 5, 3, 2]) (J:=[4, 4, 5, 3, 4]) (Q:=[(2, 3)]) [4256, 2, 4257, 5281, 1, 3168, 4098, 69, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed22 : Sol 1 1 0 3 2 1 2 :=
  complete2
    (check_sound (I:=[5, 3, 2, 5, 5]) (J:=[5, 4, 3, 5, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 4193, 3136, 165, 0, 5120, 1, 161, 3072] (by decide))
    (check_sound (I:=[5, 3, 5, 5, 2]) (J:=[4, 5, 3, 5, 3]) (Q:=[(2, 5)]) [4256, 2, 5217, 3074, 163, 0, 5281, 3074, 67, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed23 : Sol 1 1 0 5 2 6 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 5, 3]) (J:=[4, 4, 4, 4, 4, 3, 4, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (5, 3), (5, 4)]) [4257, 1, 4256, 4098, 161, 4257, 4100, 3140, 1, 4257, 3, 101, 3076, 1, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed24 : Sol 1 1 0 5 5 0 3 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 5, 2, 5]) (J:=[5, 3, 5, 3, 3, 5, 3, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 3168, 5281, 161, 3074, 4, 3072, 5281, 3076, 69, 5, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed25 : Sol 1 1 0 7 7 1 3 :=
  complete2
    (check_sound (I:=[5, 3, 5, 5, 5, 2, 5, 5, 5]) (J:=[4, 5, 3, 5, 3, 3, 3, 3, 5, 3, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [4256, 2, 5217, 3074, 161, 1, 5281, 3074, 163, 3072, 3139, 165, 3072, 161, 5124, 3074, 1, 2, 161, 3072] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 5, 5, 3, 5, 2]) (J:=[3, 5, 3, 3, 3, 3, 3, 3, 5, 5, 4]) (Q:=[(2, 4)]) [3232, 2, 5120, 161, 3232, 3074, 3233, 161, 3074, 3232, 6, 3074, 5124, 5124, 101, 161, 4098, 65, 5, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed26 : Sol 1 1 0 9 10 0 4 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 5, 2, 5, 5, 5, 5, 5]) (J:=[3, 5, 3, 5, 5, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 97, 3232, 2, 5120, 161, 5281, 3074, 3138, 161, 3076, 165, 3072, 3076, 165, 3076, 165, 3074, 1, 5120, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed27 : Sol 1 1 1 3 1 4 1 :=
  complete2
    (check_sound (I:=[5, 4, 5, 5, 3, 2]) (J:=[4, 4, 4, 5, 4, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 4224, 4098, 161, 5281, 4100, 99, 3072, 69, 5, 2] (by decide))
    (check_sound (I:=[5, 5, 5, 4, 2, 3]) (J:=[4, 4, 4, 4, 3, 5]) (Q:=[(2, 4), (4, 3)]) [4257, 1, 4256, 4098, 4259, 3202, 71, 7, 97, 5124, 4, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed28 : Sol 1 1 1 3 2 2 2 :=
  complete2
    (check_sound (I:=[5, 2, 5, 4, 3, 5]) (J:=[4, 5, 4, 3, 5, 3]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 5184, 1, 161, 4096, 3200, 99, 5120, 2, 161, 3072] (by decide))
    (check_sound (I:=[5, 5, 5, 3, 2, 4]) (J:=[3, 5, 5, 4, 4, 3]) (Q:=[(2, 3)]) [3232, 2, 5120, 161, 5281, 4098, 4192, 3137, 135, 0, 3, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed29 : Sol 1 1 1 3 3 0 3 :=
  complete1
    (check_sound (I:=[5, 3, 5, 4, 2, 5]) (J:=[5, 5, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5281, 1, 5217, 3235, 129, 3074, 5122, 67, 5, 2, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed30 : Sol 1 1 1 5 2 7 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 3, 4, 5]) (J:=[4, 4, 4, 4, 4, 3, 4, 3, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4), (5, 3), (5, 4)]) [4257, 1, 4256, 4098, 161, 4257, 4100, 3138, 97, 4102, 1, 131, 3237, 2, 5, 4096, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed31 : Sol 1 1 1 5 5 1 3 :=
  complete2
    (check_sound (I:=[5, 5, 5, 5, 5, 4, 3, 2]) (J:=[5, 3, 3, 3, 3, 3, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5280, 3233, 2, 3235, 3076, 163, 3076, 3074, 5280, 5122, 129, 4096, 97, 0, 69, 4, 3] (by decide))
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 3, 4]) (J:=[3, 5, 3, 3, 5, 3, 3, 4, 5]) (Q:=[(2, 3)]) [3233, 1, 5120, 161, 3232, 3074, 5187, 4, 3233, 161, 3076, 2, 4096, 99, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed32 : Sol 1 1 1 7 8 0 4 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 5, 5, 2, 5, 5, 4]) (J:=[3, 5, 3, 5, 5, 3, 3, 3, 3, 3, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 97, 3232, 2, 5120, 161, 5281, 3074, 3232, 69, 5, 3072, 3232, 3074, 163, 3, 3074, 5122, 129, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed33 : Sol 1 1 1 9 10 1 4 :=
  complete2
    (check_sound (I:=[5, 4, 5, 5, 2, 3, 5, 5, 5, 5, 5, 5]) (J:=[4, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 5248, 5122, 161, 5280, 3137, 103, 3072, 167, 3078, 3074, 161, 3078, 167, 3078, 3074, 3074, 167, 0, 3235, 5, 1, 5122, 1, 161, 3072] (by decide))
    (check_sound (I:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 3, 5, 2]) (J:=[5, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 5, 4, 5]) (Q:=[(2, 4), (3, 4)]) [5248, 2, 3233, 161, 3074, 3074, 3233, 161, 3072, 1, 3074, 5281, 1, 3, 3232, 3074, 161, 3074, 3233, 5122, 4196, 5, 2, 163, 5186, 1, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed34 : Sol 1 1 2 1 1 0 3 :=
  complete2
    (check_sound (I:=[5, 2, 4, 4, 3]) (J:=[5, 3, 5, 5]) (Q:=[(2, 3), (2, 5), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5280, 2, 3137, 131, 5120, 1, 129, 5120, 97] (by decide))
    (check_sound (I:=[5, 3, 2, 4, 4]) (J:=[5, 5, 3, 5]) (Q:=[(3, 3)]) [5281, 1, 5217, 3136, 129, 3, 5122, 131, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed35 : Sol 1 1 2 3 3 1 3 :=
  complete2
    (check_sound (I:=[5, 5, 5, 4, 2, 3, 4]) (J:=[5, 3, 3, 4, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 3233, 3232, 4098, 129, 5120, 3136, 97, 5, 4, 5120, 131, 1] (by decide))
    (check_sound (I:=[5, 5, 5, 4, 3, 2, 4]) (J:=[3, 5, 3, 3, 5, 4, 5]) (Q:=[(2, 4)]) [3233, 1, 5120, 161, 3233, 3074, 5250, 4098, 97, 5120, 69, 4, 129, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed36 : Sol 1 1 2 5 6 0 4 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 5, 2, 4, 4, 5]) (J:=[3, 5, 3, 5, 5, 3, 3, 3, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 97, 3232, 2, 5120, 161, 5281, 3074, 3138, 129, 3076, 133, 3076, 5122, 163, 3, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed37 : Sol 1 1 2 7 8 1 4 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 5, 5, 4, 3, 4]) (J:=[3, 5, 3, 3, 5, 3, 3, 3, 5, 3, 3, 4, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [3233, 1, 5120, 161, 3233, 3074, 5185, 4, 163, 3074, 163, 3072, 3074, 163, 5122, 2, 3232, 131, 3074, 4098, 99, 5249, 1, 3] (by decide))
    (check_sound (I:=[5, 3, 5, 5, 5, 5, 5, 4, 5, 4, 2]) (J:=[3, 5, 3, 5, 5, 5, 3, 3, 3, 3, 4, 3, 3]) (Q:=[(2, 4)]) [3233, 1, 5120, 97, 3232, 2, 5120, 161, 5281, 5280, 3076, 3237, 129, 3078, 3074, 167, 0, 4100, 3204, 3074, 65, 6, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed38 : Sol 1 1 3 1 1 1 3 :=
  complete2
    (check_sound (I:=[4, 4, 4, 5, 2, 3]) (J:=[5, 5, 5, 4, 3]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5249, 1, 5248, 131, 5122, 4257, 65, 101, 3076, 1, 2] (by decide))
    (check_sound (I:=[4, 5, 4, 4, 2, 3]) (J:=[5, 5, 5, 4, 3]) (Q:=[(2, 3)]) [5249, 1, 5280, 131, 5122, 4224, 3141, 103, 0, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed39 : Sol 1 1 3 3 4 0 4 :=
  complete1
    (check_sound (I:=[4, 4, 4, 5, 3, 5, 5, 2]) (J:=[5, 3, 3, 5, 3, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5249, 1, 3200, 3201, 3, 5122, 161, 0, 3168, 5122, 163, 1, 3233, 5122, 67, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed40 : Sol 1 1 3 5 6 1 4 :=
  complete2
    (check_sound (I:=[5, 5, 5, 5, 4, 5, 4, 3, 2, 4]) (J:=[3, 5, 3, 3, 3, 3, 5, 5, 5, 4, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [3232, 2, 5120, 161, 3233, 3074, 3233, 3076, 133, 5124, 165, 5122, 5122, 131, 4196, 3074, 71, 7, 4, 129, 1] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 5, 2, 4, 3, 4, 4]) (J:=[3, 5, 5, 5, 5, 3, 4, 3, 3, 3, 3]) (Q:=[(2, 5)]) [3233, 1, 5120, 161, 5281, 5122, 5280, 165, 3139, 135, 4096, 3078, 99, 133, 3078, 3074, 129, 3072, 5, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed41 : Sol 1 1 4 1 2 0 4 :=
  complete1
    (check_sound (I:=[5, 3, 4, 4, 4, 2, 4]) (J:=[5, 3, 5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5281, 1, 3169, 5248, 133, 5124, 4, 3200, 69, 5, 5122, 131, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed42 : Sol 1 1 4 3 4 1 4 :=
  complete2
    (check_sound (I:=[5, 4, 5, 5, 4, 4, 2, 3, 4]) (J:=[5, 5, 3, 3, 3, 3, 4, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 5248, 3235, 161, 3076, 3076, 3200, 135, 4098, 5126, 65, 103, 0, 5250, 5, 4, 2] (by decide))
    (check_sound (I:=[4, 4, 4, 4, 5, 5, 5, 2, 3]) (J:=[5, 3, 3, 5, 3, 5, 5, 4, 3]) (Q:=[(2, 3)]) [5248, 2, 3200, 131, 3072, 5122, 131, 1, 3232, 2, 5120, 161, 5280, 4098, 3137, 101, 0, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed43 : Sol 1 1 5 1 2 1 4 :=
  complete2
    (check_sound (I:=[4, 4, 4, 4, 4, 5, 3, 2]) (J:=[5, 3, 5, 5, 5, 4, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5248, 2, 3200, 131, 5120, 5122, 129, 5251, 163, 4196, 3074, 71, 7, 3, 3] (by decide))
    (check_sound (I:=[4, 5, 4, 4, 4, 2, 3, 4]) (J:=[5, 5, 5, 5, 3, 3, 4]) (Q:=[(2, 5)]) [5249, 1, 5280, 131, 5122, 5251, 3204, 71, 7, 3072, 101, 4227, 1, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed44 : Sol 1 2 0 2 1 0 3 :=
  complete1
    (check_sound (I:=[5, 5, 3, 2, 3]) (J:=[5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5280, 3171, 65, 4, 2, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed45 : Sol 1 2 0 4 1 5 1 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 3, 3, 5]) (J:=[5, 4, 4, 3, 4, 4, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 4256, 4257, 3137, 103, 4096, 97, 4096, 161, 2, 0, 4096, 2] (by decide))
    (check_sound (I:=[5, 3, 5, 5, 5, 3, 2]) (J:=[4, 3, 4, 4, 4, 4, 5]) (Q:=[(2, 5)]) [4256, 2, 3168, 4098, 161, 0, 4096, 161, 4096, 4257, 97, 5120, 67, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed46 : Sol 1 2 0 6 2 8 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 5, 3, 2, 5, 3]) (J:=[3, 4, 4, 4, 4, 4, 3, 4, 4, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (5, 3), (5, 4)]) [3233, 1, 4096, 161, 4096, 4256, 163, 4098, 4257, 3172, 4098, 71, 6, 5, 4098, 163, 97, 4096, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed47 : Sol 1 2 1 2 1 1 3 :=
  complete2
    (check_sound (I:=[5, 4, 3, 5, 3, 2]) (J:=[5, 3, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 3200, 5217, 5124, 161, 99, 4100, 65, 5, 1] (by decide))
    (check_sound (I:=[3, 5, 3, 4, 2, 5]) (J:=[5, 4, 5, 5, 3]) (Q:=[(2, 3)]) [5216, 2, 161, 4096, 5217, 129, 5120, 3139, 165, 0, 1] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed48 : Sol 1 2 1 4 1 6 1 :=
  complete2
    (check_sound (I:=[4, 5, 5, 5, 2, 3, 3, 5]) (J:=[4, 5, 4, 4, 3, 4, 4, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4225, 1, 5281, 1, 4256, 4257, 3137, 103, 4102, 1, 4193, 5, 4, 161, 4098, 2] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 3, 3, 4, 2]) (J:=[4, 4, 4, 4, 4, 4, 5, 3]) (Q:=[(2, 5), (4, 3)]) [4257, 4256, 3, 4256, 4257, 4, 4096, 4197, 5126, 97, 129, 3078, 71, 7, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed49 : Sol 1 2 1 6 2 9 0 :=
  complete1
    (check_sound (I:=[4, 5, 5, 5, 5, 5, 2, 3, 3, 5]) (J:=[4, 3, 4, 4, 4, 4, 4, 4, 3, 4, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4), (5, 3), (5, 4)]) [4225, 1, 3233, 1, 4096, 161, 4096, 4256, 163, 4098, 4259, 4100, 3138, 97, 4102, 1, 99, 0, 163, 4096, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed50 : Sol 1 2 5 0 1 0 5 :=
  complete1
    (check_sound (I:=[4, 4, 4, 4, 2, 3, 4, 3]) (J:=[5, 5, 5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5)]) [5249, 5248, 3, 131, 5122, 5248, 3139, 97, 5, 4, 0, 129, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed51 : Sol 1 2 6 0 1 1 5 :=
  complete2
    (check_sound (I:=[3, 4, 4, 4, 4, 4, 3, 2, 4]) (J:=[5, 5, 5, 5, 5, 4, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5)]) [5217, 1, 129, 5120, 129, 5249, 5122, 131, 5250, 4194, 3074, 71, 7, 4, 129, 1] (by decide))
    (check_sound (I:=[4, 4, 4, 4, 4, 3, 3, 4, 2]) (J:=[5, 5, 5, 5, 5, 4, 3]) (Q:=[(2, 5)]) [5249, 1, 5248, 131, 5122, 5249, 129, 5216, 4098, 103, 129, 3078, 71, 7, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed52 : Sol 1 2 7 0 2 0 6 :=
  complete1
    (check_sound (I:=[3, 4, 4, 4, 3, 4, 4, 4, 4, 2]) (J:=[5, 5, 5, 3, 5, 5, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5)]) [5217, 1, 129, 5120, 129, 5249, 3074, 99, 5120, 129, 129, 5122, 5248, 133, 3076, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed53 : Sol 1 2 8 0 2 1 6 :=
  complete2
    (check_sound (I:=[4, 4, 4, 4, 4, 4, 3, 4, 2, 3, 4]) (J:=[5, 5, 5, 5, 5, 3, 3, 4, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5)]) [5249, 1, 5249, 129, 5120, 5248, 133, 5251, 97, 3072, 135, 3072, 65, 6, 4194, 5, 4, 5122, 131, 1] (by decide))
    (check_sound (I:=[4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2]) (J:=[5, 3, 5, 5, 5, 5, 5, 3, 4]) (Q:=[(2, 4)]) [5248, 2, 3201, 129, 5120, 5122, 131, 129, 5250, 5122, 5249, 129, 3072, 97, 4102, 103, 65, 6, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed54 : Sol 1 3 0 3 1 2 3 :=
  complete2
    (check_sound (I:=[3, 5, 3, 5, 3, 5, 2]) (J:=[5, 3, 5, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 3072, 5216, 2, 161, 4096, 4193, 161, 5120, 65, 3] (by decide))
    (check_sound (I:=[3, 5, 3, 5, 5, 2, 3]) (J:=[5, 5, 5, 4, 3, 4]) (Q:=[(2, 3)]) [5217, 1, 161, 5120, 5216, 163, 4259, 3138, 4100, 101, 0, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed55 : Sol 1 3 1 3 1 3 3 :=
  complete2
    (check_sound (I:=[5, 3, 3, 3, 5, 4, 5, 2]) (J:=[4, 5, 5, 5, 3, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4256, 2, 5216, 5122, 99, 97, 5281, 3076, 133, 3, 4258, 4100, 69, 4, 0] (by decide))
    (check_sound (I:=[5, 4, 5, 3, 3, 2, 5, 3]) (J:=[5, 5, 3, 4, 4, 4, 5]) (Q:=[(2, 3)]) [5281, 1, 5248, 3233, 4196, 103, 4102, 71, 6, 0, 4096, 161, 0, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed56 : Sol 1 4 0 4 1 4 3 :=
  complete2
    (check_sound (I:=[3, 5, 3, 5, 2, 5, 3, 3, 5]) (J:=[5, 3, 5, 4, 5, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 3072, 5216, 2, 161, 4096, 5184, 163, 1, 4192, 4098, 99, 161, 4098, 2] (by decide))
    (check_sound (I:=[5, 3, 3, 5, 3, 5, 3, 5, 2]) (J:=[4, 4, 4, 4, 5, 5, 5, 3]) (Q:=[(2, 3)]) [4257, 1, 4192, 4098, 97, 161, 4098, 2, 5217, 1, 161, 5120, 5217, 161, 3136, 1, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed57 : Sol 1 4 1 2 1 0 5 :=
  complete2
    (check_sound (I:=[4, 5, 3, 3, 3, 5, 3, 2]) (J:=[5, 3, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3232, 99, 5122, 1, 5216, 99, 5122, 161, 97, 5122, 65, 3] (by decide))
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 2, 5]) (J:=[5, 5, 5, 5, 5, 3]) (Q:=[(2, 3)]) [5216, 2, 129, 5120, 97, 5217, 1, 161, 5120, 5217, 3139, 165, 3, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed58 : Sol 1 5 0 3 1 1 5 :=
  complete2
    (check_sound (I:=[5, 3, 3, 3, 3, 5, 3, 5, 2]) (J:=[5, 3, 5, 5, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 3169, 5218, 101, 5124, 4, 99, 161, 5122, 2, 4192, 163, 5122, 67, 2] (by decide))
    (check_sound (I:=[3, 5, 3, 5, 5, 3, 3, 3, 2]) (J:=[5, 4, 5, 5, 5, 3, 5]) (Q:=[(2, 3)]) [5217, 1, 161, 4096, 5216, 163, 5122, 163, 5216, 3171, 5126, 103, 65, 7, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed59 : Sol 1 5 1 3 1 2 5 :=
  complete2
    (check_sound (I:=[3, 5, 3, 2, 5, 3, 3, 3, 4, 5]) (J:=[5, 5, 4, 5, 5, 5, 3, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 4193, 65, 163, 5120, 1, 5217, 97, 5120, 99, 129, 3072, 4259, 3, 1] (by decide))
    (check_sound (I:=[5, 3, 3, 3, 3, 3, 5, 5, 4, 2]) (J:=[5, 5, 5, 5, 5, 4, 4, 3]) (Q:=[(2, 3)]) [5280, 2, 5217, 5216, 101, 5216, 6, 101, 5285, 161, 4096, 129, 4096, 1, 3140, 1, 3, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed60 : Sol 1 6 0 4 1 3 5 :=
  complete2
    (check_sound (I:=[3, 5, 3, 5, 2, 5, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 4, 5, 4, 5, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5216, 2, 161, 3072, 5217, 1, 161, 4096, 5185, 163, 4192, 3, 5216, 4, 99, 4098, 161, 0, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 2]) (J:=[5, 4, 4, 4, 5, 5, 5, 5, 3]) (Q:=[(2, 3)]) [5217, 1, 161, 4096, 4193, 97, 4258, 4, 2, 5120, 97, 5216, 2, 161, 5120, 5216, 163, 3139, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed61 : Sol 1 7 0 3 1 0 7 :=
  complete1
    (check_sound (I:=[5, 5, 2, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 5, 3, 5, 5, 5, 5, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5280, 3137, 101, 5120, 101, 5124, 97, 99, 5124, 101, 97, 5122, 4, 163, 1, 5120, 97] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed62 : Sol 1 7 1 3 1 1 7 :=
  complete2
    (check_sound (I:=[5, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 3, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 5217, 5216, 101, 5124, 101, 97, 5219, 5126, 97, 129, 3072, 161, 0, 5124, 165, 4100, 69, 4, 3] (by decide))
    (check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 3, 5, 5, 3, 2]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 3]) (Q:=[(2, 3), (4, 4)]) [5216, 2, 129, 4096, 161, 5120, 5217, 97, 5219, 97, 5120, 101, 161, 5120, 161, 5120, 97, 3072, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed63 : Sol 1 8 0 4 1 2 7 :=
  complete2
    (check_sound (I:=[3, 5, 3, 5, 2, 5, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 4, 5, 5, 5, 4, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5216, 2, 161, 3072, 5217, 1, 161, 4096, 5184, 163, 1, 5216, 5122, 97, 97, 4192, 101, 5280, 6, 4, 2, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 3, 3, 5, 5, 3, 3, 3, 2, 3, 5, 3]) (J:=[5, 4, 4, 5, 5, 5, 3, 5, 5, 5]) (Q:=[(2, 3)]) [5217, 1, 161, 4096, 4193, 5219, 3, 161, 0, 5281, 5122, 3169, 99, 5220, 71, 6, 101, 5282, 6, 4, 2, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed64 : Sol 1 9 1 3 1 0 9 :=
  complete2
    (check_sound (I:=[4, 5, 3, 5, 3, 3, 3, 3, 2, 3, 3, 3, 5, 3]) (J:=[5, 3, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5249, 1, 3233, 97, 5120, 2, 5280, 99, 5122, 97, 5216, 5122, 99, 65, 101, 5124, 101, 97, 5120, 1, 161, 1, 5120, 97] (by decide))
    (check_sound (I:=[3, 4, 3, 3, 5, 3, 3, 3, 3, 5, 5, 3, 3, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 3]) (Q:=[(2, 3)]) [5217, 1, 129, 5120, 97, 5216, 2, 161, 5120, 5217, 97, 5219, 97, 5120, 161, 5120, 161, 97, 5124, 3171, 5, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed65 : Sol 1 10 0 4 1 1 9 :=
  complete2
    (check_sound (I:=[3, 5, 3, 3, 3, 3, 5, 5, 3, 3, 5, 3, 2, 3, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 5217, 5219, 3, 97, 97, 5122, 161, 5283, 2, 5120, 99, 5219, 161, 5219, 3078, 65, 6, 101, 0, 2, 5120, 97] (by decide))
    (check_sound (I:=[5, 5, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3]) (J:=[5, 5, 3, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 4)]) [5280, 5281, 3232, 4, 4194, 5122, 71, 103, 5126, 97, 5120, 101, 5126, 97, 0, 99, 97, 5124, 101, 5124, 161, 99, 3, 2, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed66 : Sol 2 0 0 4 1 4 1 :=
  complete1
    (check_sound (I:=[5, 2, 5, 5, 2, 5]) (J:=[5, 4, 4, 3, 4, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 4161, 163, 4098, 163, 3074, 4160, 1, 161, 4098, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed67 : Sol 2 0 0 6 2 7 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 5, 2]) (J:=[4, 3, 4, 4, 4, 4, 3, 4, 4]) (Q:=[(2, 3), (2, 4), (5, 3), (5, 4)]) [4257, 1, 3232, 4098, 161, 4096, 4163, 4, 163, 4096, 161, 3072, 4258, 4098, 67, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed68 : Sol 2 0 1 4 1 5 1 :=
  complete2
    (check_sound (I:=[5, 5, 5, 5, 2, 4, 2]) (J:=[4, 4, 4, 4, 5, 3, 4]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 4256, 4098, 161, 4259, 5124, 3139, 135, 4096, 65, 7, 4, 2] (by decide))
    (check_sound (I:=[5, 2, 5, 5, 4, 5, 2]) (J:=[4, 5, 4, 4, 3, 4, 4]) (Q:=[(2, 5)]) [4257, 1, 5184, 1, 161, 4096, 4257, 129, 3072, 4258, 4098, 65, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed69 : Sol 2 0 1 4 3 1 3 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 4, 2]) (J:=[3, 5, 5, 5, 3, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [3233, 1, 5120, 161, 5280, 5122, 3235, 3138, 135, 0, 4100, 65, 5, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed70 : Sol 2 0 1 6 2 8 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 5, 2, 5, 2, 4]) (J:=[4, 4, 4, 4, 4, 4, 4, 3, 3, 4]) (Q:=[(2, 3), (2, 4), (4, 3), (4, 4), (5, 3), (5, 4)]) [4257, 1, 4257, 4098, 163, 4256, 4098, 4257, 65, 7, 4100, 161, 3138, 1, 3076, 4227, 5, 3, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed71 : Sol 2 0 2 2 1 1 3 :=
  complete1
    (check_sound (I:=[5, 2, 4, 4, 5, 2]) (J:=[5, 4, 5, 5, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 4160, 129, 5120, 129, 5120, 161, 3136, 1, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed72 : Sol 2 1 0 3 1 1 3 :=
  complete1
    (check_sound (I:=[5, 2, 5, 5, 3, 2]) (J:=[5, 5, 5, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 5184, 161, 5120, 161, 3169, 4100, 65, 5, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed73 : Sol 2 1 0 5 1 6 1 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 3, 2, 5]) (J:=[4, 4, 4, 4, 4, 5, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 4256, 4098, 161, 4257, 4100, 5184, 97, 3072, 71, 7, 4, 163, 4098, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed74 : Sol 2 1 0 5 4 0 4 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 2, 5, 2, 5]) (J:=[5, 5, 5, 3, 3, 5, 3, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5217, 5281, 161, 3072, 65, 4, 3072, 163, 5120, 3138, 1, 1, 161, 3072] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed75 : Sol 2 1 0 7 2 9 0 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 5, 2, 3, 5, 5, 2]) (J:=[4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (5, 3), (5, 4)]) [4256, 2, 4257, 4098, 4257, 4261, 5, 4261, 4102, 71, 103, 3078, 1, 4100, 165, 161, 4100, 3141, 6, 5, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed76 : Sol 2 1 1 3 1 2 3 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 4, 3, 2]) (J:=[5, 5, 5, 4, 4, 3]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 5280, 5281, 4164, 129, 4096, 101, 3078, 1, 4, 67, 3] (by decide))
    (check_sound (I:=[5, 4, 5, 5, 2, 3, 2]) (J:=[5, 5, 5, 4, 3, 4]) (Q:=[(2, 3)]) [5280, 2, 5249, 5282, 4098, 163, 3141, 103, 4102, 1, 67, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed77 : Sol 2 1 1 3 2 0 4 :=
  complete1
    (check_sound (I:=[5, 5, 2, 5, 4, 3, 2]) (J:=[3, 5, 5, 5, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 161, 5184, 1, 5280, 131, 5122, 3169, 65, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed78 : Sol 2 1 1 5 1 7 1 :=
  complete2
    (check_sound (I:=[5, 5, 5, 2, 5, 5, 4, 3, 2]) (J:=[4, 4, 4, 4, 4, 4, 4, 3, 5]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 4257, 4098, 163, 4162, 1, 4256, 4257, 4098, 129, 3072, 97, 5126, 1, 67, 4, 3] (by decide))
    (check_sound (I:=[4, 5, 5, 5, 5, 2, 3, 2, 5]) (J:=[4, 4, 4, 4, 4, 4, 5, 3, 4]) (Q:=[(2, 3)]) [4225, 1, 4256, 2, 4256, 4098, 161, 4257, 4100, 5184, 97, 3072, 71, 7, 4, 163, 4098, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed79 : Sol 2 1 1 5 4 1 4 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 5, 2, 3, 4, 2]) (J:=[5, 5, 5, 5, 3, 3, 4, 3, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 5280, 3, 5282, 5281, 3074, 161, 3078, 71, 7, 4196, 3074, 135, 0, 3140, 1, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed80 : Sol 2 1 1 7 2 10 0 :=
  complete1
    (check_sound (I:=[5, 5, 2, 5, 5, 5, 5, 2, 3, 4, 5]) (J:=[4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 4]) (Q:=[(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4), (5, 3), (5, 4)]) [4257, 1, 4256, 4098, 65, 163, 4098, 4098, 161, 4259, 4100, 165, 4100, 3136, 97, 5, 5, 4098, 3203, 4256, 2, 1, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed81 : Sol 2 1 2 3 2 1 4 :=
  complete1
    (check_sound (I:=[5, 4, 5, 5, 2, 3, 4, 2]) (J:=[5, 5, 5, 5, 4, 3, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 5248, 3, 5282, 5122, 161, 4160, 97, 3072, 135, 0, 3076, 65, 4, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed82 : Sol 2 2 0 4 1 3 3 :=
  complete1
    (check_sound (I:=[3, 5, 5, 5, 5, 2, 3, 2]) (J:=[5, 5, 5, 4, 4, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 5280, 163, 4257, 4165, 6, 3168, 4098, 71, 6, 5, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed83 : Sol 2 2 1 4 1 4 3 :=
  complete2
    (check_sound (I:=[3, 5, 3, 5, 5, 2, 5, 4, 2]) (J:=[5, 4, 4, 4, 4, 5, 5, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 4096, 4193, 161, 4258, 4, 4098, 5184, 161, 5120, 129, 3072, 65, 4, 3] (by decide))
    (check_sound (I:=[5, 2, 5, 5, 5, 3, 2, 3, 4]) (J:=[4, 5, 5, 5, 4, 3, 4, 4]) (Q:=[(3, 3)]) [4257, 1, 5185, 2, 161, 5120, 5281, 161, 4194, 3136, 97, 4096, 6, 133, 4100, 2, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed84 : Sol 2 2 2 2 1 0 5 :=
  complete2
    (check_sound (I:=[3, 4, 4, 5, 3, 2, 5, 2]) (J:=[5, 5, 3, 5, 5, 5]) (Q:=[(2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5216, 2, 129, 5120, 129, 3232, 5122, 97, 5120, 67, 163, 5122, 67, 2] (by decide))
    (check_sound (I:=[4, 4, 3, 5, 3, 5, 2, 2]) (J:=[5, 5, 5, 5, 5, 3]) (Q:=[(2, 3)]) [5248, 2, 5249, 97, 5120, 163, 5217, 161, 5120, 3138, 1, 4, 67, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed85 : Sol 2 3 0 3 1 0 5 :=
  complete1
    (check_sound (I:=[5, 3, 3, 3, 5, 5, 2, 2]) (J:=[5, 5, 5, 5, 3, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5216, 5217, 97, 5120, 165, 161, 3138, 1, 3, 5184, 1, 0] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed86 : Sol 2 3 1 3 1 1 5 :=
  complete2
    (check_sound (I:=[3, 5, 5, 5, 4, 2, 3, 2, 3]) (J:=[5, 5, 5, 5, 3, 4, 5]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5217, 1, 161, 5120, 5280, 5281, 131, 3139, 103, 4096, 65, 7, 3, 2, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 2, 3, 3, 5, 4, 5, 2]) (J:=[5, 5, 5, 5, 4, 5, 3]) (Q:=[(4, 3)]) [5216, 2, 161, 5120, 5185, 99, 97, 5120, 163, 4224, 3, 5122, 161, 3136, 1, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed87 : Sol 2 4 0 4 1 2 5 :=
  complete1
    (check_sound (I:=[5, 2, 5, 5, 3, 5, 3, 3, 2, 3]) (J:=[4, 5, 4, 5, 5, 3, 5, 5]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [4257, 1, 5185, 2, 161, 4096, 5281, 97, 5283, 1, 3171, 5221, 5126, 67, 7, 99, 0, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed88 : Sol 2 5 1 3 1 0 7 :=
  complete2
    (check_sound (I:=[4, 3, 5, 3, 3, 3, 5, 3, 2, 5, 2]) (J:=[5, 3, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3168, 163, 5120, 1, 5216, 99, 5122, 99, 161, 5120, 5219, 3, 67, 163, 5122, 67, 2] (by decide))
    (check_sound (I:=[4, 2, 5, 5, 3, 3, 3, 5, 3, 2, 3]) (J:=[5, 5, 5, 5, 3, 5, 5, 5]) (Q:=[(2, 3)]) [5249, 1, 5185, 163, 1, 5280, 5122, 3171, 99, 5217, 5126, 167, 97, 65, 7, 4, 3, 5120, 97] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed89 : Sol 2 6 0 4 1 1 7 :=
  complete1
    (check_sound (I:=[3, 5, 5, 5, 5, 2, 3, 3, 3, 3, 2, 3]) (J:=[5, 5, 5, 5, 5, 3, 5, 4, 5]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5216, 2, 161, 5120, 5281, 161, 5280, 5122, 3137, 103, 5120, 103, 97, 4100, 97, 5120, 71, 6, 101, 0, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed90 : Sol 3 0 1 4 2 1 4 :=
  complete1
    (check_sound (I:=[5, 2, 5, 5, 5, 2, 4, 2]) (J:=[5, 5, 5, 5, 3, 4, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 5185, 5282, 2, 161, 5280, 3139, 6, 4096, 129, 3140, 1, 3, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed91 : Sol 3 1 0 5 3 0 5 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 5, 2, 2, 5, 2]) (J:=[3, 5, 3, 5, 5, 3, 5, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [3232, 2, 5120, 97, 3232, 2, 5120, 161, 5281, 3074, 5184, 1, 65, 163, 5120, 65, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed92 : Sol 3 1 1 3 1 0 5 :=
  complete2
    (check_sound (I:=[5, 3, 5, 2, 2, 4, 5, 2]) (J:=[5, 5, 5, 5, 5, 3]) (Q:=[(2, 3), (2, 5), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5280, 2, 5216, 5281, 65, 5, 67, 2, 5120, 129, 5281, 3074, 67, 3] (by decide))
    (check_sound (I:=[5, 3, 5, 4, 2, 5, 2, 2]) (J:=[5, 3, 5, 5, 5, 5]) (Q:=[(3, 3)]) [5281, 1, 3169, 5282, 5122, 129, 5188, 4, 163, 5120, 65, 69, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed93 : Sol 3 1 1 5 3 1 5 :=
  complete2
    (check_sound (I:=[5, 5, 5, 5, 2, 2, 5, 4, 2, 3]) (J:=[5, 5, 5, 5, 5, 3, 4, 3, 3]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5280, 2, 5281, 5280, 5285, 5126, 71, 71, 6, 3072, 4261, 129, 3072, 65, 6, 101, 3072, 4, 0] (by decide))
    (check_sound (I:=[4, 5, 5, 5, 5, 2, 5, 3, 2, 2]) (J:=[5, 3, 5, 5, 5, 5, 3, 4, 3]) (Q:=[(2, 4)]) [5248, 2, 3232, 163, 5122, 5122, 5280, 165, 5189, 167, 3078, 103, 4096, 71, 6, 3072, 65, 4, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed94 : Sol 3 1 2 3 1 1 5 :=
  complete2
    (check_sound (I:=[5, 2, 5, 5, 4, 2, 4, 3, 2]) (J:=[5, 5, 5, 5, 5, 3, 4]) (Q:=[(2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 5184, 3, 161, 5120, 161, 5251, 5186, 1, 3203, 97, 4102, 65, 7, 4, 3] (by decide))
    (check_sound (I:=[3, 5, 2, 2, 5, 5, 4, 4, 2]) (J:=[5, 5, 5, 5, 5, 3, 4]) (Q:=[(2, 3)]) [5216, 2, 161, 5120, 5185, 65, 163, 0, 5120, 161, 5248, 3074, 4227, 65, 5, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed95 : Sol 3 2 0 4 1 1 5 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 3, 2, 2, 3]) (J:=[5, 5, 5, 5, 5, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4), (5, 5)]) [5280, 5281, 2, 5283, 161, 5120, 5186, 97, 3072, 71, 7, 4100, 65, 99, 0, 3] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed96 : Sol 4 0 1 4 1 1 5 :=
  complete1
    (check_sound (I:=[5, 5, 5, 5, 2, 2, 2, 4, 2]) (J:=[5, 5, 5, 5, 5, 3, 4]) (Q:=[(2, 3), (2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5)]) [5281, 1, 5280, 5281, 5284, 71, 6, 5185, 6, 3137, 133, 0, 4096, 65, 5, 1] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed97 : Sol 4 1 0 5 2 0 6 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 2, 5, 2, 2, 5, 2]) (J:=[5, 5, 5, 3, 5, 3, 5, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5217, 5281, 161, 3072, 65, 4, 5120, 163, 3138, 1, 5122, 67, 163, 5122, 67, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed98 : Sol 4 1 1 5 2 1 6 :=
  complete2
    (check_sound (I:=[4, 5, 5, 5, 5, 2, 2, 3, 2, 5, 2]) (J:=[5, 3, 5, 5, 5, 5, 3, 4, 5]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 3), (5, 4), (5, 5)]) [5249, 1, 3232, 163, 5120, 5122, 5282, 165, 5185, 71, 6, 3169, 4102, 65, 7, 4, 163, 5120, 65, 3] (by decide))
    (check_sound (I:=[5, 5, 5, 5, 2, 5, 2, 2, 4, 2, 3]) (J:=[5, 5, 5, 5, 5, 5, 4, 3, 3]) (Q:=[(4, 4)]) [5280, 2, 5281, 5280, 5283, 65, 7, 5284, 5122, 65, 71, 135, 4102, 3074, 71, 7, 3076, 101, 0, 3] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed99 : Sol 4 2 1 4 1 0 7 :=
  complete2
    (check_sound (I:=[4, 3, 5, 2, 5, 2, 5, 2, 2, 5, 3]) (J:=[5, 3, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 3), (3, 5), (4, 3), (4, 5), (5, 3), (5, 5)]) [5248, 2, 3169, 161, 5122, 2, 5184, 161, 0, 5184, 1, 161, 5120, 5185, 65, 163, 0, 5120, 97] (by decide))
    (check_sound (I:=[3, 5, 3, 2, 5, 2, 5, 2, 4, 5, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 3]) (Q:=[(2, 3)]) [5217, 1, 161, 5120, 5216, 67, 163, 5184, 1, 3, 5281, 1, 5185, 131, 5122, 3233, 65, 4, 0] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed100 : Sol 5 1 0 5 1 0 7 :=
  complete1
    (check_sound (I:=[5, 3, 5, 5, 2, 5, 2, 2, 5, 2, 2]) (J:=[5, 5, 3, 5, 5, 5, 5, 5]) (Q:=[(2, 3), (2, 5), (3, 3), (3, 5), (5, 3), (5, 5)]) [5281, 1, 5217, 3235, 5124, 165, 67, 4, 5120, 163, 5185, 69, 4, 5281, 5124, 67, 5, 67, 2] (by decide))
    (by decide) (by decide) (by decide)
set_option maxHeartbeats 3200000 in
theorem seed101 : Sol 5 1 1 5 1 1 7 :=
  complete2
    (check_sound (I:=[5, 2, 5, 2, 5, 2, 2, 5, 5, 4, 3, 2]) (J:=[5, 5, 5, 5, 5, 5, 5, 4, 3]) (Q:=[(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (5, 4), (5, 5)]) [5280, 2, 5184, 161, 5120, 65, 163, 5120, 5187, 4, 67, 163, 5120, 5283, 3, 4225, 97, 3140, 1, 4, 3] (by decide))
    (check_sound (I:=[5, 2, 5, 5, 5, 2, 2, 2, 5, 2, 4, 3]) (J:=[5, 5, 5, 5, 5, 5, 5, 4, 3]) (Q:=[(5, 3)]) [5281, 1, 5185, 163, 5122, 163, 5280, 5185, 71, 71, 6, 5120, 165, 5124, 4163, 135, 97, 3072, 6, 0, 2] (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

def payOK (z : State) : Prop := ∃ Q, Chunk (left z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) (right z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) Q
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem payAll : ∀ z ∈ groups, payOK z := by
  simp only [groups,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
  exact ⟨pay0,pay1,pay2,pay3,pay4,pay5,pay6,pay7,pay8,pay9,pay10,pay11,pay12,pay13,pay14,pay15,pay16,pay17,pay18,pay19,pay20,pay21,pay22,pay23,pay24,pay25,pay26,pay27,pay28,pay29,pay30⟩

def seedOK (z : State) : Prop := Sol z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem seedAll : ∀ z ∈ seeds, seedOK z := by
  simp only [seeds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]
  exact ⟨seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18,seed19,seed20,seed21,seed22,seed23,seed24,seed25,seed26,seed27,seed28,seed29,seed30,seed31,seed32,seed33,seed34,seed35,seed36,seed37,seed38,seed39,seed40,seed41,seed42,seed43,seed44,seed45,seed46,seed47,seed48,seed49,seed50,seed51,seed52,seed53,seed54,seed55,seed56,seed57,seed58,seed59,seed60,seed61,seed62,seed63,seed64,seed65,seed66,seed67,seed68,seed69,seed70,seed71,seed72,seed73,seed74,seed75,seed76,seed77,seed78,seed79,seed80,seed81,seed82,seed83,seed84,seed85,seed86,seed87,seed88,seed89,seed90,seed91,seed92,seed93,seed94,seed95,seed96,seed97,seed98,seed99,seed100,seed101⟩


def fits (c d e f t q g : ℕ) (s : State) : Prop :=
  let (i,j,l,k,m,u,n) := s
  ((i = 0 ∨ i < c) ∧ (j = 0 ∨ j < d) ∧ (l = 0 ∨ l < e) ∧ (k = 0 ∨ k < f) ∧ (m = 0 ∨ m < t) ∧ (u = 0 ∨ u < q) ∧ (n = 0 ∨ n < g))
theorem excluded {c d e f t q g : ℕ} (h : good c d e f t q g) (c2 : 2 ≤ c) (d0 : d ≤ 0) (q0 : q ≤ 0) : False := by
  have := h.2.2.1
  omega
theorem rewriteAll {c d e f t q g i j l k m u n : ℕ} (c0 : c = i) (d0 : d = j) (e0 : e = l) (f0 : f = k) (t0 : t = m) (q0 : q = u) (g0 : g = n) :
    (c,d,e,f,t,q,g) = (i,j,l,k,m,u,n) := by subst_vars; rfl
theorem boundrow6c {c d e t q g bd be bt bq bg : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : t ≤ bt) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 6*w+4*bd+2*be+bt < 2*bq+5*bg+6) : w ≤ c := by omega
theorem boundrow6d {c d e t q g bc be bt bq bg : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (c0 : c ≤ bc) (e0 : e ≤ be) (t0 : t ≤ bt) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 6*bc+4*w+2*be+bt < 2*bq+5*bg+4) : w ≤ d := by omega
theorem boundrow6t {c d e t q g bc bd be bq bg : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 6*bc+4*bd+2*be+w < 2*bq+5*bg+1) : w ≤ t := by omega
theorem boundrow6q {c d e t q g bc bd be bt bg : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 6*bc+4*bd+2*be+bt < 2*w+5*bg+2) : q ≤ w := by omega
theorem boundrow6g {c d e t q g bc bd be bt bq : ℕ} (r : 2*q+5*g = 6*c+4*d+2*e+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : t ≤ bt) (q0 : bq ≤ q) (w : ℕ) (lt : 6*bc+4*bd+2*be+bt < 2*bq+5*w+5) : g ≤ w := by omega
theorem boundrow3c {c d e f q g bd be bf bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*w+3*bd+2*be+bf < 2*bq+4*bg+4) : w ≤ c := by omega
theorem boundrow3d {c d e f q g bc be bf bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*w+2*be+bf < 2*bq+4*bg+3) : w ≤ d := by omega
theorem boundrow3e {c d e f q g bc bd bf bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*bd+2*w+bf < 2*bq+4*bg+2) : w ≤ e := by omega
theorem boundrow3f {c d e f q g bc bd be bq bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*bd+2*be+w < 2*bq+4*bg+1) : w ≤ f := by omega
theorem boundrow3q {c d e f q g bc bd be bf bg : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (g0 : bg ≤ g) (w : ℕ) (lt : 4*bc+3*bd+2*be+bf < 2*w+4*bg+2) : q ≤ w := by omega
theorem boundrow3g {c d e f q g bc bd be bf bq : ℕ} (r : 2*q+4*g = 4*c+3*d+2*e+f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (w : ℕ) (lt : 4*bc+3*bd+2*be+bf < 2*bq+4*w+4) : g ≤ w := by omega
theorem boundrow5X {c d e f t q bc bd be bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (lt : 4*bc+bd+4*bt+2*bq < 2*be+5*bf) : False := by omega
theorem boundrow5c {c d e f t q bd be bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (d0 : d ≤ bd) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*w+bd+4*bt+2*bq < 2*be+5*bf+4) : w ≤ c := by omega
theorem boundrow5d {c d e f t q bc be bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+w+4*bt+2*bq < 2*be+5*bf+1) : w ≤ d := by omega
theorem boundrow5e {c d e f t q bc bd bf bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+bd+4*bt+2*bq < 2*w+5*bf+2) : e ≤ w := by omega
theorem boundrow5f {c d e f t q bc bd be bt bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+bd+4*bt+2*bq < 2*be+5*w+5) : f ≤ w := by omega
theorem boundrow5t {c d e f t q bc bd be bf bq : ℕ} (r : 2*e+5*f = 4*c+d+4*t+2*q)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (w : ℕ) (lt : 4*bc+bd+4*w+2*bq < 2*be+5*bf+4) : w ≤ t := by omega
theorem boundrow1c {c d e f t q g bd be bf bt bq bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*w+2*bd+2*be+2*bf < bt+2*bq+3*bg+2) : w ≤ c := by omega
theorem boundrow1d {c d e f t q g bc be bf bt bq bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+2*w+2*be+2*bf < bt+2*bq+3*bg+2) : w ≤ d := by omega
theorem boundrow1f {c d e f t q g bc bd be bt bq bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+2*bd+2*be+2*w < bt+2*bq+3*bg+2) : w ≤ f := by omega
theorem boundrow1q {c d e f t q g bc bd be bf bt bg : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+2*bd+2*be+2*bf < bt+2*w+3*bg+2) : q ≤ w := by omega
theorem boundrow1g {c d e f t q g bc bd be bf bt bq : ℕ} (r : t+2*q+3*g = 2*c+2*d+2*e+2*f)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*bc+2*bd+2*be+2*bf < bt+2*bq+3*w+3) : g ≤ w := by omega
theorem boundrow2c {c d f t g bd bf bt bg : ℕ} (r : f+g = 2*c+d+t)
    (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*w+bd+bt < bf+bg+2) : w ≤ c := by omega
theorem boundrow2d {c d f t g bc bf bt bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+w+bt < bf+bg+1) : w ≤ d := by omega
theorem boundrow2f {c d f t g bc bd bt bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (t0 : t ≤ bt) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+bd+bt < w+bg+1) : f ≤ w := by omega
theorem boundrow2t {c d f t g bc bd bf bg : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (g0 : bg ≤ g) (w : ℕ) (lt : 2*bc+bd+w < bf+bg+1) : w ≤ t := by omega
theorem boundrow2g {c d f t g bc bd bf bt : ℕ} (r : f+g = 2*c+d+t)
    (c0 : c ≤ bc) (d0 : d ≤ bd) (f0 : bf ≤ f) (t0 : t ≤ bt) (w : ℕ) (lt : 2*bc+bd+bt < bf+w+1) : g ≤ w := by omega
theorem boundrow4e {c e f t q g bc bf bt bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*bq+bg < 2*w+4*bf+2) : e ≤ w := by omega
theorem boundrow4f {c e f t q g bc be bt bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*bq+bg < 2*be+4*w+4) : f ≤ w := by omega
theorem boundrow4t {c e f t q g bc be bf bq bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*w+2*bq+bg < 2*be+4*bf+3) : w ≤ t := by omega
theorem boundrow4q {c e f t q g bc be bf bt bg : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bc+3*bt+2*w+bg < 2*be+4*bf+2) : w ≤ q := by omega
theorem boundrow4g {c e f t q g bc be bf bt bq : ℕ} (r : 2*e+4*f = 2*c+3*t+2*q+g)
    (c0 : c ≤ bc) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bc+3*bt+2*bq+w < 2*be+4*bf+1) : w ≤ g := by omega
theorem boundrow7d {d e f t q g be bf bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : w+2*be+3*bf < 2*bt+2*bq+2*bg+1) : w ≤ d := by omega
theorem boundrow7e {d e f t q g bd bf bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*w+3*bf < 2*bt+2*bq+2*bg+2) : w ≤ e := by omega
theorem boundrow7f {d e f t q g bd be bt bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*be+3*w < 2*bt+2*bq+2*bg+3) : w ≤ f := by omega
theorem boundrow7t {d e f t q g bd be bf bq bg : ℕ} (r : 2*t+2*q+2*g = d+2*e+3*f)
    (d0 : d ≤ bd) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : bd+2*be+3*bf < 2*w+2*bq+2*bg+2) : t ≤ w := by omega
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
theorem boundrow0t {d e f t q g bd be bf bq bg : ℕ} (r : d+2*e+3*f = 2*t+2*q+2*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*w+2*bq+2*bg < bd+2*be+3*bf+2) : w ≤ t := by omega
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
theorem boundrow11t {c e f t q g bc be bf bq bg : ℕ} (r : 2*c+3*t+2*q+g = 2*e+4*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (g0 : bg ≤ g) (w : ℕ) (lt : 2*be+4*bf < 2*bc+3*w+2*bq+bg+3) : t ≤ w := by omega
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
theorem boundrow9t {c d f t g bc bd bf bg : ℕ} (r : 2*c+d+t = f+g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : f ≤ bf) (g0 : g ≤ bg) (w : ℕ) (lt : bf+bg < 2*bc+bd+w+1) : t ≤ w := by omega
theorem boundrow9g {c d f t g bc bd bf bt : ℕ} (r : 2*c+d+t = f+g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : f ≤ bf) (t0 : bt ≤ t) (w : ℕ) (lt : bf+w < 2*bc+bd+bt+1) : w ≤ g := by omega
theorem boundrow8X {c d e f t q g bc bd be bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (lt : bt+2*bq+3*bg < 2*bc+2*bd+2*be+2*bf) : False := by omega
theorem boundrow8c {c d e f t q g bd be bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*w+2*bd+2*be+2*bf+2) : c ≤ w := by omega
theorem boundrow8d {c d e f t q g bc be bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*bc+2*w+2*be+2*bf+2) : d ≤ w := by omega
theorem boundrow8e {c d e f t q g bc bd bf bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*bc+2*bd+2*w+2*bf+2) : e ≤ w := by omega
theorem boundrow8f {c d e f t q g bc bd be bt bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : t ≤ bt) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*bq+3*bg < 2*bc+2*bd+2*be+2*w+2) : f ≤ w := by omega
theorem boundrow8t {c d e f t q g bc bd be bf bq bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : w+2*bq+3*bg < 2*bc+2*bd+2*be+2*bf+1) : w ≤ t := by omega
theorem boundrow8q {c d e f t q g bc bd be bf bt bg : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (g0 : g ≤ bg) (w : ℕ) (lt : bt+2*w+3*bg < 2*bc+2*bd+2*be+2*bf+2) : w ≤ q := by omega
theorem boundrow8g {c d e f t q g bc bd be bf bt bq : ℕ} (r : 2*c+2*d+2*e+2*f = t+2*q+3*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (t0 : t ≤ bt) (q0 : q ≤ bq) (w : ℕ) (lt : bt+2*bq+3*w < 2*bc+2*bd+2*be+2*bf+3) : w ≤ g := by omega
theorem boundrow12c {c d e f t q bd be bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*bf < 4*w+bd+4*bt+2*bq+4) : c ≤ w := by omega
theorem boundrow12d {c d e f t q bc be bf bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*bf < 4*bc+w+4*bt+2*bq+1) : d ≤ w := by omega
theorem boundrow12f {c d e f t q bc bd be bt bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (t0 : bt ≤ t) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*w < 4*bc+bd+4*bt+2*bq+5) : w ≤ f := by omega
theorem boundrow12t {c d e f t q bc bd be bf bq : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (q0 : bq ≤ q) (w : ℕ) (lt : 2*be+5*bf < 4*bc+bd+4*w+2*bq+4) : t ≤ w := by omega
theorem boundrow12q {c d e f t q bc bd be bf bt : ℕ} (r : 4*c+d+4*t+2*q = 2*e+5*f)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : e ≤ be) (f0 : f ≤ bf) (t0 : bt ≤ t) (w : ℕ) (lt : 2*be+5*bf < 4*bc+bd+4*bt+2*w+2) : q ≤ w := by omega
theorem boundrow10X {c d e f q g bc bd be bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (lt : 2*bq+4*bg < 4*bc+3*bd+2*be+bf) : False := by omega
theorem boundrow10c {c d e f q g bd be bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*w+3*bd+2*be+bf+4) : c ≤ w := by omega
theorem boundrow10d {c d e f q g bc be bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*bc+3*w+2*be+bf+3) : d ≤ w := by omega
theorem boundrow10e {c d e f q g bc bd bf bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (f0 : bf ≤ f) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*bc+3*bd+2*w+bf+2) : e ≤ w := by omega
theorem boundrow10f {c d e f q g bc bd be bq bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+4*bg < 4*bc+3*bd+2*be+w+1) : f ≤ w := by omega
theorem boundrow10q {c d e f q g bc bd be bf bg : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (g0 : g ≤ bg) (w : ℕ) (lt : 2*w+4*bg < 4*bc+3*bd+2*be+bf+2) : w ≤ q := by omega
theorem boundrow10g {c d e f q g bc bd be bf bq : ℕ} (r : 4*c+3*d+2*e+f = 2*q+4*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (f0 : bf ≤ f) (q0 : q ≤ bq) (w : ℕ) (lt : 2*bq+4*w < 4*bc+3*bd+2*be+bf+4) : w ≤ g := by omega
theorem boundrow13X {c d e t q g bc bd be bt bq bg : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : bt ≤ t) (q0 : q ≤ bq) (g0 : g ≤ bg) (lt : 2*bq+5*bg < 6*bc+4*bd+2*be+bt) : False := by omega
theorem boundrow13c {c d e t q g bd be bt bq bg : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : bt ≤ t) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+5*bg < 6*w+4*bd+2*be+bt+6) : c ≤ w := by omega
theorem boundrow13d {c d e t q g bc be bt bq bg : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (c0 : bc ≤ c) (e0 : be ≤ e) (t0 : bt ≤ t) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+5*bg < 6*bc+4*w+2*be+bt+4) : d ≤ w := by omega
theorem boundrow13t {c d e t q g bc bd be bq bg : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (q0 : q ≤ bq) (g0 : g ≤ bg) (w : ℕ) (lt : 2*bq+5*bg < 6*bc+4*bd+2*be+w+1) : t ≤ w := by omega
theorem boundrow13q {c d e t q g bc bd be bt bg : ℕ} (r : 6*c+4*d+2*e+t = 2*q+5*g)
    (c0 : bc ≤ c) (d0 : bd ≤ d) (e0 : be ≤ e) (t0 : bt ≤ t) (g0 : g ≤ bg) (w : ℕ) (lt : 2*w+5*bg < 6*bc+4*bd+2*be+bt+2) : w ≤ q := by omega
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
  have tl1 : 1 ≤ t := h.2.1
  have ql0 : 0 ≤ q := Nat.zero_le _
  have gl0 : 0 ≤ g := Nat.zero_le _
  rcases le_or_gt f 2 with fu2|fl3
  · have gl1 := boundrow9g row9 cl1 dl0 fu2 tl1 1 (by decide)
    rcases le_or_gt e 1 with eu1|el2
    · have cu3 := boundrow11c row11 eu1 fu2 tl1 ql0 gl1 3 (by decide)
      have fl1 := boundrow11f row11 cl1 eu1 tl1 ql0 gl1 1 (by decide)
      have tu2 := boundrow11t row11 cl1 eu1 fu2 ql0 gl1 2 (by decide)
      have qu2 := boundrow11q row11 cl1 eu1 fu2 tl1 gl1 2 (by decide)
      have gu5 := boundrow11g row11 cl1 eu1 fu2 tl1 ql0 5 (by decide)
      have cu2 := boundrow12c row12 dl0 eu1 fu2 tl1 ql0 2 (by decide)
      have du4 := boundrow12d row12 cl1 eu1 fu2 tl1 ql0 4 (by decide)
      have fl2 := boundrow12f row12 cl1 dl0 eu1 tl1 ql0 2 (by decide)
      rcases le_or_gt d 1 with du1|dl2
      · have gu3 := boundrow7g row7 du1 eu1 fu2 tl1 ql0 3 (by decide)
        rcases le_or_gt d 0 with du0|dl1
        · rcases le_or_gt e 0 with eu0|el1
          · have qu1 := boundrow7q row7 du0 eu0 fu2 tl1 gl1 1 (by decide)
            have gu2 := boundrow7g row7 du0 eu0 fu2 tl1 ql0 2 (by decide)
            have cu1 := boundrow9c row9 dl0 fu2 tl1 gu2 1 (by decide)
            have gu1 := boundrow3g row3 cu1 du0 eu0 fu2 ql0 1 (by decide)
            have ql1 := boundrow10q row10 cl1 dl0 el0 fl2 gu1 1 (by decide)
            have tu1 := boundrow11t row11 cl1 eu0 fu2 ql1 gl1 1 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu1 gl1)]; decide)
          · rcases le_or_gt q 0 with qu0|ql1
            · have gl2 := boundrow0g row0 dl0 el1 fl2 tu2 qu0 2 (by decide)
              rcases le_or_gt c 1 with cu1|cl2
              · have gu2 := boundrow1g row1 cu1 du0 eu1 fu2 tl1 ql0 2 (by decide)
                have tl2 := boundrow8t row8 cl1 dl0 el1 fl2 qu0 gu2 2 (by decide)
                exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu2 gl2)]; decide)
              · have gl3 := boundrow8g row8 cl2 dl0 el1 fl2 tu2 qu0 3 (by decide)
                have tu1 := boundrow9t row9 cl2 dl0 fu2 gu3 1 (by decide)
                exact False.elim (excluded h cl2 du0 qu0)
            · have gu2 := boundrow7g row7 du0 eu1 fu2 tl1 ql1 2 (by decide)
              have cu1 := boundrow9c row9 dl0 fu2 tl1 gu2 1 (by decide)
              have gu1 := boundrow3g row3 cu1 du0 eu1 fu2 ql1 1 (by decide)
              have ql2 := boundrow10q row10 cl1 dl0 el1 fl2 gu1 2 (by decide)
              have tu1 := boundrow11t row11 cl1 eu1 fu2 ql2 gl1 1 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu1 gl1)]; decide)
        · have cu1 := boundrow9c row9 dl1 fu2 tl1 gu3 1 (by decide)
          have gl2 := boundrow9g row9 cl1 dl1 fu2 tl1 2 (by decide)
          have qu1 := boundrow3q row3 cu1 du1 eu1 fu2 gl2 1 (by decide)
          have gu2 := boundrow3g row3 cu1 du1 eu1 fu2 ql0 2 (by decide)
          have eu0 := boundrow10e row10 cl1 dl1 fl2 qu1 gu2 0 (by decide)
          have ql1 := boundrow10q row10 cl1 dl1 el0 fl2 gu2 1 (by decide)
          exact False.elim (boundrow11X row11 cl1 eu0 fu2 tl1 ql1 gl2 (by decide))
      · have gl2 := boundrow8g row8 cl1 dl2 el0 fl2 tu2 qu2 2 (by decide)
        have gl3 := boundrow9g row9 cl1 dl2 fu2 tl1 3 (by decide)
        have tu1 := boundrow11t row11 cl1 eu1 fu2 ql0 gl3 1 (by decide)
        have qu1 := boundrow11q row11 cl1 eu1 fu2 tl1 gl3 1 (by decide)
        have cu1 := boundrow12c row12 dl2 eu1 fu2 tl1 ql0 1 (by decide)
        rcases le_or_gt e 0 with eu0|el1
        · have gu4 := boundrow7g row7 du4 eu0 fu2 tl1 ql0 4 (by decide)
          have du3 := boundrow9d row9 cl1 fu2 tl1 gu4 3 (by decide)
          have gu3 := boundrow3g row3 cu1 du3 eu0 fu2 ql0 3 (by decide)
          have du2 := boundrow10d row10 cl1 el0 fl2 qu1 gu3 2 (by decide)
          have qu0 := boundrow11q row11 cl1 eu0 fu2 tl1 gl3 0 (by decide)
          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
        · rcases le_or_gt q 0 with qu0|ql1
          · have gl4 := boundrow0g row0 dl2 el1 fl2 tu1 qu0 4 (by decide)
            have dl3 := boundrow1d row1 cu1 eu1 fu2 tl1 ql0 gl4 3 (by decide)
            have gl5 := boundrow8g row8 cl1 dl3 el1 fl2 tu1 qu0 5 (by decide)
            have dl4 := boundrow2d row2 cu1 fl2 tu1 gl5 4 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
          · have gu4 := boundrow7g row7 du4 eu1 fu2 tl1 ql1 4 (by decide)
            have du3 := boundrow8d row8 cl1 el1 fl2 tu1 qu1 gu4 3 (by decide)
            have gu3 := boundrow3g row3 cu1 du3 eu1 fu2 ql1 3 (by decide)
            have du2 := boundrow10d row10 cl1 el1 fl2 qu1 gu3 2 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
    · rcases le_or_gt q 1 with qu1|ql2
      · have gl2 := boundrow10g row10 cl1 dl0 el2 fl0 qu1 2 (by decide)
        rcases le_or_gt g 2 with gu2|gl3
        · have cu1 := boundrow9c row9 dl0 fu2 tl1 gu2 1 (by decide)
          have du1 := boundrow9d row9 cl1 fu2 tl1 gu2 1 (by decide)
          have fl1 := boundrow9f row9 cl1 dl0 tl1 gu2 1 (by decide)
          have tu2 := boundrow9t row9 cl1 dl0 fu2 gu2 2 (by decide)
          have du0 := boundrow10d row10 cl1 el2 fl1 qu1 gu2 0 (by decide)
          have eu2 := boundrow10e row10 cl1 dl0 fl1 qu1 gu2 2 (by decide)
          have ql1 := boundrow10q row10 cl1 dl0 el2 fl1 gu2 1 (by decide)
          have fl2 := boundrow11f row11 cl1 eu2 tl1 ql1 gl2 2 (by decide)
          have tl2 := boundrow5t row5 cu1 du0 el2 fl2 qu1 2 (by decide)
          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
        · rcases le_or_gt d 2 with du2|dl3
          · rcases le_or_gt c 1 with cu1|cl2
            · rcases le_or_gt t 2 with tu2|tl3
              · have gu6 := boundrow2g row2 cu1 du2 fl0 tu2 6 (by decide)
                have eu8 := boundrow4e row4 cu1 fl0 tu2 qu1 gu6 8 (by decide)
                rcases le_or_gt d 1 with du1|dl2
                · have gu5 := boundrow2g row2 cu1 du1 fl0 tu2 5 (by decide)
                  have eu7 := boundrow4e row4 cu1 fl0 tu2 qu1 gu5 7 (by decide)
                  rcases le_or_gt d 0 with du0|dl1
                  · have fu1 := boundrow2f row2 cu1 du0 tu2 gl3 1 (by decide)
                    have gu4 := boundrow2g row2 cu1 du0 fl0 tu2 4 (by decide)
                    have el4 := boundrow3e row3 cu1 du0 fu1 ql0 gl3 4 (by decide)
                    rcases le_or_gt f 0 with fu0|fl1
                    · rcases le_or_gt q 0 with qu0|ql1
                      · have eu6 := boundrow0e row0 dl0 fl0 tu2 qu0 gu4 6 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu5 := boundrow0e row0 dl0 fl0 tu1 qu0 gu4 5 (by decide)
                          have gu3 := boundrow1g row1 cu1 du0 eu5 fu0 tl1 ql0 3 (by decide)
                          have eu4 := boundrow8e row8 cl1 dl0 fl0 tu1 qu0 gu3 4 (by decide)
                          exact False.elim (h.2.2.2.1 (rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu4 el4) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)))
                        · have el5 := boundrow7e row7 du0 fu0 tl2 ql0 gl3 5 (by decide)
                          have gl4 := boundrow8g row8 cl1 dl0 el5 fl0 tu2 qu0 4 (by decide)
                          have el6 := boundrow3e row3 cu1 du0 fu0 ql0 gl4 6 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu6 el6) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                      · have el5 := boundrow7e row7 du0 fu0 tl1 ql1 gl3 5 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu6 := boundrow0e row0 dl0 fl0 tu1 qu1 gu4 6 (by decide)
                          have gu3 := boundrow1g row1 cu1 du0 eu6 fu0 tl1 ql1 3 (by decide)
                          have eu5 := boundrow8e row8 cl1 dl0 fl0 tu1 qu1 gu3 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu5 el5) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                        · have el6 := boundrow7e row7 du0 fu0 tl2 ql1 gl3 6 (by decide)
                          have gl4 := boundrow8g row8 cl1 dl0 el6 fl0 tu2 qu1 4 (by decide)
                          have el7 := boundrow3e row3 cu1 du0 fu0 ql1 gl4 7 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu7 el7) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                    · have eu5 := boundrow0e row0 dl0 fl1 tu2 qu1 gu4 5 (by decide)
                      have tl2 := boundrow2t row2 cu1 du0 fl1 gl3 2 (by decide)
                      have gu3 := boundrow2g row2 cu1 du0 fl1 tu2 3 (by decide)
                      have eu4 := boundrow10e row10 cl1 dl0 fl1 qu1 gu3 4 (by decide)
                      have ql1 := boundrow10q row10 cl1 dl0 el4 fl1 gu3 1 (by decide)
                      exact False.elim (boundrow11X row11 cl1 eu4 fu1 tl2 ql1 gl3 (by decide))
                  · rcases le_or_gt f 0 with fu0|fl1
                    · have el4 := boundrow7e row7 du1 fu0 tl1 ql0 gl3 4 (by decide)
                      have gl4 := boundrow9g row9 cl1 dl1 fu0 tl1 4 (by decide)
                      have el5 := boundrow3e row3 cu1 du1 fu0 ql0 gl4 5 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have eu6 := boundrow0e row0 dl1 fl0 tu2 qu0 gu5 6 (by decide)
                        have gu4 := boundrow3g row3 cu1 du1 eu6 fu0 ql0 4 (by decide)
                        exact False.elim (boundrow10X row10 cl1 dl1 el5 fl0 qu0 gu4 (by decide))
                      · have el6 := boundrow7e row7 du1 fu0 tl1 ql1 gl4 6 (by decide)
                        have gu4 := boundrow3g row3 cu1 du1 eu7 fu0 ql1 4 (by decide)
                        exact False.elim (boundrow10X row10 cl1 dl1 el6 fl0 qu1 gu4 (by decide))
                    · have eu6 := boundrow0e row0 dl1 fl1 tu2 qu1 gu5 6 (by decide)
                      have gu4 := boundrow2g row2 cu1 du1 fl1 tu2 4 (by decide)
                      have eu5 := boundrow10e row10 cl1 dl1 fl1 qu1 gu4 5 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have eu4 := boundrow0e row0 dl1 fl1 tu2 qu0 gu4 4 (by decide)
                        have fu1 := boundrow5f row5 cu1 du1 el2 tu2 qu0 1 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu3 := boundrow0e row0 dl1 fl1 tu1 qu0 gu4 3 (by decide)
                          have gu3 := boundrow1g row1 cu1 du1 eu3 fu1 tl1 ql0 3 (by decide)
                          have eu2 := boundrow8e row8 cl1 dl1 fl1 tu1 qu0 gu3 2 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                        · have el3 := boundrow7e row7 du1 fu1 tl2 ql0 gl3 3 (by decide)
                          have gl4 := boundrow8g row8 cl1 dl1 el3 fl1 tu2 qu0 4 (by decide)
                          have el4 := boundrow3e row3 cu1 du1 fu1 ql0 gl4 4 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu4 el4) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                      · have el3 := boundrow3e row3 cu1 du1 fu2 ql1 gl3 3 (by decide)
                        have fu1 := boundrow5f row5 cu1 du1 el3 tu2 qu1 1 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu4 := boundrow0e row0 dl1 fl1 tu1 qu1 gu4 4 (by decide)
                          have gu3 := boundrow1g row1 cu1 du1 eu4 fu1 tl1 ql1 3 (by decide)
                          have eu3 := boundrow8e row8 cl1 dl1 fl1 tu1 qu1 gu3 3 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                        · have el4 := boundrow7e row7 du1 fu1 tl2 ql1 gl3 4 (by decide)
                          have gl4 := boundrow8g row8 cl1 dl1 el4 fl1 tu2 qu1 4 (by decide)
                          have el5 := boundrow3e row3 cu1 du1 fu1 ql1 gl4 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu5 el5) (Nat.le_antisymm fu1 fl1) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                · have gl4 := boundrow13g row13 cl1 dl2 el2 tl1 qu1 4 (by decide)
                  rcases le_or_gt f 1 with fu1|fl2
                  · have el3 := boundrow7e row7 du2 fu1 tl1 ql0 gl4 3 (by decide)
                    rcases le_or_gt f 0 with fu0|fl1
                    · have el4 := boundrow7e row7 du2 fu0 tl1 ql0 gl4 4 (by decide)
                      have gl5 := boundrow9g row9 cl1 dl2 fu0 tl1 5 (by decide)
                      have el5 := boundrow3e row3 cu1 du2 fu0 ql0 gl5 5 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have eu7 := boundrow0e row0 dl2 fl0 tu2 qu0 gu6 7 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu6 := boundrow0e row0 dl2 fl0 tu1 qu0 gu6 6 (by decide)
                          have gu5 := boundrow1g row1 cu1 du2 eu6 fu0 tl1 ql0 5 (by decide)
                          have eu5 := boundrow8e row8 cl1 dl2 fl0 tu1 qu0 gu5 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu5 el5) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
                        · have el6 := boundrow7e row7 du2 fu0 tl2 ql0 gl5 6 (by decide)
                          have gl6 := boundrow8g row8 cl1 dl2 el6 fl0 tu2 qu0 6 (by decide)
                          have el7 := boundrow3e row3 cu1 du2 fu0 ql0 gl6 7 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu7 el7) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
                      · have el6 := boundrow7e row7 du2 fu0 tl1 ql1 gl5 6 (by decide)
                        rcases le_or_gt t 1 with tu1|tl2
                        · have eu7 := boundrow0e row0 dl2 fl0 tu1 qu1 gu6 7 (by decide)
                          have gu5 := boundrow1g row1 cu1 du2 eu7 fu0 tl1 ql1 5 (by decide)
                          have eu6 := boundrow8e row8 cl1 dl2 fl0 tu1 qu1 gu5 6 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu6 el6) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                        · have el7 := boundrow7e row7 du2 fu0 tl2 ql1 gl5 7 (by decide)
                          have gl6 := boundrow8g row8 cl1 dl2 el7 fl0 tu2 qu1 6 (by decide)
                          have el8 := boundrow3e row3 cu1 du2 fu0 ql1 gl6 8 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu8 el8) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
                    · have eu6 := boundrow0e row0 dl2 fl1 tu2 qu1 gu6 6 (by decide)
                      have gu5 := boundrow2g row2 cu1 du2 fl1 tu2 5 (by decide)
                      have eu5 := boundrow10e row10 cl1 dl2 fl1 qu1 gu5 5 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have eu4 := boundrow0e row0 dl2 fl1 tu2 qu0 gu5 4 (by decide)
                        have gu4 := boundrow3g row3 cu1 du2 eu4 fu1 ql0 4 (by decide)
                        exact False.elim (boundrow10X row10 cl1 dl2 el3 fl1 qu0 gu4 (by decide))
                      · have el4 := boundrow7e row7 du2 fu1 tl1 ql1 gl4 4 (by decide)
                        have gu4 := boundrow3g row3 cu1 du2 eu5 fu1 ql1 4 (by decide)
                        exact False.elim (boundrow10X row10 cl1 dl2 el4 fl1 qu1 gu4 (by decide))
                  · have eu5 := boundrow0e row0 dl2 fl2 tu2 qu1 gu6 5 (by decide)
                    have tl2 := boundrow2t row2 cu1 du2 fl2 gl4 2 (by decide)
                    have gu4 := boundrow2g row2 cu1 du2 fl2 tu2 4 (by decide)
                    have eu3 := boundrow10e row10 cl1 dl2 fl2 qu1 gu4 3 (by decide)
                    exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl2), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
              · have el3 := boundrow11e row11 cl1 fu2 tl3 ql0 gl3 3 (by decide)
                rcases le_or_gt e 4 with eu4|el5
                · have fl1 := boundrow7f row7 du2 eu4 tl3 ql0 gl3 1 (by decide)
                  have tu5 := boundrow7t row7 du2 eu4 fu2 ql0 gl3 5 (by decide)
                  have gu5 := boundrow7g row7 du2 eu4 fu2 tl3 ql0 5 (by decide)
                  have fl2 := boundrow11f row11 cl1 eu4 tl3 ql0 gl3 2 (by decide)
                  have tu3 := boundrow11t row11 cl1 eu4 fu2 ql0 gl3 3 (by decide)
                  rcases le_or_gt d 1 with du1|dl2
                  · have gu4 := boundrow7g row7 du1 eu4 fu2 tl3 ql0 4 (by decide)
                    rcases le_or_gt d 0 with du0|dl1
                    · have gu3 := boundrow1g row1 cu1 du0 eu4 fu2 tl3 ql0 3 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have eu3 := boundrow0e row0 dl0 fl2 tu3 qu0 gu3 3 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have el4 := boundrow7e row7 du0 fu2 tl3 ql1 gl3 4 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu4 el4) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                    · have gl4 := boundrow9g row9 cl1 dl1 fu2 tl3 4 (by decide)
                      have el4 := boundrow3e row3 cu1 du1 fu2 ql0 gl4 4 (by decide)
                      have qu0 := boundrow3q row3 cu1 du1 eu4 fu2 gl4 0 (by decide)
                      exact False.elim (boundrow10X row10 cl1 dl1 el4 fl2 qu0 gu4 (by decide))
                  · have gl4 := boundrow8g row8 cl1 dl2 el3 fl2 tu3 qu1 4 (by decide)
                    have gl5 := boundrow9g row9 cl1 dl2 fu2 tl3 5 (by decide)
                    have el4 := boundrow3e row3 cu1 du2 fu2 ql0 gl5 4 (by decide)
                    have qu0 := boundrow3q row3 cu1 du2 eu4 fu2 gl5 0 (by decide)
                    exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl2), .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                · have gl4 := boundrow13g row13 cl1 dl0 el5 tl3 qu1 4 (by decide)
                  rcases le_or_gt d 1 with du1|dl2
                  · rcases le_or_gt d 0 with du0|dl1
                    · rcases le_or_gt f 0 with fu0|fl1
                      · have el7 := boundrow7e row7 du0 fu0 tl3 ql0 gl4 7 (by decide)
                        have gl5 := boundrow9g row9 cl1 dl0 fu0 tl3 5 (by decide)
                        have el8 := boundrow3e row3 cu1 du0 fu0 ql0 gl5 8 (by decide)
                        rcases le_or_gt q 0 with qu0|ql1
                        · rcases le_or_gt t 3 with tu3|tl4
                          · have gu5 := boundrow2g row2 cu1 du0 fl0 tu3 5 (by decide)
                            have eu8 := boundrow10e row10 cl1 dl0 fl0 qu0 gu5 8 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu8 el8) (Nat.le_antisymm fu0 fl0) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
                          · have el9 := boundrow7e row7 du0 fu0 tl4 ql0 gl5 9 (by decide)
                            have gl6 := boundrow9g row9 cl1 dl0 fu0 tl4 6 (by decide)
                            have el10 := boundrow3e row3 cu1 du0 fu0 ql0 gl6 10 (by decide)
                            exact .inr ⟨(0, 0, 4, 0, 2, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el10), .inl rfl, .inr (Nat.le_trans (by decide) tl4), .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
                        · have el9 := boundrow7e row7 du0 fu0 tl3 ql1 gl5 9 (by decide)
                          exact .inr ⟨(0, 0, 4, 0, 2, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el9), .inl rfl, .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                      · exact .inr ⟨(0, 0, 4, 0, 2, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el5), .inl rfl, .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have gl5 := boundrow13g row13 cl1 dl1 el5 tl3 qu1 5 (by decide)
                      have el6 := boundrow3e row3 cu1 du1 fu2 ql0 gl5 6 (by decide)
                      exact .inr ⟨(0, 0, 4, 0, 2, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el6), .inl rfl, .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                  · have gl5 := boundrow9g row9 cl1 dl2 fu2 tl3 5 (by decide)
                    exact .inr ⟨(0, 0, 4, 0, 2, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el5), .inl rfl, .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
            · rcases le_or_gt e 2 with eu2|el3
              · have fl1 := boundrow7f row7 du2 eu2 tl1 ql0 gl3 1 (by decide)
                have tu3 := boundrow7t row7 du2 eu2 fu2 ql0 gl3 3 (by decide)
                have gu5 := boundrow7g row7 du2 eu2 fu2 tl1 ql0 5 (by decide)
                have cu3 := boundrow9c row9 dl0 fu2 tl1 gu5 3 (by decide)
                have fl2 := boundrow11f row11 cl2 eu2 tl1 ql0 gl3 2 (by decide)
                have tu1 := boundrow11t row11 cl2 eu2 fu2 ql0 gl3 1 (by decide)
                have cu2 := boundrow12c row12 dl0 eu2 fu2 tl1 ql0 2 (by decide)
                rcases le_or_gt d 0 with du0|dl1
                · have gu4 := boundrow7g row7 du0 eu2 fu2 tl1 ql0 4 (by decide)
                  have gu3 := boundrow1g row1 cu2 du0 eu2 fu2 tl1 ql0 3 (by decide)
                  have ql1 := boundrow8q row8 cl2 dl0 el2 fl2 tu1 gu3 1 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                · have gl4 := boundrow0g row0 dl1 el2 fl2 tu1 qu1 4 (by decide)
                  have qu0 := boundrow11q row11 cl2 eu2 fu2 tl1 gl4 0 (by decide)
                  have dl2 := boundrow5d row5 cu2 el2 fl2 tu1 qu0 2 (by decide)
                  have gl5 := boundrow13g row13 cl2 dl2 el2 tl1 qu0 5 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu2 fl2) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
              · have gl4 := boundrow13g row13 cl2 dl0 el3 tl1 qu1 4 (by decide)
                rcases le_or_gt t 2 with tu2|tl3
                · rcases le_or_gt d 1 with du1|dl2
                  · rcases le_or_gt d 0 with du0|dl1
                    · rcases le_or_gt f 0 with fu0|fl1
                      · have el5 := boundrow7e row7 du0 fu0 tl1 ql0 gl4 5 (by decide)
                        have gl5 := boundrow9g row9 cl2 dl0 fu0 tl1 5 (by decide)
                        rcases le_or_gt q 0 with qu0|ql1
                        · exact False.elim (excluded h cl2 du0 qu0)
                        · have el7 := boundrow7e row7 du0 fu0 tl1 ql1 gl5 7 (by decide)
                          exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el7), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                      · exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have gl5 := boundrow13g row13 cl2 dl1 el3 tl1 qu1 5 (by decide)
                      exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                  · have gl5 := boundrow9g row9 cl2 dl2 fu2 tl1 5 (by decide)
                    exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                · have gl5 := boundrow9g row9 cl2 dl0 fu2 tl3 5 (by decide)
                  have el5 := boundrow11e row11 cl2 fu2 tl3 ql0 gl5 5 (by decide)
                  exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el5), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
          · have gl4 := boundrow9g row9 cl1 dl3 fu2 tl1 4 (by decide)
            have gl5 := boundrow13g row13 cl1 dl3 el2 tl1 qu1 5 (by decide)
            exact .inr ⟨(0, 2, 1, 0, 0, 0, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
      · exact .inr ⟨(0, 0, 1, 0, 0, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
  · rcases le_or_gt g 2 with gu2|gl3
    · rcases le_or_gt q 1 with qu1|ql2
      · have tl2 := boundrow0t row0 dl0 el0 fl3 qu1 gu2 2 (by decide)
        have cu1 := boundrow10c row10 dl0 el0 fl3 qu1 gu2 1 (by decide)
        have du1 := boundrow10d row10 cl1 el0 fl3 qu1 gu2 1 (by decide)
        have eu1 := boundrow10e row10 cl1 dl0 fl3 qu1 gu2 1 (by decide)
        have fu6 := boundrow10f row10 cl1 dl0 el0 qu1 gu2 6 (by decide)
        have gl2 := boundrow10g row10 cl1 dl0 el0 fl3 qu1 2 (by decide)
        have tu7 := boundrow11t row11 cl1 eu1 fu6 ql0 gl2 7 (by decide)
        have tu6 := boundrow13t row13 cl1 dl0 el0 qu1 gu2 6 (by decide)
        rcases le_or_gt d 0 with du0|dl1
        · have tl3 := boundrow2t row2 cu1 du0 fl3 gl2 3 (by decide)
          rcases le_or_gt e 0 with eu0|el1
          · have fl4 := boundrow7f row7 du0 eu0 tl3 ql0 gl2 4 (by decide)
            have tl4 := boundrow2t row2 cu1 du0 fl4 gl2 4 (by decide)
            rcases le_or_gt q 0 with qu0|ql1
            · have fu5 := boundrow0f row0 dl0 el0 tu6 qu0 gu2 5 (by decide)
              have tu5 := boundrow7t row7 du0 eu0 fu5 ql0 gl2 5 (by decide)
              have fu4 := boundrow8f row8 cl1 dl0 el0 tu5 qu0 gu2 4 (by decide)
              have tu4 := boundrow9t row9 cl1 dl0 fu4 gu2 4 (by decide)
              exact False.elim (h.2.2.2.2 (rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu2 gl2)))
            · have fl5 := boundrow7f row7 du0 eu0 tl4 ql1 gl2 5 (by decide)
              have tl5 := boundrow2t row2 cu1 du0 fl5 gl2 5 (by decide)
              have fl6 := boundrow3f row3 cu1 du0 eu0 ql1 gl2 6 (by decide)
              have tl6 := boundrow4t row4 cu1 el0 fl6 qu1 gu2 6 (by decide)
              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu6 tl6) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
          · have fu5 := boundrow0f row0 dl0 el1 tu6 qu1 gu2 5 (by decide)
            have tu5 := boundrow9t row9 cl1 dl0 fu5 gu2 5 (by decide)
            have fu4 := boundrow10f row10 cl1 dl0 el1 qu1 gu2 4 (by decide)
            have ql1 := boundrow10q row10 cl1 dl0 el1 fl3 gu2 1 (by decide)
            have fl4 := boundrow11f row11 cl1 eu1 tl3 ql1 gl2 4 (by decide)
            have tu4 := boundrow11t row11 cl1 eu1 fu4 ql1 gl2 4 (by decide)
            have tl4 := boundrow5t row5 cu1 du0 el1 fl4 qu1 4 (by decide)
            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
        · have fu5 := boundrow0f row0 dl1 el0 tu6 qu1 gu2 5 (by decide)
          have tu4 := boundrow9t row9 cl1 dl1 fu5 gu2 4 (by decide)
          have eu0 := boundrow10e row10 cl1 dl1 fl3 qu1 gu2 0 (by decide)
          have fu3 := boundrow10f row10 cl1 dl1 el0 qu1 gu2 3 (by decide)
          have ql1 := boundrow10q row10 cl1 dl1 el0 fl3 gu2 1 (by decide)
          have tu2 := boundrow11t row11 cl1 eu0 fu3 ql1 gl2 2 (by decide)
          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu2 gl2)]; decide)
      · rcases le_or_gt e 1 with eu1|el2
        · rcases le_or_gt t 2 with tu2|tl3
          · rcases le_or_gt d 2 with du2|dl3
            · rcases le_or_gt t 1 with tu1|tl2
              · rcases le_or_gt c 2 with cu2|cl3
                · have fu7 := boundrow2f row2 cu2 du2 tu1 gl0 7 (by decide)
                  have qu11 := boundrow3q row3 cu2 du2 eu1 fu7 gl0 11 (by decide)
                  rcases le_or_gt c 1 with cu1|cl2
                  · have qu10 := boundrow1q row1 cu1 du2 eu1 fu7 tl1 gl0 10 (by decide)
                    have fu5 := boundrow2f row2 cu1 du2 tu1 gl0 5 (by decide)
                    have qu8 := boundrow3q row3 cu1 du2 eu1 fu5 gl0 8 (by decide)
                    have ql3 := boundrow4q row4 cu1 el0 fl3 tu1 gu2 3 (by decide)
                    rcases le_or_gt d 0 with du0|dl1
                    · have qu7 := boundrow7q row7 du0 eu1 fu5 tl1 gl0 7 (by decide)
                      have qu6 := boundrow1q row1 cu1 du0 eu1 fu5 tl1 gl0 6 (by decide)
                      have fu3 := boundrow2f row2 cu1 du0 tu1 gl0 3 (by decide)
                      have gu0 := boundrow2g row2 cu1 du0 fl3 tu1 0 (by decide)
                      have qu4 := boundrow3q row3 cu1 du0 eu1 fu3 gl0 4 (by decide)
                      have eu0 := boundrow10e row10 cl1 dl0 fl3 qu4 gu0 0 (by decide)
                      have ql4 := boundrow10q row10 cl1 dl0 el0 fl3 gu0 4 (by decide)
                      exact False.elim (boundrow11X row11 cl1 eu0 fu3 tl1 ql4 gl0 (by decide))
                    · rcases le_or_gt e 0 with eu0|el1
                      · have qu7 := boundrow7q row7 du2 eu0 fu5 tl1 gl0 7 (by decide)
                        have fu4 := boundrow5f row5 cu1 du2 el0 tu1 qu7 4 (by decide)
                        have qu5 := boundrow12q row12 cl1 dl1 eu0 fu4 tl1 5 (by decide)
                        have gu1 := boundrow6g row6 cu1 du2 eu0 tu1 ql3 1 (by decide)
                        have gl1 := boundrow13g row13 cl1 dl1 el0 tl1 qu5 1 (by decide)
                        rcases le_or_gt d 1 with du1|dl2
                        · have qu4 := boundrow7q row7 du1 eu0 fu4 tl1 gl1 4 (by decide)
                          have fu3 := boundrow2f row2 cu1 du1 tu1 gl1 3 (by decide)
                          have qu3 := boundrow3q row3 cu1 du1 eu0 fu3 gl1 3 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu1 gl1)]; decide)
                        · have ql4 := boundrow0q row0 dl2 el0 fl3 tu1 gu1 4 (by decide)
                          have fl4 := boundrow7f row7 du2 eu0 tl1 ql4 gl1 4 (by decide)
                          have ql5 := boundrow8q row8 cl1 dl2 el0 fl4 tu1 gu1 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu5 ql5) (Nat.le_antisymm gu1 gl1)]; decide)
                      · have ql4 := boundrow4q row4 cu1 el1 fl3 tu1 gu2 4 (by decide)
                        have fu4 := boundrow5f row5 cu1 du2 el1 tu1 qu8 4 (by decide)
                        have qu6 := boundrow12q row12 cl1 dl1 eu1 fu4 tl1 6 (by decide)
                        have gu1 := boundrow6g row6 cu1 du2 eu1 tu1 ql4 1 (by decide)
                        have gl1 := boundrow13g row13 cl1 dl1 el1 tl1 qu6 1 (by decide)
                        rcases le_or_gt d 1 with du1|dl2
                        · have qu5 := boundrow7q row7 du1 eu1 fu4 tl1 gl1 5 (by decide)
                          have fu3 := boundrow2f row2 cu1 du1 tu1 gl1 3 (by decide)
                          have qu4 := boundrow3q row3 cu1 du1 eu1 fu3 gl1 4 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu1 gl1)]; decide)
                        · have ql5 := boundrow0q row0 dl2 el1 fl3 tu1 gu1 5 (by decide)
                          have fl4 := boundrow7f row7 du2 eu1 tl1 ql5 gl1 4 (by decide)
                          have ql6 := boundrow8q row8 cl1 dl2 el1 fl4 tu1 gu1 6 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu6 ql6) (Nat.le_antisymm gu1 gl1)]; decide)
                  · rcases le_or_gt d 1 with du1|dl2
                    · have qu10 := boundrow1q row1 cu2 du1 eu1 fu7 tl1 gl0 10 (by decide)
                      have fu6 := boundrow2f row2 cu2 du1 tu1 gl0 6 (by decide)
                      have qu9 := boundrow3q row3 cu2 du1 eu1 fu6 gl0 9 (by decide)
                      rcases le_or_gt d 0 with du0|dl1
                      · have qu8 := boundrow1q row1 cu2 du0 eu1 fu6 tl1 gl0 8 (by decide)
                        have fu5 := boundrow2f row2 cu2 du0 tu1 gl0 5 (by decide)
                        have qu7 := boundrow3q row3 cu2 du0 eu1 fu5 gl0 7 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · have qu6 := boundrow7q row7 du0 eu0 fu5 tl1 gl0 6 (by decide)
                          have fu4 := boundrow5f row5 cu2 du0 el0 tu1 qu6 4 (by decide)
                          have fl4 := boundrow12f row12 cl2 dl0 eu0 tl1 ql2 4 (by decide)
                          have qu4 := boundrow12q row12 cl2 dl0 eu0 fu4 tl1 4 (by decide)
                          have gu1 := boundrow6g row6 cu2 du0 eu0 tu1 ql2 1 (by decide)
                          have ql4 := boundrow13q row13 cl2 dl0 el0 tl1 gu1 4 (by decide)
                          have gl1 := boundrow13g row13 cl2 dl0 el0 tl1 qu4 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu1 gl1)]; decide)
                        · have ql3 := boundrow0q row0 dl0 el1 fl3 tu1 gu2 3 (by decide)
                          have fu4 := boundrow5f row5 cu2 du0 el1 tu1 qu7 4 (by decide)
                          have fl4 := boundrow12f row12 cl2 dl0 eu1 tl1 ql3 4 (by decide)
                          have qu5 := boundrow12q row12 cl2 dl0 eu1 fu4 tl1 5 (by decide)
                          have gu1 := boundrow6g row6 cu2 du0 eu1 tu1 ql3 1 (by decide)
                          have ql5 := boundrow13q row13 cl2 dl0 el1 tl1 gu1 5 (by decide)
                          have gl1 := boundrow13g row13 cl2 dl0 el1 tl1 qu5 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu5 ql5) (Nat.le_antisymm gu1 gl1)]; decide)
                      · have ql3 := boundrow8q row8 cl2 dl1 el0 fl3 tu1 gu2 3 (by decide)
                        have fl4 := boundrow9f row9 cl2 dl1 tl1 gu2 4 (by decide)
                        have ql4 := boundrow10q row10 cl2 dl1 el0 fl4 gu2 4 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · have qu8 := boundrow7q row7 du1 eu0 fu6 tl1 gl0 8 (by decide)
                          have fu5 := boundrow5f row5 cu2 du1 el0 tu1 qu8 5 (by decide)
                          have fl5 := boundrow12f row12 cl2 dl1 eu0 tl1 ql4 5 (by decide)
                          have qu6 := boundrow12q row12 cl2 dl1 eu0 fu5 tl1 6 (by decide)
                          have gu1 := boundrow6g row6 cu2 du1 eu0 tu1 ql4 1 (by decide)
                          have ql6 := boundrow13q row13 cl2 dl1 el0 tl1 gu1 6 (by decide)
                          have gl1 := boundrow13g row13 cl2 dl1 el0 tl1 qu6 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu6 ql6) (Nat.le_antisymm gu1 gl1)]; decide)
                        · have ql5 := boundrow0q row0 dl1 el1 fl4 tu1 gu2 5 (by decide)
                          have fu5 := boundrow5f row5 cu2 du1 el1 tu1 qu9 5 (by decide)
                          have fl5 := boundrow12f row12 cl2 dl1 eu1 tl1 ql5 5 (by decide)
                          have qu7 := boundrow12q row12 cl2 dl1 eu1 fu5 tl1 7 (by decide)
                          have gu1 := boundrow6g row6 cu2 du1 eu1 tu1 ql5 1 (by decide)
                          have ql7 := boundrow13q row13 cl2 dl1 el1 tl1 gu1 7 (by decide)
                          have gl1 := boundrow13g row13 cl2 dl1 el1 tl1 qu7 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu7 ql7) (Nat.le_antisymm gu1 gl1)]; decide)
                    · have ql3 := boundrow0q row0 dl2 el0 fl3 tu1 gu2 3 (by decide)
                      have ql4 := boundrow8q row8 cl2 dl2 el0 fl3 tu1 gu2 4 (by decide)
                      have fl5 := boundrow9f row9 cl2 dl2 tl1 gu2 5 (by decide)
                      have ql6 := boundrow10q row10 cl2 dl2 el0 fl5 gu2 6 (by decide)
                      exact .inr ⟨(1, 1, 0, 3, 0, 5, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inr (Nat.le_trans (by decide) ql6), .inl rfl⟩⟩
                · have ql3 := boundrow8q row8 cl3 dl0 el0 fl3 tu1 gu2 3 (by decide)
                  have fl5 := boundrow9f row9 cl3 dl0 tl1 gu2 5 (by decide)
                  have ql5 := boundrow10q row10 cl3 dl0 el0 fl5 gu2 5 (by decide)
                  rcases le_or_gt q 6 with qu6|ql7
                  · have fu6 := boundrow0f row0 dl0 el0 tu1 qu6 gu2 6 (by decide)
                    have cu4 := boundrow8c row8 dl0 el0 fl5 tu1 qu6 gu2 4 (by decide)
                    have du1 := boundrow8d row8 cl3 el0 fl5 tu1 qu6 gu2 1 (by decide)
                    have cu3 := boundrow9c row9 dl0 fu6 tl1 gu2 3 (by decide)
                    have gl2 := boundrow10g row10 cl3 dl0 el0 fl5 qu6 2 (by decide)
                    have fu5 := boundrow4f row4 cu3 el0 tu1 qu6 gu2 5 (by decide)
                    have el1 := boundrow11e row11 cl3 fu5 tl1 ql5 gl2 1 (by decide)
                    have qu5 := boundrow11q row11 cl3 eu1 fu5 tl1 gl2 5 (by decide)
                    have dl1 := boundrow5d row5 cu3 el1 fl5 tu1 qu5 1 (by decide)
                    exact False.elim (boundrow13X row13 cl3 dl1 el1 tl1 qu5 gu2 (by decide))
                  · have fl6 := boundrow11f row11 cl3 eu1 tl1 ql7 gl0 6 (by decide)
                    exact .inr ⟨(2, 0, 0, 4, 0, 6, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inl rfl, .inr (Nat.le_trans (by decide) ql7), .inl rfl⟩⟩
              · rcases le_or_gt g 1 with gu1|gl2
                · rcases le_or_gt c 2 with cu2|cl3
                  · have fu8 := boundrow2f row2 cu2 du2 tu2 gl0 8 (by decide)
                    rcases le_or_gt c 1 with cu1|cl2
                    · have qu11 := boundrow1q row1 cu1 du2 eu1 fu8 tl2 gl0 11 (by decide)
                      have fu6 := boundrow2f row2 cu1 du2 tu2 gl0 6 (by decide)
                      have qu9 := boundrow3q row3 cu1 du2 eu1 fu6 gl0 9 (by decide)
                      rcases le_or_gt d 0 with du0|dl1
                      · have qu8 := boundrow7q row7 du0 eu1 fu6 tl2 gl0 8 (by decide)
                        have qu7 := boundrow1q row1 cu1 du0 eu1 fu6 tl2 gl0 7 (by decide)
                        have fu4 := boundrow2f row2 cu1 du0 tu2 gl0 4 (by decide)
                        have qu5 := boundrow3q row3 cu1 du0 eu1 fu4 gl0 5 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · have qu4 := boundrow7q row7 du0 eu0 fu4 tl2 gl0 4 (by decide)
                          have fl4 := boundrow12f row12 cl1 dl0 eu0 tl2 ql2 4 (by decide)
                          have gu0 := boundrow6g row6 cu1 du0 eu0 tu2 ql2 0 (by decide)
                          have ql4 := boundrow13q row13 cl1 dl0 el0 tl2 gu0 4 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu0 gl0)]; decide)
                        · have ql3 := boundrow0q row0 dl0 el1 fl3 tu2 gu1 3 (by decide)
                          have fl4 := boundrow12f row12 cl1 dl0 eu1 tl2 ql3 4 (by decide)
                          have gu0 := boundrow6g row6 cu1 du0 eu1 tu2 ql3 0 (by decide)
                          have ql5 := boundrow13q row13 cl1 dl0 el1 tl2 gu0 5 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu5 ql5) (Nat.le_antisymm gu0 gl0)]; decide)
                      · have ql3 := boundrow8q row8 cl1 dl1 el0 fl3 tu2 gu1 3 (by decide)
                        have fl4 := boundrow9f row9 cl1 dl1 tl2 gu1 4 (by decide)
                        have ql4 := boundrow10q row10 cl1 dl1 el0 fl4 gu1 4 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · have qu8 := boundrow7q row7 du2 eu0 fu6 tl2 gl0 8 (by decide)
                          have fl5 := boundrow12f row12 cl1 dl1 eu0 tl2 ql4 5 (by decide)
                          have ql5 := boundrow0q row0 dl1 el0 fl5 tu2 gu1 5 (by decide)
                          have ql6 := boundrow4q row4 cu1 el0 fl5 tu2 gu1 6 (by decide)
                          have gu0 := boundrow6g row6 cu1 du2 eu0 tu2 ql6 0 (by decide)
                          rcases le_or_gt d 1 with du1|dl2
                          · have qu7 := boundrow7q row7 du1 eu0 fu6 tl2 gl0 7 (by decide)
                            have fu5 := boundrow2f row2 cu1 du1 tu2 gl0 5 (by decide)
                            have qu6 := boundrow3q row3 cu1 du1 eu0 fu5 gl0 6 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu6 ql6) (Nat.le_antisymm gu0 gl0)]; decide)
                          · have ql7 := boundrow0q row0 dl2 el0 fl5 tu2 gu0 7 (by decide)
                            have fl6 := boundrow7f row7 du2 eu0 tl2 ql7 gl0 6 (by decide)
                            have ql8 := boundrow8q row8 cl1 dl2 el0 fl6 tu2 gu0 8 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu8 ql8) (Nat.le_antisymm gu0 gl0)]; decide)
                        · have ql5 := boundrow0q row0 dl1 el1 fl4 tu2 gu1 5 (by decide)
                          have fl5 := boundrow12f row12 cl1 dl1 eu1 tl2 ql5 5 (by decide)
                          have ql6 := boundrow0q row0 dl1 el1 fl5 tu2 gu1 6 (by decide)
                          have ql7 := boundrow4q row4 cu1 el1 fl5 tu2 gu1 7 (by decide)
                          have gu0 := boundrow6g row6 cu1 du2 eu1 tu2 ql7 0 (by decide)
                          rcases le_or_gt d 1 with du1|dl2
                          · have qu8 := boundrow7q row7 du1 eu1 fu6 tl2 gl0 8 (by decide)
                            have fu5 := boundrow2f row2 cu1 du1 tu2 gl0 5 (by decide)
                            have qu7 := boundrow3q row3 cu1 du1 eu1 fu5 gl0 7 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu7 ql7) (Nat.le_antisymm gu0 gl0)]; decide)
                          · have ql8 := boundrow0q row0 dl2 el1 fl5 tu2 gu0 8 (by decide)
                            have fl6 := boundrow7f row7 du2 eu1 tl2 ql8 gl0 6 (by decide)
                            have ql9 := boundrow8q row8 cl1 dl2 el1 fl6 tu2 gu0 9 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu9 ql9) (Nat.le_antisymm gu0 gl0)]; decide)
                    · have ql3 := boundrow8q row8 cl2 dl0 el0 fl3 tu2 gu1 3 (by decide)
                      have fl5 := boundrow9f row9 cl2 dl0 tl2 gu1 5 (by decide)
                      have ql5 := boundrow10q row10 cl2 dl0 el0 fl5 gu1 5 (by decide)
                      rcases le_or_gt d 1 with du1|dl2
                      · have qu11 := boundrow7q row7 du1 eu1 fu8 tl2 gl0 11 (by decide)
                        have fu7 := boundrow2f row2 cu2 du1 tu2 gl0 7 (by decide)
                        have qu10 := boundrow3q row3 cu2 du1 eu1 fu7 gl0 10 (by decide)
                        rcases le_or_gt d 0 with du0|dl1
                        · have qu9 := boundrow7q row7 du0 eu1 fu7 tl2 gl0 9 (by decide)
                          have fu6 := boundrow2f row2 cu2 du0 tu2 gl0 6 (by decide)
                          have qu8 := boundrow3q row3 cu2 du0 eu1 fu6 gl0 8 (by decide)
                          rcases le_or_gt e 0 with eu0|el1
                          · have qu7 := boundrow7q row7 du0 eu0 fu6 tl2 gl0 7 (by decide)
                            have fl6 := boundrow12f row12 cl2 dl0 eu0 tl2 ql5 6 (by decide)
                            have gu0 := boundrow6g row6 cu2 du0 eu0 tu2 ql5 0 (by decide)
                            have ql7 := boundrow13q row13 cl2 dl0 el0 tl2 gu0 7 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu7 ql7) (Nat.le_antisymm gu0 gl0)]; decide)
                          · have ql6 := boundrow0q row0 dl0 el1 fl5 tu2 gu1 6 (by decide)
                            have fl6 := boundrow12f row12 cl2 dl0 eu1 tl2 ql6 6 (by decide)
                            have gu0 := boundrow6g row6 cu2 du0 eu1 tu2 ql6 0 (by decide)
                            have ql8 := boundrow13q row13 cl2 dl0 el1 tl2 gu0 8 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu8 ql8) (Nat.le_antisymm gu0 gl0)]; decide)
                        · have ql6 := boundrow8q row8 cl2 dl1 el0 fl5 tu2 gu1 6 (by decide)
                          have fl6 := boundrow9f row9 cl2 dl1 tl2 gu1 6 (by decide)
                          have ql7 := boundrow10q row10 cl2 dl1 el0 fl6 gu1 7 (by decide)
                          rcases le_or_gt e 0 with eu0|el1
                          · have qu9 := boundrow7q row7 du1 eu0 fu7 tl2 gl0 9 (by decide)
                            have fl7 := boundrow12f row12 cl2 dl1 eu0 tl2 ql7 7 (by decide)
                            have gu0 := boundrow6g row6 cu2 du1 eu0 tu2 ql7 0 (by decide)
                            have ql9 := boundrow13q row13 cl2 dl1 el0 tl2 gu0 9 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu7 fl7) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu9 ql9) (Nat.le_antisymm gu0 gl0)]; decide)
                          · have ql8 := boundrow0q row0 dl1 el1 fl6 tu2 gu1 8 (by decide)
                            have fl7 := boundrow12f row12 cl2 dl1 eu1 tl2 ql8 7 (by decide)
                            have gu0 := boundrow6g row6 cu2 du1 eu1 tu2 ql8 0 (by decide)
                            have ql10 := boundrow13q row13 cl2 dl1 el1 tl2 gu0 10 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu7 fl7) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu10 ql10) (Nat.le_antisymm gu0 gl0)]; decide)
                      · have ql6 := boundrow0q row0 dl2 el0 fl5 tu2 gu1 6 (by decide)
                        have fl7 := boundrow9f row9 cl2 dl2 tl2 gu1 7 (by decide)
                        have ql9 := boundrow10q row10 cl2 dl2 el0 fl7 gu1 9 (by decide)
                        exact .inr ⟨(1, 1, 0, 3, 0, 5, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl7), .inl rfl, .inr (Nat.le_trans (by decide) ql9), .inl rfl⟩⟩
                  · have ql4 := boundrow8q row8 cl3 dl0 el0 fl3 tu2 gu1 4 (by decide)
                    have fl7 := boundrow9f row9 cl3 dl0 tl2 gu1 7 (by decide)
                    have ql8 := boundrow10q row10 cl3 dl0 el0 fl7 gu1 8 (by decide)
                    exact .inr ⟨(2, 0, 0, 4, 0, 6, 0),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl7), .inl rfl, .inr (Nat.le_trans (by decide) ql8), .inl rfl⟩⟩
                · rcases le_or_gt c 1 with cu1|cl2
                  · have dl1 := boundrow2d row2 cu1 fl3 tu2 gl2 1 (by decide)
                    have fu4 := boundrow2f row2 cu1 du2 tu2 gl2 4 (by decide)
                    have qu4 := boundrow3q row3 cu1 du2 eu1 fu4 gl2 4 (by decide)
                    rcases le_or_gt d 1 with du1|dl2
                    · have qu3 := boundrow7q row7 du1 eu1 fu4 tl2 gl2 3 (by decide)
                      have fu3 := boundrow2f row2 cu1 du1 tu2 gl2 3 (by decide)
                      have el1 := boundrow3e row3 cu1 du1 fu3 ql2 gl2 1 (by decide)
                      have qu2 := boundrow3q row3 cu1 du1 eu1 fu3 gl2 2 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu2 gl2)]; decide)
                    · have fl4 := boundrow9f row9 cl1 dl2 tl2 gu2 4 (by decide)
                      have ql3 := boundrow10q row10 cl1 dl2 el0 fl4 gu2 3 (by decide)
                      exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl2)⟩⟩
                  · have fl4 := boundrow9f row9 cl2 dl0 tl2 gu2 4 (by decide)
                    exact .inr ⟨(1, 0, 0, 2, 1, 1, 1),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl2), .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl2)⟩⟩
            · have ql3 := boundrow8q row8 cl1 dl3 el0 fl3 tu2 gu2 3 (by decide)
              have fl4 := boundrow9f row9 cl1 dl3 tl1 gu2 4 (by decide)
              have ql5 := boundrow10q row10 cl1 dl3 el0 fl4 gu2 5 (by decide)
              exact .inr ⟨(0, 2, 0, 2, 0, 4, 0),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql5), .inl rfl⟩⟩
          · have fl4 := boundrow11f row11 cl1 eu1 tl3 ql2 gl0 4 (by decide)
            exact .inr ⟨(0, 0, 0, 2, 2, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl3), .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
        · exact .inr ⟨(0, 0, 1, 0, 0, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
    · rcases le_or_gt q 1 with qu1|ql2
      · rcases le_or_gt e 1 with eu1|el2
        · rcases le_or_gt f 4 with fu4|fl5
          · have cu6 := boundrow11c row11 eu1 fu4 tl1 ql0 gl3 6 (by decide)
            have tu4 := boundrow11t row11 cl1 eu1 fu4 ql0 gl3 4 (by decide)
            have gu13 := boundrow11g row11 cl1 eu1 fu4 tl1 ql0 13 (by decide)
            have cu4 := boundrow12c row12 dl0 eu1 fu4 tl1 ql0 4 (by decide)
            have du14 := boundrow12d row12 cl1 eu1 fu4 tl1 ql0 14 (by decide)
            rcases le_or_gt d 1 with du1|dl2
            · have gu6 := boundrow7g row7 du1 eu1 fu4 tl1 ql0 6 (by decide)
              rcases le_or_gt d 0 with du0|dl1
              · have gu5 := boundrow1g row1 cu4 du0 eu1 fu4 tl1 ql0 5 (by decide)
                have cl2 := boundrow3c row3 du0 eu1 fu4 ql0 gl3 2 (by decide)
                have tu3 := boundrow11t row11 cl2 eu1 fu4 ql0 gl3 3 (by decide)
                rcases le_or_gt e 0 with eu0|el1
                · rcases le_or_gt q 0 with qu0|ql1
                  · exact False.elim (excluded h cl2 du0 qu0)
                  · have fl4 := boundrow7f row7 du0 eu0 tl1 ql1 gl3 4 (by decide)
                    have tu2 := boundrow7t row7 du0 eu0 fu4 ql1 gl3 2 (by decide)
                    have gu4 := boundrow7g row7 du0 eu0 fu4 tl1 ql1 4 (by decide)
                    have cl3 := boundrow2c row2 du0 fl4 tu2 gl3 3 (by decide)
                    have cu3 := boundrow9c row9 dl0 fu4 tl1 gu4 3 (by decide)
                    have gu3 := boundrow3g row3 cu3 du0 eu0 fu4 ql1 3 (by decide)
                    exact False.elim (boundrow10X row10 cl3 dl0 el0 fl4 qu1 gu3 (by decide))
                · rcases le_or_gt q 0 with qu0|ql1
                  · have cu3 := boundrow10c row10 dl0 el1 fl3 qu0 gu5 3 (by decide)
                    have gl4 := boundrow10g row10 cl2 dl0 el1 fl3 qu0 4 (by decide)
                    have tl2 := boundrow5t row5 cu3 du0 el1 fl3 qu0 2 (by decide)
                    have cl3 := boundrow6c row6 du0 eu1 tu3 ql0 gl4 3 (by decide)
                    have gu4 := boundrow6g row6 cu3 du0 eu1 tu3 ql0 4 (by decide)
                    exact False.elim (boundrow13X row13 cl3 dl0 el1 tl2 qu0 gu4 (by decide))
                  · rcases le_or_gt t 1 with tu1|tl2
                    · have gl4 := boundrow0g row0 dl0 el1 fl3 tu1 qu1 4 (by decide)
                      have fl4 := boundrow7f row7 du0 eu1 tl1 ql1 gl4 4 (by decide)
                      have cl3 := boundrow1c row1 du0 eu1 fu4 tl1 ql1 gl4 3 (by decide)
                      have gl5 := boundrow8g row8 cl3 dl0 el1 fl4 tu1 qu1 5 (by decide)
                      have cl4 := boundrow2c row2 du0 fl4 tu1 gl5 4 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                    · have fl4 := boundrow7f row7 du0 eu1 tl2 ql1 gl3 4 (by decide)
                      have gu4 := boundrow7g row7 du0 eu1 fu4 tl2 ql1 4 (by decide)
                      have cu3 := boundrow8c row8 dl0 el1 fl4 tu3 qu1 gu4 3 (by decide)
                      rcases le_or_gt c 2 with cu2|cl3
                      · have gu3 := boundrow1g row1 cu2 du0 eu1 fu4 tl2 ql1 3 (by decide)
                        have tl3 := boundrow8t row8 cl2 dl0 el1 fl4 qu1 gu3 3 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have gl4 := boundrow8g row8 cl3 dl0 el1 fl4 tu3 qu1 4 (by decide)
                        have tu2 := boundrow9t row9 cl3 dl0 fu4 gu4 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
              · rcases le_or_gt e 0 with eu0|el1
                · have tu3 := boundrow7t row7 du1 eu0 fu4 ql0 gl3 3 (by decide)
                  have gu5 := boundrow7g row7 du1 eu0 fu4 tl1 ql0 5 (by decide)
                  have cu3 := boundrow9c row9 dl1 fu4 tl1 gu5 3 (by decide)
                  have cl2 := boundrow3c row3 du1 eu0 fu4 ql0 gl3 2 (by decide)
                  have gu4 := boundrow3g row3 cu3 du1 eu0 fu4 ql0 4 (by decide)
                  have tu2 := boundrow12t row12 cl2 dl1 eu0 fu4 ql0 2 (by decide)
                  have cu2 := boundrow13c row13 dl1 el0 tl1 qu1 gu4 2 (by decide)
                  have gu3 := boundrow3g row3 cu2 du1 eu0 fu4 ql0 3 (by decide)
                  have fu3 := boundrow10f row10 cl2 dl1 el0 qu1 gu3 3 (by decide)
                  have ql1 := boundrow10q row10 cl2 dl1 el0 fl3 gu3 1 (by decide)
                  have tu1 := boundrow11t row11 cl2 eu0 fu3 ql1 gl3 1 (by decide)
                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                · rcases le_or_gt q 0 with qu0|ql1
                  · have cu3 := boundrow13c row13 dl1 el1 tl1 qu0 gu6 3 (by decide)
                    have gu5 := boundrow1g row1 cu3 du1 eu1 fu4 tl1 ql0 5 (by decide)
                    rcases le_or_gt c 1 with cu1|cl2
                    · have gu4 := boundrow1g row1 cu1 du1 eu1 fu4 tl1 ql0 4 (by decide)
                      have tl3 := boundrow2t row2 cu1 du1 fl3 gl3 3 (by decide)
                      have gu3 := boundrow3g row3 cu1 du1 eu1 fu4 ql0 3 (by decide)
                      have fu3 := boundrow10f row10 cl1 dl1 el1 qu0 gu3 3 (by decide)
                      have tu3 := boundrow11t row11 cl1 eu1 fu3 ql0 gl3 3 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                    · have gl4 := boundrow8g row8 cl2 dl1 el1 fl3 tu4 qu0 4 (by decide)
                      have tu3 := boundrow11t row11 cl2 eu1 fu4 ql0 gl4 3 (by decide)
                      rcases le_or_gt t 1 with tu1|tl2
                      · have fu3 := boundrow0f row0 dl1 el1 tu1 qu0 gu5 3 (by decide)
                        have gl5 := boundrow0g row0 dl1 el1 fl3 tu1 qu0 5 (by decide)
                        have cl3 := boundrow1c row1 du1 eu1 fu3 tl1 ql0 gl5 3 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
                      · have cu2 := boundrow13c row13 dl1 el1 tl2 qu0 gu5 2 (by decide)
                        have gu4 := boundrow1g row1 cu2 du1 eu1 fu4 tl2 ql0 4 (by decide)
                        have fu3 := boundrow8f row8 cl2 dl1 el1 tu3 qu0 gu4 3 (by decide)
                        have tu2 := boundrow9t row9 cl2 dl1 fu3 gu4 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                  · have tu3 := boundrow7t row7 du1 eu1 fu4 ql1 gl3 3 (by decide)
                    have gu5 := boundrow7g row7 du1 eu1 fu4 tl1 ql1 5 (by decide)
                    have cu3 := boundrow9c row9 dl1 fu4 tl1 gu5 3 (by decide)
                    have cl2 := boundrow3c row3 du1 eu1 fu4 ql1 gl3 2 (by decide)
                    have gu4 := boundrow3g row3 cu3 du1 eu1 fu4 ql1 4 (by decide)
                    have cu2 := boundrow10c row10 dl1 el1 fl3 qu1 gu4 2 (by decide)
                    have gl4 := boundrow10g row10 cl2 dl1 el1 fl3 qu1 4 (by decide)
                    have tl2 := boundrow4t row4 cu2 el1 fl3 qu1 gu4 2 (by decide)
                    have fl4 := boundrow11f row11 cl2 eu1 tl2 ql1 gl4 4 (by decide)
                    have tu2 := boundrow11t row11 cl2 eu1 fu4 ql1 gl4 2 (by decide)
                    exact False.elim (boundrow5X row5 cu2 du1 el1 fl4 tu2 qu1 (by decide))
            · rcases le_or_gt t 1 with tu1|tl2
              · have gl4 := boundrow0g row0 dl2 el0 fl3 tu1 qu1 4 (by decide)
                rcases le_or_gt g 8 with gu8|gl9
                · have du11 := boundrow0d row0 el0 fl3 tu1 qu1 gu8 11 (by decide)
                  have du9 := boundrow8d row8 cl1 el0 fl3 tu1 qu1 gu8 9 (by decide)
                  have du8 := boundrow13d row13 cl1 el0 tl1 qu1 gu8 8 (by decide)
                  rcases le_or_gt c 1 with cu1|cl2
                  · have dl4 := boundrow2d row2 cu1 fl3 tu1 gl4 4 (by decide)
                    have gl5 := boundrow10g row10 cl1 dl4 el0 fl3 qu1 5 (by decide)
                    have fu3 := boundrow4f row4 cu1 el0 tu1 qu1 gu8 3 (by decide)
                    have dl5 := boundrow5d row5 cu1 el0 fl3 tu1 qu1 5 (by decide)
                    rcases le_or_gt e 0 with eu0|el1
                    · have gu7 := boundrow7g row7 du8 eu0 fu3 tl1 ql0 7 (by decide)
                      have du7 := boundrow9d row9 cl1 fu3 tl1 gu7 7 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have gl6 := boundrow0g row0 dl5 el0 fl3 tu1 qu0 6 (by decide)
                        have dl6 := boundrow1d row1 cu1 eu0 fu3 tl1 ql0 gl6 6 (by decide)
                        have gl7 := boundrow8g row8 cl1 dl6 el0 fl3 tu1 qu0 7 (by decide)
                        have dl7 := boundrow2d row2 cu1 fl3 tu1 gl7 7 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du7 dl7) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu7 gl7)]; decide)
                      · have gu6 := boundrow7g row7 du7 eu0 fu3 tl1 ql1 6 (by decide)
                        have du6 := boundrow8d row8 cl1 el0 fl3 tu1 qu1 gu6 6 (by decide)
                        have gu5 := boundrow3g row3 cu1 du6 eu0 fu3 ql1 5 (by decide)
                        have du5 := boundrow10d row10 cl1 el0 fl3 qu1 gu5 5 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du5 dl5) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                    · have gl6 := boundrow0g row0 dl5 el1 fl3 tu1 qu1 6 (by decide)
                      have dl6 := boundrow2d row2 cu1 fl3 tu1 gl6 6 (by decide)
                      have gl7 := boundrow10g row10 cl1 dl6 el1 fl3 qu1 7 (by decide)
                      have ql1 := boundrow4q row4 cu1 el1 fl3 tu1 gu8 1 (by decide)
                      have gu7 := boundrow11g row11 cl1 eu1 fu3 tl1 ql1 7 (by decide)
                      have dl7 := boundrow5d row5 cu1 el1 fl3 tu1 qu1 7 (by decide)
                      have du7 := boundrow12d row12 cl1 eu1 fu3 tl1 ql1 7 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du7 dl7) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu7 gl7)]; decide)
                  · have du7 := boundrow9d row9 cl2 fu4 tl1 gu8 7 (by decide)
                    rcases le_or_gt d 6 with du6|dl7
                    · rcases le_or_gt c 2 with cu2|cl3
                      · have gu7 := boundrow6g row6 cu2 du6 eu1 tu1 ql0 7 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · rcases le_or_gt q 0 with qu0|ql1
                          · have gl5 := boundrow0g row0 dl2 el0 fl3 tu1 qu0 5 (by decide)
                            have dl3 := boundrow2d row2 cu2 fl3 tu1 gl5 3 (by decide)
                            have du5 := boundrow10d row10 cl2 el0 fl3 qu0 gu7 5 (by decide)
                            have fu3 := boundrow4f row4 cu2 el0 tu1 qu0 gu7 3 (by decide)
                            have gu5 := boundrow11g row11 cl2 eu0 fu3 tl1 ql0 5 (by decide)
                            have du3 := boundrow12d row12 cl2 eu0 fu3 tl1 ql0 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
                          · have fl4 := boundrow11f row11 cl2 eu0 tl1 ql1 gl4 4 (by decide)
                            have dl6 := boundrow5d row5 cu2 el0 fl4 tu1 qu1 6 (by decide)
                            have gl7 := boundrow13g row13 cl2 dl6 el0 tl1 qu1 7 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du6 dl6) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu7 gl7)]; decide)
                        · have gl5 := boundrow0g row0 dl2 el1 fl3 tu1 qu1 5 (by decide)
                          have dl3 := boundrow2d row2 cu2 fl3 tu1 gl5 3 (by decide)
                          have du5 := boundrow10d row10 cl2 el1 fl3 qu1 gu7 5 (by decide)
                          have fu3 := boundrow4f row4 cu2 el1 tu1 qu1 gu7 3 (by decide)
                          rcases le_or_gt q 0 with qu0|ql1
                          · have gl6 := boundrow0g row0 dl3 el1 fl3 tu1 qu0 6 (by decide)
                            have dl4 := boundrow1d row1 cu2 eu1 fu3 tl1 ql0 gl6 4 (by decide)
                            have gl7 := boundrow8g row8 cl2 dl4 el1 fl3 tu1 qu0 7 (by decide)
                            have dl5 := boundrow2d row2 cu2 fl3 tu1 gl7 5 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du5 dl5) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu7 gl7)]; decide)
                          · have gu6 := boundrow7g row7 du5 eu1 fu3 tl1 ql1 6 (by decide)
                            have du4 := boundrow8d row8 cl2 el1 fl3 tu1 qu1 gu6 4 (by decide)
                            have gu5 := boundrow3g row3 cu2 du4 eu1 fu3 ql1 5 (by decide)
                            have du3 := boundrow10d row10 cl2 el1 fl3 qu1 gu5 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                      · have gl5 := boundrow8g row8 cl3 dl2 el0 fl3 tu1 qu1 5 (by decide)
                        have du5 := boundrow9d row9 cl3 fu4 tl1 gu8 5 (by decide)
                        have fl4 := boundrow12f row12 cl3 dl2 eu1 tl1 ql0 4 (by decide)
                        rcases le_or_gt d 2 with du2|dl3
                        · have gu7 := boundrow7g row7 du2 eu1 fu4 tl1 ql0 7 (by decide)
                          rcases le_or_gt e 0 with eu0|el1
                          · have gu6 := boundrow7g row7 du2 eu0 fu4 tl1 ql0 6 (by decide)
                            have cu3 := boundrow9c row9 dl2 fu4 tl1 gu6 3 (by decide)
                            have gu5 := boundrow3g row3 cu3 du2 eu0 fu4 ql0 5 (by decide)
                            have ql1 := boundrow10q row10 cl3 dl2 el0 fl4 gu5 1 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                          · have gl6 := boundrow0g row0 dl2 el1 fl4 tu1 qu1 6 (by decide)
                            have cl4 := boundrow2c row2 du2 fl4 tu1 gl6 4 (by decide)
                            have gl7 := boundrow9g row9 cl4 dl2 fu4 tl1 7 (by decide)
                            have qu0 := boundrow3q row3 cu4 du2 eu1 fu4 gl7 0 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu7 gl7)]; decide)
                        · have gl6 := boundrow0g row0 dl3 el0 fl4 tu1 qu1 6 (by decide)
                          have cu3 := boundrow12c row12 dl3 eu1 fu4 tl1 ql0 3 (by decide)
                          exact .inr ⟨(2, 2, 0, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
                    · have gl6 := boundrow0g row0 dl7 el0 fl3 tu1 qu1 6 (by decide)
                      have cu3 := boundrow8c row8 dl7 el0 fl3 tu1 qu1 gu8 3 (by decide)
                      have gl7 := boundrow8g row8 cl2 dl7 el0 fl3 tu1 qu1 7 (by decide)
                      have cu2 := boundrow9c row9 dl7 fu4 tl1 gu8 2 (by decide)
                      have fl4 := boundrow9f row9 cl2 dl7 tl1 gu8 4 (by decide)
                      have gl8 := boundrow9g row9 cl2 dl7 fu4 tl1 8 (by decide)
                      have eu0 := boundrow10e row10 cl2 dl7 fl4 qu1 gu8 0 (by decide)
                      have ql1 := boundrow10q row10 cl2 dl7 el0 fl4 gu8 1 (by decide)
                      exact False.elim (boundrow11X row11 cl2 eu0 fu4 tl1 ql1 gl8 (by decide))
                · have dl6 := boundrow7d row7 eu1 fu4 tl1 ql0 gl9 6 (by decide)
                  have cu3 := boundrow11c row11 eu1 fu4 tl1 ql0 gl9 3 (by decide)
                  rcases le_or_gt c 2 with cu2|cl3
                  · have dl7 := boundrow1d row1 cu2 eu1 fu4 tl1 ql0 gl9 7 (by decide)
                    have dl8 := boundrow3d row3 cu2 eu1 fu4 ql0 gl9 8 (by decide)
                    rcases le_or_gt c 1 with cu1|cl2
                    · have dl9 := boundrow2d row2 cu1 fl3 tu1 gl9 9 (by decide)
                      rcases le_or_gt d 10 with du10|dl11
                      · have gu11 := boundrow7g row7 du10 eu1 fu4 tl1 ql0 11 (by decide)
                        have gu10 := boundrow1g row1 cu1 du10 eu1 fu4 tl1 ql0 10 (by decide)
                        have gu9 := boundrow6g row6 cu1 du10 eu1 tu1 ql0 9 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · have fl4 := boundrow7f row7 du10 eu0 tl1 ql0 gl9 4 (by decide)
                          have dl10 := boundrow2d row2 cu1 fl4 tu1 gl9 10 (by decide)
                          have ql1 := boundrow10q row10 cl1 dl10 el0 fl4 gu9 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du10 dl10) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu9 gl9)]; decide)
                        · have fu3 := boundrow0f row0 dl9 el1 tu1 qu1 gu9 3 (by decide)
                          have qu0 := boundrow7q row7 du10 eu1 fu3 tl1 gl9 0 (by decide)
                          have du9 := boundrow8d row8 cl1 el1 fl3 tu1 qu0 gu9 9 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du9 dl9) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu9 gl9)]; decide)
                      · have gl10 := boundrow9g row9 cl1 dl11 fu4 tl1 10 (by decide)
                        have fl4 := boundrow11f row11 cl1 eu1 tl1 ql0 gl10 4 (by decide)
                        exact .inr ⟨(0, 10, 0, 2, 0, 0, 8),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl11), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl10)⟩⟩
                    · have du12 := boundrow9d row9 cl2 fu4 tl1 gu13 12 (by decide)
                      have gu12 := boundrow3g row3 cu2 du12 eu1 fu4 ql0 12 (by decide)
                      have fl4 := boundrow11f row11 cl2 eu1 tl1 ql0 gl9 4 (by decide)
                      have gu11 := boundrow11g row11 cl2 eu1 fu4 tl1 ql0 11 (by decide)
                      have du10 := boundrow12d row12 cl2 eu1 fu4 tl1 ql0 10 (by decide)
                      exact .inr ⟨(1, 6, 0, 2, 0, 0, 6),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl8), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl9)⟩⟩
                  · have du10 := boundrow9d row9 cl3 fu4 tl1 gu13 10 (by decide)
                    have gu12 := boundrow3g row3 cu3 du10 eu1 fu4 ql0 12 (by decide)
                    have el1 := boundrow11e row11 cl3 fu4 tl1 ql0 gl9 1 (by decide)
                    have fl4 := boundrow11f row11 cl3 eu1 tl1 ql0 gl9 4 (by decide)
                    have qu0 := boundrow11q row11 cl3 eu1 fu4 tl1 gl9 0 (by decide)
                    have du6 := boundrow12d row12 cl3 eu1 fu4 tl1 ql0 6 (by decide)
                    exact .inr ⟨(2, 2, 0, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inr (Nat.le_trans (by decide) dl6), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl9)⟩⟩
              · have gu12 := boundrow7g row7 du14 eu1 fu4 tl2 ql0 12 (by decide)
                have gu10 := boundrow11g row11 cl1 eu1 fu4 tl2 ql0 10 (by decide)
                have cu3 := boundrow12c row12 dl2 eu1 fu4 tl2 ql0 3 (by decide)
                exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl3)⟩⟩
          · rcases le_or_gt c 1 with cu1|cl2
            · rcases le_or_gt d 1 with du1|dl2
              · have tl5 := boundrow2t row2 cu1 du1 fl5 gl3 5 (by decide)
                rcases le_or_gt f 8 with fu8|fl9
                · have tu10 := boundrow7t row7 du1 eu1 fu8 ql0 gl3 10 (by decide)
                  have gu8 := boundrow7g row7 du1 eu1 fu8 tl5 ql0 8 (by decide)
                  have gu5 := boundrow1g row1 cu1 du1 eu1 fu8 tl5 ql0 5 (by decide)
                  have gu4 := boundrow3g row3 cu1 du1 eu1 fu8 ql0 4 (by decide)
                  have tu9 := boundrow11t row11 cl1 eu1 fu8 ql0 gl3 9 (by decide)
                  rcases le_or_gt d 0 with du0|dl1
                  · have tl6 := boundrow2t row2 cu1 du0 fl5 gl3 6 (by decide)
                    have fl6 := boundrow3f row3 cu1 du0 eu1 ql0 gl3 6 (by decide)
                    have gu3 := boundrow3g row3 cu1 du0 eu1 fu8 ql0 3 (by decide)
                    have tl7 := boundrow6t row6 cu1 du0 eu1 ql0 gl3 7 (by decide)
                    rcases le_or_gt e 0 with eu0|el1
                    · have fl7 := boundrow7f row7 du0 eu0 tl7 ql0 gl3 7 (by decide)
                      have tl8 := boundrow2t row2 cu1 du0 fl7 gl3 8 (by decide)
                      have fl8 := boundrow3f row3 cu1 du0 eu0 ql0 gl3 8 (by decide)
                      have qu0 := boundrow3q row3 cu1 du0 eu0 fu8 gl3 0 (by decide)
                      have tl9 := boundrow4t row4 cu1 el0 fl8 qu0 gu3 9 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu8 fl8) (Nat.le_antisymm tu9 tl9) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                    · rcases le_or_gt q 0 with qu0|ql1
                      · have fu7 := boundrow0f row0 dl0 el1 tu9 qu0 gu3 7 (by decide)
                        have tu8 := boundrow7t row7 du0 eu1 fu7 ql0 gl3 8 (by decide)
                        have fu6 := boundrow8f row8 cl1 dl0 el1 tu8 qu0 gu3 6 (by decide)
                        have tu7 := boundrow9t row9 cl1 dl0 fu6 gu3 7 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu7 tl7) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have fl7 := boundrow7f row7 du0 eu1 tl7 ql1 gl3 7 (by decide)
                        have tl8 := boundrow2t row2 cu1 du0 fl7 gl3 8 (by decide)
                        have fl8 := boundrow3f row3 cu1 du0 eu1 ql1 gl3 8 (by decide)
                        have tl9 := boundrow4t row4 cu1 el1 fl8 qu1 gu3 9 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu8 fl8) (Nat.le_antisymm tu9 tl9) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                  · rcases le_or_gt e 0 with eu0|el1
                    · have gu3 := boundrow3g row3 cu1 du1 eu0 fu8 ql0 3 (by decide)
                      have fu7 := boundrow10f row10 cl1 dl1 el0 qu1 gu3 7 (by decide)
                      have tu7 := boundrow11t row11 cl1 eu0 fu7 ql0 gl3 7 (by decide)
                      rcases le_or_gt q 0 with qu0|ql1
                      · have fu6 := boundrow0f row0 dl1 el0 tu7 qu0 gu3 6 (by decide)
                        have tu6 := boundrow7t row7 du1 eu0 fu6 ql0 gl3 6 (by decide)
                        have fu5 := boundrow8f row8 cl1 dl1 el0 tu6 qu0 gu3 5 (by decide)
                        have tu5 := boundrow9t row9 cl1 dl1 fu5 gu3 5 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu5 tl5) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have fl6 := boundrow7f row7 du1 eu0 tl5 ql1 gl3 6 (by decide)
                        have tl6 := boundrow2t row2 cu1 du1 fl6 gl3 6 (by decide)
                        have fl7 := boundrow3f row3 cu1 du1 eu0 ql1 gl3 7 (by decide)
                        have tl7 := boundrow4t row4 cu1 el0 fl7 qu1 gu3 7 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu7 fl7) (Nat.le_antisymm tu7 tl7) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                    · rcases le_or_gt q 0 with qu0|ql1
                      · have fu7 := boundrow0f row0 dl1 el1 tu9 qu0 gu4 7 (by decide)
                        have tu8 := boundrow9t row9 cl1 dl1 fu7 gu4 8 (by decide)
                        have gl4 := boundrow10g row10 cl1 dl1 el1 fl5 qu0 4 (by decide)
                        have tl6 := boundrow4t row4 cu1 el1 fl5 qu0 gu4 6 (by decide)
                        have fl6 := boundrow11f row11 cl1 eu1 tl6 ql0 gl4 6 (by decide)
                        have tl7 := boundrow5t row5 cu1 du1 el1 fl6 qu0 7 (by decide)
                        have fl7 := boundrow12f row12 cl1 dl1 eu1 tl7 ql0 7 (by decide)
                        have tl8 := boundrow6t row6 cu1 du1 eu1 ql0 gl4 8 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu7 fl7) (Nat.le_antisymm tu8 tl8) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                      · have gu3 := boundrow3g row3 cu1 du1 eu1 fu8 ql1 3 (by decide)
                        have fu5 := boundrow10f row10 cl1 dl1 el1 qu1 gu3 5 (by decide)
                        have tu5 := boundrow11t row11 cl1 eu1 fu5 ql1 gl3 5 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu5 tl5) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                · have tl9 := boundrow2t row2 cu1 du1 fl9 gl3 9 (by decide)
                  have tl10 := boundrow5t row5 cu1 du1 el0 fl9 qu1 10 (by decide)
                  rcases le_or_gt t 10 with tu10|tl11
                  · have fu10 := boundrow2f row2 cu1 du1 tu10 gl3 10 (by decide)
                    have gu4 := boundrow2g row2 cu1 du1 fl9 tu10 4 (by decide)
                    have fu9 := boundrow4f row4 cu1 el0 tu10 qu1 gu4 9 (by decide)
                    rcases le_or_gt d 0 with du0|dl1
                    · have gu3 := boundrow2g row2 cu1 du0 fl9 tu10 3 (by decide)
                      have eu0 := boundrow10e row10 cl1 dl0 fl9 qu1 gu3 0 (by decide)
                      have ql1 := boundrow10q row10 cl1 dl0 el0 fl9 gu3 1 (by decide)
                      exact False.elim (boundrow11X row11 cl1 eu0 fu9 tl10 ql1 gl3 (by decide))
                    · have gl4 := boundrow8g row8 cl1 dl1 el0 fl9 tu10 qu1 4 (by decide)
                      rcases le_or_gt e 0 with eu0|el1
                      · have qu0 := boundrow7q row7 du1 eu0 fu9 tl10 gl4 0 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu9 fl9) (Nat.le_antisymm tu10 tl10) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                      · have ql1 := boundrow0q row0 dl1 el1 fl9 tu10 gu4 1 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu9 fl9) (Nat.le_antisymm tu10 tl10) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                  · have fl10 := boundrow12f row12 cl1 dl0 eu1 tl11 ql0 10 (by decide)
                    rcases le_or_gt d 0 with du0|dl1
                    · rcases le_or_gt e 0 with eu0|el1
                      · rcases le_or_gt q 0 with qu0|ql1
                        · have gl4 := boundrow10g row10 cl1 dl0 el0 fl10 qu0 4 (by decide)
                          have tl12 := boundrow5t row5 cu1 du0 el0 fl10 qu0 12 (by decide)
                          have tl14 := boundrow6t row6 cu1 du0 eu0 ql0 gl4 14 (by decide)
                          have fl12 := boundrow7f row7 du0 eu0 tl14 ql0 gl4 12 (by decide)
                          rcases le_or_gt g 4 with gu4|gl5
                          · have fu12 := boundrow10f row10 cl1 dl0 el0 qu0 gu4 12 (by decide)
                            have tu14 := boundrow11t row11 cl1 eu0 fu12 ql0 gl4 14 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu12 fl12) (Nat.le_antisymm tu14 tl14) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                          · have fl13 := boundrow7f row7 du0 eu0 tl14 ql0 gl5 13 (by decide)
                            have fl16 := boundrow3f row3 cu1 du0 eu0 ql0 gl5 16 (by decide)
                            have tl19 := boundrow5t row5 cu1 du0 el0 fl16 qu0 19 (by decide)
                            exact .inr ⟨(0, 0, 0, 8, 10, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl16), .inr (Nat.le_trans (by decide) tl19), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                        · exact .inr ⟨(0, 0, 0, 8, 10, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl10), .inr (Nat.le_trans (by decide) tl11), .inl rfl, .inr (Nat.le_trans (by decide) gl3)⟩⟩
                      · have gl4 := boundrow10g row10 cl1 dl0 el1 fl10 qu1 4 (by decide)
                        have tl12 := boundrow5t row5 cu1 du0 el1 fl10 qu1 12 (by decide)
                        exact .inr ⟨(0, 0, 0, 8, 10, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl10), .inr (Nat.le_trans (by decide) tl12), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have gl4 := boundrow10g row10 cl1 dl1 el0 fl10 qu1 4 (by decide)
                      exact .inr ⟨(0, 0, 0, 8, 10, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl10), .inr (Nat.le_trans (by decide) tl11), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
              · have gl4 := boundrow10g row10 cl1 dl2 el0 fl5 qu1 4 (by decide)
                rcases le_or_gt t 1 with tu1|tl2
                · have gl7 := boundrow0g row0 dl2 el0 fl5 tu1 qu1 7 (by decide)
                  have dl9 := boundrow2d row2 cu1 fl5 tu1 gl7 9 (by decide)
                  have gl13 := boundrow4g row4 cu1 el0 fl5 tu1 qu1 13 (by decide)
                  have dl15 := boundrow5d row5 cu1 el0 fl5 tu1 qu1 15 (by decide)
                  exact .inr ⟨(0, 10, 0, 2, 0, 0, 8),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl15), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl13)⟩⟩
                · exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
            · rcases le_or_gt t 4 with tu4|tl5
              · rcases le_or_gt g 6 with gu6|gl7
                · have du7 := boundrow0d row0 el0 fl5 tu4 qu1 gu6 7 (by decide)
                  have fu7 := boundrow0f row0 dl0 el0 tu4 qu1 gu6 7 (by decide)
                  have du5 := boundrow8d row8 cl2 el0 fl5 tu4 qu1 gu6 5 (by decide)
                  have cu5 := boundrow10c row10 dl0 el0 fl5 qu1 gu6 5 (by decide)
                  have du4 := boundrow10d row10 cl2 el0 fl5 qu1 gu6 4 (by decide)
                  rcases le_or_gt t 1 with tu1|tl2
                  · have du1 := boundrow0d row0 el0 fl5 tu1 qu1 gu6 1 (by decide)
                    have eu0 := boundrow0e row0 dl0 fl5 tu1 qu1 gu6 0 (by decide)
                    have fu5 := boundrow0f row0 dl0 el0 tu1 qu1 gu6 5 (by decide)
                    have ql1 := boundrow0q row0 dl0 el0 fl5 tu1 gu6 1 (by decide)
                    have gl6 := boundrow0g row0 dl0 el0 fl5 tu1 qu1 6 (by decide)
                    have dl1 := boundrow7d row7 eu0 fu5 tl1 ql1 gl6 1 (by decide)
                    have cl5 := boundrow1c row1 du1 eu0 fu5 tl1 ql1 gl6 5 (by decide)
                    exact False.elim (boundrow8X row8 cl5 dl1 el0 fl5 tu1 qu1 gu6 (by decide))
                  · rcases le_or_gt d 1 with du1|dl2
                    · rcases le_or_gt c 4 with cu4|cl5
                      · rcases le_or_gt c 2 with cu2|cl3
                        · have fu6 := boundrow2f row2 cu2 du1 tu4 gl3 6 (by decide)
                          have tl3 := boundrow2t row2 cu2 du1 fl5 gl3 3 (by decide)
                          have gu4 := boundrow2g row2 cu2 du1 fl5 tu4 4 (by decide)
                          have fu5 := boundrow4f row4 cu2 el0 tu4 qu1 gu4 5 (by decide)
                          have tl4 := boundrow4t row4 cu2 el0 fl5 qu1 gu4 4 (by decide)
                          rcases le_or_gt d 0 with du0|dl1
                          · have gu3 := boundrow2g row2 cu2 du0 fl5 tu4 3 (by decide)
                            have eu0 := boundrow10e row10 cl2 dl0 fl5 qu1 gu3 0 (by decide)
                            have ql1 := boundrow10q row10 cl2 dl0 el0 fl5 gu3 1 (by decide)
                            exact False.elim (boundrow11X row11 cl2 eu0 fu5 tl4 ql1 gl3 (by decide))
                          · have gl4 := boundrow8g row8 cl2 dl1 el0 fl5 tu4 qu1 4 (by decide)
                            rcases le_or_gt e 0 with eu0|el1
                            · have qu0 := boundrow7q row7 du1 eu0 fu5 tl4 gl4 0 (by decide)
                              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                            · have ql1 := boundrow0q row0 dl1 el1 fl5 tu4 gu4 1 (by decide)
                              exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                        · have gl4 := boundrow8g row8 cl3 dl0 el0 fl5 tu4 qu1 4 (by decide)
                          rcases le_or_gt t 3 with tu3|tl4
                          · have fu6 := boundrow0f row0 dl0 el0 tu3 qu1 gu6 6 (by decide)
                            rcases le_or_gt t 2 with tu2|tl3
                            · have gl5 := boundrow0g row0 dl0 el0 fl5 tu2 qu1 5 (by decide)
                              have cl4 := boundrow2c row2 du1 fl5 tu2 gl5 4 (by decide)
                              have fu5 := boundrow4f row4 cu4 el0 tu2 qu1 gu6 5 (by decide)
                              rcases le_or_gt d 0 with du0|dl1
                              · have gu5 := boundrow2g row2 cu4 du0 fl5 tu2 5 (by decide)
                                have eu0 := boundrow10e row10 cl4 dl0 fl5 qu1 gu5 0 (by decide)
                                have ql1 := boundrow10q row10 cl4 dl0 el0 fl5 gu5 1 (by decide)
                                exact False.elim (boundrow11X row11 cl4 eu0 fu5 tl2 ql1 gl5 (by decide))
                              · have gl6 := boundrow8g row8 cl4 dl1 el0 fl5 tu2 qu1 6 (by decide)
                                rcases le_or_gt e 0 with eu0|el1
                                · have qu0 := boundrow7q row7 du1 eu0 fu5 tl2 gl6 0 (by decide)
                                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu6 gl6)]; decide)
                                · have ql1 := boundrow0q row0 dl1 el1 fl5 tu2 gu6 1 (by decide)
                                  exact .inl (by rw [rewriteAll (Nat.le_antisymm cu4 cl4) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu6 gl6)]; decide)
                            · rcases le_or_gt c 3 with cu3|cl4
                              · have gu5 := boundrow2g row2 cu3 du1 fl5 tu3 5 (by decide)
                                have fu5 := boundrow4f row4 cu3 el0 tu3 qu1 gu5 5 (by decide)
                                rcases le_or_gt d 0 with du0|dl1
                                · have gu4 := boundrow2g row2 cu3 du0 fl5 tu3 4 (by decide)
                                  have eu0 := boundrow10e row10 cl3 dl0 fl5 qu1 gu4 0 (by decide)
                                  have ql1 := boundrow10q row10 cl3 dl0 el0 fl5 gu4 1 (by decide)
                                  exact False.elim (boundrow11X row11 cl3 eu0 fu5 tl3 ql1 gl4 (by decide))
                                · have gl5 := boundrow8g row8 cl3 dl1 el0 fl5 tu3 qu1 5 (by decide)
                                  rcases le_or_gt e 0 with eu0|el1
                                  · have qu0 := boundrow7q row7 du1 eu0 fu5 tl3 gl5 0 (by decide)
                                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu5 gl5)]; decide)
                                  · have ql1 := boundrow0q row0 dl1 el1 fl5 tu3 gu5 1 (by decide)
                                    exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                              · have gl5 := boundrow8g row8 cl4 dl0 el0 fl5 tu3 qu1 5 (by decide)
                                have fl6 := boundrow12f row12 cl4 dl0 eu1 tl3 ql0 6 (by decide)
                                have eu0 := boundrow4e row4 cu4 fl6 tu3 qu1 gu6 0 (by decide)
                                have ql1 := boundrow4q row4 cu4 el0 fl6 tu3 gu6 1 (by decide)
                                have gu5 := boundrow11g row11 cl4 eu0 fu6 tl3 ql1 5 (by decide)
                                have du0 := boundrow12d row12 cl4 eu0 fu6 tl3 ql1 0 (by decide)
                                exact .inr ⟨(3, 0, 0, 4, 2, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                          · have fl6 := boundrow12f row12 cl3 dl0 eu1 tl4 ql0 6 (by decide)
                            exact .inr ⟨(2, 0, 0, 4, 3, 0, 3),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl4), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                      · have gl5 := boundrow8g row8 cl5 dl0 el0 fl5 tu4 qu1 5 (by decide)
                        have fl6 := boundrow9f row9 cl5 dl0 tl2 gu6 6 (by decide)
                        have tu3 := boundrow9t row9 cl5 dl0 fu7 gu6 3 (by decide)
                        have du0 := boundrow10d row10 cl5 el0 fl6 qu1 gu6 0 (by decide)
                        have eu0 := boundrow10e row10 cl5 dl0 fl6 qu1 gu6 0 (by decide)
                        have fu6 := boundrow10f row10 cl5 dl0 el0 qu1 gu6 6 (by decide)
                        have ql1 := boundrow10q row10 cl5 dl0 el0 fl6 gu6 1 (by decide)
                        have gl6 := boundrow10g row10 cl5 dl0 el0 fl6 qu1 6 (by decide)
                        have tu2 := boundrow11t row11 cl5 eu0 fu6 ql1 gl6 2 (by decide)
                        exact .inr ⟨(4, 0, 0, 4, 1, 0, 5),by decide,⟨.inr (Nat.le_trans (by decide) cl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
                    · have fu6 := boundrow0f row0 dl2 el0 tu4 qu1 gu6 6 (by decide)
                      have gl4 := boundrow0g row0 dl2 el0 fl5 tu4 qu1 4 (by decide)
                      have cu3 := boundrow10c row10 dl2 el0 fl5 qu1 gu6 3 (by decide)
                      have gl5 := boundrow10g row10 cl2 dl2 el0 fl5 qu1 5 (by decide)
                      exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                · rcases le_or_gt c 5 with cu5|cl6
                  · rcases le_or_gt d 6 with du6|dl7
                    · have fu13 := boundrow2f row2 cu5 du6 tu4 gl7 13 (by decide)
                      have fu8 := boundrow5f row5 cu5 du6 el0 tu4 qu1 8 (by decide)
                      have gu12 := boundrow6g row6 cu5 du6 eu1 tu4 ql0 12 (by decide)
                      rcases le_or_gt t 1 with tu1|tl2
                      · have cl3 := boundrow2c row2 du6 fl5 tu1 gl7 3 (by decide)
                        have dl1 := boundrow2d row2 cu5 fl5 tu1 gl7 1 (by decide)
                        have fu6 := boundrow4f row4 cu5 el0 tu1 qu1 gu12 6 (by decide)
                        have cl4 := boundrow5c row5 du6 el0 fl5 tu1 qu1 4 (by decide)
                        have gu11 := boundrow6g row6 cu5 du6 eu1 tu1 ql0 11 (by decide)
                        rcases le_or_gt d 2 with du2|dl3
                        · have gu10 := boundrow7g row7 du2 eu1 fu6 tl1 ql0 10 (by decide)
                          have cl5 := boundrow2c row2 du2 fl5 tu1 gl7 5 (by decide)
                          have gu8 := boundrow2g row2 cu5 du2 fl5 tu1 8 (by decide)
                          have fu5 := boundrow4f row4 cu5 el0 tu1 qu1 gu8 5 (by decide)
                          rcases le_or_gt e 0 with eu0|el1
                          · have qu0 := boundrow7q row7 du2 eu0 fu5 tl1 gl7 0 (by decide)
                            have gu7 := boundrow7g row7 du2 eu0 fu5 tl1 ql0 7 (by decide)
                            have du1 := boundrow8d row8 cl5 el0 fl5 tu1 qu0 gu7 1 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu5 cl5) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu7 gl7)]; decide)
                          · have ql1 := boundrow4q row4 cu5 el1 fl5 tu1 gu8 1 (by decide)
                            have gu7 := boundrow11g row11 cl5 eu1 fu5 tl1 ql1 7 (by decide)
                            have du1 := boundrow12d row12 cl5 eu1 fu5 tl1 ql1 1 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu5 cl5) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu7 gl7)]; decide)
                        · exact .inr ⟨(2, 2, 0, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl4), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
                      · rcases le_or_gt d 1 with du1|dl2
                        · have gu11 := boundrow7g row7 du1 eu1 fu8 tl2 ql0 11 (by decide)
                          have cl4 := boundrow2c row2 du1 fl5 tu4 gl7 4 (by decide)
                          have fu7 := boundrow5f row5 cu5 du1 el0 tu4 qu1 7 (by decide)
                          have cl5 := boundrow6c row6 du1 eu1 tu4 ql0 gl7 5 (by decide)
                          have fl6 := boundrow11f row11 cl5 eu1 tl2 ql0 gl7 6 (by decide)
                          exact .inr ⟨(4, 0, 0, 4, 1, 0, 5),by decide,⟨.inr (Nat.le_trans (by decide) cl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
                        · exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
                    · have gl8 := boundrow8g row8 cl2 dl7 el0 fl5 tu4 qu1 8 (by decide)
                      exact .inr ⟨(1, 6, 0, 2, 0, 0, 6),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl7), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl8)⟩⟩
                  · have fl6 := boundrow12f row12 cl6 dl0 eu1 tl1 ql0 6 (by decide)
                    rcases le_or_gt t 1 with tu1|tl2
                    · exact .inr ⟨(5, 0, 0, 4, 0, 0, 6),by decide,⟨.inr (Nat.le_trans (by decide) cl6), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl7)⟩⟩
                    · have gl8 := boundrow13g row13 cl6 dl0 el0 tl2 qu1 8 (by decide)
                      exact .inr ⟨(4, 0, 0, 4, 1, 0, 5),by decide,⟨.inr (Nat.le_trans (by decide) cl6), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl8)⟩⟩
              · have fl6 := boundrow12f row12 cl2 dl0 eu1 tl5 ql0 6 (by decide)
                rcases le_or_gt d 1 with du1|dl2
                · rcases le_or_gt c 2 with cu2|cl3
                  · rcases le_or_gt f 8 with fu8|fl9
                    · have tu10 := boundrow7t row7 du1 eu1 fu8 ql0 gl3 10 (by decide)
                      have gu6 := boundrow1g row1 cu2 du1 eu1 fu8 tl5 ql0 6 (by decide)
                      have gu5 := boundrow3g row3 cu2 du1 eu1 fu8 ql0 5 (by decide)
                      have tu9 := boundrow11t row11 cl2 eu1 fu8 ql0 gl3 9 (by decide)
                      have tu8 := boundrow12t row12 cl2 dl0 eu1 fu8 ql0 8 (by decide)
                      rcases le_or_gt d 0 with du0|dl1
                      · have gu4 := boundrow3g row3 cu2 du0 eu1 fu8 ql0 4 (by decide)
                        rcases le_or_gt e 0 with eu0|el1
                        · rcases le_or_gt q 0 with qu0|ql1
                          · have gl4 := boundrow10g row10 cl2 dl0 el0 fl6 qu0 4 (by decide)
                            have tl6 := boundrow4t row4 cu2 el0 fl6 qu0 gu4 6 (by decide)
                            have fl7 := boundrow11f row11 cl2 eu0 tl6 ql0 gl4 7 (by decide)
                            have tl7 := boundrow5t row5 cu2 du0 el0 fl7 qu0 7 (by decide)
                            have fl8 := boundrow12f row12 cl2 dl0 eu0 tl7 ql0 8 (by decide)
                            have tl8 := boundrow6t row6 cu2 du0 eu0 ql0 gl4 8 (by decide)
                            exact False.elim (excluded h cl2 du0 qu0)
                          · have gu3 := boundrow3g row3 cu2 du0 eu0 fu8 ql1 3 (by decide)
                            have fu6 := boundrow10f row10 cl2 dl0 el0 qu1 gu3 6 (by decide)
                            have tu5 := boundrow11t row11 cl2 eu0 fu6 ql1 gl3 5 (by decide)
                            exact .inr ⟨(1, 0, 0, 4, 4, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl5), .inl rfl, .inr (Nat.le_trans (by decide) gl3)⟩⟩
                        · have gl4 := boundrow10g row10 cl2 dl0 el1 fl6 qu1 4 (by decide)
                          have tl6 := boundrow4t row4 cu2 el1 fl6 qu1 gu4 6 (by decide)
                          exact .inr ⟨(1, 0, 0, 4, 4, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl6), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                      · have gl4 := boundrow10g row10 cl2 dl1 el0 fl6 qu1 4 (by decide)
                        exact .inr ⟨(1, 0, 0, 4, 4, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl5), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have tl7 := boundrow2t row2 cu2 du1 fl9 gl3 7 (by decide)
                      have gl4 := boundrow10g row10 cl2 dl0 el0 fl9 qu1 4 (by decide)
                      have tl9 := boundrow5t row5 cu2 du1 el0 fl9 qu1 9 (by decide)
                      exact .inr ⟨(1, 0, 0, 4, 4, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl9), .inr (Nat.le_trans (by decide) tl9), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                  · have gl4 := boundrow10g row10 cl3 dl0 el0 fl6 qu1 4 (by decide)
                    have gl5 := boundrow13g row13 cl3 dl0 el0 tl5 qu1 5 (by decide)
                    exact .inr ⟨(1, 0, 0, 4, 4, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl5), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                · have gl5 := boundrow10g row10 cl2 dl2 el0 fl6 qu1 5 (by decide)
                  exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl5), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
        · rcases le_or_gt d 2 with du2|dl3
          · rcases le_or_gt c 1 with cu1|cl2
            · have tl2 := boundrow2t row2 cu1 du2 fl3 gl3 2 (by decide)
              have tl3 := boundrow5t row5 cu1 du2 el2 fl3 qu1 3 (by decide)
              rcases le_or_gt d 1 with du1|dl2
              · rcases le_or_gt e 4 with eu4|el5
                · rcases le_or_gt e 3 with eu3|el4
                  · rcases le_or_gt f 6 with fu6|fl7
                    · have tu9 := boundrow7t row7 du1 eu3 fu6 ql0 gl3 9 (by decide)
                      have gu6 := boundrow1g row1 cu1 du1 eu3 fu6 tl3 ql0 6 (by decide)
                      have gu4 := boundrow3g row3 cu1 du1 eu3 fu6 ql0 4 (by decide)
                      have tu8 := boundrow11t row11 cl1 eu3 fu6 ql0 gl3 8 (by decide)
                      rcases le_or_gt e 2 with eu2|el3
                      · have tu7 := boundrow11t row11 cl1 eu2 fu6 ql0 gl3 7 (by decide)
                        rcases le_or_gt d 0 with du0|dl1
                        · have tl4 := boundrow2t row2 cu1 du0 fl3 gl3 4 (by decide)
                          have fl4 := boundrow3f row3 cu1 du0 eu2 ql0 gl3 4 (by decide)
                          have gu3 := boundrow3g row3 cu1 du0 eu2 fu6 ql0 3 (by decide)
                          have tl5 := boundrow4t row4 cu1 el2 fl4 qu1 gu3 5 (by decide)
                          rcases le_or_gt q 0 with qu0|ql1
                          · have fu5 := boundrow0f row0 dl0 el2 tu7 qu0 gu3 5 (by decide)
                            have tu6 := boundrow7t row7 du0 eu2 fu5 ql0 gl3 6 (by decide)
                            have fu4 := boundrow8f row8 cl1 dl0 el2 tu6 qu0 gu3 4 (by decide)
                            have tu5 := boundrow9t row9 cl1 dl0 fu4 gu3 5 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu5 tl5) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu3 gl3)]; decide)
                          · have fl5 := boundrow7f row7 du0 eu2 tl5 ql1 gl3 5 (by decide)
                            have tl6 := boundrow2t row2 cu1 du0 fl5 gl3 6 (by decide)
                            have fl6 := boundrow3f row3 cu1 du0 eu2 ql1 gl3 6 (by decide)
                            have tl7 := boundrow4t row4 cu1 el2 fl6 qu1 gu3 7 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu6 fl6) (Nat.le_antisymm tu7 tl7) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                        · rcases le_or_gt q 0 with qu0|ql1
                          · have fu5 := boundrow0f row0 dl1 el2 tu7 qu0 gu4 5 (by decide)
                            have tu6 := boundrow9t row9 cl1 dl1 fu5 gu4 6 (by decide)
                            have gl4 := boundrow10g row10 cl1 dl1 el2 fl3 qu0 4 (by decide)
                            have tl4 := boundrow4t row4 cu1 el2 fl3 qu0 gu4 4 (by decide)
                            have fl4 := boundrow11f row11 cl1 eu2 tl4 ql0 gl4 4 (by decide)
                            have tl5 := boundrow5t row5 cu1 du1 el2 fl4 qu0 5 (by decide)
                            have fl5 := boundrow12f row12 cl1 dl1 eu2 tl5 ql0 5 (by decide)
                            have tl6 := boundrow6t row6 cu1 du1 eu2 ql0 gl4 6 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu6 tl6) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                          · have gu3 := boundrow3g row3 cu1 du1 eu2 fu6 ql1 3 (by decide)
                            have fu3 := boundrow10f row10 cl1 dl1 el2 qu1 gu3 3 (by decide)
                            have tu3 := boundrow11t row11 cl1 eu2 fu3 ql1 gl3 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu3 tl3) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have tl4 := boundrow4t row4 cu1 el3 fl3 qu1 gu4 4 (by decide)
                        rcases le_or_gt f 4 with fu4|fl5
                        · have tu6 := boundrow7t row7 du1 eu3 fu4 ql0 gl3 6 (by decide)
                          have tu5 := boundrow11t row11 cl1 eu3 fu4 ql0 gl3 5 (by decide)
                          rcases le_or_gt d 0 with du0|dl1
                          · have gu3 := boundrow3g row3 cu1 du0 eu3 fu4 ql0 3 (by decide)
                            have ql1 := boundrow10q row10 cl1 dl0 el3 fl3 gu3 1 (by decide)
                            have fl4 := boundrow11f row11 cl1 eu3 tl4 ql1 gl3 4 (by decide)
                            have tl5 := boundrow5t row5 cu1 du0 el3 fl4 qu1 5 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du0 dl0) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu5 tl5) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu3 gl3)]; decide)
                          · have gl4 := boundrow10g row10 cl1 dl1 el3 fl3 qu1 4 (by decide)
                            have qu0 := boundrow6q row6 cu1 du1 eu3 tu5 gl4 0 (by decide)
                            have tu4 := boundrow13t row13 cl1 dl1 el3 qu0 gu4 4 (by decide)
                            have fu3 := boundrow0f row0 dl1 el3 tu4 qu0 gu4 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu0 ql0) (Nat.le_antisymm gu4 gl4)]; decide)
                        · have tl6 := boundrow0t row0 dl0 el3 fl5 qu1 gu4 6 (by decide)
                          have gl4 := boundrow10g row10 cl1 dl0 el3 fl5 qu1 4 (by decide)
                          rcases le_or_gt t 6 with tu6|tl7
                          · have fu5 := boundrow0f row0 dl0 el3 tu6 qu1 gu4 5 (by decide)
                            have ql1 := boundrow0q row0 dl0 el3 fl5 tu6 gu4 1 (by decide)
                            have dl1 := boundrow7d row7 eu3 fu5 tl6 ql1 gl4 1 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu3 el3) (Nat.le_antisymm fu5 fl5) (Nat.le_antisymm tu6 tl6) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                          · have fl6 := boundrow11f row11 cl1 eu3 tl7 ql0 gl4 6 (by decide)
                            have tl8 := boundrow5t row5 cu1 du1 el3 fl6 qu1 8 (by decide)
                            exact .inr ⟨(0, 0, 2, 4, 6, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el3), .inr (Nat.le_trans (by decide) fl6), .inr (Nat.le_trans (by decide) tl8), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have tl7 := boundrow2t row2 cu1 du1 fl7 gl3 7 (by decide)
                      have gl4 := boundrow10g row10 cl1 dl0 el2 fl7 qu1 4 (by decide)
                      have tl8 := boundrow5t row5 cu1 du1 el2 fl7 qu1 8 (by decide)
                      rcases le_or_gt e 2 with eu2|el3
                      · rcases le_or_gt t 8 with tu8|tl9
                        · have dl1 := boundrow2d row2 cu1 fl7 tu8 gl4 1 (by decide)
                          have fu7 := boundrow2f row2 cu1 du1 tu8 gl4 7 (by decide)
                          have gu4 := boundrow2g row2 cu1 du1 fl7 tu8 4 (by decide)
                          have ql1 := boundrow10q row10 cl1 dl1 el2 fl7 gu4 1 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu7 fl7) (Nat.le_antisymm tu8 tl8) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                        · have fl8 := boundrow11f row11 cl1 eu2 tl9 ql0 gl4 8 (by decide)
                          have tl10 := boundrow5t row5 cu1 du1 el2 fl8 qu1 10 (by decide)
                          exact .inr ⟨(0, 0, 1, 6, 8, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inr (Nat.le_trans (by decide) fl8), .inr (Nat.le_trans (by decide) tl10), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                      · have tl9 := boundrow5t row5 cu1 du1 el3 fl7 qu1 9 (by decide)
                        exact .inr ⟨(0, 0, 1, 6, 8, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el3), .inr (Nat.le_trans (by decide) fl7), .inr (Nat.le_trans (by decide) tl9), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                  · have gl4 := boundrow10g row10 cl1 dl0 el4 fl3 qu1 4 (by decide)
                    have tl4 := boundrow5t row5 cu1 du1 el4 fl3 qu1 4 (by decide)
                    rcases le_or_gt t 4 with tu4|tl5
                    · have dl1 := boundrow2d row2 cu1 fl3 tu4 gl4 1 (by decide)
                      have fu3 := boundrow2f row2 cu1 du1 tu4 gl4 3 (by decide)
                      have gu4 := boundrow2g row2 cu1 du1 fl3 tu4 4 (by decide)
                      have ql1 := boundrow10q row10 cl1 dl1 el4 fl3 gu4 1 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu4 el4) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu4 tl4) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                    · have fl4 := boundrow11f row11 cl1 eu4 tl5 ql0 gl4 4 (by decide)
                      have tl6 := boundrow5t row5 cu1 du1 el4 fl4 qu1 6 (by decide)
                      exact .inr ⟨(0, 0, 3, 2, 4, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el4), .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl6), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
                · have gl4 := boundrow10g row10 cl1 dl0 el5 fl3 qu1 4 (by decide)
                  have tl5 := boundrow5t row5 cu1 du1 el5 fl3 qu1 5 (by decide)
                  exact .inr ⟨(0, 0, 3, 2, 4, 0, 2),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el5), .inr (Nat.le_trans (by decide) fl3), .inr (Nat.le_trans (by decide) tl5), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
              · have gl4 := boundrow10g row10 cl1 dl2 el2 fl3 qu1 4 (by decide)
                exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
            · have gl4 := boundrow10g row10 cl2 dl0 el2 fl3 qu1 4 (by decide)
              rcases le_or_gt t 2 with tu2|tl3
              · rcases le_or_gt e 2 with eu2|el3
                · rcases le_or_gt t 1 with tu1|tl2
                  · have gl5 := boundrow0g row0 dl0 el2 fl3 tu1 qu1 5 (by decide)
                    have cl3 := boundrow2c row2 du2 fl3 tu1 gl5 3 (by decide)
                    rcases le_or_gt c 3 with cu3|cl4
                    · have dl1 := boundrow2d row2 cu3 fl3 tu1 gl5 1 (by decide)
                      have fu4 := boundrow2f row2 cu3 du2 tu1 gl5 4 (by decide)
                      have gu6 := boundrow2g row2 cu3 du2 fl3 tu1 6 (by decide)
                      have fu3 := boundrow4f row4 cu3 el2 tu1 qu1 gu6 3 (by decide)
                      have ql1 := boundrow4q row4 cu3 el2 fl3 tu1 gu6 1 (by decide)
                      have gu5 := boundrow11g row11 cl3 eu2 fu3 tl1 ql1 5 (by decide)
                      have du1 := boundrow12d row12 cl3 eu2 fu3 tl1 ql1 1 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu3 cl3) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu5 gl5)]; decide)
                    · have gl6 := boundrow10g row10 cl4 dl0 el2 fl3 qu1 6 (by decide)
                      have fl4 := boundrow11f row11 cl4 eu2 tl1 ql0 gl6 4 (by decide)
                      exact .inr ⟨(3, 0, 1, 2, 0, 0, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl4), .inl rfl, .inr (Nat.le_trans (by decide) el2), .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
                  · rcases le_or_gt d 1 with du1|dl2
                    · rcases le_or_gt c 2 with cu2|cl3
                      · have dl1 := boundrow2d row2 cu2 fl3 tu2 gl4 1 (by decide)
                        have fu3 := boundrow2f row2 cu2 du1 tu2 gl4 3 (by decide)
                        have gu4 := boundrow2g row2 cu2 du1 fl3 tu2 4 (by decide)
                        have ql1 := boundrow10q row10 cl2 dl1 el2 fl3 gu4 1 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu2 el2) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu2 tl2) (Nat.le_antisymm qu1 ql1) (Nat.le_antisymm gu4 gl4)]; decide)
                      · have gl5 := boundrow10g row10 cl3 dl0 el2 fl3 qu1 5 (by decide)
                        have fl4 := boundrow11f row11 cl3 eu2 tl2 ql0 gl5 4 (by decide)
                        have cl4 := boundrow5c row5 du1 el2 fl4 tu2 qu1 4 (by decide)
                        have gl6 := boundrow13g row13 cl4 dl0 el2 tl2 qu1 6 (by decide)
                        exact .inr ⟨(2, 0, 1, 2, 1, 0, 3),by decide,⟨.inr (Nat.le_trans (by decide) cl4), .inl rfl, .inr (Nat.le_trans (by decide) el2), .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl6)⟩⟩
                    · have gl5 := boundrow0g row0 dl2 el2 fl3 tu2 qu1 5 (by decide)
                      exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl2), .inl rfl, .inr (Nat.le_trans (by decide) fl3), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
                · have gl5 := boundrow0g row0 dl0 el3 fl3 tu2 qu1 5 (by decide)
                  have cl3 := boundrow5c row5 du2 el3 fl3 tu2 qu1 3 (by decide)
                  exact .inr ⟨(1, 0, 2, 0, 0, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inr (Nat.le_trans (by decide) el3), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
              · exact .inr ⟨(1, 0, 1, 2, 2, 0, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inr (Nat.le_trans (by decide) el2), .inr (Nat.le_trans (by decide) fl3), .inr (Nat.le_trans (by decide) tl3), .inl rfl, .inr (Nat.le_trans (by decide) gl4)⟩⟩
          · have gl5 := boundrow10g row10 cl1 dl3 el2 fl3 qu1 5 (by decide)
            exact .inr ⟨(0, 2, 1, 0, 0, 0, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) gl5)⟩⟩
      · rcases le_or_gt e 1 with eu1|el2
        · rcases le_or_gt c 2 with cu2|cl3
          · rcases le_or_gt t 2 with tu2|tl3
            · have dl1 := boundrow6d row6 cu2 eu1 tu2 ql2 gl3 1 (by decide)
              rcases le_or_gt c 1 with cu1|cl2
              · have dl2 := boundrow2d row2 cu1 fl3 tu2 gl3 2 (by decide)
                have dl3 := boundrow6d row6 cu1 eu1 tu2 ql2 gl3 3 (by decide)
                rcases le_or_gt t 1 with tu1|tl2
                · rcases le_or_gt q 4 with qu4|ql5
                  · rcases le_or_gt q 3 with qu3|ql4
                    · rcases le_or_gt g 6 with gu6|gl7
                      · have du11 := boundrow0d row0 el0 fl3 tu1 qu3 gu6 11 (by decide)
                        have du8 := boundrow8d row8 cl1 el0 fl3 tu1 qu3 gu6 8 (by decide)
                        have du7 := boundrow10d row10 cl1 el0 fl3 qu3 gu6 7 (by decide)
                        have fu4 := boundrow4f row4 cu1 el0 tu1 qu3 gu6 4 (by decide)
                        rcases le_or_gt q 2 with qu2|ql3
                        · have fu3 := boundrow4f row4 cu1 el0 tu1 qu2 gu6 3 (by decide)
                          have gu5 := boundrow11g row11 cl1 eu1 fu3 tl1 ql2 5 (by decide)
                          have du5 := boundrow12d row12 cl1 eu1 fu3 tl1 ql2 5 (by decide)
                          rcases le_or_gt e 0 with eu0|el1
                          · have gu4 := boundrow7g row7 du5 eu0 fu3 tl1 ql2 4 (by decide)
                            have du4 := boundrow8d row8 cl1 el0 fl3 tu1 qu2 gu4 4 (by decide)
                            have gu3 := boundrow3g row3 cu1 du4 eu0 fu3 ql2 3 (by decide)
                            have du3 := boundrow10d row10 cl1 el0 fl3 qu2 gu3 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu3 gl3)]; decide)
                          · have gl4 := boundrow0g row0 dl3 el1 fl3 tu1 qu2 4 (by decide)
                            have dl4 := boundrow1d row1 cu1 eu1 fu3 tl1 ql2 gl4 4 (by decide)
                            have gl5 := boundrow8g row8 cl1 dl4 el1 fl3 tu1 qu2 5 (by decide)
                            have dl5 := boundrow2d row2 cu1 fl3 tu1 gl5 5 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du5 dl5) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu5 gl5)]; decide)
                        · rcases le_or_gt g 4 with gu4|gl5
                          · have du5 := boundrow8d row8 cl1 el0 fl3 tu1 qu3 gu4 5 (by decide)
                            have fu3 := boundrow4f row4 cu1 el0 tu1 qu3 gu4 3 (by decide)
                            have el1 := boundrow11e row11 cl1 fu3 tl1 ql3 gl3 1 (by decide)
                            have gu3 := boundrow11g row11 cl1 eu1 fu3 tl1 ql3 3 (by decide)
                            have du3 := boundrow12d row12 cl1 eu1 fu3 tl1 ql3 3 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du3 dl3) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu3 gl3)]; decide)
                          · have dl4 := boundrow7d row7 eu1 fu4 tl1 ql3 gl5 4 (by decide)
                            have dl5 := boundrow1d row1 cu1 eu1 fu4 tl1 ql3 gl5 5 (by decide)
                            have dl6 := boundrow3d row3 cu1 eu1 fu4 ql3 gl5 6 (by decide)
                            have fl4 := boundrow11f row11 cl1 eu1 tl1 ql3 gl5 4 (by decide)
                            have eu0 := boundrow5e row5 cu1 du7 fl4 tu1 qu3 0 (by decide)
                            have du6 := boundrow12d row12 cl1 eu0 fu4 tl1 ql3 6 (by decide)
                            have gu5 := boundrow6g row6 cu1 du6 eu0 tu1 ql3 5 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du6 dl6) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu5 gl5)]; decide)
                      · have dl7 := boundrow2d row2 cu1 fl3 tu1 gl7 7 (by decide)
                        have fl4 := boundrow11f row11 cl1 eu1 tl1 ql2 gl7 4 (by decide)
                        have dl8 := boundrow6d row6 cu1 eu1 tu1 ql2 gl7 8 (by decide)
                        rcases le_or_gt q 2 with qu2|ql3
                        · rcases le_or_gt d 8 with du8|dl9
                          · have fu4 := boundrow2f row2 cu1 du8 tu1 gl7 4 (by decide)
                            have gu7 := boundrow2g row2 cu1 du8 fl4 tu1 7 (by decide)
                            have eu0 := boundrow10e row10 cl1 dl8 fl4 qu2 gu7 0 (by decide)
                            exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du8 dl8) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu7 gl7)]; decide)
                          · have gl8 := boundrow0g row0 dl9 el0 fl4 tu1 qu2 8 (by decide)
                            exact .inr ⟨(0, 8, 0, 2, 0, 1, 6),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl9), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl8)⟩⟩
                        · exact .inr ⟨(0, 6, 0, 2, 0, 2, 4),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl8), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl7)⟩⟩
                    · have fl4 := boundrow11f row11 cl1 eu1 tl1 ql4 gl3 4 (by decide)
                      have dl4 := boundrow5d row5 cu1 el0 fl4 tu1 qu4 4 (by decide)
                      rcases le_or_gt d 4 with du4|dl5
                      · have fu4 := boundrow2f row2 cu1 du4 tu1 gl3 4 (by decide)
                        have gu3 := boundrow2g row2 cu1 du4 fl4 tu1 3 (by decide)
                        have eu0 := boundrow10e row10 cl1 dl4 fl4 qu4 gu3 0 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu1 cl1) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have gl4 := boundrow0g row0 dl5 el0 fl4 tu1 qu4 4 (by decide)
                        exact .inr ⟨(0, 4, 0, 2, 0, 3, 2),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl5), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql4), .inr (Nat.le_trans (by decide) gl4)⟩⟩
                  · have fl4 := boundrow11f row11 cl1 eu1 tl1 ql5 gl3 4 (by decide)
                    have dl4 := boundrow6d row6 cu1 eu1 tu1 ql5 gl3 4 (by decide)
                    exact .inr ⟨(0, 2, 0, 2, 0, 4, 0),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl4), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql5), .inl rfl⟩⟩
                · have fl4 := boundrow11f row11 cl1 eu1 tl2 ql2 gl3 4 (by decide)
                  exact .inr ⟨(0, 1, 0, 1, 1, 0, 1),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl2), .inl rfl, .inr (Nat.le_trans (by decide) gl3)⟩⟩
              · rcases le_or_gt t 1 with tu1|tl2
                · rcases le_or_gt d 2 with du2|dl3
                  · have fu4 := boundrow2f row2 cu2 du2 tu1 gl3 4 (by decide)
                    have qu4 := boundrow3q row3 cu2 du2 eu1 fu4 gl3 4 (by decide)
                    have gu3 := boundrow6g row6 cu2 du2 eu1 tu1 ql2 3 (by decide)
                    rcases le_or_gt e 0 with eu0|el1
                    · have fl4 := boundrow7f row7 du2 eu0 tl1 ql2 gl3 4 (by decide)
                      have qu3 := boundrow7q row7 du2 eu0 fu4 tl1 gl3 3 (by decide)
                      have dl2 := boundrow2d row2 cu2 fl4 tu1 gl3 2 (by decide)
                      have ql3 := boundrow10q row10 cl2 dl2 el0 fl4 gu3 3 (by decide)
                      exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu3 ql3) (Nat.le_antisymm gu3 gl3)]; decide)
                    · rcases le_or_gt d 1 with du1|dl2
                      · have qu3 := boundrow7q row7 du1 eu1 fu4 tl1 gl3 3 (by decide)
                        have fu3 := boundrow2f row2 cu2 du1 tu1 gl3 3 (by decide)
                        have qu2 := boundrow3q row3 cu2 du1 eu1 fu3 gl3 2 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du1 dl1) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu3 fl3) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu3 gl3)]; decide)
                      · have ql3 := boundrow0q row0 dl2 el1 fl3 tu1 gu3 3 (by decide)
                        have fl4 := boundrow7f row7 du2 eu1 tl1 ql3 gl3 4 (by decide)
                        have ql4 := boundrow8q row8 cl2 dl2 el1 fl4 tu1 gu3 4 (by decide)
                        exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du2 dl2) (Nat.le_antisymm eu1 el1) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu4 ql4) (Nat.le_antisymm gu3 gl3)]; decide)
                  · have fl4 := boundrow12f row12 cl2 dl3 eu1 tl1 ql2 4 (by decide)
                    rcases le_or_gt q 4 with qu4|ql5
                    · have gl4 := boundrow10g row10 cl2 dl3 el0 fl4 qu4 4 (by decide)
                      rcases le_or_gt q 2 with qu2|ql3
                      · have gl5 := boundrow0g row0 dl3 el0 fl4 tu1 qu2 5 (by decide)
                        have dl4 := boundrow2d row2 cu2 fl4 tu1 gl5 4 (by decide)
                        rcases le_or_gt d 4 with du4|dl5
                        · have fu4 := boundrow2f row2 cu2 du4 tu1 gl5 4 (by decide)
                          have gu5 := boundrow2g row2 cu2 du4 fl4 tu1 5 (by decide)
                          have eu0 := boundrow10e row10 cl2 dl4 fl4 qu2 gu5 0 (by decide)
                          exact .inl (by rw [rewriteAll (Nat.le_antisymm cu2 cl2) (Nat.le_antisymm du4 dl4) (Nat.le_antisymm eu0 el0) (Nat.le_antisymm fu4 fl4) (Nat.le_antisymm tu1 tl1) (Nat.le_antisymm qu2 ql2) (Nat.le_antisymm gu5 gl5)]; decide)
                        · have gl6 := boundrow0g row0 dl5 el0 fl4 tu1 qu2 6 (by decide)
                          exact .inr ⟨(1, 4, 0, 2, 0, 1, 4),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl5), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl6)⟩⟩
                      · exact .inr ⟨(1, 2, 0, 2, 0, 2, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql3), .inr (Nat.le_trans (by decide) gl4)⟩⟩
                    · have fl5 := boundrow11f row11 cl2 eu1 tl1 ql5 gl3 5 (by decide)
                      exact .inr ⟨(0, 2, 0, 2, 0, 4, 0),by decide,⟨.inl rfl, .inr (Nat.le_trans (by decide) dl3), .inl rfl, .inr (Nat.le_trans (by decide) fl5), .inl rfl, .inr (Nat.le_trans (by decide) ql5), .inl rfl⟩⟩
                · have fl4 := boundrow11f row11 cl2 eu1 tl2 ql2 gl3 4 (by decide)
                  exact .inr ⟨(1, 0, 0, 2, 1, 1, 1),by decide,⟨.inr (Nat.le_trans (by decide) cl2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl2), .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl3)⟩⟩
            · have fl4 := boundrow11f row11 cl1 eu1 tl3 ql2 gl3 4 (by decide)
              exact .inr ⟨(0, 0, 0, 2, 2, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inr (Nat.le_trans (by decide) tl3), .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩
          · have fl4 := boundrow11f row11 cl3 eu1 tl1 ql2 gl3 4 (by decide)
            exact .inr ⟨(2, 0, 0, 2, 0, 1, 2),by decide,⟨.inr (Nat.le_trans (by decide) cl3), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) fl4), .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inr (Nat.le_trans (by decide) gl3)⟩⟩
        · exact .inr ⟨(0, 0, 1, 0, 0, 1, 0),by decide,⟨.inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) el2), .inl rfl, .inl rfl, .inr (Nat.le_trans (by decide) ql2), .inl rfl⟩⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem addBack : ∀ z ∈ groups,
    let (i,j,l,k,m,u,n) := z
    (i=0 → j=0 → k=0 → u=0 → (1,0,4+l,0,1+m,0,3+n) ∈ seeds) ∧
    (i=0 → j=0 → l=0 → u=0 → (1,0,0,4+k,4+m,0,2+n) ∈ seeds) := by
  simp [groups]
  decide

theorem remains {a b : ℕ} (h : b=0 ∨ b<a) :
    b ≤ a ∧ (a-b=0 → a=0 ∧ b=0) ∧ (0 < a → 0 < a-b) := by omega

set_option maxHeartbeats 1500000 in
theorem smaller {c d e f t q g i j l k m u n : ℕ}
    (h : good c d e f t q g)
    (hz : (i,j,l,k,m,u,n) ∈ groups)
    (fit : fits c d e f t q g (i,j,l,k,m,u,n)) :
    (c,d,e,f,t,q,g) ∈ seeds ∨ shift c d e f t q g (i,j,l,k,m,u,n) := by
  obtain ⟨hc,ht,hs,_,_⟩ := h
  have hfit := fit
  obtain ⟨ci,dj,el,fk,tm,qu,gn⟩ := hfit
  have cc := remains ci
  have dd := remains dj
  have ee := remains el
  have ff := remains fk
  have tt := remains tm
  have qq := remains qu
  have gg := remains gn
  have v : c-i=1 ∨ 0<d-j ∨ 0<q-u := by
    rcases hs with h|h|h
    · exact .inl (by clear * - h ci; omega)
    · exact .inr (.inl (dd.2.2 h))
    · exact .inr (.inr (qq.2.2 h))
  obtain ⟨b1,b2⟩ := addBack _ hz
  by_cases bad : (c-i,d-j,e-l,f-k,t-m,q-u,g-n) = (1,0,4,0,1,0,3)
  · simp only [Prod.mk.injEq] at bad
    obtain ⟨a,b,o,p,r,s,t'⟩ := bad
    obtain ⟨rfl,rfl⟩ := dd.2.1 b
    obtain ⟨rfl,rfl⟩ := ff.2.1 p
    obtain ⟨rfl,rfl⟩ := qq.2.1 s
    obtain rfl : c=1 := by clear * - hs; omega
    rw [show e=4+l by clear * - el o; omega,show t=1+m by clear * - tm r; omega,show g=3+n by clear * - gn t'; omega]
    exact .inl (b1 (by clear * - ci; omega) rfl rfl rfl)
  by_cases bad' : (c-i,d-j,e-l,f-k,t-m,q-u,g-n) = (1,0,0,4,4,0,2)
  · simp only [Prod.mk.injEq] at bad'
    obtain ⟨a,b,o,p,r,s,t'⟩ := bad'
    obtain ⟨rfl,rfl⟩ := dd.2.1 b
    obtain ⟨rfl,rfl⟩ := ee.2.1 o
    obtain ⟨rfl,rfl⟩ := qq.2.1 s
    obtain rfl : c=1 := by clear * - hs; omega
    rw [show f=4+k by clear * - fk p; omega,show t=4+m by clear * - tm r; omega,show g=2+n by clear * - gn t'; omega]
    exact .inl (b2 (by clear * - ci; omega) rfl rfl rfl)
  exact .inr ⟨fit,cc.2.2 hc,tt.2.2 ht,v,bad,bad'⟩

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

/- Adapted from xa1 #400782 (Apache-2.0), with fresh labels retained
   on either side even when its mark is the joined label. -/
namespace ExtendedGlue
open Finset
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
variable {V F U G : Type}
include hO in
theorem odd_push (L : List ((Bool → V) × (Bool → F))) (h : O L)
    (M : List ((Bool → U) × (Bool → G))) (l : V → U) (r : F → G) :
    O (L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M) := by
  classical
  obtain ⟨b,hb,he,ho⟩ := (hO _).mp h
  let R := L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M
  let f : Fin L.length → Fin R.length := fun i => ⟨i.val,by simp [R]; omega⟩
  let j := fun x : Fin L.length × Bool × Bool => (f x.1,x.2)
  have hj : Function.Injective j := by
    rintro ⟨i,a⟩ ⟨k,c⟩ eq
    simp only [j,Prod.mk.injEq] at eq
    exact Prod.ext (Fin.ext (congrArg (@Fin.val R.length) eq.1)) eq.2
  let B := Function.extend j (j ∘ b) id
  have Bj (x) : B (j x) = j (b x) := hj.extend_apply _ _ _
  have Bn (x) (h : x ∉ Set.range j) : B x = x := by
    simp [B,show ¬ ∃ a, j a = x from h]
  apply (hO R).mpr
  refine ⟨B,?_,?_,?_⟩
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj,Bj,hb a]
    rw [Bn x k,Bn x k]
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj]
      have get (i : Fin L.length) : R.get (f i) = (l ∘ (L.get i).1,r ∘ (L.get i).2) := by
        simp only [R,List.get_eq_getElem,f]
        rw [List.getElem_append_left (by simp),List.getElem_map]
      simp only [j,get,Function.comp_apply]
      exact congrArg (Prod.map l r) (he a)
    rw [Bn x k]
  · rintro ⟨s,h₁,h₂,h₃⟩
    refine ho ⟨s ∘ j,fun i => h₁ (f i),fun i => h₂ (f i),?_⟩
    intro a ha
    have H := h₃ (j a) (by rw [Bj]; exact hj.ne ha)
    rwa [Bj] at H

variable [DecidableEq V] [DecidableEq F] [DecidableEq U] [DecidableEq G]

include hw in
theorem wpush (l : V → U) (hl : Function.Injective l) (a : Bool → V) i :
    wt (l ∘ a) (l i) = wt a i := by simp [hw,hl.eq_iff]

include hw in
omit [DecidableEq V] in
theorem wmiss (l : V → U) (i : U) (hi : i ∉ Set.range l) (a : Bool → V) :
    wt (l ∘ a) i = 0 := by
  have h : ∀ z, l z ≠ i := fun z e => hi ⟨z,e⟩
  simp [hw,h]

include hw hW in
theorem sendWeb (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop)
    (old : W L C) (l : V → U) (r : F → G) (hl : Function.Injective l) (hr : Function.Injective r) :
    W (L.map fun p => (l ∘ p.1, r ∘ p.2)) (fun i j => ∃ a b, C a b ∧ i = l a ∧ j = r b) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [List.map_map,Function.comp_def]
    by_cases hi : i ∈ Set.range l
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : j ∈ Set.range r
      · obtain ⟨b,rfl⟩ := hj
        simpa only [hw,hl.eq_iff,hr.eq_iff] using ev a b
      have hz : ∀ a, r a ≠ j := fun a e => hj ⟨a,e⟩
      simp [hw,hz]
    have hz : ∀ a, l a ≠ i := fun a e => hi ⟨a,e⟩
    simp [hw,hz]
  · intro p hp a b
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,_,cv q hq a b,rfl,rfl⟩
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,h,rfl⟩
    obtain rfl := hl h
    exact rv (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,h⟩
    obtain rfl := hr h
    exact rf (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,rfl⟩
    exact gl (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ _ H K

include hW in
theorem unionWeb (L M : List ((Bool → V) × (Bool → F))) (C D : V → F → Prop)
    (a : V) (b : F) (old : W L C) (new : W M D) (hc : C a b) (hd : D a b)
    (meet : ∀ i j u v, C i j → D u v → (i = u → i = a) ∧ (j = v → j = b)) :
    W (L ++ M) (fun i j => C i j ∨ D i j) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  obtain ⟨ee,ce,re,fe,ge⟩ := (hW _ _).mp new
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    rw [List.map_append,List.sum_append]
    exact (ev i j).add (ee i j)
  · intro p hp i j
    exact (List.mem_append.mp hp).imp (fun h => cv _ h i j) (fun h => ce _ h i j)
  · intro z hz i j k
    specialize rv z (fun p h => hz p (List.mem_append_left _ h))
    specialize re z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rv _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).1 rfl
      exact (rv _ _ _ h hc).trans (re _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).1 rfl
      exact (re _ _ _ h hd).trans (rv _ _ _ hc l)
    exact re _ _ _ h l
  · intro z hz j i k
    specialize rf z (fun p h => hz p (List.mem_append_left _ h))
    specialize fe z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rf _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).2 rfl
      exact (rf _ _ _ h hc).trans (fe _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).2 rfl
      exact (fe _ _ _ h hd).trans (rf _ _ _ hc l)
    exact fe _ _ _ h l
  · intro z hz i j k l
    specialize gl z (fun p h => hz p (List.mem_append_left _ h))
    specialize ge z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (p|p)
    · exact gl _ _ _ _ h p
    · exact (gl _ _ _ _ h hc).trans (ge _ _ _ _ hd p)
    · exact (ge _ _ _ _ h hd).trans (gl _ _ _ _ hc p)
    exact ge _ _ _ _ h p


omit [DecidableEq V] [DecidableEq U] in
theorem sumBag [Fintype V] [Fintype U] (d : V ⊕ U → ℕ) :
    univ.val.map d = univ.val.map (d ∘ Sum.inl) + univ.val.map (d ∘ Sum.inr) := by
  rw [← univ_disjSum_univ]
  change Multiset.map d (univ.val.map Sum.inl + univ.val.map Sum.inr) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]

theorem leftBag [Fintype V] (d e : V → ℕ) (i : V) (I : Multiset ℕ)
    (hh : univ.val.map d = d i ::ₘ I) (he : ∀ a, a ≠ i → e a = d a) :
    univ.val.map e = e i ::ₘ I := by
  have h : (univ : Finset V).val = i ::ₘ (univ.erase i).val := by
    rw [← Finset.cons_val (notMem_erase i univ)]
    congr 1
    ext a
    simp
  rw [h, Multiset.map_cons] at hh ⊢
  rw [← (Multiset.cons_inj_right _).mp hh]
  congr 1
  exact Multiset.map_congr rfl fun a ha => he a (mem_erase.mp ha).1

omit [DecidableEq V] [DecidableEq U] in
theorem put_inj (i : V) :
    Function.Injective (fun a : Option U => a.elim (Sum.inl i) (@Sum.inr V U)) := by
  rintro (_|a) (_|b) <;> simp

omit [DecidableEq V] [DecidableEq U] in
theorem put_meet (i a : V) (v : Option U)
    (h : Sum.inl a = v.elim (Sum.inl i) (@Sum.inr V U)) : a = i := by
  cases v <;> simp_all

include hw in
theorem sum_load {R S : Type} (L : List R) (M : List S) (i : V)
    (l : R → Bool → V) (r : S → Bool → Option U) (d : V ⊕ U → ℕ)
    (hd : ∀ j, d j =
      (L.map fun p => wt (fun c => Sum.inl (l p c)) j).sum +
      (M.map fun p => wt (fun c => (r p c).elim (Sum.inl i) Sum.inr) j).sum) :
    (∀ a, d (.inl a) = (L.map fun p => wt (l p) a).sum +
      if i = a then (M.map fun p => wt (r p) none).sum else 0) ∧
    (∀ b, d (.inr b) = (M.map fun p => wt (r p) (some b)).sum) := by
  have f (a : V) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inl a ↔ u = none ∧ i = a := by
    cases u <;> simp
  have h (b : U) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inr b ↔ u = some b := by
    cases u <;> simp
  constructor
  · intro a
    by_cases e : i = a
    · subst a; simp [hd,hw,f]
    simp [hd,hw,f,e]
  · intro b
    simp [hd,hw,h]

omit [DecidableEq U] in
theorem combineDeg [Fintype V] [Fintype U] (d : V → ℕ) (i : V)
    (e : Option U → ℕ) (i' : Option U) (f : V ⊕ U → ℕ)
    (x : ℕ) (I A : Multiset ℕ) (dx : d i = x) (h : univ.val.map d = x ::ₘ I)
    (ha : univ.val.map (e ∘ some) = A)
    (hf : (∀ a, f (.inl a) = d a + if i = a then e none else 0) ∧
      (∀ b, f (.inr b) = e (some b))) :
    univ.val.map f = (x + e none) ::ₘ (I+A) ∧
    f (i'.elim (Sum.inl i) Sum.inr) = if i'.isSome then e i' else x + e none := by
  subst x
  rw [sumBag, leftBag d _ i I h (by intro a hn; simp [hf.1,Ne.symm hn])]
  have eq : f ∘ Sum.inr = e ∘ some := funext hf.2
  rw [eq,ha,Multiset.cons_add]
  cases i' <;> simp [hf.1,hf.2]


include hw hW hO hP hT in
theorem glue {a b x y u w : ℕ} {A B I J : Multiset ℕ} (t : T a b x y A B) (p : P u w I J) :
    P (if x=0 then u+a else x) (if y=0 then w+b else y)
      (if x=0 then A + I else A + ((u+a) ::ₘ I)) (if y=0 then B + J else B + ((w+b) ::ₘ J)) := by
  obtain ⟨n,m,M,D,i',j',ha,hb,hA,hB,hx,hy,hd,hd',hm⟩ := (hT _ _ _ _ _ _).mp t
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,i,j,hi,hj,hu,hw',hc,hl,ho⟩ := (hP _ _ _ _).mp p
  change (M.map fun z => wt z.1 none).sum = a at ha
  change (M.map fun z => wt z.2 none).sum = b at hb
  let l : Option (Fin n) → X ⊕ Fin n := fun v => v.elim (Sum.inl i) Sum.inr
  let r : Option (Fin m) → Y ⊕ Fin m := fun v => v.elim (Sum.inl j) Sum.inr
  let L' := L.map (fun p => ((@Sum.inl X (Fin n)) ∘ p.1,(@Sum.inl Y (Fin m)) ∘ p.2))
  let M' := M.map (fun p => (l ∘ p.1,r ∘ p.2))
  let C' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, C v w ∧ a = Sum.inl v ∧ b = Sum.inl w
  let D' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, D v w ∧ a = l v ∧ b = r w
  have hl' : W L' C' := sendWeb @wt @hw @W @hW L C hl _ _ Sum.inl_injective Sum.inl_injective
  have hm' : W M' D' := sendWeb @wt @hw @W @hW M D hm _ _ (put_inj i) (put_inj j)
  have hg := unionWeb @wt @W @hW L' M' C' D' (.inl i) (.inl j) hl' hm'
    ⟨i,j,hc,rfl,rfl⟩ ⟨none,none,hd,rfl,rfl⟩ (by
      rintro _ _ _ _ ⟨c,d,_,rfl,rfl⟩ ⟨e,f,_,rfl,rfl⟩
      exact ⟨fun h => congrArg Sum.inl (put_meet _ _ _ h),fun h => congrArg Sum.inl (put_meet _ _ _ h)⟩)
  let d := fun v => ((L' ++ M').map fun z => wt z.1 v).sum
  let f := fun v => ((L' ++ M').map fun z => wt z.2 v).sum
  have dx := sum_load @wt @hw L M i Prod.fst Prod.fst d (U := Fin n) (by
    intro k; simp only [d,L',M',l,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  have dy := sum_load @wt @hw L M j Prod.snd Prod.snd f (U := Fin m) (by
    intro k; simp only [f,L',M',r,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  obtain ⟨h₁,h₂⟩ := combineDeg _ i (fun v => (M.map fun z => wt z.1 v).sum) i' d u I _ hu hi hA dx
  obtain ⟨h₃,h₄⟩ := combineDeg _ j (fun v => (M.map fun z => wt z.2 v).sum) j' f w J _ hw' hj hB dy
  apply (hP _ _ _ _).mpr
  refine ⟨X ⊕ Fin n,Y ⊕ Fin m,inferInstance,inferInstance,inferInstance,inferInstance,L' ++ M',
    fun a b => C' a b ∨ D' a b,l i',r j',?_,?_,?_,?_,.inr ⟨i',j',hd',rfl,rfl⟩,hg,
    odd_push O hO L ho M' Sum.inl Sum.inl⟩
  · change univ.val.map d = _
    rw [h₁,ha]
    by_cases h : x = 0
    · simp [h,add_comm]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change univ.val.map f = _
    rw [h₃,hb]
    by_cases h : y = 0
    · simp [h,add_comm]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change d (l i') = _
    unfold l
    rw [h₂]
    split at hx
    · rename_i e
      rw [if_pos e,if_neg hx.2]
      exact hx.1
    · rename_i e
      rw [if_neg e,if_pos hx]
      exact congrArg (u + ·) ha
  · change f (r j') = _
    unfold r
    rw [h₄]
    split at hy
    · rename_i e
      rw [if_pos e,if_neg hy.2]
      exact hy.1
    · rename_i e
      rw [if_neg e,if_pos hy]
      exact congrArg (w + ·) hb

-- Certificate replay adapted from R4.H2.R1, extended to allow additional fresh labels on a joining side.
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

include hw hW hT in
theorem cert (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (L : List ((Bool → (Option (Fin n))) × (Bool → (Option (Fin m))))) (i : (Option (Fin n))) (j : (Option (Fin m)))
    (C S R : List ((Option (Fin n)) × (Option (Fin m))))
    (check :
    let d := fun u => (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0)) * ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum % 2 = 0) ∧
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
        (true,[])).1 = true) : T a b x y A B := by
  dsimp only at check
  obtain ⟨ha,hb,hd,ht,hx,hy,hc,hij,he,hcov,htree,h₁,h₂,h₃⟩ := check
  apply (hT _ _ _ _ _ _).mpr
  refine ⟨n,m,L,fun u v => (u,v) ∈ C,i,j,?_,?_,?_,?_,?_,?_,hc,hij,?_⟩
  · simpa only [hw] using ha
  · simpa only [hw] using hb
  · simpa only [hw] using hd
  · simpa only [hw] using ht
  · simpa only [hw] using hx
  · simpa only [hw] using hy
  apply (hW _ _).mpr
  refine ⟨fun u v => Nat.even_iff.mpr (by simpa only [hw] using he u v),hcov,?_,?_,?_⟩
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

-- Cell codes are two decimal digits and rectangle codes are four (both vertices first).
-- Out-of-range indices denote the common labels. Fresh marked indices are zero. A joining mark uses none.
include hw hW hT in
theorem readTile (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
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
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    let d := fun u => (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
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
        (true,[])).1 = true) : T a b x y A B := by
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    exact cert @wt @hw @W @hW T hT a b x y A B n m L i j C S R check

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem leafX : T 1 2 0 0 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 0
    [1000] [10, 0]
    [10, 0] [10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem leafY : T 2 1 0 0 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 0 1
    [10] [1, 0]
    [1, 0] [1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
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
theorem cycAA : T 2 3 0 0 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycAB : T 2 3 0 3 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycBA : T 2 3 2 0 (2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycBB : T 2 3 2 3 (2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
end
end ExtendedGlue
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
theorem base423 : P 2 3 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 3
    [413, 1022, 2120, 3210, 3300, 1310, 1021, 2413, 2032] [43, 41, 31, 30, 23, 22, 21, 20, 12, 10, 11, 3, 2, 1]
    [43, 41, 31, 30, 23, 22, 21, 20, 12, 11, 10, 3, 2, 1] [43, 23, 3, 22, 12, 2, 41, 21, 31, 11, 1, 30, 20, 10] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base425 : P 2 5 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 3
    [430, 1022, 2121, 3231, 3311, 1331, 1023, 2430, 2002] [43, 40, 33, 31, 23, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [43, 40, 33, 31, 23, 21, 22, 20, 13, 12, 11, 3, 2, 0] [43, 23, 33, 13, 3, 22, 12, 2, 31, 21, 11, 40, 20, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base443 : P 4 3 (2 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 3
    [4013, 1422, 2120, 3210, 3300, 1310, 1421, 2013, 2432] [43, 42, 41, 31, 30, 23, 22, 12, 11, 10, 20, 21, 3, 1]
    [43, 42, 41, 31, 30, 23, 22, 21, 20, 12, 11, 10, 3, 1] [43, 23, 3, 42, 22, 12, 41, 11, 31, 21, 1, 30, 20, 10] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base445 : P 4 5 (2 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 3
    [4030, 1422, 2121, 3231, 3311, 1331, 1423, 2030, 2402] [43, 42, 40, 33, 31, 23, 21, 13, 12, 11, 22, 20, 3, 0]
    [43, 42, 40, 33, 31, 23, 21, 22, 20, 13, 12, 11, 3, 0] [43, 13, 33, 23, 3, 42, 22, 12, 31, 21, 11, 40, 20, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base523 : P 2 3 (5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 5
    [445, 1014, 2113, 3233, 3300, 3330, 1223, 2041, 2024, 4145, 152] [45, 44, 30, 33, 24, 23, 22, 21, 15, 14, 13, 12, 11, 5, 2, 4, 1]
    [45, 44, 33, 30, 24, 22, 23, 21, 15, 14, 12, 13, 11, 5, 2, 4, 1] [45, 15, 5, 44, 24, 14, 4, 33, 23, 13, 22, 12, 2, 21, 11, 1, 30] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base525 : P 2 5 (5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 5
    [452, 1015, 2114, 3244, 3300, 3340, 1234, 2051, 2035, 4152, 123] [45, 42, 30, 34, 25, 24, 23, 21, 15, 14, 13, 12, 11, 3, 2, 5, 1]
    [45, 42, 34, 30, 25, 23, 24, 21, 15, 12, 13, 14, 11, 3, 2, 5, 1] [45, 25, 15, 5, 34, 24, 14, 23, 13, 3, 42, 12, 2, 21, 11, 1, 30] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base553 : P 5 3 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 5
    [4045, 1414, 2113, 3233, 3300, 3330, 1223, 2441, 2424, 145, 4152] [45, 44, 42, 41, 30, 33, 24, 23, 22, 21, 15, 12, 13, 11, 14, 5, 4]
    [45, 42, 44, 41, 33, 30, 24, 22, 23, 21, 15, 14, 12, 13, 11, 5, 4] [45, 15, 5, 24, 44, 14, 4, 33, 23, 13, 42, 22, 12, 41, 21, 11, 30] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2800000 in
theorem base555 : P 5 5 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) := by
  refine readFull _ _ _ _ 4 5
    [4052, 1415, 2114, 3244, 3300, 3340, 1234, 2451, 2435, 152, 4123] [45, 43, 42, 41, 30, 34, 25, 24, 23, 21, 15, 11, 14, 13, 12, 5, 2]
    [43, 42, 45, 41, 34, 30, 25, 23, 24, 21, 15, 12, 13, 14, 11, 5, 2] [25, 45, 15, 5, 34, 24, 14, 43, 23, 13, 42, 12, 2, 41, 21, 11, 30] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact exSingle _ ⟨4,by decide +kernel⟩ (by decide +kernel)

/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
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
  have h := ExtendedGlue.withLeaf @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) (k:=2) (I:=K) (J:=L) (x:=c) (y:=f) ih (by omega) hK hL
    (by omega) (by omega) enough
  have H := ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) tile h
  rwa [cx,fy,cI,fJ] at H

theorem provide (p : ℕ) (K : Multiset ℕ) (amount : a+l ≤ p)
    (mark : (if s = 0 then p else s) = x)
    (tail : (if s = 0 then A + K else A + (p ::ₘ K)) = I)
    (outside : l = 1 → ∃ z ∈ K, 3 ≤ z) : Room x I a s A l :=
  ⟨p-a,K,by omega,outside,by rwa [show p-a+a=p by omega],by rwa [show p-a+a=p by omega]⟩
variable {M N : ℕ}


theorem pair23 (hm : 4 ≤ M) (hn : 5 ≤ N)
    (d : Ready 2 3 (2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 2 3 (2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (ExtendedGlue.cycBB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pair2y (hm : 4 ≤ M) (hy : 5 ≤ y)
    (d : Ready 2 y (2 ::ₘ M ::ₘ I) (3 ::ₘ J)) :
    P 2 y (2 ::ₘ M ::ₘ I) (3 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (ExtendedGlue.cycBA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide y (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pairx3 (hx : 4 ≤ x) (hn : 5 ≤ N)
    (d : Ready x 3 (2 ::ₘ 2 ::ₘ I) (N ::ₘ J)) :
    P x 3 (2 ::ₘ 2 ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (ExtendedGlue.cycAB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x (I) (by omega) (by simp)
        (by simp) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pairxy (hx : 4 ≤ x) (hy : 5 ≤ y)
    (d : Ready x y (2 ::ₘ 2 ::ₘ I) (3 ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ I) (3 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (ExtendedGlue.cycAA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x (I) (by omega) (by simp)
        (by simp) (by intro h; omega)
  · exact provide y (J) (by omega) (by simp)
        (by simp) (by intro h; omega)


theorem easy (d : Ready x y I J)
    (tw : 2 ≤ (x ::ₘ I).count 2)
    (hi : ∃ z ∈ x ::ₘ I, 4 ≤ z)
    (x2 : x=2 ∨ 4 ≤ x) (y3 : y=3 ∨ 5 ≤ y)
    (ht : 3 ∈ y ::ₘ J) (hf : 5 ∈ y ::ₘ J) : P x y I J := by
  rcases x2 with rfl | hx
  · obtain ⟨M,hM,hm⟩ := hi
    rw [Multiset.count_cons_self] at tw
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (show 0 < I.count 2 by omega))
    simp only [Multiset.mem_cons] at hM
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem (hM.resolve_left (by omega) |>.resolve_left (by omega))
    rcases y3 with rfl | hy
    · obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hf).resolve_left (by decide))
      exact pair23 hm (by decide) d
    · obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp ht).resolve_left (by omega))
      exact pair2y hm hy d
  · rw [Multiset.count_cons,if_neg (show 2 ≠ x by omega),Nat.add_zero] at tw
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (show 0 < I.count 2 by omega))
    rw [Multiset.count_cons_self] at tw
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (show 0 < K.count 2 by omega))
    rcases y3 with rfl | hy
    · obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hf).resolve_left (by decide))
      exact pairx3 hx (by decide) d
    · obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp ht).resolve_left (by omega))
      exact pairxy hx hy d
end G
namespace G
variable {x y : ℕ} {I J : Multiset ℕ}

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

theorem finish0 (u : x ::ₘ I = left 1 0 4 0 1 0 3) (v : y ::ₘ J = right 1 0 4 0 1 0 3) : P x y I J := by
  have X := Multiset.mem_cons_self x I
  rw [u] at X
  have Y := Multiset.mem_cons_self y J
  rw [v] at Y
  simp only [left,right,Multiset.mem_add,Multiset.mem_replicate] at X Y
  rcases show x=2 ∨ x=4 from by omega with rfl|rfl <;>
    rcases show y=3 ∨ y=5 from by omega with rfl|rfl
  · exact reroute base423 u v (by decide) (by decide)
  · exact reroute base425 u v (by decide) (by decide)
  · exact reroute base443 u v (by decide) (by decide)
  · exact reroute base445 u v (by decide) (by decide)

theorem finish1 (u : x ::ₘ I = left 1 0 0 4 4 0 2) (v : y ::ₘ J = right 1 0 0 4 4 0 2) : P x y I J := by
  have X := Multiset.mem_cons_self x I
  rw [u] at X
  have Y := Multiset.mem_cons_self y J
  rw [v] at Y
  simp only [left,right,Multiset.mem_add,Multiset.mem_replicate] at X Y
  rcases show x=2 ∨ x=5 from by omega with rfl|rfl <;>
    rcases show y=3 ∨ y=5 from by omega with rfl|rfl
  · exact reroute base523 u v (by decide) (by decide)
  · exact reroute base525 u v (by decide) (by decide)
  · exact reroute base553 u v (by decide) (by decide)
  · exact reroute base555 u v (by decide) (by decide)

set_option maxHeartbeats 1200000 in
theorem bounded (d0 : Ready x y I J)
    (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hc : 2 ∈ x ::ₘ I) (ht : 3 ∈ y ::ₘ J)
    (u : ∀ z ∈ x ::ₘ I, z ≤ 5) (v : ∀ z ∈ y ::ₘ J, z ≤ 5)
    (rich : ∀ c d e f t q g, good c d e f t q g →
      d+2*e+3*f=2*(t+q+g) → t+2*q+3*g=2*(c+d+e+f) →
        (x ::ₘ I) = left c d e f t q g → (y ::ₘ J) = right c d e f t q g → P x y I J) :
    P x y I J := by
  have lx : ∀ z ∈ x ::ₘ I, 2 ≤ z := by
    intro z h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hx
    exact d0.hi _ h
  have ly : ∀ z ∈ y ::ₘ J, 3 ≤ z := by
    intro z h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hy
    exact d0.hj _ h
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
  have b : 0 < t := et ▸ Multiset.count_pos.mpr ht
  have sx := d0.sx
  have sy := d0.sy
  have cx := congrArg Multiset.card X
  have cy := congrArg Multiset.card Y
  have ux := congrArg Multiset.sum X
  have uy := congrArg Multiset.sum Y
  simp [left,right] at cx cy ux uy
  have r : d+2*e+3*f=2*(t+q+g) := by omega
  have s : t+2*q+3*g=2*(c+d+e+f) := by omega
  by_cases z : (c,d,e,f,t,q,g) = (1,0,4,0,1,0,3)
  · simp only [Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact finish0 X Y
  by_cases w : (c,d,e,f,t,q,g) = (1,0,0,4,4,0,2)
  · simp only [Prod.mk.injEq] at w
    rcases w with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact finish1 X Y
  by_cases k : c=1 ∨ 0<d ∨ 0<q
  · exact rich c d e f t q g ⟨a,b,k,z,w⟩ r s X Y
  clear z w
  have hg : 0 < g := by clear * - r s k a b; omega
  have hef : 0 < e ∨ 0 < f := by clear * - r s k a b; omega
  have xx := Multiset.mem_cons_self x I
  have yy := Multiset.mem_cons_self y J
  rw [X] at xx
  rw [Y] at yy
  simp only [left,right,Multiset.mem_add,Multiset.mem_replicate] at xx yy
  apply easy d0 (by omega) _ (by omega) (by omega) ht
  · rw [Y]
    simp only [right,Multiset.mem_add,Multiset.mem_replicate]
    exact .inr ⟨hg.ne',trivial⟩
  · rw [X]
    by_cases he : 0 < e
    · exact ⟨4, by simp only [left,Multiset.mem_add,Multiset.mem_replicate]; exact .inl (.inr ⟨he.ne',trivial⟩),le_rfl⟩
    exact ⟨5, by simp only [left,Multiset.mem_add,Multiset.mem_replicate]; exact .inr ⟨(hef.resolve_left he).ne',trivial⟩, by decide⟩

theorem box (d0 : Ready x y I J)
    (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hc : 2 ∈ x ::ₘ I) (ht : 3 ∈ y ::ₘ J)
    (u : ∀ z ∈ x ::ₘ I, z ≤ 5) (v : ∀ z ∈ y ::ₘ J, z ≤ 5) :
    P x y I J := by
  apply bounded d0 hx hy hc ht u v
  intro c d e f t q g good r s X Y
  have h : Full (x ::ₘ I) (y ::ₘ J) := by
    rw [X,Y]
    exact solve (c+d+e+f) c d e f t q g le_rfl good r s
  obtain ⟨Q,k,m⟩ := h _ (Multiset.mem_cons_self _ _) _ (Multiset.mem_cons_self _ _)
  exact k.close m

end G

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H1

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H1.G in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro x y I J ih hx hy hi hj sx sy cx cy mx my
  refine box ⟨?_,hi,hj,sx,sy⟩ hx hy cx cy mx my
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))
