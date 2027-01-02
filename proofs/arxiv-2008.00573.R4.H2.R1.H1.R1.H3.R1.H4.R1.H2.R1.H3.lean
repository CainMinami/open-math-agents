import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
# Mixed quadrangles and pentagons with a vertex of degree three

The initial sphere tests use only lower bounds for the available
multiplicities. The residual degree sums give a bound of five on the
total excess of vertex degrees over four among degrees above four.
Keep at most one vertex of degree four or at most three quadrangles
by taking out pairs of fours. There are then 55 degree inventories.
Their requested contacts follow by rectangle lists with an oddness
witness or by square strips admitting reinsertion of the removed pairs.

Uses gp4's compact link certificate method for #404807, gp10's strip
reader and composition, the ancestor gluing by gp4 and gp11, and
xa1's formulation (#400782), following the flag method of r3 (#397520)
and Cameron and Lyons.
-/
namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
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

def field (N k : ℕ) : ℕ := N / 32^k % 32
abbrev Axis := ℕ → Bool → ℕ
def here (X : Axis) (i : ℕ) : ℕ := X (i/4) (i/2%2 == 1)
def other (X : Axis) (i : ℕ) : ℕ := X (i/4) (!(i/2%2 == 1))
def src (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (i%2 == 1)
def dst (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (!(i%2 == 1))
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, c => c%256 :: bytes n (c/256)
def cuts : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | d::D, c => bytes d c :: cuts D (c/256^d)
def path (X Y : Axis) (r finish : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == finish
  | a, i::I => here X i == r && src Y i == a && path X Y r finish (dst Y i) I
def ringOK (X Y : Axis) (r : ℕ) (I : List ℕ) : Bool :=
  path X Y r (src Y (I.headD 0)) (src Y (I.headD 0)) I
def value (s : List ℕ) : ℕ := (s.map (fun a => 128^a)).sum
def darts (e : ℕ) : List ℕ := (List.range e).flatMap fun i => [2*i,2*i+1]
def turn (X Y : Axis) (e : ℕ) (S : List (List ℕ)) : Bool :=
  let l := S.flatten.map (·/2)
  l.length < 128 && (2*e < 128) && value l == value (darts e) &&
  S.zipIdx.all (fun p => ringOK X Y p.2 p.1)
def front (X Y : Axis) (ranks : ℕ) (S : List (List ℕ)) : Bool :=
  S.zipIdx.all fun p =>
    ((0 < p.2) || p.1.any (fun i => src Y i == p.2)) &&
    (p.2 == 0 || p.1.any (fun i => field ranks (other X i) < field ranks p.2))
def axis (N b : ℕ) : Axis := fun k u => field N (4*k+b+if u then 1 else 0)
def check (D F : List ℕ) (N r a b : ℕ) : Bool :=
  let e := D.length+F.length
  let S := cuts D a
  let X := axis N 0
  let Y := axis N 2
  turn X Y e S && front X Y r S && turn Y X e (cuts F b)

theorem splitZero (l : List ℕ) : ∃ k, ∃ r : List ℕ, l.Perm (List.replicate k 0 ++ r.map Nat.succ) := by
  induction l with
  | nil => exact ⟨0,[],List.Perm.refl _⟩
  | cons a l ih =>
    obtain ⟨k,r,h⟩ := ih
    cases a with
    | zero => exact ⟨k+1,r,by rw [List.replicate_succ,List.cons_append]; exact h.cons _⟩
    | succ a =>
      refine ⟨k,a::r,?_⟩
      rw [List.map_cons]
      exact (h.cons _).trans (List.perm_middle.symm)

theorem value_split (l : List ℕ) (k : ℕ) (r : List ℕ)
    (h : l.Perm (List.replicate k 0 ++ r.map Nat.succ)) :
    value l = k + 128 * value r := by
  have hu : value (r.map Nat.succ) = 128 * value r := by
    clear h
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih, pow_succ]
      ring
  unfold value at hu ⊢
  rw [(h.map _).sum_eq,List.map_append,List.sum_append,hu]
  simp

theorem value_perm_aux (v : ℕ) (l s : List ℕ) (hl : l.length < 128) (hs : s.length < 128)
    (h1 : value l = v) (h2 : value s = v) : l.Perm s := by
  induction v using Nat.strong_induction_on generalizing l s with
  | h v ih =>
    by_cases hv : v = 0
    · have hn (a : List ℕ) (he : value a = v) : a = [] := by
        cases a with
        | nil => rfl
        | cons b a =>
          simp only [value,List.map_cons,List.sum_cons,hv] at he
          have hp : 0 < 128^b := by positivity
          omega
      rw [hn l h1,hn s h2]
    obtain ⟨k,a,ha⟩ := splitZero l
    obtain ⟨j,b,hb⟩ := splitZero s
    have ea := value_split l k a ha
    have eb := value_split s j b hb
    have la := ha.length_eq
    have lb := hb.length_eq
    simp only [List.length_append,List.length_replicate,List.length_map] at la lb
    have eq : k=j := by omega
    subst j
    have p := ih (value a) (by omega) a b (by omega) (by omega) rfl (by omega)
    exact ha.trans ((List.Perm.append_left _ (p.map _)).trans hb.symm)

theorem turn_elim {X Y : Axis} {e : ℕ} {S : List (List ℕ)} (h : turn X Y e S) :
    (S.flatten.map (·/2)).Perm (darts e) ∧
      ∀ I r, (I,r) ∈ S.zipIdx → ringOK X Y r I := by
  simp only [turn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  refine ⟨value_perm_aux _ _ _ h.1.1.1 ?_ h.1.2 rfl,fun I r hp => h.2 (I,r) hp⟩
  simpa [darts,List.length_flatMap,mul_comm] using h.1.1.2

theorem bytes_len (d c : ℕ) : (bytes d c).length = d := by
  induction d generalizing c <;> simp [bytes, *]

theorem cut_lengths (D : List ℕ) (a : ℕ) : (cuts D a).map List.length = D := by
  induction D generalizing a <;> simp [cuts,bytes_len, *]

theorem path_here {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) :
    ∀ t ∈ I, here X t = r := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1,ih h.2⟩

theorem path_sum {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (f : ℕ → ℕ) :
    (I.map (f ∘ src Y)).sum + f b = (I.map (f ∘ dst Y)).sum + f a := by
  induction I generalizing a with
  | nil => simp [path] at h; simp [h]
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    have he := ih h.2
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,h.1.2]
    omega

theorem path_color {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (z : ℕ → Bool)
    (hz : ∀ t ∈ I, z (src Y t) = z (dst Y t)) :
    ∀ t ∈ I, z (src Y t) = z a ∧ z (dst Y t) = z a := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.forall_mem_cons] at hz ⊢
    have eq := hz.1.symm.trans (congrArg z h.1.2)
    exact ⟨⟨congrArg z h.1.2,eq⟩,by rw [← eq]; exact ih h.2 hz.2⟩

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
def useEnd (X : Axis) (d : ℕ) := X (d/2) (d%2 == 1)
theorem end_here (X : Axis) (i : ℕ) : here X i = useEnd X (i/2) := by
  unfold here useEnd
  rw [Nat.div_div_eq_div_mul]
theorem use0 (X : Axis) (i : ℕ) : useEnd X (2*i) = X i false := by
  unfold useEnd
  rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]
  rfl
theorem use1 (X : Axis) (i : ℕ) : useEnd X (2*i+1) = X i true := by
  unfold useEnd
  rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  rfl

theorem inTurn (h : turn X Y e S) (i) (hi : i ∈ S.flatten) : i/4 < e := by
  have hh := (turn_elim h).1.mem_iff.mp (List.mem_map_of_mem (f:=fun x => x/2) hi)
  simp only [darts,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hh
  obtain ⟨k,hk,hk'⟩ := hh
  omega

theorem atIndex (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    ∃ i ∈ S.flatten, i/4 = k ∧ here X i = X k b := by
  have hd : 2*k + (if b then 1 else 0) ∈ darts e := by
    apply List.mem_flatMap.mpr
    exact ⟨k,List.mem_range.mpr hk,by cases b <;> simp⟩
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ((turn_elim h).1.mem_iff.mpr hd)
  refine ⟨i,hi,?_,?_⟩
  · cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  rw [end_here,he]
  cases b <;> simp [use0,use1]

theorem segment (h : turn X Y e S) (i) (hi : i ∈ S.flatten) :
    ∃ I, (I,here X i) ∈ S.zipIdx ∧ i ∈ I := by
  obtain ⟨I,hI,hi⟩ := List.mem_flatten.mp hi
  rw [← List.zipIdx_map_fst 0 S] at hI
  obtain ⟨⟨J,k⟩,hj,rfl⟩ := List.mem_map.mp hI
  have he := path_here ((turn_elim h).2 J k hj) i hi
  exact ⟨J,he.symm ▸ hj,hi⟩

theorem bounded (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    X k b < S.length := by
  obtain ⟨i,hi,_,he⟩ := atIndex h k hk b
  obtain ⟨I,hI,_⟩ := segment h i hi
  simpa [he] using (List.mem_zipIdx hI).2.1

theorem sums (h : turn X Y e S) (f : ℕ → ℕ → ℕ) :
    ((List.range e).map (fun k => f k (X k false) + f k (X k true))).sum =
    (S.flatten.map (fun i => f (i/4) (here X i))).sum := by
  let g := fun i => f (i/2) (useEnd X i)
  have hp := ((turn_elim h).1.map g).sum_eq
  rw [List.map_map] at hp
  have he : (fun i => f (i/4) (here X i)) = (g ∘ (fun i => i/2)) := by
    funext i
    simp only [Function.comp_apply,g,Nat.div_div_eq_div_mul,end_here]
  rw [he,hp]
  unfold darts
  generalize List.range e = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_nil,List.sum_nil,add_zero,ih]
    simp [g,use0,use1,show 2*a/2 = a by omega,show (2*a+1)/2 = a by omega]
end

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
theorem even_aux (k : ℕ) (hr : ∀ I r, (I,r) ∈ S.zipIdx k → ringOK X Y r I)
    (f g : ℕ → ℕ) :
    Even (S.flatten.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))).sum := by
  induction S generalizing k with
  | nil => exact ⟨0,rfl⟩
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    have hw := path_sum hc g
    have eq : (I.map (g ∘ src Y)).sum = (I.map (g ∘ dst Y)).sum := by omega
    rw [List.flatten_cons,List.map_append,List.sum_append]
    refine Even.add ?_ (ih (k+1) (fun J r h => hr J r (.inr h)))
    have em : (I.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))) =
        I.map fun i => f k * ((g ∘ src Y) i + (g ∘ dst Y) i) := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [em,List.sum_map_mul_left,List.sum_map_add,eq,mul_add]
    exact ⟨_,rfl⟩

theorem even_edges (h : turn X Y e S) (f g : ℕ → ℕ) :
    Even ((List.range e).map fun k =>
      (f (X k false) + f (X k true)) * (g (Y k false) + g (Y k true))).sum := by
  have hs := sums h (fun k i => f i * (g (Y k false) + g (Y k true)))
  simp only [← add_mul] at hs
  rw [hs]
  have he : (fun i => g (Y (i/4) false) + g (Y (i/4) true)) =
      fun i => g (src Y i) + g (dst Y i) := by
    funext i
    unfold src dst
    cases (i%2 == 1) <;> simp [add_comm]
  have hf := congrArg (fun u : ℕ → ℕ => (S.flatten.map fun i => f (here X i) * u i).sum) he
  exact hf.symm ▸ even_aux 0 (turn_elim h).2 f g

def Inc (X Y : Axis) (e r s : ℕ) := ∃ k < e, ∃ b c, X k b = r ∧ Y k c = s
theorem link (h : turn X Y e S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b, z (X k b) (Y k false) = z (X k b) (Y k true))
    {r s t} (hs : Inc X Y e r s) (ht : Inc X Y e r t) : z r s = z r t := by
  have hp (s : ℕ) (hs : Inc X Y e r s) :
      ∃ I, (I,r) ∈ S.zipIdx ∧ z r s = z r (src Y (I.headD 0)) := by
    obtain ⟨k,hk,b,c,hb,hc⟩ := hs
    obtain ⟨i,hi,eq,hi'⟩ := atIndex h k hk b
    obtain ⟨I,hI,hii⟩ := segment h i hi
    rw [hi',hb] at hI
    have hr := (turn_elim h).2 I r hI
    have hc' : ∀ j ∈ I, z r (src Y j) = z r (dst Y j) := by
      intro j hj
      have hj' := inTurn h j (List.mem_flatten.mpr ⟨I,by
        rw [← List.zipIdx_map_fst 0 S]
        exact List.mem_map.mpr ⟨(I,r),hI,rfl⟩,hj⟩)
      have he := hz _ hj' (j/2%2 == 1)
      change z (here X j) _ = z (here X j) _ at he
      rw [path_here hr j hj] at he
      unfold src dst
      cases (j%2 == 1)
      · exact he
      exact he.symm
    refine ⟨I,hI,?_⟩
    obtain ⟨a,d⟩ := path_color hr (z r) hc' i hii
    unfold src at a
    unfold dst at d
    rw [eq] at a d
    rw [← hc]
    cases c <;> cases he : (i%2 == 1) <;> simp only [he,Bool.not_true,Bool.not_false] at a d <;>
      first | exact a | exact d
  obtain ⟨I,hI,hi⟩ := hp s hs
  obtain ⟨J,hJ,hj⟩ := hp t ht
  rw [List.mem_zipIdx_iff_getElem?] at hI hJ
  have : I = J := Option.some.inj (hI.symm.trans hJ)
  exact hi.trans (this.symm ▸ hj.symm)
end

section
variable {X Y : Axis} {e ranks : ℕ} {S : List (List ℕ)}
theorem front_spec (h : turn X Y e S) (hf : front X Y ranks S) (r : ℕ) (hr : r < S.length) :
    (r ≤ 0 → Inc X Y e r r) ∧ (r ≠ 0 →
      ∃ k < e, ∃ b, X k b = r ∧ field ranks (X k (!b)) < field ranks r) := by
  have hm : (S[r],r) ∈ S.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
  have hc := (turn_elim h).2 _ _ hm
  have ha := List.all_eq_true.mp hf (S[r],r) hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ha
  constructor
  · intro hl
    obtain ⟨i,hi,hu⟩ := ha.1.resolve_left (by omega)
    have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
    exact ⟨_,hi',(i/2%2 == 1),(i%2 == 1),path_here hc i hi,hu⟩
  intro hl
  obtain ⟨i,hi,hu⟩ := ha.2.resolve_left hl
  have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
  exact ⟨_,hi',(i/2%2 == 1),path_here hc i hi,hu⟩

theorem whole (h : turn X Y e S) (hf : front X Y ranks S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b c, z (X k b) (Y k c) = z (X k false) (Y k false))
    {r s} (hs : Inc X Y e r s) : z r s = z 0 0 := by
  have row {r s t} (a : Inc X Y e r s) (b : Inc X Y e r t) := link h z (fun k hk b => (hz k hk b false).trans (hz k hk b true).symm) a b
  generalize hv : field ranks r = v
  induction v using Nat.strong_induction_on generalizing r s with
  | h v ih =>
    have hr : r < S.length := by
      obtain ⟨k,hk,b,_,rfl,_⟩ := hs
      exact bounded h k hk b
    obtain ⟨root,step⟩ := front_spec h hf r hr
    by_cases h0 : r = 0
    · subst r
      exact row hs (root (by decide))
    obtain ⟨k,hk,b,he,hlt⟩ := step h0
    have nxt : Inc X Y e (X k (!b)) (Y k false) := ⟨k,hk,!b,false,rfl,rfl⟩
    exact (row hs (show Inc X Y e r (Y k false) from ⟨k,hk,b,false,he,rfl⟩)).trans
      ((by rw [← he]; exact (hz k hk b false).trans (hz k hk (!b) false).symm :
        z r (Y k false) = z (X k (!b)) (Y k false)).trans
          (ih _ (hlt.trans_eq hv) nxt rfl))
end

def cnt (X : Axis) (e r : ℕ) : ℕ := ((List.range e).map fun k =>
  (if X k false = r then 1 else 0) + (if X k true = r then 1 else 0)).sum

theorem cnt_segments {X Y : Axis} {S : List (List ℕ)} (k r : ℕ)
    (hr : ∀ I j, (I,j) ∈ S.zipIdx k → ringOK X Y j I) :
    (S.flatten.map fun i => if here X i = r then 1 else 0).sum =
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum := by
  induction S generalizing k with
  | nil => rfl
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    rw [List.flatten_cons,List.map_append,List.sum_append,List.zipIdx_cons,List.map_cons,
      List.sum_cons,ih (k+1) (fun J j hj => hr J j (.inr hj))]
    have he : (I.map fun i => if here X i = r then 1 else 0) =
        I.map fun _ => if k = r then (1 : ℕ) else 0 := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [he]
    by_cases hk : k = r <;> simp [hk]

theorem sum_segments (S : List (List ℕ)) (k r : ℕ) :
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum =
    if k ≤ r then (S.map List.length)[r-k]?.getD 0 else 0 := by
  induction S generalizing k with
  | nil => simp
  | cons I S ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    rcases lt_trichotomy r k with h|h|h
    · simp [show k ≠ r by omega,show ¬ k+1 ≤ r by omega,show ¬ k ≤ r by omega]
    · subst k; simp
    rw [if_pos (show k+1 ≤ r by omega),if_pos (show k ≤ r by omega)]
    simp only [if_neg (show k ≠ r by omega),zero_add,List.map_cons]
    rw [show r-k = (r-(k+1))+1 by omega,List.getElem?_cons_succ]

theorem cnt_cuts {X Y : Axis} {D : List ℕ} {e a : ℕ} (h : turn X Y e (cuts D a)) (r : ℕ) :
    cnt X e r = D[r]?.getD 0 := by
  unfold cnt
  rw [sums h (fun _ i => if i=r then 1 else 0), cnt_segments 0 r (turn_elim h).2,sum_segments]
  simp [cut_lengths]

def idx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1
def label (n i : ℕ) : Option (Fin n) :=
  if h : i-1 < n ∧ i ≠ 0 then some ⟨i-1,h.1⟩ else none

theorem idx_label {n i : ℕ} (h : i < n+1) : idx (label n i) = i := by
  cases i with
  | zero => simp [label,idx]
  | succ i => simp [label,idx,show i<n by omega]

theorem label_idx {n : ℕ} (i : Option (Fin n)) : label n (idx i) = i := by
  cases i <;> simp [idx,label]

theorem range_bound {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (k : ℕ) (hk : k < e) (b : Bool) :
    idx (label n (X k b)) = X k b := by
  apply idx_label
  have he := congrArg List.length (cut_lengths D a)
  rw [List.length_map,hd] at he
  exact he ▸ bounded h k hk b

theorem multiset_ofFn {n : ℕ} (f : Fin n → ℕ) :
    Finset.univ.val.map f = (List.ofFn f : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.ofFn_eq_map,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  rfl

theorem degree_bag {n : ℕ} {D : List ℕ} {a : ℕ} (hd : D.length=n)
    (f : Option (Fin n) → ℕ) (he : ∀ i, f i = (a::D)[idx i]?.getD 0) :
    f none = a ∧ Finset.univ.val.map (f ∘ some) = (D : Multiset ℕ) := by
  subst n
  constructor
  · simp [he,idx]
  rw [multiset_ofFn]
  have hf : f ∘ some = D.get := by
    funext i
    simp [he,idx,List.get_eq_getElem]
  rw [hf,List.ofFn_get]

theorem count_label {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (r : Option (Fin n)) :
    ((List.range e).map fun k =>
      (if label n (X k false) = r then 1 else 0) + (if label n (X k true) = r then 1 else 0)).sum =
      D[idx r]?.getD 0 := by
  rw [← cnt_cuts h]
  unfold cnt
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have he (b) : label n (X k b) = r ↔ X k b = idx r := by
    constructor
    · intro eq
      exact (range_bound h hd k (List.mem_range.mp hk) b).symm.trans (congrArg idx eq)
    intro eq
    rw [eq,label_idx]
  simp only [he]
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

set_option maxHeartbeats 1200000 in
theorem build {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (p q : Bool) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v))
    (hit : ∃ k ∈ List.range e, ∃ c d : Bool,
      X k c = (if p then 0 else 1) ∧ Y k d = (if q then 0 else 1)) :
    T a b (if p then 0 else x) (if q then 0 else y)
      (if p then x ::ₘ (A : Multiset ℕ) else A)
      (if q then y ::ₘ (B : Multiset ℕ) else B) := by
  let n := (x::A).length
  let m := (y::B).length
  let R := fun k => (label n ∘ X k, label m ∘ Y k)
  let L := (List.range e).map R
  let C := fun i : Option (Fin n) => fun j : Option (Fin m) => Inc X Y e (idx i) (idx j)
  let i : Option (Fin n) := if p then none else some ⟨0,by simp [n]⟩
  let j : Option (Fin m) := if q then none else some ⟨0,by simp [m]⟩
  let d := fun p => (L.map fun r => wt r.1 p).sum
  let t := fun q => (L.map fun r => wt r.2 q).sum
  have de (p) : d p = (a::x::A)[idx p]?.getD 0 := by
    simpa only [d,L,List.map_map,Function.comp_def,R,wt] using
      count_label h (n:=n) rfl p
  have te (q) : t q = (b::y::B)[idx q]?.getD 0 := by
    simpa only [t,L,List.map_map,Function.comp_def,R,wt] using
      count_label g (n:=m) rfl q
  obtain ⟨da,dA⟩ := degree_bag (D:=x::A) rfl d de
  obtain ⟨tb,tB⟩ := degree_bag (D:=y::B) rfl t te
  have mr (r) (hr : r ≤ 0) := (front_spec h hf r (by
    have eq := congrArg List.length (cut_lengths (a::x::A) u)
    simp only [List.length_map,List.length_cons] at eq
    omega)).1 hr
  have hm (k) (hk : k < e) : R k ∈ L := List.mem_map_of_mem (List.mem_range.mpr hk)
  obtain ⟨w,hw,c,c',hx',hy'⟩ := hit
  refine ⟨n,m,L,C,i,j,da,tb,?_,?_,?_,?_,mr 0 (by decide),?_,?_⟩
  · cases p <;> simpa [hx] using dA
  · cases q <;> simpa [hy] using tB
  · change if i.isSome then d i = _ ∧ _ else _
    cases p <;> simp [i,de,idx,hx]
  · change if j.isSome then t j = _ ∧ _ else _
    cases q <;> simp [j,te,idx,hy]
  · refine ⟨w,List.mem_range.mp hw,c,c',?_,?_⟩
    · cases p <;> exact hx'
    · cases q <;> exact hy'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p q
    simpa only [L,List.map_map,Function.comp_def,R,wt] using
      even_edges h (fun r => if label n r = p then 1 else 0)
        (fun s => if label m s = q then 1 else 0)
  · intro r hr c d
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact ⟨k,List.mem_range.mp hk,c,d,(range_bound h rfl k (List.mem_range.mp hk) c).symm,
      (range_bound g rfl k (List.mem_range.mp hk) d).symm⟩
  · intro z hz p q r hq hr
    simpa only [label_idx] using link h (fun i j => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) hq hr
  · intro z hz p q r hq hr
    have tr {i j} (hi : C i j) : Inc Y X e (idx j) (idx i) := by
      obtain ⟨k,hk,u,w,hu,hw⟩ := hi
      exact ⟨k,hk,w,u,hw,hu⟩
    simpa only [label_idx] using link g (fun j i => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) (tr hq) (tr hr)
  intro z hz p q r s hq hr
  have constant {i j} (hi : C i j) : z i j = z (label n 0) (label m 0) := by
    simpa only [label_idx] using whole h hf (fun i j => z (label n i) (label m j))
      (fun k hk c d => hz _ (hm k hk) c d) hi
  exact (constant hq).trans (constant hr).symm


theorem optionBag {n : ℕ} (f : Option (Fin n) → ℕ) :
    univ.val.map f = f none ::ₘ univ.val.map (f ∘ some) := by
  have eq : (univ : Finset (Option (Fin n))).val =
      none ::ₘ (univ : Finset (Fin n)).val.map some := by rfl
  rw [eq,Multiset.map_cons,Multiset.map_map]


def Pure (U V : Multiset ℕ) : Prop :=
  ∀ x y I J, x ::ₘ I = U → y ::ₘ J = V → P x y I J

def meets (X Y : Axis) (e : ℕ) (D F : List ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ F, ∃ k ∈ List.range e, ∃ a b : Bool,
    D[X k a]?.getD 0 = x ∧ F[Y k b]?.getD 0 = y

set_option maxHeartbeats 1200000 in
theorem large {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (k : ℕ) (hk : k < e) (lk : X k false = X k true ∧ Y k false = Y k true)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v))
    (hits : meets X Y e (a::x::A) (b::y::B)) :
    Pure (↑(a::x::A)) (↑(b::y::B)) := by
  let n := (x::A).length
  let m := (y::B).length
  let R := fun k => (label n ∘ X k, label m ∘ Y k)
  let L := (List.range e).map R
  let C := fun i : Option (Fin n) => fun j : Option (Fin m) => Inc X Y e (idx i) (idx j)
  let d := fun p => (L.map fun r => wt r.1 p).sum
  let t := fun q => (L.map fun r => wt r.2 q).sum
  have de (p) : d p = (a::x::A)[idx p]?.getD 0 := by
    simpa only [d,L,List.map_map,Function.comp_def,R,wt] using
      count_label h (n:=n) rfl p
  have te (q) : t q = (b::y::B)[idx q]?.getD 0 := by
    simpa only [t,L,List.map_map,Function.comp_def,R,wt] using
      count_label g (n:=m) rfl q
  obtain ⟨da,dA⟩ := degree_bag (D:=x::A) rfl d de
  obtain ⟨tb,tB⟩ := degree_bag (D:=y::B) rfl t te
  have hm (k) (hk : k < e) : R k ∈ L := List.mem_map_of_mem (List.mem_range.mpr hk)
  intro x' y' I J ex ey
  have hx : x' ∈ (a::x::A) := Multiset.mem_coe.mp (ex ▸ Multiset.mem_cons_self x' I :
    x' ∈ (↑(a::x::A) : Multiset ℕ))
  have hy : y' ∈ (b::y::B) := Multiset.mem_coe.mp (ey ▸ Multiset.mem_cons_self y' J :
    y' ∈ (↑(b::y::B) : Multiset ℕ))
  obtain ⟨w,hw,c,d',u',v'⟩ := hits _ hx _ hy
  have hit := List.mem_range.mp hw
  have i₀ := range_bound h (n:=n) rfl w hit c
  have j₀ := range_bound g (n:=m) rfl w hit d'
  refine ⟨Option (Fin n),Option (Fin m),inferInstance,inferInstance,inferInstance,inferInstance,
    L,C,label n (X w c),label m (Y w d'),?_,?_,?_,?_,⟨w,hit,c,d',i₀.symm,j₀.symm⟩,?_,?_⟩
  · change univ.val.map d = _
    rw [optionBag,da,dA,ex]
    rfl
  · change univ.val.map t = _
    rw [optionBag,tb,tB,ey]
    rfl
  · change d _ = x'
    rw [de,i₀]; exact u'
  · change t _ = y'
    rw [te,j₀]; exact v'
  case refine_6 =>
    exact exSingle L ⟨k,by simpa [L] using hk⟩ (by simp [L,R,lk.1,lk.2])
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p q
    simpa only [L,List.map_map,Function.comp_def,R,wt] using
      even_edges h (fun r => if label n r = p then 1 else 0)
        (fun s => if label m s = q then 1 else 0)
  · intro r hr c d
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact ⟨k,List.mem_range.mp hk,c,d,(range_bound h rfl k (List.mem_range.mp hk) c).symm,
      (range_bound g rfl k (List.mem_range.mp hk) d).symm⟩
  · intro z hz p q r hq hr
    simpa only [label_idx] using link h (fun i j => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) hq hr
  · intro z hz p q r hq hr
    have tr {i j} (hi : C i j) : Inc Y X e (idx j) (idx i) := by
      obtain ⟨k,hk,u,w,hu,hw⟩ := hi
      exact ⟨k,hk,w,u,hw,hu⟩
    simpa only [label_idx] using link g (fun j i => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) (tr hq) (tr hr)
  intro z hz p q r s hq hr
  have constant {i j} (hi : C i j) : z i j = z (label n 0) (label m 0) := by
    simpa only [label_idx] using whole h hf (fun i j => z (label n i) (label m j))
      (fun k hk c d => hz _ (hm k hk) c d) hi
  exact (constant hq).trans (constant hr).symm

open Flux.Band Flux.Tape

def upper (c d e : ℕ) (Z : Multiset ℕ) :=
  Multiset.replicate c 2 + (Multiset.replicate d 3 + (Multiset.replicate e 4 + Z))

def lower (q f : ℕ) :=
  Multiset.replicate q 4 + Multiset.replicate f 5

def Extend (U V : Multiset ℕ) :=
  ∀ x ∈ U, ∀ y ∈ V, ∃ Q, Chunk U V Q ∧ (x,y) ∈ Q

def Done (c d e q f : ℕ) (Z : Multiset ℕ) : Prop :=
  ∀ k, (k = 0 ∨ 1 ≤ e ∧ 3 ≤ q) →
    Pure (upper c d (e+k) Z) (lower (q+k) f)

theorem direct {c d e q f : ℕ} {U V Z : Multiset ℕ}
    (p : Pure U V) (a : U = upper c d e Z) (b : V = lower q f) (h : q ≤ 2) :
    Done c d e q f Z := by
  intro k hk
  rw [show k=0 by omega, Nat.add_zero,Nat.add_zero,← a,← b]
  exact p

theorem extend {c d e q f : ℕ} {U V Z : Multiset ℕ}
    (p : Extend U V) (a : U = upper c d e Z) (b : V = lower q f) :
    Done c d e q f Z := by
  subst U V
  intro k hk x y I J hx hy
  have x' : x ∈ upper c d (e+k) Z := hx ▸ Multiset.mem_cons_self x I
  have y' : y ∈ lower (q+k) f := hy ▸ Multiset.mem_cons_self y J
  have u : x ∈ upper c d e Z := by
    by_cases h : x ∈ Z
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h)))))
    simp only [upper,Multiset.mem_add,Multiset.mem_replicate,h,or_false] at x' ⊢
    omega
  have v : y ∈ lower q f := by
    simp only [lower,Multiset.mem_add,Multiset.mem_replicate] at y' ⊢
    omega
  obtain ⟨Q,h,m⟩ := p x u y v
  have X : upper c d e Z + Multiset.replicate k 4 = x ::ₘ I := by
    rw [hx]; unfold upper; rw [Multiset.replicate_add]; ac_rfl
  have Y : lower q f + Multiset.replicate k 4 = y ::ₘ J := by
    rw [hy]; unfold lower; rw [Multiset.replicate_add]; ac_rfl
  have seq (n : ℕ) :
      ∃ R, Chunk (upper c d e Z + Multiset.replicate n 4)
        (lower q f + Multiset.replicate n 4) R ∧ (x,y) ∈ R := by
    induction n with
    | zero => simpa using (show ∃ R, Chunk (upper c d e Z) (lower q f) R ∧ (x,y) ∈ R from ⟨Q,h,m⟩)
    | succ n ih =>
      obtain ⟨R,hR,t⟩ := ih
      have w : Chunk ([4] : List ℕ) ([4] : List ℕ) {q | q ∈ ([] : List (ℕ × ℕ))} := check_sound (I:=[4]) (J:=[4]) (Q:=[]) [4224,2] (by decide)
      rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.add_cons]
      rw [← Multiset.singleton_add,← Multiset.singleton_add]
      exact ⟨_,w.append hR,Or.inr t⟩
  obtain ⟨R,H,r⟩ := seq k
  rw [X,Y] at H
  exact H.close r
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base0 : Pure (↑([2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 289067487888108499351293497078742365456610291923126377911946134040491376959352634941986536418265704982659601630019380654704190095648 0) (Y:=axis 289067487888108499351293497078742365456610291923126377911946134040491376959352634941986536418265704982659601630019380654704190095648 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=1800650919553241609463897199228650817320124269130797674254688431176840094101233132017640737441566073566976) (v:=3056029024090835310544819950897596967871578647622396228879656224539338320810975961602097319837507458054144) (ranks:=2382441725962586208)
    19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done0 : Done 2 6 4 1 8 (↑([6] : List ℕ)) :=
  direct base0 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base1 : Pure (↑([2, 2, 3, 3, 3, 3, 3, 3, 4, 8] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 221258766721286066497446905789959979344114228950510100981052628945079945214021800027991653462753511561 0) (Y:=axis 221258766721286066497446905789959979344114228950510100981052628945079945214021800027991653462753511561 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 4, 8]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1456113671822973935990586679159764173457073061781784284732483310281428688524416780) (v:=926132334030549221915748269121115891461689000404836407650171981724179071459601932) (ranks:=72604311455840)
    15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done1 : Done 2 6 1 1 6 (↑([8] : List ℕ)) :=
  direct base1 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base2 : Pure (↑([2, 2, 3, 3, 3, 3, 3, 3, 5, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 219013697744865827664981177304274045704730579811702130801690331157890171893892133555351648836707780706 0) (Y:=axis 219013697744865827664981177304274045704730579811702130801690331157890171893892133555351648836707780706 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 5, 7]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1489100766422314359403602397425549200640699637537671202313638893128785039864381194) (v:=1369724120870697386471719567908256782342051204192870723450210383929315480345656584) (ranks:=37419971873856)
    3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done2 : Done 2 6 0 1 6 (↑([5, 7] : List ℕ)) :=
  direct base2 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base3 : Pure (↑([2, 2, 3, 3, 3, 3, 3, 3, 6, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 210266643612936376200159709533397035797657302799227811457520443641883520234995948284690883603700222180 0) (Y:=axis 210266643612936376200159709533397035797657302799227811457520443641883520234995948284690883603700222180 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 6, 6]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=656562500448266855239498065172686015588779265867512390922537522736496403292107562) (v:=1813211010055582490858885953538231270651059934331613117103674442744444078502451212) (ranks:=71572478037088)
    13 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done3 : Done 2 6 0 1 6 (↑([6, 6] : List ℕ)) :=
  direct base3 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base4 : Pure (↑([2, 2, 3, 3, 3, 3, 3, 4, 4, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 70609465488962134183258762604175381798008238556620008713175877412929582145851756955215743958936193161 0) (Y:=axis 70609465488962134183258762604175381798008238556620008713175877412929582145851756955215743958936193161 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 4, 4, 7]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=302694580373895189921026703764118952821162929194972383855334668383934437485460016) (v:=892081766915322816326597183334485231792153745311541548804664139410183314892075266) (ranks:=72671988649024)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done4 : Done 2 5 2 1 6 (↑([7] : List ℕ)) :=
  direct base4 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base5 : Pure (↑([2, 2, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 13134251231077160953902862307806310284615024834914225570441898278218781139660441733539077973213250825 0) (Y:=axis 13134251231077160953902862307806310284615024834914225570441898278218781139660441733539077973213250825 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1458753726281734919789923276858345915050257335600836563952311229959205723978220344) (v:=1933403225324845150786986824768785656709718638047732716085575771105626657962802192) (ranks:=72675177303104)
    1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done5 : Done 2 4 3 1 6 (↑([6] : List ℕ)) :=
  direct base5 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base6 : Pure (↑([2, 2, 3, 3, 3, 3, 8] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 220864467909905107723343708893807646452626958530155918018389145024528579 0) (Y:=axis 220864467909905107723343708893807646452626958530155918018389145024528579 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 8]) (B:=[5, 5, 5])
    (e:=12) (u:=886650095795991968101662908681581449690452618818979769874) (v:=860705416367892658376559602346587030638964095563470743040) (ranks:=2183201856)
    5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done6 : Done 2 4 0 1 4 (↑([8] : List ℕ)) :=
  direct base6 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base7 : Pure (↑([2, 2, 3, 3, 3, 4, 7] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 6912014557263021881239774022308335465413106089851898119555721229041862 0) (Y:=axis 6912014557263021881239774022308335465413106089851898119555721229041862 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 4, 7]) (B:=[5, 5, 5])
    (e:=12) (u:=1081184215266506158540643489428180114784271561225901059872) (v:=713585121001679769158022281491059728490767209176265982976) (ranks:=1142982720)
    3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done7 : Done 2 3 1 1 4 (↑([7] : List ℕ)) :=
  direct base7 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base8 : Pure (↑([2, 2, 3, 3, 3, 5, 6] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 171042539014480166789792535854389800076183341364572020100824134321243206 0) (Y:=axis 171042539014480166789792535854389800076183341364572020100824134321243206 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 5, 6]) (B:=[5, 5, 5])
    (e:=12) (u:=172415876645106023430818137810187697345284755024003472910) (v:=935792481783176176894678252043539747381325564118979843592) (ranks:=2183170112)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done8 : Done 2 3 0 1 4 (↑([5, 6] : List ℕ)) :=
  direct base8 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base9 : Pure (↑([2, 2, 3, 3, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 5400626897095891724013526425242577856169898564410956891913851527823366 0) (Y:=axis 5400626897095891724013526425242577856169898564410956891913851527823366 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 4, 4, 6]) (B:=[5, 5, 5])
    (e:=12) (u:=542322396984979444356082069536624422932964062250614656514) (v:=1057240866632215014280183482726775798728170996698234883840) (ranks:=1109461056)
    7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done9 : Done 2 2 2 1 4 (↑([6] : List ℕ)) :=
  direct base9 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base10 : Pure (↑([2, 2, 3, 4, 7] : List ℕ)) (↑([4, 4, 5, 5] : List ℕ)) := by
  exact large (X:=axis 48079065170446877700446370782004002072575863964141698 0) (Y:=axis 48079065170446877700446370782004002072575863964141698 2)
    (a:=2) (b:=4) (x:=2) (y:=4) (A:=[3, 4, 7]) (B:=[5, 5])
    (e:=9) (u:=1573476428964360493380943546290349820089870) (v:=2095147817727464332678019745834187980870926) (ranks:=1083456)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done10 : Done 2 1 1 2 2 (↑([7] : List ℕ)) :=
  direct base10 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base11 : Pure (↑([2, 2, 3, 5, 6] : List ℕ)) (↑([4, 4, 5, 5] : List ℕ)) := by
  exact large (X:=axis 145309845967867506274938898891703018180004624121006178 0) (Y:=axis 145309845967867506274938898891703018180004624121006178 2)
    (a:=2) (b:=4) (x:=2) (y:=4) (A:=[3, 5, 6]) (B:=[5, 5])
    (e:=9) (u:=1921249000630548707141495453823931531927316) (v:=3052707798313877332812026681187650416481550) (ranks:=1083456)
    6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done11 : Done 2 1 0 2 2 (↑([5, 6] : List ℕ)) :=
  direct base11 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base12 : Pure (↑([2, 2, 3, 7] : List ℕ)) (↑([5, 4, 5] : List ℕ)) := by
  exact large (X:=axis 87243964002436355993973975390210856388707 0) (Y:=axis 87243964002436355993973975390210856388707 2)
    (a:=2) (b:=5) (x:=2) (y:=4) (A:=[3, 7]) (B:=[5])
    (e:=7) (u:=529330168519905771093294194626310) (v:=529088457053567513366406238310150) (ranks:=34848)
    0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done12 : Done 2 1 0 1 2 (↑([7] : List ℕ)) :=
  direct base12 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base13 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 447453798076847094427397616041951971732492854981496724676950942098879796165622611451511111503291817254804083984389869074032848077986 0) (Y:=axis 447453798076847094427397616041951971732492854981496724676950942098879796165622611451511111503291817254804083984389869074032848077986 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=1983158947450968116931808715358961466780928381254411010162328887768237386472249908074781555387569687642922) (v:=2051651185194895307939781425647010310308474845262649787249674990933856958254572020592769118771810427607818) (ranks:=1227268352790006848)
    15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done13 : Done 1 11 0 1 8 (↑([9] : List ℕ)) :=
  direct base13 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base14 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 257914431284358276222121752963863069052499312103129813991073487767970831886060673179125329681752935191041224349033621747852890848622226468610654872800676446046635 0) (Y:=axis 257914431284358276222121752963863069052499312103129813991073487767970831886060673179125329681752935191041224349033621747852890848622226468610654872800676446046635 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5, 5, 5, 5])
    (e:=27) (u:=3255175850899115610893793133235380347128253729877141872747594100322424024755520434246526501262136518627773035300804546544400814084) (v:=3871536643223308061825410369296424569960297193232732638994422305537924411101336197620584785978493270512271675315711531616452686340) (ranks:=114630446843541793572992)
    6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done14 : Done 1 10 4 1 10 (↑([6] : List ℕ)) :=
  direct base14 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base15 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 641559639138302839540027401665103696155469508825119001506952919404983641681529374325238344790604016669797894225386733101806677690593 0) (Y:=axis 641559639138302839540027401665103696155469508825119001506952919404983641681529374325238344790604016669797894225386733101806677690593 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=1552470280319746186532874521331400867794371835142079728719446637301786864654927408296794739816540156281864) (v:=1726455683667803675860818506568085093868260467829302843010374185450553243830948566075784603387211574560006) (ranks:=1227304635633536096)
    21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done15 : Done 1 10 0 1 8 (↑([6, 6] : List ℕ)) :=
  direct base15 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base16 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 540854803270131945841127991578259661324591184801678880581761264336368411227863692791721989460964991954430149954416083430135007543594 0) (Y:=axis 540854803270131945841127991578259661324591184801678880581761264336368411227863692791721989460964991954430149954416083430135007543594 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=2733776387293430964593651955197828283529512129484139976633256163669291214838552178887880087557145954302738) (v:=1190043913481684438585896090153920636466322999850083544947578163204984720043455446233459561992119377931264) (ranks:=2415129073859725440)
    10 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done16 : Done 1 8 3 1 8 (↑([6] : List ℕ)) :=
  direct base16 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base17 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 8] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 291534673655715730575080305912077866597166820107366878095673166714476750352520293141358424058652330153 0) (Y:=axis 291534673655715730575080305912077866597166820107366878095673166714476750352520293141358424058652330153 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 8]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=924730201593710724623971882004881519561725168875313231446416677840008203208242444) (v:=1575374495200753124706184986243098680243912132597260735963733226984771715071159306) (ranks:=37454330497088)
    5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done17 : Done 1 8 0 1 6 (↑([8] : List ℕ)) :=
  direct base17 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base18 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 4, 4, 7] : List ℕ)) (↑([4, 4, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 231343708251266318613499288545961312632424772464676388115724298387743472719241788974557845459162434461237114931270 0) (Y:=axis 231343708251266318613499288545961312632424772464676388115724298387743472719241788974557845459162434461237114931270 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 4, 4, 7]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=19) (u:=5363254683657748139502728484903932985018850692719911536170303319592557161448264784075433992) (v:=7923453410746197887660145441068504018778626760645229487810754163799171607025467888316788232) (ranks:=1162254726827072)
    15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done18 : Done 1 7 2 2 6 (↑([7] : List ℕ)) :=
  direct base18 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base19 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) (↑([4, 4, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 395015991672048625479524010051080036276807503820730110131303063777934431185562689900618465536123278402567350094149 0) (Y:=axis 395015991672048625479524010051080036276807503820730110131303063777934431185562689900618465536123278402567350094149 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 4, 5, 6]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=19) (u:=2299642307685953889772128429372356343257242509896224872069648092241710223041843211629042182) (v:=5365232395823652070658660082412850467373780875862058434813180698801865158588608651874670854) (ranks:=3414020180740192)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done19 : Done 1 7 1 2 6 (↑([5, 6] : List ℕ)) :=
  direct base19 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base20 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 4, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 151076631737336077005845044515027229250278723510348738399256456555930452004755510384045122934040232128 0) (Y:=axis 151076631737336077005845044515027229250278723510348738399256456555930452004755510384045122934040232128 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 4, 7]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1665350827018337772923543796502076954360865067698328843060470062907957019391114752) (v:=536608653926537561797430362768917592870026444508909980590159146271277624800253696) (ranks:=72637596370016)
    12 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done20 : Done 1 7 1 1 6 (↑([7] : List ℕ)) :=
  direct base20 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base21 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 5, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 2736600021028342488084605401527902743467465979349075904544272330766962744925680214853265869035833639 0) (Y:=axis 2736600021028342488084605401527902743467465979349075904544272330766962744925680214853265869035833639 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 5, 6]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1487714876630606289495946739890130585215910832847552517547838636471401621147692572) (v:=1222553780066523584425158544957209135763131121500767822179793212340126499219522054) (ranks:=71539158484032)
    12 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done21 : Done 1 7 0 1 6 (↑([5, 6] : List ℕ)) :=
  direct base21 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base22 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) (↑([4, 4, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 12048184649044308740933753262788900788271159233335966660262679734869529787794706445707351905249401018146886879401 0) (Y:=axis 12048184649044308740933753262788900788271159233335966660262679734869529787794706445707351905249401018146886879401 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=19) (u:=8434719197029805988846781259924088247484407491097307085591867477187259573996407791848929838) (v:=8434724804675904801731139327744337666336365123651655360014305391665971671038536436278832156) (ranks:=1198504250738752)
    16 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done22 : Done 1 6 3 2 6 (↑([6] : List ℕ)) :=
  direct base22 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base23 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 4, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 217172610726821249537289447571865439562204258758497926731446861469168750473351962710889512807805550758 0) (Y:=axis 217172610726821249537289447571865439562204258758497926731446861469168750473351962710889512807805550758 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 4, 4, 6]) (B:=[5, 5, 5, 5, 5])
    (e:=17) (u:=1963858331014091985474595417186601611658223358873217627799550121426398089593961476) (v:=1399838684588544575311333448957198724269745248011435687952055032825439187139706112) (ranks:=36354786397248)
    16 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done23 : Done 1 6 2 1 6 (↑([6] : List ℕ)) :=
  direct base23 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base24 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 8] : List ℕ)) (↑([4, 4, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 64741910232533789981871959670625547891415153122061858908921645742318764071022788739 0) (Y:=axis 64741910232533789981871959670625547891415153122061858908921645742318764071022788739 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 8]) (B:=[5, 5, 5, 5])
    (e:=14) (u:=1273652886268962210852525143259358058800565864269155944932213137418) (v:=3597119676890185113882203641220509542412859136221199596915417165568) (ranks:=35502721088)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done24 : Done 1 6 0 2 4 (↑([8] : List ℕ)) :=
  direct base24 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base25 : Pure (↑([3, 2, 3, 3, 3, 3, 4, 7] : List ℕ)) (↑([4, 4, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 191616518288912228329094234413994776510378718723883128249391971948306883904248252645 0) (Y:=axis 191616518288912228329094234413994776510378718723883128249391971948306883904248252645 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 4, 7]) (B:=[5, 5, 5, 5])
    (e:=14) (u:=1069205379297897896979377702758336827743199050055376750079226296084) (v:=4857576381268637262395809690958779328002474994905723799394945213448) (ranks:=36575414336)
    3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done25 : Done 1 5 1 2 4 (↑([7] : List ℕ)) :=
  direct base25 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base26 : Pure (↑([3, 2, 3, 3, 3, 3, 5, 6] : List ℕ)) (↑([4, 4, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 182481220820835994521847134912999091267964740994105463188360058374808614990790101088 0) (Y:=axis 182481220820835994521847134912999091267964740994105463188360058374808614990790101088 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 5, 6]) (B:=[5, 5, 5, 5])
    (e:=14) (u:=2328016346544838272048692459871500123752637408135099760721915688192) (v:=3706576343377111178368673962985850795094989316880405963440031282188) (ranks:=69862458432)
    12 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done26 : Done 1 5 0 2 4 (↑([5, 6] : List ℕ)) :=
  direct base26 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base27 : Pure (↑([3, 2, 3, 3, 3, 3, 7] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 172708895611042236714857514585442535833334254042060659014624761437290656 0) (Y:=axis 172708895611042236714857514585442535833334254042060659014624761437290656 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 7]) (B:=[5, 5, 5])
    (e:=12) (u:=224807325529330079522932828165781184945758975690040019968) (v:=886941554298920210730190072897569498282258754457322325504) (ranks:=2182154272)
    5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done27 : Done 1 5 0 1 4 (↑([7] : List ℕ)) :=
  direct base27 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base28 : Pure (↑([3, 2, 3, 3, 3, 4, 4, 6] : List ℕ)) (↑([4, 4, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 68719487966785495371331131650834910158507607329600256761748731939975370162589239493 0) (Y:=axis 68719487966785495371331131650834910158507607329600256761748731939975370162589239493 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 3, 4, 4, 6]) (B:=[5, 5, 5, 5])
    (e:=14) (u:=3389415051216982296247603707191807280297488049364894350430544801054) (v:=3068943296178295093303398498986470805909757760078782868093561282832) (ranks:=35502753824)
    2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done28 : Done 1 4 2 2 4 (↑([6] : List ℕ)) :=
  direct base28 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base29 : Pure (↑([3, 2, 3, 3, 3, 4, 6] : List ℕ)) (↑([5, 4, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 114045682363354103603733129064866058823312691564302221067377398140438723 0) (Y:=axis 114045682363354103603733129064866058823312691564302221067377398140438723 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 4, 6]) (B:=[5, 5, 5])
    (e:=12) (u:=444726807772773112147463390422742815293858523152182090766) (v:=959444016866320421508633091851905508729056399601499580420) (ranks:=1109460032)
    11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done29 : Done 1 4 1 1 4 (↑([6] : List ℕ)) :=
  direct base29 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base30 : Pure (↑([3, 2, 3, 3, 7] : List ℕ)) (↑([4, 4, 5, 5] : List ℕ)) := by
  exact large (X:=axis 52429959741541972629009491677996165241128488751073408 0) (Y:=axis 52429959741541972629009491677996165241128488751073408 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 3, 7]) (B:=[5, 5])
    (e:=9) (u:=1052530631356840803603622146141376532584448) (v:=2537169305953814542524761840295357786296322) (ranks:=1083456)
    2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done30 : Done 1 3 0 2 2 (↑([7] : List ℕ)) :=
  direct base30 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base31 : Pure (↑([3, 2, 3, 4, 6] : List ℕ)) (↑([4, 4, 5, 5] : List ℕ)) := by
  exact large (X:=axis 148165620299577847923427939002620020502096755707413540 0) (Y:=axis 148165620299577847923427939002620020502096755707413540 2)
    (a:=3) (b:=4) (x:=2) (y:=4) (A:=[3, 4, 6]) (B:=[5, 5])
    (e:=9) (u:=1309415987994247161882558644729453059580426) (v:=1231524514848976333463668609445838132873220) (ranks:=1083456)
    6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done31 : Done 1 2 1 2 2 (↑([6] : List ℕ)) :=
  direct base31 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base32 : Pure (↑([3, 2, 3, 6] : List ℕ)) (↑([5, 4, 5] : List ℕ)) := by
  exact large (X:=axis 131596171614594985799417661099989827648 0) (Y:=axis 131596171614594985799417661099989827648 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 6]) (B:=[5])
    (e:=7) (u:=304955728248128762413918484564480) (v:=386402259875569672032727179200000) (ranks:=33856)
    6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done32 : Done 1 2 0 1 2 (↑([6] : List ℕ)) :=
  direct base32 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base33 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 697399313680711151112669889901594339983231402295748983137860106115002813296688404372039142131368989755648925774583406034753138540029894716883740416004934202394895 0) (Y:=axis 697399313680711151112669889901594339983231402295748983137860106115002813296688404372039142131368989755648925774583406034753138540029894716883740416004934202394895 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 7]) (B:=[5, 5, 5, 5, 5, 5, 5, 5, 5])
    (e:=27) (u:=2614473761688748822860514776791053776049597755453333521871872014752749614013553571596677564571895688053280761234772448907406480400) (v:=3353169612738923486611965401622511335596631720878730962005650920080206568294235397923165765742112455066144687038619607180582536200) (ranks:=41395721040162275296320)
    26 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done33 : Done 1 11 3 1 10 (↑([7] : List ℕ)) :=
  direct base33 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base34 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 8] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 538959862806448303605081883719139872002988434719868868805458313261803534576824272729581409063285232612638992119663044575185078421670 0) (Y:=axis 538959862806448303605081883719139872002988434719868868805458313261803534576824272729581409063285232612638992119663044575185078421670 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 8]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=793322481524773860119767740930939452004800446239727019094967904137099877635388730056537082172082106798346) (v:=1910541802583801978153829483353278510910382679058004820449734163285434990493598508836083011828027109225224) (ranks:=2344232494307575840)
    1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done34 : Done 1 10 1 1 8 (↑([8] : List ℕ)) :=
  direct base34 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base35 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 183979618598255467365912775019736356901903954271182449968305813366319174699502204759029392524835902827712844310123351334881068157316 0) (Y:=axis 183979618598255467365912775019736356901903954271182449968305813366319174699502204759029392524835902827712844310123351334881068157316 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=1621027860143236939468660356839989809910695685084161403644852480217411814346209905514840708424201050273064) (v:=1229774690626825547699923324369061171112853318394327584849094179777054722144767725325544726413259530322440) (ranks:=2415126874803995776)
    21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done35 : Done 1 10 0 1 8 (↑([5, 7] : List ℕ)) :=
  direct base35 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem base36 : Pure (↑([3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 7] : List ℕ)) (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 710258938953864516164484848742157192821774628540248846854481896517595921715936570233862451325737937042274361362201989828079040660812 0) (Y:=axis 710258938953864516164484848742157192821774628540248846854481896517595921715936570233862451325737937042274361362201989828079040660812 2)
    (a:=3) (b:=5) (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 7]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=22) (u:=513084226452494570081067423814161393196853062905825109726582889668098103565863842406128502714795455949846) (v:=2193858048627296765287626823024309919993643136168089377883750347695545695322784488377383018777752256265748) (ranks:=1263367519594383424)
    18 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold meets; decide +kernel)

theorem done36 : Done 1 9 2 1 8 (↑([7] : List ℕ)) :=
  direct base36 (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done37 : Done 2 5 1 1 6 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 2, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) (V:=↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 4, 3, 3, 5, 3, 6, 2, 2, 3] : List ℕ) ([5, 5, 5, 4, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 3, 3, 5, 3, 6, 2, 2, 3]) (J:=[5, 5, 5, 4, 5, 5, 5]) (Q:=[(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [5216, 2, 129, 5120, 97, 5216, 2, 161, 4096, 5216, 195, 5122, 67, 67, 2, 5120, 97] (by decide)
  rw [show (↑([3, 4, 3, 3, 5, 3, 6, 2, 2, 3] : List ℕ) : Multiset ℕ) = (↑([2, 2, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 5, 5, 4, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w0
  have w1 : Chunk ([3, 4, 3, 3, 5, 2, 3, 3, 6, 2] : List ℕ) ([5, 5, 5, 5, 5, 5, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 5), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 3, 3, 5, 2, 3, 3, 6, 2]) (J:=[5, 5, 5, 5, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 5), (4, 5), (5, 5), (6, 4), (6, 5)]) [5216, 2, 129, 5120, 97, 5216, 2, 161, 5120, 5185, 97, 97, 5122, 193, 0, 4161, 2] (by decide)
  rw [show (↑([3, 4, 3, 3, 5, 2, 3, 3, 6, 2] : List ℕ) : Multiset ℕ) = (↑([2, 2, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 5, 5, 5, 5, 5, 4] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w1
  have w2 : Chunk ([4, 3, 5, 3, 3, 2, 3, 6, 2, 3] : List ℕ) ([4, 5, 5, 5, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 3, 5, 3, 3, 2, 3, 6, 2, 3]) (J:=[4, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 5)]) [4224, 5217, 2, 3, 161, 5120, 5217, 97, 5187, 97, 5120, 195, 3, 65, 2, 5120, 97] (by decide)
  rw [show (↑([4, 3, 5, 3, 3, 2, 3, 6, 2, 3] : List ℕ) : Multiset ℕ) = (↑([2, 2, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w2
  have all : ∀ a ∈ ([2, 2, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ), ∀ b ∈ ([4, 5, 5, 5, 5, 5, 5] : List ℕ), (a,b) ∈ ([(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) ∨ (a,b) ∈ ([(2, 4), (2, 5), (3, 5), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) ∨ (a,b) ∈ ([(2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m|m|m
  · exact ⟨_,w0,m⟩
  · exact ⟨_,w1,m⟩
  · exact ⟨_,w2,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done38 : Done 2 1 2 3 2 (↑([7] : List ℕ)) := by
  refine extend (U:=↑([2, 2, 3, 4, 4, 7] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 2, 7, 2, 3, 4] : List ℕ) ([5, 4, 4, 4, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 2, 7, 2, 3, 4]) (J:=[5, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)]) [5248, 2, 4160, 225, 0, 4096, 4161, 99, 5122, 131, 1] (by decide)
  rw [show (↑([4, 2, 7, 2, 3, 4] : List ℕ) : Multiset ℕ) = (↑([2, 2, 3, 4, 4, 7] : List ℕ)) by decide,
      show (↑([5, 4, 4, 4, 5] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 2, 3, 4, 4, 7] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done39 : Done 2 1 1 3 2 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 2, 3, 4, 5, 6] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 3, 5, 2, 6, 2] : List ℕ) ([4, 5, 4, 5, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 3, 5, 2, 6, 2]) (J:=[4, 5, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [4224, 2, 5216, 2, 161, 4096, 5184, 193, 0, 4160, 1] (by decide)
  rw [show (↑([4, 3, 5, 2, 6, 2] : List ℕ) : Multiset ℕ) = (↑([2, 2, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([4, 5, 4, 5, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 2, 3, 4, 5, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done40 : Done 1 11 2 1 10 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 6] : List ℕ)) (V:=↑([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 2, 6, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 4, 3] : List ℕ) ([5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 2, 6, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 4, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)]) [5248, 2, 4161, 193, 0, 5120, 5217, 97, 5216, 5122, 97, 99, 99, 5124, 101, 5124, 101, 3, 161, 0, 5120, 97, 5217, 1, 129, 5120, 97] (by decide)
  rw [show (↑([4, 2, 6, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 4, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w0
  have w1 : Chunk ([5, 3, 3, 3, 2, 6, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4] : List ℕ) ([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[5, 3, 3, 3, 2, 6, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4]) (J:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 5)]) [4257, 1, 5216, 5122, 99, 97, 5184, 197, 1, 3, 5120, 5217, 5219, 97, 97, 5120, 101, 5124, 101, 129, 97, 5124, 1, 5217, 3, 131, 1] (by decide)
  rw [show (↑([5, 3, 3, 3, 2, 6, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 6] : List ℕ)) by decide,
      show (↑([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w1
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 6] : List ℕ), ∀ b ∈ ([4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) ∨ (a,b) ∈ ([(2, 5), (3, 4), (3, 5), (4, 5), (5, 4), (5, 5), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m|m
  · exact ⟨_,w0,m⟩
  · exact ⟨_,w1,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done41 : Done 1 9 1 1 8 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) (V:=↑([4, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([6, 2, 3, 4, 3, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ) ([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[6, 2, 3, 4, 3, 3, 3, 3, 3, 3, 3, 5, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)]) [5313, 1, 4160, 97, 5251, 1, 5120, 99, 5218, 5217, 1, 97, 99, 5120, 101, 5124, 99, 0, 161, 0, 5120, 97] (by decide)
  rw [show (↑([6, 2, 3, 4, 3, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w0
  have w1 : Chunk ([3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 6, 2, 3] : List ℕ) ([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 5), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 6, 2, 3]) (J:=[5, 4, 5, 5, 5, 5, 5, 5, 5]) (Q:=[(2, 5), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 5)]) [5217, 1, 129, 4096, 161, 5120, 5217, 97, 5216, 5122, 97, 97, 97, 5122, 5219, 5, 195, 3, 65, 2, 5120, 97] (by decide)
  rw [show (↑([3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 6, 2, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) by decide] at w1
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ), ∀ b ∈ ([4, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) ∨ (a,b) ∈ ([(2, 5), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m|m
  · exact ⟨_,w0,m⟩
  · exact ⟨_,w1,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done42 : Done 1 4 3 3 4 (↑([6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) (V:=↑([4, 4, 4, 5, 5, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 4, 4, 6, 2, 3, 3, 3, 4] : List ℕ) ([5, 4, 4, 4, 5, 5, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 4, 6, 2, 3, 3, 3, 4]) (J:=[5, 4, 4, 4, 5, 5, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)]) [5216, 2, 129, 4096, 129, 4096, 193, 4096, 5184, 97, 5120, 99, 97, 5120, 129, 0] (by decide)
  rw [show (↑([3, 4, 4, 6, 2, 3, 3, 3, 4] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) by decide,
      show (↑([5, 4, 4, 4, 5, 5, 5] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done43 : Done 1 4 1 6 2 (↑([5, 5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 4, 5, 5, 6] : List ℕ)) (V:=↑([4, 4, 4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 4, 5, 2, 3, 6, 3, 3, 5] : List ℕ) ([5, 4, 5, 4, 4, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 5, 2, 3, 6, 3, 3, 5]) (J:=[5, 4, 5, 4, 4, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [5217, 1, 129, 4096, 161, 5120, 4160, 97, 193, 4098, 2, 4193, 4098, 99, 161, 4096, 1] (by decide)
  rw [show (↑([3, 4, 5, 2, 3, 6, 3, 3, 5] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 4, 5, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 5, 4, 4, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 4, 5, 5, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done44 : Done 1 4 1 5 2 (↑([5, 7] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 4, 5, 7] : List ℕ)) (V:=↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 4, 5, 3, 7, 3, 2, 3] : List ℕ) ([5, 4, 4, 5, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (7, 4), (7, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 5, 3, 7, 3, 2, 3]) (J:=[5, 4, 4, 5, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (7, 4), (7, 5)]) [5217, 1, 129, 4096, 161, 4096, 5216, 227, 4098, 99, 4163, 4, 97, 4098, 1] (by decide)
  rw [show (↑([3, 4, 5, 3, 7, 3, 2, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 4, 5, 7] : List ℕ)) by decide,
      show (↑([5, 4, 4, 5, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 4, 5, 7] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (7, 4), (7, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done45 : Done 1 4 1 5 2 (↑([6, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 4, 6, 6] : List ℕ)) (V:=↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 4, 6, 3, 2, 3, 6, 3] : List ℕ) ([5, 4, 4, 5, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 4, 6, 3, 2, 3, 6, 3]) (J:=[5, 4, 4, 5, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)]) [5216, 2, 129, 4096, 193, 4096, 5217, 4160, 101, 4288, 6, 4193, 2, 1, 2] (by decide)
  rw [show (↑([3, 4, 6, 3, 2, 3, 6, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 4, 6, 6] : List ℕ)) by decide,
      show (↑([5, 4, 4, 5, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 4, 6, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done46 : Done 1 4 1 4 2 (↑([8] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 4, 8] : List ℕ)) (V:=↑([4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 3, 8, 3, 3, 3, 2] : List ℕ) ([5, 4, 5, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (8, 4), (8, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 3, 8, 3, 3, 3, 2]) (J:=[5, 4, 5, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (8, 4), (8, 5)]) [5248, 4193, 2, 259, 5120, 97, 4096, 99, 4193, 4100, 69, 4, 0] (by decide)
  rw [show (↑([4, 3, 8, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 4, 8] : List ℕ)) by decide,
      show (↑([5, 4, 5, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 4, 8] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (8, 4), (8, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done47 : Done 1 4 0 5 2 (↑([5, 5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 5, 5, 6] : List ℕ)) (V:=↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 5, 2, 3, 6, 3, 3, 5] : List ℕ) ([5, 5, 4, 4, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 5, 2, 3, 6, 3, 3, 5]) (J:=[5, 5, 4, 4, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [5216, 2, 161, 5120, 4161, 99, 193, 4096, 1, 4192, 4098, 97, 161, 4096, 1] (by decide)
  rw [show (↑([3, 5, 2, 3, 6, 3, 3, 5] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 5, 5, 6] : List ℕ)) by decide,
      show (↑([5, 5, 4, 4, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 5, 5, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done48 : Done 1 4 0 4 2 (↑([5, 7] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 5, 7] : List ℕ)) (V:=↑([4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 5, 3, 7, 3, 3, 2] : List ℕ) ([5, 4, 4, 4, 4, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (7, 4), (7, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 5, 3, 7, 3, 3, 2]) (J:=[5, 4, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (7, 4), (7, 5)]) [5217, 1, 161, 4096, 4192, 227, 4098, 99, 4098, 5219, 3, 67, 2] (by decide)
  rw [show (↑([3, 5, 3, 7, 3, 3, 2] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 5, 7] : List ℕ)) by decide,
      show (↑([5, 4, 4, 4, 4, 5] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 5, 7] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (7, 4), (7, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done49 : Done 1 4 0 4 2 (↑([6, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 6, 6] : List ℕ)) (V:=↑([4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 6, 2, 3, 3, 6, 3] : List ℕ) ([5, 5, 4, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 6, 2, 3, 3, 6, 3]) (J:=[5, 5, 4, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (6, 4), (6, 5)]) [5216, 2, 193, 5120, 4161, 99, 4193, 193, 4096, 1, 4194, 2, 3] (by decide)
  rw [show (↑([3, 6, 2, 3, 3, 6, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 6, 6] : List ℕ)) by decide,
      show (↑([5, 5, 4, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 6, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done50 : Done 1 4 0 3 2 (↑([8] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 3, 8] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([8, 3, 3, 2, 3, 3] : List ℕ) ([5, 5, 4, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (8, 4), (8, 5)] : List (ℕ × ℕ))} := check_sound (I:=[8, 3, 3, 2, 3, 3]) (J:=[5, 5, 4, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (8, 4), (8, 5)]) [5376, 2, 5216, 4194, 4098, 67, 101, 0, 99, 4096, 2] (by decide)
  rw [show (↑([8, 3, 3, 2, 3, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 3, 8] : List ℕ)) by decide,
      show (↑([5, 5, 4, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 3, 8] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (8, 4), (8, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done51 : Done 1 3 1 4 2 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 4, 5, 6] : List ℕ)) (V:=↑([4, 4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 2, 6, 3, 3, 5, 3] : List ℕ) ([5, 4, 4, 4, 4, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 2, 6, 3, 3, 5, 3]) (J:=[5, 4, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [5248, 2, 4161, 195, 1, 4096, 4193, 97, 4096, 161, 0, 5120, 97] (by decide)
  rw [show (↑([4, 2, 6, 3, 3, 5, 3] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 4, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 4, 4, 4, 5] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 4, 5, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done52 : Done 1 3 1 3 2 (↑([7] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 4, 7] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 3, 7, 3, 3, 2] : List ℕ) ([5, 4, 5, 4, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 3, 7, 3, 3, 2]) (J:=[5, 4, 5, 4, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)]) [5248, 2, 4193, 225, 5120, 97, 4096, 4193, 67, 5, 2] (by decide)
  rw [show (↑([4, 3, 7, 3, 3, 2] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 4, 7] : List ℕ)) by decide,
      show (↑([5, 4, 5, 4, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 4, 7] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (7, 4), (7, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done53 : Done 1 3 0 3 2 (↑([5, 6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 3, 5, 6] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([3, 5, 3, 3, 6, 2] : List ℕ) ([5, 4, 4, 5, 4] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[3, 5, 3, 3, 6, 2]) (J:=[5, 4, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [5216, 2, 161, 4096, 4193, 97, 5120, 195, 1, 4160, 1] (by decide)
  rw [show (↑([3, 5, 3, 3, 6, 2] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 3, 5, 6] : List ℕ)) by decide,
      show (↑([5, 4, 4, 5, 4] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 3, 5, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem done54 : Done 1 2 2 3 2 (↑([6] : List ℕ)) := by
  refine extend (U:=↑([2, 3, 3, 4, 4, 6] : List ℕ)) (V:=↑([4, 4, 4, 5, 5] : List ℕ)) ?_ (by decide) (by decide)
  have w0 : Chunk ([4, 2, 6, 3, 3, 4] : List ℕ) ([5, 4, 4, 4, 5] : List ℕ) {q | q ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))} := check_sound (I:=[4, 2, 6, 3, 3, 4]) (J:=[5, 4, 4, 4, 5]) (Q:=[(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)]) [5249, 1, 4160, 195, 1, 4096, 4193, 97, 5120, 129, 0] (by decide)
  rw [show (↑([4, 2, 6, 3, 3, 4] : List ℕ) : Multiset ℕ) = (↑([2, 3, 3, 4, 4, 6] : List ℕ)) by decide,
      show (↑([5, 4, 4, 4, 5] : List ℕ) : Multiset ℕ) = (↑([4, 4, 4, 5, 5] : List ℕ)) by decide] at w0
  have all : ∀ a ∈ ([2, 3, 3, 4, 4, 6] : List ℕ), ∀ b ∈ ([4, 4, 4, 5, 5] : List ℕ), (a,b) ∈ ([(2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ)) := by decide
  intro a ha b hb
  rcases all a (Multiset.mem_coe.mp ha) b (Multiset.mem_coe.mp hb) with m
  · exact ⟨_,w0,m⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case0 : T 3 2 2 4 (↑([3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5] : List ℕ)) := by
  exact build (X:=axis 157031759161390038347178477007484467377741912413655007298595 0) (Y:=axis 157031759161390038347178477007484467377741912413655007298595 2)
    (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3]) (B:=[4, 5, 5])
    (e:=10) (u:=171671843336729019699255379151594113154196442884) (v:=165965379827104050780784683227987471986558247684) (ranks:=2183201888)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case1 : T 3 2 3 4 (↑([2, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5] : List ℕ)) := by
  exact build (X:=axis 157080799065465799185149766822011318888066243382092182389825 0) (Y:=axis 157080799065465799185149766822011318888066243382092182389825 2)
    (x:=3) (y:=4) (A:=[2, 3, 3, 3, 3]) (B:=[4, 5, 5])
    (e:=10) (u:=171671843336729019699269943038767968416411160324) (v:=165965379827104050780784683227987471986558247684) (ranks:=2183171136)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case2 : T 3 2 3 5 (↑([2, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 5] : List ℕ)) := by
  exact build (X:=axis 56549091491173057254749999437709237821623378580402761467971 0) (Y:=axis 56549091491173057254749999437709237821623378580402761467971 2)
    (x:=3) (y:=5) (A:=[2, 3, 3, 3, 3]) (B:=[4, 4, 5])
    (e:=10) (u:=171671843336729019699255379149854347234094616324) (v:=165965379827166479154603289991490369985282712324) (ranks:=2183203872)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case3 : T 3 2 0 0 (↑([2, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 5, 5] : List ℕ)) := by
  exact build (X:=axis 157031759161390038347178477007484467377741912413655007298595 0) (Y:=axis 157031759161390038347178477007484467377741912413655007298595 2)
    (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3]) (B:=[4, 5, 5])
    (e:=10) (u:=171671843336729019699255379151594113154196442884) (v:=165965379827104050780784683227987471986558247684) (ranks:=2183201888)
    true true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case4 : T 3 2 0 5 (↑([2, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 5] : List ℕ)) := by
  exact build (X:=axis 56598131395248818092806359925095962362420234826118139578403 0) (Y:=axis 56598131395248818092806359925095962362420234826118139578403 2)
    (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3]) (B:=[4, 4, 5])
    (e:=10) (u:=171671843336729019699255379151594113154196442884) (v:=165965379827166479154603289991490369985282712324) (ranks:=2183201888)
    true false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case5 : T 3 3 2 5 (↑([3, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 4] : List ℕ)) := by
  exact build (X:=axis 106911679711387721811318059384915672378290652719392848117830 0) (Y:=axis 106911679711387721811318059384915672378290652719392848117830 2)
    (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3]) (B:=[4, 4, 4])
    (e:=10) (u:=85790977033825143931703272489836723990236433416) (v:=194621745546938053868434924302565490770955733760) (ranks:=1142981728)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case6 : T 2 3 4 4 (↑([2, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 5] : List ℕ)) := by
  exact build (X:=axis 105392885391813852142105816181482054174824240650608751677446 0) (Y:=axis 105392885391813852142105816181482054174824240650608751677446 2)
    (x:=4) (y:=4) (A:=[2, 3, 3, 3, 3]) (B:=[4, 4, 5])
    (e:=10) (u:=200238404451299701603237146010353110877066369026) (v:=183379733513339012881190113004140474856404817922) (ranks:=1143016480)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case7 : T 2 3 4 0 (↑([2, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 4, 5] : List ℕ)) := by
  exact build (X:=axis 105392885391813852142105816181482054174824240650608751677446 0) (Y:=axis 105392885391813852142105816181482054174824240650608751677446 2)
    (x:=4) (y:=4) (A:=[2, 3, 3, 3, 3]) (B:=[4, 4, 5])
    (e:=10) (u:=200238404451299701603237146010353110877066369026) (v:=183379733513339012881190113004140474856404817922) (ranks:=1143016480)
    false true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case8 : T 4 1 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 324445143073508341175453543960872103730832066683386273703690985557049591980578705079602435 0) (Y:=axis 324445143073508341175453543960872103730832066683386273703690985557049591980578705079602435 2)
    (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866116850301454921453168586339356) (v:=359864756666809415640998546642659327131588642651044142686571768298276406) (ranks:=38552803051648)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case9 : T 4 1 0 0 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 322455850127983177389461132636122056316506820259300064396440212171708846140855036343781635 0) (Y:=axis 322455850127983177389461132636122056316506820259300064396440212171708846140855036343781635 2)
    (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866116850301454921453168586339356) (v:=359864756666809415640998546642659326908239303319144847304372478311465526) (ranks:=38552803051648)
    true true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case10 : T 4 1 2 4 (↑([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 322455850127983177389461132636122056316506820259300064396440212171708846140855036343781635 0) (Y:=axis 322455850127983177389461132636122056316506820259300064396440212171708846140855036343781635 2)
    (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866116850301454921453168586339356) (v:=359864756666809415640998546642659326908239303319144847304372478311465526) (ranks:=38552803051648)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case11 : T 4 1 3 4 (↑([2, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 322333461987772956457994891532658871540376976818519964165844923761638555548956479782422785 0) (Y:=axis 322333461987772956457994891532658871540376976818519964165844923761638555548956479782422785 2)
    (x:=3) (y:=4) (A:=[2, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866112555138521004135823430857756) (v:=359864756666809415640998546642659326908239303319144847304372478311465526) (ranks:=38552803020896)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case12 : T 4 1 3 5 (↑([2, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 320344169042132000582765058700193584583856344568555523462431479196781340989119917136610561 0) (Y:=axis 320344169042132000582765058700193584583856344568555523462431479196781340989119917136610561 2)
    (x:=3) (y:=5) (A:=[2, 3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866112555138521004135823430857756) (v:=359864756666809415640998546642659326908239303318993122388853000504410166) (ranks:=38552803020896)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case13 : T 4 1 0 5 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 324445143073682029309309676222294312602475860802132567118407190061433588891557159228214531 0) (Y:=axis 324445143073682029309309676222294312602475860802132567118407190061433588891557159228214531 2)
    (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5, 5])
    (e:=15) (u:=215222117732034615692790113908667335039866116850301454921453168586339356) (v:=359864756666809415640998461119052061133239855398014167685260257451313206) (ranks:=38552803051648)
    true false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case14 : T 2 3 4 4 (↑([2, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 124962250142223269071529549519296766979415293952658763726948061768298245751844 0) (Y:=axis 124962250142223269071529549519296766979415293952658763726948061768298245751844 2)
    (x:=4) (y:=4) (A:=[2, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5])
    (e:=13) (u:=54830975509242180001209591871626936672426655908570988133096202) (v:=78960181289919891359784223575704093325030461495163939732527882) (ranks:=3336185122848)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case15 : T 2 3 4 0 (↑([2, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 4, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 124962250142223269071529549519296766979415293952658763726948061768298245751844 0) (Y:=axis 124962250142223269071529549519296766979415293952658763726948061768298245751844 2)
    (x:=4) (y:=4) (A:=[2, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5])
    (e:=13) (u:=54830975509242180001209591871626936672426655908570988133096202) (v:=78960181289919891359784223575704093325030461495163939732527882) (ranks:=3336185122848)
    false true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case16 : T 3 3 0 4 (↑([2, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 67124402666404223723648029634960141408234854809177265211351047672967538512006 0) (Y:=axis 67124402666404223723648029634960141408234854809177265211351047672967538512006 2)
    (x:=2) (y:=4) (A:=[3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5])
    (e:=13) (u:=38748649600921359045781435288626560234586447587885008865732880) (v:=62972475869857025442545673892618320299314847875306383379540232) (ranks:=2234559562848)
    true false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case17 : T 4 1 4 4 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 424451205025409679025046191566333609954984393715568125390228372766732226089620681187398349676576803344632607771559299177 0) (Y:=axis 424451205025409679025046191566333609954984393715568125390228372766732226089620681187398349676576803344632607771559299177 2)
    (x:=4) (y:=4) (A:=[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=20) (u:=326254498443504359228732913538385212691813723696100781254706704660566665708738993801739691573254) (v:=644331819076287176961060238350109684021600869082537112584513543368985678770278015259377951775298) (ranks:=3534274645340491808)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case18 : T 4 1 4 5 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 101669970264621790774570953238168644391150496551309966727421441152018094108270011263640361054131374610775024007763856489 0) (Y:=axis 101669970264621790774570953238168644391150496551309966727421441152018094108270011263640361054131374610775024007763856489 2)
    (x:=4) (y:=5) (A:=[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5, 5, 5, 5])
    (e:=20) (u:=326254498443504359228732913538385212691813723696100781254706704660566665708738993801739691573254) (v:=644331819076287176961060238350109683701786765056402617316289685633886899685030994561311970102338) (ranks:=3534274645340491808)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case19 : T 2 3 5 4 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 5392396949022614177174290482751046147771535289724988217134844333275869901741070479551356683914454396182226178410622502406472 0) (Y:=axis 5392396949022614177174290482751046147771535289724988217134844333275869901741070479551356683914454396182226178410622502406472 2)
    (x:=5) (y:=4) (A:=[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=21) (u:=40083983856906535947157879385168921825016537462978608442206596110470421801206779942707136429686927894) (v:=22588690574473922999737441023630531121061281891445200760764927348542005641545623127892558484256010518) (ranks:=149954176567402926112)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case20 : T 2 3 5 5 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([4, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 8036620824183608648667476034577683246623884194909339924453896270484303093149888517639791296417116668303586847736650366225736 0) (Y:=axis 8036620824183608648667476034577683246623884194909339924453896270484303093149888517639791296417116668303586847736650366225736 2)
    (x:=5) (y:=5) (A:=[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[4, 5, 5, 5, 5, 5, 5])
    (e:=21) (u:=40083983856906535947157879385168921825016537462978608442206596110470421801206779942707136429686927894) (v:=22588690574473922999737441023630531121061281891445200760764947790854009117369155411266610756876185878) (ranks:=149954176567402926112)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case21 : T 4 2 0 0 (↑([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 101423674043963656720444802793469758373071210022428817729170937073809870870679107452981179613472464816384583314685495334668544 0) (Y:=axis 101423674043963656720444802793469758373071210022428817729170937073809870870679107452981179613472464816384583314685495334668544 2)
    (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=21) (u:=31341539074661624846853990183008090138411828456005365089646708449457679555283804071747988749365890560) (v:=20933333640221427837431559172003212009227649204496790716436163145366990698679935645027506375734086658) (ranks:=113096717181499051136)
    true true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case22 : T 2 3 2 4 (↑([2, 3, 3] : List ℕ)) (↑([5] : List ℕ)) := by
  exact build (X:=axis 41665182175498841732124230396478561 0) (Y:=axis 41665182175498841732124230396478561 2)
    (x:=2) (y:=4) (A:=[2, 3, 3]) (B:=[5])
    (e:=6) (u:=6521012390465423299957492996) (v:=3115468079551256051613242628) (ranks:=1083456)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case23 : T 2 3 2 5 (↑([2, 3, 3] : List ℕ)) (↑([4] : List ℕ)) := by
  exact build (X:=axis 83203595419880901640390834269489249 0) (Y:=axis 83203595419880901640390834269489249 2)
    (x:=2) (y:=5) (A:=[2, 3, 3]) (B:=[4])
    (e:=6) (u:=6521012390465423299957492996) (v:=2498958284297920944202913028) (ranks:=1083456)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case24 : T 2 3 3 4 (↑([2, 2, 3] : List ℕ)) (↑([5] : List ℕ)) := by
  exact build (X:=axis 41584052537084235050498810068403235 0) (Y:=axis 41584052537084235050498810068403235 2)
    (x:=3) (y:=4) (A:=[2, 2, 3]) (B:=[5])
    (e:=6) (u:=6521012187050767244530420996) (v:=3115468079551256051613242628) (ranks:=1116192)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case25 : T 2 3 3 0 (↑([2, 2, 3] : List ℕ)) (↑([4, 5] : List ℕ)) := by
  exact build (X:=axis 41584052537084235050498810068403235 0) (Y:=axis 41584052537084235050498810068403235 2)
    (x:=3) (y:=4) (A:=[2, 2, 3]) (B:=[5])
    (e:=6) (u:=6521012187050767244530420996) (v:=3115468079551256051613242628) (ranks:=1116192)
    false true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case26 : T 2 3 0 0 (↑([2, 2, 3, 3] : List ℕ)) (↑([4, 5] : List ℕ)) := by
  exact build (X:=axis 41665182174289915912543686082233442 0) (Y:=axis 41665182174289915912543686082233442 2)
    (x:=2) (y:=4) (A:=[2, 3, 3]) (B:=[5])
    (e:=6) (u:=6521012390465417768124026116) (v:=3115468079551256051613242628) (ranks:=1083456)
    true true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case27 : T 2 3 4 4 (↑([2, 2, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 164661536950557623637203405307578219724280399770823906308296605697 0) (Y:=axis 164661536950557623637203405307578219724280399770823906308296605697 2)
    (x:=4) (y:=4) (A:=[2, 2, 3, 3, 3, 3]) (B:=[5, 5, 5])
    (e:=11) (u:=8628763427910932695716288661368183087253543496713730) (v:=10523041020237912861700468475869196564863040561481472) (ranks:=69862525984)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case28 : T 3 3 0 4 (↑([2, 2, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 112257632035974641333261964278450268453761750303152860058460653764 0) (Y:=axis 112257632035974641333261964278450268453761750303152860058460653764 2)
    (x:=2) (y:=4) (A:=[2, 3, 3, 3, 3, 3]) (B:=[5, 5, 5])
    (e:=11) (u:=14279019632584196189312111215489788561551455323102724) (v:=13134744021393488752701336847983208431321183279062538) (ranks:=69828906048)
    true false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case29 : T 3 1 4 4 (↑([2, 2, 3] : List ℕ)) (↑([4, 5] : List ℕ)) := by
  exact build (X:=axis 133562284203420967656091015977178594608162 0) (Y:=axis 133562284203420967656091015977178594608162 2)
    (x:=4) (y:=4) (A:=[2, 2, 3]) (B:=[4, 5])
    (e:=7) (u:=427992401711539642892507514146572) (v:=387512080412159256336634939244558) (ranks:=2197536)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case30 : T 3 2 0 4 (↑([2, 2, 3] : List ℕ)) (↑([4] : List ℕ)) := by
  exact build (X:=axis 42092419367882770689164313696 0) (Y:=axis 42092419367882770689164313696 2)
    (x:=2) (y:=4) (A:=[2, 3]) (B:=[4])
    (e:=5) (u:=56779226888721084318720) (v:=75743197566455538255106) (ranks:=33856)
    true false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case31 : T 3 2 4 0 (↑([2, 2, 2, 3] : List ℕ)) (↑([4, 5, 5] : List ℕ)) := by
  exact build (X:=axis 50002539279778984083513081026399571894946859138 0) (Y:=axis 50002539279778984083513081026399571894946859138 2)
    (x:=4) (y:=4) (A:=[2, 2, 2, 3]) (B:=[5, 5])
    (e:=8) (u:=22669651036903267395585035389445409802) (v:=21294199429618369128227450908104333320) (ranks:=35719200)
    false true (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case32 : T 3 2 4 4 (↑([2, 2, 2, 3] : List ℕ)) (↑([5, 5] : List ℕ)) := by
  exact build (X:=axis 50002539279778984083513081026399571894946859138 0) (Y:=axis 50002539279778984083513081026399571894946859138 2)
    (x:=4) (y:=4) (A:=[2, 2, 2, 3]) (B:=[5, 5])
    (e:=8) (u:=22669651036903267395585035389445409802) (v:=21294199429618369128227450908104333320) (ranks:=35719200)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem case33 : T 3 2 4 5 (↑([2, 2, 2, 3] : List ℕ)) (↑([4, 5] : List ℕ)) := by
  exact build (X:=axis 95674421890225436283426157174490150163637699714 0) (Y:=axis 95674421890225436283426157174490150163637699714 2)
    (x:=4) (y:=5) (A:=[2, 2, 2, 3]) (B:=[4, 5])
    (e:=8) (u:=22669651036903267395585035389445409802) (v:=21294199429611096738108268786502080520) (ranks:=35719200)
    false false (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


variable {x y a b i j k l z : ℕ} {I J A B : Multiset ℕ}

theorem enough {u v : ℕ} (ne : u ≠ v) (e : A = Multiset.replicate i u + Multiset.replicate j v)
    (p : i ≤ I.count u) (r : j ≤ I.count v) : A ≤ I := by
  rw [e]
  refine Multiset.le_iff_count.mpr ?_
  intro w
  by_cases h : w = u
  · subst w; simpa [Multiset.count_replicate,Ne.symm ne] using p
  by_cases h' : w = v
  · subst w; simpa [Multiset.count_replicate,ne] using r
  simp [Multiset.count_replicate,Ne.symm h,Ne.symm h']

theorem unspent (hc : A.count z < I.count z) (hp : a+2 ≤ z) : ∃ t ∈ I-A, a+2 ≤ t := by
  refine ⟨z,Multiset.count_pos.mp ?_,hp⟩
  rw [Multiset.count_sub]
  omega

theorem fresh {s : ℕ} (mx : ∃ t ∈ x ::ₘ I, 6 ≤ t)
    (e : A = Multiset.replicate i 2 + Multiset.replicate j 3)
    (hc : i ≤ I.count 2) (hd : j ≤ I.count 3) (eq : x=s) (hs : s≤5) (h : a≤4) :
    A ≤ I ∧ x=s ∧ ∃ t ∈ I-A, a+2 ≤ t := by
  refine ⟨enough (by decide) e hc hd,eq,?_⟩
  obtain ⟨t,ht,u⟩ := mx
  apply unspent (z:=t) _ (by omega)
  have h₂ : 2 ≠ t := by omega
  have h₃ : 3 ≠ t := by omega
  rw [e]
  simpa [Multiset.count_replicate,h₂,h₃] using
    Multiset.count_pos.mpr ((Multiset.mem_cons.mp ht).resolve_left (by omega))

structure Input (x y : ℕ) (I J : Multiset ℕ) : Prop where
  ih : IH 1 (I.card+J.card)
  hx : 2 ≤ x
  hy : 4 ≤ y
  hi : ∀ z ∈ I, 2 ≤ z
  hj : ∀ z ∈ J, 4 ≤ z
  sx : x+I.sum=2*(I.card+J.card+2)
  sy : y+J.sum=x+I.sum
  mx : ∃ z ∈ x ::ₘ I, 6 ≤ z
  my : y ≤ 5

theorem Input.use {u v : ℕ} (r : Input x y I J)
    (h : T a b u v A B)
    (l : A ≤ I ∧ if u = 0 then a+2 ≤ x else x=u ∧ ∃ z ∈ I-A, a+2 ≤ z)
    (w : B ≤ J ∧ if v = 0 then b+2 ≤ y else y=v ∧ ∃ z ∈ J-B, b+2 ≤ z)
    (bal : let m := A.card + B.card + (if u=0 then 0 else 1) + (if v=0 then 0 else 1)
      0 < m ∧ a + u + A.sum = 2*m ∧ b + v + B.sum = 2*m) : P x y I J :=
  insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) r.ih
    (fun i h => Nat.le_trans (by decide : 1 ≤ 2) (r.hi i h))
    (fun j h => Nat.le_trans (by decide : 1 ≤ 4) (r.hj j h))
    r.sx r.sy h l w bal
set_option maxHeartbeats 2800000 in
theorem region0 (R : Input x y I J)
    (hc : 1 ≤ (x ::ₘ I).count 2) (hd : 5 ≤ (x ::ₘ I).count 3)
    (hq : 3 ≤ (y ::ₘ J).count 4) (hf : 2 ≤ (y ::ₘ J).count 5) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|rfl|big <;>
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case0
      (fresh (i:=0) (j:=5) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case5
      (fresh (i:=0) (j:=5) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=3) (j:=0) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case1
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case2
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case6
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case7
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=3) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case3
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case4
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case3
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case4
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region1 (R : Input x y I J)
    (hc : 1 ≤ (x ::ₘ I).count 2) (hd : 8 ≤ (x ::ₘ I).count 3)
    (hq : 2 ≤ (y ::ₘ J).count 4) (hf : 6 ≤ (y ::ₘ J).count 5) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|rfl|big <;>
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case0
      (fresh (i:=0) (j:=5) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case8
      (fresh (i:=0) (j:=8) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=4) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case1
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case2
      (fresh (i:=1) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case14
      (fresh (i:=1) (j:=6) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=3) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case15
      (fresh (i:=1) (j:=6) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=3) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case16
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=7) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=3) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case4
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case9
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=8) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case4
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region2 (R : Input x y I J)
    (hc : 1 ≤ (x ::ₘ I).count 2) (hd : 12 ≤ (x ::ₘ I).count 3)
    (hq : 1 ≤ (y ::ₘ J).count 4) (hf : 10 ≤ (y ::ₘ J).count 5) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|rfl|big <;>
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case10
      (fresh (i:=0) (j:=8) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=5) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case8
      (fresh (i:=0) (j:=8) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=4) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case11
      (fresh (i:=1) (j:=7) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=5) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case12
      (fresh (i:=1) (j:=7) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=4) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case17
      (fresh (i:=1) (j:=10) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=7) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case18
      (fresh (i:=1) (j:=10) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=6) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case19
      (fresh (i:=1) (j:=11) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=7) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case20
      (fresh (i:=1) (j:=11) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=6) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case21
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=12) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=8) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case13
      ⟨enough (u:=2) (v:=3) (i:=1) (j:=8) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=4) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region3 (R : Input x y I J)
    (hc : 2 ≤ (x ::ₘ I).count 2) (hd : 7 ≤ (x ::ₘ I).count 3)
    (hq : 1 ≤ (y ::ₘ J).count 4) (hf : 6 ≤ (y ::ₘ J).count 5) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|rfl|big <;>
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case22
      (fresh (i:=1) (j:=2) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case23
      (fresh (i:=1) (j:=2) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=0) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case24
      (fresh (i:=2) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case25
      (fresh (i:=2) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case27
      (fresh (i:=2) (j:=4) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=3) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case28
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=3) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case28
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=5) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=3) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region4 (R : Input x y I J)
    (hc : 2 ≤ (x ::ₘ I).count 2) (hd : 2 ≤ (x ::ₘ I).count 3)
    (hq : 2 ≤ (y ::ₘ J).count 4) (hf : 2 ≤ (y ::ₘ J).count 5) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|rfl|big <;>
    rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case22
      (fresh (i:=1) (j:=2) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case23
      (fresh (i:=1) (j:=2) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=0) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case24
      (fresh (i:=2) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case25
      (fresh (i:=2) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case29
      (fresh (i:=2) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case30
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=0) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case30
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=0) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · have ne : x ≠ 2 := by omega
    have ne3 : x ≠ 3 := by omega
    simp [ne,ne3,Ne.symm ne,Ne.symm ne3] at hc hd hq hf
    exact R.use case26
      ⟨enough (u:=2) (v:=3) (i:=2) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region5 (R : Input x y I J)
    (hc : 3 ≤ (x ::ₘ I).count 2) (hd : 1 ≤ (x ::ₘ I).count 3)
    (hq : 3 ≤ (y ::ₘ J).count 4) (hf : 2 ≤ (y ::ₘ J).count 5) (eq : x=4) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  subst x
  rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case31
      (fresh (i:=3) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case33
      (fresh (i:=3) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=1) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=4) (by simp; omega) (by decide)⟩ (by decide)

set_option maxHeartbeats 2800000 in
theorem region6 (R : Input x y I J)
    (hc : 3 ≤ (x ::ₘ I).count 2) (hd : 1 ≤ (x ::ₘ I).count 3)
    (hq : 1 ≤ (y ::ₘ J).count 4) (hf : 4 ≤ (y ::ₘ J).count 5) (eq : x=4) : P x y I J := by
  have hx := R.hx
  have hy := R.hy
  have my := R.my
  simp only [Multiset.count_cons] at hc hd hq hf
  subst x
  rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · simp at hc hd hq hf
    exact R.use case32
      (fresh (i:=3) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=0) (j:=2) (by decide) (by decide) (by omega) (by omega),rfl,unspent (z:=5) (by simp; omega) (by decide)⟩ (by decide)
  · simp at hc hd hq hf
    exact R.use case31
      (fresh (i:=3) (j:=1) R.mx (by decide) (by omega) (by omega) rfl (by decide) (by decide))
      ⟨enough (u:=4) (v:=5) (i:=1) (j:=2) (by decide) (by decide) (by omega) (by omega),by simp <;> omega⟩ (by decide)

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


def Small (c d q : ℕ) : Prop :=
  1 ≤ d ∧ 1 ≤ q ∧
  ((c = 1 ∧ ((q=1 ∧ d≤11) ∨ (q=2 ∧ d≤7) ∨ (3≤q ∧ d≤4))) ∨
   (c = 2 ∧ ((q=1 ∧ d≤6) ∨ (2≤q ∧ d≤1))))

def Count (c d e q p h w : ℕ) : Prop :=
  Small c d q ∧ 1 ≤ p ∧ 1 ≤ h ∧ 2 ≤ w ∧
  c+d+e+h=q+3*p ∧ w+2*p=d+2*c

theorem width {c d e q p h w : ℕ} (r : Count c d e q p h w) :
    w ≤ 5 ∧ (w = 5 → h = 1) := by
  unfold Count Small at r
  omega

theorem trimmed {c d e q p h w : ℕ} (r : Count c d e q p h w) :
    ∃ i j k, Count c d i j p h w ∧ e=i+k ∧ q=j+k ∧
      (k = 0 ∨ 1 ≤ i ∧ 3 ≤ j) ∧ (i ≤ 1 ∨ j ≤ 3) := by
  by_cases he : e ≤ 1 ∨ q ≤ 3
  · exact ⟨e,q,0,r,rfl,rfl,Or.inl rfl,he⟩
  let k := min (e-1) (q-3)
  refine ⟨e-k,q-k,k,?_,?_,?_,?_,?_⟩
  all_goals unfold k
  · unfold Count Small at r ⊢; omega
  all_goals omega

def Given (c d e q p : ℕ) (Z : Multiset ℕ) : Prop :=
    Count c d e q p Z.card (Z.sum - 4*Z.card) → e ≤ 1 ∨ q ≤ 3 →
      Done c d e q (2*p) Z

set_option maxHeartbeats 6000000 in
theorem givenG (c d e q p : ℕ) : Given c d e q p (↑([6] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases be2 : e ≤ 2
  · by_cases bd2 : d ≤ 2
    · by_cases be1 : e ≤ 1
      · by_cases be0 : e ≤ 0
        · have ec : c = 1 := by omega
          have ed : d = 2 := by omega
          have ee : e = 0 := by omega
          have eq : q = 1 := by omega
          have ep : p = 1 := by omega
          rw [ec,ed,ee,eq,ep]
          exact done32
        have ec : c = 1 := by omega
        have ed : d = 2 := by omega
        have ee : e = 1 := by omega
        have eq : q = 2 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done31
      by_cases bc1 : c ≤ 1
      · have ec : c = 1 := by omega
        have ed : d = 2 := by omega
        have ee : e = 2 := by omega
        have eq : q = 3 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done54
      have ec : c = 2 := by omega
      have ed : d = 2 := by omega
      have ee : e = 2 := by omega
      have eq : q = 1 := by omega
      have ep : p = 2 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done9
    by_cases bd4 : d ≤ 4
    · by_cases be1 : e ≤ 1
      · have ec : c = 1 := by omega
        have ed : d = 4 := by omega
        have ee : e = 1 := by omega
        have eq : q = 1 := by omega
        have ep : p = 2 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done29
      have ec : c = 1 := by omega
      have ed : d = 4 := by omega
      have ee : e = 2 := by omega
      have eq : q = 2 := by omega
      have ep : p = 2 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done28
    have ec : c = 1 := by omega
    have ed : d = 6 := by omega
    have ee : e = 2 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done23
  by_cases bp3 : p ≤ 3
  · by_cases bc1 : c ≤ 1
    · by_cases bd4 : d ≤ 4
      · have ec : c = 1 := by omega
        have ed : d = 4 := by omega
        have ee : e = 3 := by omega
        have eq : q = 3 := by omega
        have ep : p = 2 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done42
      have ec : c = 1 := by omega
      have ed : d = 6 := by omega
      have ee : e = 3 := by omega
      have eq : q = 2 := by omega
      have ep : p = 3 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done22
    have ec : c = 2 := by omega
    have ed : d = 4 := by omega
    have ee : e = 3 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done5
  by_cases bc1 : c ≤ 1
  · by_cases bd8 : d ≤ 8
    · have ec : c = 1 := by omega
      have ed : d = 8 := by omega
      have ee : e = 3 := by omega
      have eq : q = 1 := by omega
      have ep : p = 4 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done16
    have ec : c = 1 := by omega
    have ed : d = 10 := by omega
    have ee : e = 4 := by omega
    have eq : q = 1 := by omega
    have ep : p = 5 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done14
  have ec : c = 2 := by omega
  have ed : d = 6 := by omega
  have ee : e = 4 := by omega
  have eq : q = 1 := by omega
  have ep : p = 4 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done0

set_option maxHeartbeats 6000000 in
theorem givenI (c d e q p : ℕ) : Given c d e q p (↑([8] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases bd4 : d ≤ 4
  · by_cases bc1 : c ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 1 := by omega
        have ed : d = 4 := by omega
        have ee : e = 0 := by omega
        have eq : q = 3 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done50
      have ec : c = 1 := by omega
      have ed : d = 4 := by omega
      have ee : e = 1 := by omega
      have eq : q = 4 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done46
    have ec : c = 2 := by omega
    have ed : d = 4 := by omega
    have ee : e = 0 := by omega
    have eq : q = 1 := by omega
    have ep : p = 2 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done6
  by_cases bd6 : d ≤ 6
  · by_cases bc1 : c ≤ 1
    · have ec : c = 1 := by omega
      have ed : d = 6 := by omega
      have ee : e = 0 := by omega
      have eq : q = 2 := by omega
      have ep : p = 2 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done24
    have ec : c = 2 := by omega
    have ed : d = 6 := by omega
    have ee : e = 1 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done1
  by_cases bd8 : d ≤ 8
  · have ec : c = 1 := by omega
    have ed : d = 8 := by omega
    have ee : e = 0 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done17
  have ec : c = 1 := by omega
  have ed : d = 10 := by omega
  have ee : e = 1 := by omega
  have eq : q = 1 := by omega
  have ep : p = 4 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done34

set_option maxHeartbeats 6000000 in
theorem givenFH (c d e q p : ℕ) : Given c d e q p (↑([5, 7] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases bd4 : d ≤ 4
  · by_cases be0 : e ≤ 0
    · have ec : c = 1 := by omega
      have ed : d = 4 := by omega
      have ee : e = 0 := by omega
      have eq : q = 4 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done48
    have ec : c = 1 := by omega
    have ed : d = 4 := by omega
    have ee : e = 1 := by omega
    have eq : q = 5 := by omega
    have ep : p = 1 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done44
  by_cases bc1 : c ≤ 1
  · have ec : c = 1 := by omega
    have ed : d = 10 := by omega
    have ee : e = 0 := by omega
    have eq : q = 1 := by omega
    have ep : p = 4 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done35
  have ec : c = 2 := by omega
  have ed : d = 6 := by omega
  have ee : e = 0 := by omega
  have eq : q = 1 := by omega
  have ep : p = 3 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done2

set_option maxHeartbeats 6000000 in
theorem givenGG (c d e q p : ℕ) : Given c d e q p (↑([6, 6] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases bd4 : d ≤ 4
  · by_cases be0 : e ≤ 0
    · have ec : c = 1 := by omega
      have ed : d = 4 := by omega
      have ee : e = 0 := by omega
      have eq : q = 4 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done49
    have ec : c = 1 := by omega
    have ed : d = 4 := by omega
    have ee : e = 1 := by omega
    have eq : q = 5 := by omega
    have ep : p = 1 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done45
  by_cases bc1 : c ≤ 1
  · have ec : c = 1 := by omega
    have ed : d = 10 := by omega
    have ee : e = 0 := by omega
    have eq : q = 1 := by omega
    have ep : p = 4 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done15
  have ec : c = 2 := by omega
  have ed : d = 6 := by omega
  have ee : e = 0 := by omega
  have eq : q = 1 := by omega
  have ep : p = 3 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done3

set_option maxHeartbeats 6000000 in
theorem givenH (c d e q p : ℕ) : Given c d e q p (↑([7] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases bd3 : d ≤ 3
  · by_cases bd1 : d ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 2 := by omega
        have ed : d = 1 := by omega
        have ee : e = 0 := by omega
        have eq : q = 1 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done12
      by_cases be1 : e ≤ 1
      · have ec : c = 2 := by omega
        have ed : d = 1 := by omega
        have ee : e = 1 := by omega
        have eq : q = 2 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done10
      have ec : c = 2 := by omega
      have ed : d = 1 := by omega
      have ee : e = 2 := by omega
      have eq : q = 3 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done38
    by_cases bc1 : c ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 1 := by omega
        have ed : d = 3 := by omega
        have ee : e = 0 := by omega
        have eq : q = 2 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done30
      have ec : c = 1 := by omega
      have ed : d = 3 := by omega
      have ee : e = 1 := by omega
      have eq : q = 3 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done52
    have ec : c = 2 := by omega
    have ed : d = 3 := by omega
    have ee : e = 1 := by omega
    have eq : q = 1 := by omega
    have ep : p = 2 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done7
  by_cases bd5 : d ≤ 5
  · by_cases bc1 : c ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 1 := by omega
        have ed : d = 5 := by omega
        have ee : e = 0 := by omega
        have eq : q = 1 := by omega
        have ep : p = 2 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done27
      have ec : c = 1 := by omega
      have ed : d = 5 := by omega
      have ee : e = 1 := by omega
      have eq : q = 2 := by omega
      have ep : p = 2 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done25
    have ec : c = 2 := by omega
    have ed : d = 5 := by omega
    have ee : e = 2 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done4
  by_cases bd7 : d ≤ 7
  · by_cases be1 : e ≤ 1
    · have ec : c = 1 := by omega
      have ed : d = 7 := by omega
      have ee : e = 1 := by omega
      have eq : q = 1 := by omega
      have ep : p = 3 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done20
    have ec : c = 1 := by omega
    have ed : d = 7 := by omega
    have ee : e = 2 := by omega
    have eq : q = 2 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done18
  by_cases bd9 : d ≤ 9
  · have ec : c = 1 := by omega
    have ed : d = 9 := by omega
    have ee : e = 2 := by omega
    have eq : q = 1 := by omega
    have ep : p = 4 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done36
  have ec : c = 1 := by omega
  have ed : d = 11 := by omega
  have ee : e = 3 := by omega
  have eq : q = 1 := by omega
  have ep : p = 5 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done33

set_option maxHeartbeats 6000000 in
theorem givenFG (c d e q p : ℕ) : Given c d e q p (↑([5, 6] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases bd3 : d ≤ 3
  · by_cases bc1 : c ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 1 := by omega
        have ed : d = 3 := by omega
        have ee : e = 0 := by omega
        have eq : q = 3 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done53
      have ec : c = 1 := by omega
      have ed : d = 3 := by omega
      have ee : e = 1 := by omega
      have eq : q = 4 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done51
    by_cases bd1 : d ≤ 1
    · by_cases be0 : e ≤ 0
      · have ec : c = 2 := by omega
        have ed : d = 1 := by omega
        have ee : e = 0 := by omega
        have eq : q = 2 := by omega
        have ep : p = 1 := by omega
        rw [ec,ed,ee,eq,ep]
        exact done11
      have ec : c = 2 := by omega
      have ed : d = 1 := by omega
      have ee : e = 1 := by omega
      have eq : q = 3 := by omega
      have ep : p = 1 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done39
    have ec : c = 2 := by omega
    have ed : d = 3 := by omega
    have ee : e = 0 := by omega
    have eq : q = 1 := by omega
    have ep : p = 2 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done8
  by_cases bd5 : d ≤ 5
  · by_cases bc1 : c ≤ 1
    · have ec : c = 1 := by omega
      have ed : d = 5 := by omega
      have ee : e = 0 := by omega
      have eq : q = 2 := by omega
      have ep : p = 2 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done26
    have ec : c = 2 := by omega
    have ed : d = 5 := by omega
    have ee : e = 1 := by omega
    have eq : q = 1 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done37
  by_cases bd7 : d ≤ 7
  · by_cases be0 : e ≤ 0
    · have ec : c = 1 := by omega
      have ed : d = 7 := by omega
      have ee : e = 0 := by omega
      have eq : q = 1 := by omega
      have ep : p = 3 := by omega
      rw [ec,ed,ee,eq,ep]
      exact done21
    have ec : c = 1 := by omega
    have ed : d = 7 := by omega
    have ee : e = 1 := by omega
    have eq : q = 2 := by omega
    have ep : p = 3 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done19
  by_cases bd9 : d ≤ 9
  · have ec : c = 1 := by omega
    have ed : d = 9 := by omega
    have ee : e = 1 := by omega
    have eq : q = 1 := by omega
    have ep : p = 4 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done41
  have ec : c = 1 := by omega
  have ed : d = 11 := by omega
  have ee : e = 2 := by omega
  have eq : q = 1 := by omega
  have ep : p = 5 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done40

set_option maxHeartbeats 6000000 in
theorem givenJ (c d e q p : ℕ) : Given c d e q p (↑([9] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  have ec : c = 1 := by omega
  have ed : d = 11 := by omega
  have ee : e = 0 := by omega
  have eq : q = 1 := by omega
  have ep : p = 4 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done13

set_option maxHeartbeats 6000000 in
theorem givenFFG (c d e q p : ℕ) : Given c d e q p (↑([5, 5, 6] : List ℕ)) := by
  intro h le
  simp [Count,Small] at h
  by_cases be0 : e ≤ 0
  · have ec : c = 1 := by omega
    have ed : d = 4 := by omega
    have ee : e = 0 := by omega
    have eq : q = 5 := by omega
    have ep : p = 1 := by omega
    rw [ec,ed,ee,eq,ep]
    exact done47
  have ec : c = 1 := by omega
  have ed : d = 4 := by omega
  have ee : e = 1 := by omega
  have eq : q = 6 := by omega
  have ep : p = 1 := by omega
  rw [ec,ed,ee,eq,ep]
  exact done43



theorem normalize {M : Multiset ℕ} (low : ∀ z ∈ M, 5 ≤ z)
    (high : ∃ z ∈ M, 6 ≤ z) (b : M.sum ≤ 4*M.card+5) (v : M.sum = 4*M.card+5 → M.card=1) :
    M = (↑([6] : List ℕ)) ∨ M = (↑([7] : List ℕ)) ∨ M = (↑([8] : List ℕ)) ∨
    M = (↑([9] : List ℕ)) ∨ M = (↑([5,6] : List ℕ)) ∨ M = (↑([5,7] : List ℕ)) ∨
    M = (↑([6,6] : List ℕ)) ∨ M = (↑([5,5,6] : List ℕ)) := by
  obtain ⟨z,hz,m⟩ := high
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  have lower (a) (h : a ∈ K) := low a (Multiset.mem_cons_of_mem h)
  simp only [Multiset.card_cons,Multiset.sum_cons] at b v
  have sh (M : Multiset ℕ) (h : ∀ i ∈ M, 5 ≤ i) : 5*M.card ≤ M.sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons i R ih =>
      have u := h _ (Multiset.mem_cons_self _ _)
      specialize ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have le := sh _ lower
  cases K using Multiset.induction_on with
  | empty =>
    simp at b
    rcases show z=6 ∨ z=7 ∨ z=8 ∨ z=9 by omega with rfl|rfl|rfl|rfl <;> decide
  | @cons u R _ =>
    have lu := lower _ (Multiset.mem_cons_self _ _)
    have lr := sh R (fun a h => lower _ (Multiset.mem_cons_of_mem h))
    simp only [Multiset.card_cons,Multiset.sum_cons] at b v le
    cases R using Multiset.induction_on with
    | empty =>
      simp at b v
      rcases show (z=6 ∧ u=5) ∨ (z=7 ∧ u=5) ∨ (z=6 ∧ u=6) by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    | @cons a S _ =>
      have la := lower _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Multiset.card_cons,Multiset.sum_cons] at lr b v
      have s : S=0 := Multiset.card_eq_zero.mp (by omega)
      subst S
      simp at b v
      obtain ⟨rfl,rfl,rfl⟩ : z=6 ∧ u=5 ∧ a=5 := by omega
      decide

theorem finishCount {c d e q p : ℕ} {Z : Multiset ℕ}
    (r : Count c d e q p Z.card (Z.sum - 4*Z.card))
    (low : ∀ z ∈ Z, 5 ≤ z) (high : ∃ z ∈ Z, 6 ≤ z) :
    Pure (upper c d e Z) (lower q (2*p)) := by
  obtain ⟨b,v⟩ := width r
  obtain ⟨i,j,k,ri,he,hq,hk,hij⟩ := trimmed r
  have g : Given c d i j p Z := by
    rcases normalize low high (by omega) (by omega) with l|l|l|l|l|l|l|l <;> rw [l]
    · exact givenG _ _ _ _ _
    · exact givenH _ _ _ _ _
    · exact givenI _ _ _ _ _
    · exact givenJ _ _ _ _ _
    · exact givenFG _ _ _ _ _
    · exact givenFH _ _ _ _ _
    · exact givenGG _ _ _ _ _
    · exact givenFFG _ _ _ _ _
  rw [he,hq]
  exact g ri hij k hk

theorem finishCore {c d q f : ℕ} (R : Input x y I J)
    (small : Small c d q) (cs : 0 < f)
    (cx : c = (x ::ₘ I).count 2) (dx : d = (x ::ₘ I).count 3)
    (qx : q = (y ::ₘ J).count 4) (fx : f = (y ::ₘ J).count 5)
    (even : 2 ∣ f) (up : ∀ z ∈ J, z ≤ 5) : P x y I J := by
  have lp : ∀ z ∈ x ::ₘ I, 2 ≤ z :=
    fun z hz => (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ R.hx) (R.hi z)
  have lq : ∀ z ∈ y ::ₘ J, 4 ≤ z :=
    fun z hz => (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ R.hy) (R.hj z)
  have uq : ∀ z ∈ y ::ₘ J, z ≤ 5 :=
    fun z hz => (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ R.my) (up z)
  obtain ⟨D,hD,ld⟩ := peelLow 2 lp
  obtain ⟨E,hE,le⟩ := peelLow 3 ld
  obtain ⟨Z,hZ,lz⟩ := peelLow 4 le
  obtain ⟨F,hF,lf⟩ := peelLow 4 lq
  have td : D.count 3 = d := by
    rw [dx]
    conv_rhs => rw [hD]
    simp [Multiset.count_replicate]
  have tf : F.count 5 = f := by
    rw [fx]
    conv_rhs => rw [hF]
    simp [Multiset.count_replicate]
  have uf : F = Multiset.replicate f 5 := by
    have hz : F = Multiset.replicate F.card 5 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨rfl,fun i hi => Nat.le_antisymm (uq i ?_) (lf i hi)⟩
      rw [hF]; exact Multiset.mem_add.mpr (.inr hi)
    have len : F.card=f := by
      rw [← tf]
      conv_rhs => rw [hz]
      simp
    rw [len] at hz
    exact hz
  generalize eh : E.count 4 = e at hZ
  have X : x ::ₘ I = upper c d e Z := by
    rw [← cx] at hD
    rw [td] at hE
    rw [hD,hE,hZ]
    rfl
  have Y : y ::ₘ J = lower q f := by
    rw [← qx,uf] at hF
    exact hF
  obtain ⟨p,rfl⟩ := even
  have hi : ∃ z ∈ Z, 6 ≤ z := by
    obtain ⟨z,hz,ge⟩ := R.mx
    rw [X] at hz
    simp only [upper,Multiset.mem_add,Multiset.mem_replicate] at hz
    refine ⟨z,?_,ge⟩
    rcases hz with h|h|h|h
    · omega
    · omega
    · omega
    exact h
  obtain ⟨z,hz,ge⟩ := id hi
  obtain ⟨K,k⟩ := Multiset.exists_cons_of_mem hz
  have cost : 4*K.card ≤ K.sum := by
    have a : ∀ v ∈ K, 4 ≤ v := by
      intro v hv
      have w : v ∈ Z := by rw [k]; exact Multiset.mem_cons_of_mem hv
      exact Nat.le_trans (by decide) (lz _ w)
    clear k
    induction K using Multiset.induction_on with
    | empty => simp
    | @cons v L ih =>
      have g := a _ (Multiset.mem_cons_self _ _)
      specialize ih (fun i hi => a _ (Multiset.mem_cons_of_mem hi))
      simp only [Multiset.sum_cons,Multiset.card_cons]; omega
  have hcx := congrArg Multiset.card X
  have hcy := congrArg Multiset.card Y
  have hsx := congrArg Multiset.sum X
  have hsy := congrArg Multiset.sum Y
  simp [upper,lower] at hcx hcy hsx hsy
  have sx := R.sx
  have sy := R.sy
  have cst : Count c d e q p Z.card (Z.sum - 4*Z.card) := by
    rw [k] at hcx hsx ⊢
    simp only [Multiset.card_cons,Multiset.sum_cons] at hcx hsx ⊢
    exact ⟨small,by omega,by omega,by omega,by omega,by omega⟩
  exact finishCount cst lz hi x y I J X Y

theorem twoCounts (L : Multiset ℕ) : L.count 2 + L.count 3 ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons i L ih =>
    simp only [Multiset.count_cons,Multiset.card_cons]
    split_ifs <;> omega

theorem more (L : Multiset ℕ) (h : ∃ z ∈ L, 6 ≤ z) : L.count 2 + L.count 3 + 1 ≤ L.card := by
  obtain ⟨z,hz,u⟩ := h
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  have := twoCounts K
  simp only [Multiset.count_cons,Multiset.card_cons]
  split_ifs <;> omega

theorem fiveCounts (M : Multiset ℕ) (h : ∀ v ∈ M, 4 ≤ v ∧ v ≤ 5) :
    M.card = M.count 4+M.count 5 ∧ M.sum = 4*M.card+M.count 5 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons v M ih =>
    have g := h v (Multiset.mem_cons_self _ _)
    specialize ih (fun z hz => h _ (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.card_cons,Multiset.count_cons,Multiset.sum_cons]
    split_ifs <;> omega

set_option maxHeartbeats 2500000 in
theorem solve (r : Input x y I J) (up : ∀ j ∈ J, j ≤ 5)
    (tc : 1 ≤ (x ::ₘ I).count 2) (td : 3 ∈ x ::ₘ I)
    (tq : 4 ∈ y ::ₘ J) (tf : 5 ∈ y ::ₘ J)
    (cond : (x ::ₘ I).count 2 ≤ 2 ∨ x = 4) : P x y I J := by
  have d := Multiset.count_pos.mpr td
  have q := Multiset.count_pos.mpr tq
  have f := Multiset.count_pos.mpr tf
  have H := more _ r.mx
  have cap : x = 4 → (x ::ₘ I).count 2 + (x ::ₘ I).count 3 + 2 ≤ (x ::ₘ I).card := by
    rintro rfl
    obtain ⟨z,hz,l⟩ := r.mx
    have := more I ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),l⟩
    simp only [Multiset.card_cons,Multiset.count_cons]
    split_ifs <;> omega
  have z := fiveCounts (y ::ₘ J) (by
    intro v h
    rcases Multiset.mem_cons.mp h with rfl|k
    · exact ⟨r.hy,r.my⟩
    exact ⟨r.hj _ k,up _ k⟩)
  simp only [Multiset.card_cons,Multiset.sum_cons] at H z cap
  have sx := r.sx
  have sy := r.sy
  have even : 2 ∣ (y ::ₘ J).count 5 := by omega
  by_cases a : 3 ≤ (x ::ₘ I).count 2
  · have e := cond.resolve_left (by omega)
    by_cases b : 3 ≤ (y ::ₘ J).count 4
    · exact region5 r a d b (by omega) e
    exact region6 r a d q (by omega) e
  by_cases one : (x ::ₘ I).count 2 = 1
  · by_cases g : 12 ≤ (x ::ₘ I).count 3 ∧ (y ::ₘ J).count 4 = 1
    · exact region2 r tc g.1 q (by omega)
    by_cases h : 8 ≤ (x ::ₘ I).count 3 ∧ (y ::ₘ J).count 4 = 2
    · exact region1 r tc h.1 (by omega) (by omega)
    by_cases l : 5 ≤ (x ::ₘ I).count 3 ∧ 3 ≤ (y ::ₘ J).count 4
    · exact region0 r tc l.1 l.2 (by omega)
    exact finishCore r (by unfold Small; omega) f rfl rfl rfl rfl even up
  by_cases j : 7 ≤ (x ::ₘ I).count 3 ∧ (y ::ₘ J).count 4 = 1
  · exact region3 r (by omega) j.1 q (by omega)
  by_cases k : 2 ≤ (x ::ₘ I).count 3 ∧ 2 ≤ (y ::ₘ J).count 4
  · exact region4 r (by omega) k.1 k.2 (by omega)
  exact finishCore r (by unfold Small; omega) f rfl rfl rfl rfl even up

end G
end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3.G in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro x y I J ih hx hy hi hj sx sy cx d q f cond mx my
  exact solve ⟨ih,hx,hy,hi,hj,sx,sy,mx,my y (Multiset.mem_cons_self _ _)⟩
    (fun z hz => my z (Multiset.mem_cons_of_mem hz)) (Multiset.count_pos.mpr cx) d q f cond
