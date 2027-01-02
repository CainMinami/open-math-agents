import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# One or two fours and a bivalent mark

Use gp4's triangular endings and gp10's path calculus. The opening
strip now takes all the fours. Choose its further labels according to
the two quotas and the size of the marked nontriangle. The isolated
profile with one four and two sixes uses its own closing strip.
-/
namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3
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

def Tag (x : Label) (B : List New) (R : List Ticket) (y : ℕ) (bump : Bool) :=
  ∃ a ∈ blacks B, ∃ b ∈ whites B, a.deg = 2 ∧ b.deg = y ∧
    (a.white,a.name) ≠ x ∧ ((b.white,b.name) == x) = bump ∧
    ∃ e ∈ R, e.1 = a.name ∧ e.2.1 = b.name
instance (x : Label) (B : List New) (R : List Ticket) (y : ℕ) (bump : Bool) :
    Decidable (Tag x B R y bump) := by unfold Tag; infer_instance

theorem tag_raise {x : Label} {B : List New} {R : List Ticket} {y : ℕ} {bump : Bool}
    (n : ℕ) (h : Tag x B R y bump) :
    evidence (B.map (New.raiseBy (inflate x n))) R (2,if bump then n+y else y) := by
  obtain ⟨a,ha,b,hb,ea,eb,na,rfl,w⟩ := h
  let f := New.raiseBy (inflate x n)
  obtain ⟨ma,ca⟩ := List.mem_filter.mp ha
  obtain ⟨mb,cb⟩ := List.mem_filter.mp hb
  refine ⟨f a,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ma,rfl⟩,ca⟩,
    f b,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,mb,rfl⟩,cb⟩,?_,?_,w⟩
  · simp [f,New.raiseBy,inflate,na,ea]
  simp [f,New.raiseBy,inflate,eb]
  split <;> simp

theorem repeat2 {l : ℕ → List Slot} {a : Mask} {k j : ℕ}
    (h : ∀ n, Path (l (n+2)) (l n) a a (Multiset.replicate k 5) (Multiset.replicate j 3) ∅)
    (t : ℕ) :
    Path (l (2*t)) (l 0) a a (Multiset.replicate (k*t) 5) (Multiset.replicate (j*t) 3) ∅ := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    simp only [Nat.mul_succ,Multiset.replicate_add]
    rw [add_comm (Multiset.replicate (k*t) 5),add_comm (Multiset.replicate (j*t) 3)]
    exact (h _).plus ih
theorem tagged {y : ℕ} {bump : Bool} {l m : List Slot} {a b : Mask} {I J : List ℕ} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J)
    (c : Tag x (record L p).add (record L p).emit y bump) :
    Path l m a b I J {(2,if bump then n+y else y)} := by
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
  exact offer (u:=u) run low own (clear_raised d valid) (by
    intro z hz
    obtain rfl : z = (2,if bump then n+y else y) := hz
    exact tag_raise n c)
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


theorem payF {l : ℕ → List Slot} {a : Mask} {k : ℕ}
    (h : ∀ n, Path (l (n+k)) (l n) [0] all8 (Multiset.replicate k 5) (Multiset.replicate (2*k) 3) ∅)
    (lo : 0 ∈ a) (hi : a ⊆ all8) (t : ℕ) :
    Path (l (k*t)) (l 0) a a (Multiset.replicate (k*t) 5) (Multiset.replicate (2*k*t) 3) ∅ := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    simp only [Nat.mul_succ,Multiset.replicate_add]
    rw [add_comm (Multiset.replicate (k*t) 5),add_comm (Multiset.replicate (2*k*t) 3)]
    exact ((h _).restrict (by simpa using lo) hi).plus ih
end Path
namespace Triangle
abbrev Bag := Multiset ℕ
def Three (l m : List Slot) (I : Bag) :=
  Path l m [] all8 I (Multiset.replicate (2*I.card) 3) ∅
def Open3 (l m : List Slot) (a : Mask) (I : Bag) :=
  Path l m a all8 I (Multiset.replicate (2*I.card) 3) ∅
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
abbrev R := ring6 1 2 2 2 3 2
abbrev S := ring6 1 2 3 2 2 2
def Group (r t : ℕ) : Bag := {10*t+(r+6)} + Multiset.replicate (10*t+r) 5
abbrev part : Mask := [1,2,3,4,5]
def Track (l m : List Slot) (a b : Mask) (I : Bag) :=
  Path l m a b I (Multiset.replicate (2*I.card) 3) ∅
def Batch (r t : ℕ) : Bag := {2*t+(r+6)} + Multiset.replicate (2*t+r) 5
theorem batch_eq (r t : ℕ) : Group r t = Batch (r%2) (5*t+r/2) := by
  unfold Group Batch
  rw [show 2*(5*t+r/2)+(r%2+6)=10*t+(r+6) by omega,show 2*(5*t+r/2)+r%2=10*t+r by omega]
theorem track {l m : List Slot} {a b : Mask} {I J K : Bag}
    (h : Path l m a b I J ∅) (e : K = I) (f : Multiset.replicate (2*K.card) 3 = J) :
    Track l m a b K := by
  unfold Track
  rwa [f,e]
theorem twoCBCCC (n : ℕ) : Path (ring6 (n+3) 2 1 2 2 2) (ring6 (n+1) 2 1 2 2 2) [0] all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[5, 5]) (J:=[3, 3, 3, 3]) 4
  exact flex (a:=[0]) (b:=all8) (l:=(ring6 (n+3) 2 1 2 2 2)) (m:=(ring6 (n+1) 2 1 2 2 2).rotate 4) (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 3 2 1 2 2 2) [3232, 2, 3072, 3232, 2, 3072]
    (replacement [0, 32, 32, 35, 35, 37] [96, 97, 105, 106, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem twoCCCBC (n : ℕ) : Path (ring6 (n+3) 2 2 2 1 2) (ring6 (n+1) 2 2 2 1 2) [0] all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[5, 5]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=[0]) (b:=all8) (l:=(ring6 (n+3) 2 2 2 1 2)) (m:=(ring6 (n+1) 2 2 2 1 2).rotate 2) (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 3 2 2 2 1 2) [3232, 3074, 161, 0, 3072, 3076]
    (replacement [0, 32, 32, 37, 34, 36] [96, 97, 111, 112, 108, 109]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem normRRLeft (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+3) 2 1 2 2 2) [1, 2, 3, 4, 5] all8 ([n+6] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+6]) (J:=[3, 3]) 4
  exact flex (a:=[1, 2, 3, 4, 5]) (b:=all8) (l:=(ring6 1 2 2 2 3 2)) (m:=(ring6 (n+3) 2 1 2 2 2).rotate 4) (I:=[n+6]) (J:=[3, 3]) (false,32) n (ring6 1 2 2 2 3 2) [3265, 5, 3076]
    (replacement [32, 32, 2, 3, 4, 34] [97, 98, 2, 3, 102, 103]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem normRRRight : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 4
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem normRR (t : ℕ) : Track R R [1, 2, 3, 4, 5] all8 (Batch 0 t) := by
  have h := Path.payF (a:=all8) (k:=2) (l:=fun n => (ring6 (n+3) 2 1 2 2 2))
    (fun n => twoCBCCC (n+2)) (by decide) (by decide) t
  apply track (((normRRLeft (2*t)).plus h).plus normRRRight)
  all_goals simp only [Batch,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
    Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero]

theorem normSSLeft (n : ℕ) : Path (ring6 1 2 3 2 2 2) (ring6 (n+3) 2 2 2 1 2) [1, 2, 3, 4, 5] all8 ([n+6] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+6]) (J:=[3, 3]) 4
  exact flex (a:=[1, 2, 3, 4, 5]) (b:=all8) (l:=(ring6 1 2 3 2 2 2)) (m:=(ring6 (n+3) 2 2 2 1 2).rotate 4) (I:=[n+6]) (J:=[3, 3]) (false,32) n (ring6 1 2 3 2 2 2) [3265, 5, 3076]
    (replacement [32, 32, 2, 3, 4, 34] [97, 98, 2, 3, 102, 103]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem normSSRight : Path (ring6 3 2 2 2 1 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 2
  have h := @frozen_sound (ring6 3 2 2 2 1 2) ((ring6 1 2 3 2 2 2).rotate 2) all8 all8 [] [] []
    (replacement [4, 5, 0, 1, 2, 3] [4, 5, 0, 1, 2, 3]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem normSS (t : ℕ) : Track S S [1, 2, 3, 4, 5] all8 (Batch 0 t) := by
  have h := Path.payF (a:=all8) (k:=2) (l:=fun n => (ring6 (n+3) 2 2 2 1 2))
    (fun n => twoCCCBC (n+2)) (by decide) (by decide) t
  apply track (((normSSLeft (2*t)).plus h).plus normSSRight)
  all_goals simp only [Batch,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
    Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero]

theorem normSRLeft (n : ℕ) : Path (ring6 1 2 3 2 2 2) (ring6 (n+3) 2 1 2 2 2) [1, 2, 3, 4, 5] all8 ([n+7,5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7,5]) (J:=[3, 3, 3, 3]) 4
  exact flex (a:=[1, 2, 3, 4, 5]) (b:=all8) (l:=(ring6 1 2 3 2 2 2)) (m:=(ring6 (n+3) 2 1 2 2 2).rotate 4) (I:=[n+7,5]) (J:=[3, 3, 3, 3]) (false,32) n (ring6 1 2 3 2 2 2) [3297, 5, 3234, 3074, 1, 3076]
    (replacement [32, 32, 2, 34, 34, 37] [97, 98, 102, 103, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem normSRRight : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 4
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem normSR (t : ℕ) : Track S R [1, 2, 3, 4, 5] all8 (Batch 1 t) := by
  have h := Path.payF (a:=all8) (k:=2) (l:=fun n => (ring6 (n+3) 2 1 2 2 2))
    (fun n => twoCBCCC (n+2)) (by decide) (by decide) t
  apply track (((normSRLeft (2*t)).plus h).plus normSRRight)
  all_goals simp only [Batch,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
    Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals ac_rfl
theorem normRSLeft (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+3) 2 2 2 1 2) [1, 2, 3, 4, 5] all8 ([n+7,5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7,5]) (J:=[3, 3, 3, 3]) 4
  exact flex (a:=[1, 2, 3, 4, 5]) (b:=all8) (l:=(ring6 1 2 2 2 3 2)) (m:=(ring6 (n+3) 2 2 2 1 2).rotate 4) (I:=[n+7,5]) (J:=[3, 3, 3, 3]) (false,32) n (ring6 1 2 2 2 3 2) [3297, 161, 3072, 3, 3072, 3076]
    (replacement [32, 36, 33, 34, 4, 37] [108, 109, 102, 103, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem normRSRight : Path (ring6 3 2 2 2 1 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 2
  have h := @frozen_sound (ring6 3 2 2 2 1 2) ((ring6 1 2 3 2 2 2).rotate 2) all8 all8 [] [] []
    (replacement [4, 5, 0, 1, 2, 3] [4, 5, 0, 1, 2, 3]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem normRS (t : ℕ) : Track R S [1, 2, 3, 4, 5] all8 (Batch 1 t) := by
  have h := Path.payF (a:=all8) (k:=2) (l:=fun n => (ring6 (n+3) 2 2 2 1 2))
    (fun n => twoCCCBC (n+2)) (by decide) (by decide) t
  apply track (((normRSLeft (2*t)).plus h).plus normRSRight)
  all_goals simp only [Batch,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,
    Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals ac_rfl
abbrev From (l m : List Slot) (I : Bag) := Track l m part all8 I
theorem evenR (r t : ℕ) (h : r%2=0) : From R R (Group r t) := by
  rw [batch_eq,h]
  exact normRR _
theorem evenS (r t : ℕ) (h : r%2=0) : From S S (Group r t) := by
  rw [batch_eq,h]
  exact normSS _
theorem oddR (r t : ℕ) (h : r%2=1) : From R S (Group r t) := by
  rw [batch_eq,h]
  exact normRS _
theorem oddS (r t : ℕ) (h : r%2=1) : From S R (Group r t) := by
  rw [batch_eq,h]
  exact normSR _

theorem V4RRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5] : List ℕ) ([3, 4, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5] [3, 4, 3] []
    (replacement [4, 33, 32, 34, 35, 36] [99, 100, 102, 105, 108, 109]) [165, 3076, 4098, 161, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V4SSfixed : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5] : List ℕ) ([4, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5] [4, 3, 3] []
    (replacement [2, 36, 34, 33, 32, 35] [108, 109, 103, 100, 105, 106]) [165, 4100, 165, 3074, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V5RSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 5, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5, 5, 5] [3, 5, 3, 3, 3, 3] []
    (replacement [37, 41, 40, 34, 35, 38] [123, 124, 121, 105, 114, 115]) [165, 3076, 5122, 161, 3072, 161, 3076, 3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V5SRfixed : Path (ring6 1 2 3 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([5, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [5, 5, 5, 5] [5, 3, 3, 3, 3, 3] []
    (replacement [37, 41, 35, 33, 39, 40] [123, 124, 106, 117, 120, 121]) [165, 5124, 3074, 163, 3076, 165, 3076, 165, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V6RRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 (n+5) 1 2 2 2) all8 all8 ([5] : List ℕ) ([3, n+6] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 (n+5) 1 2 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5]) (J:=[3, n+6]) (true,34) n (ring6 1 2 2 2 3 2) [165, 3076, 6146]
    (replacement [32, 34, 2, 3, 4, 33] [102, 103, 2, 3, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem V6RRpay (n : ℕ) : Path (ring6 2 (n+7) 1 2 2 2) (ring6 2 (n+5) 1 2 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 (n+7) 1 2 2 2)) (m:=((ring6 2 (n+5) 1 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 2 7 1 2 2 2) [161, 3072, 161, 3072, 3076, 163, 3076, 165, 3076, 3074]
    (replacement [37, 1, 32, 40, 39, 41] [112, 96, 120, 121, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem V6RRstop : Path (ring6 2 5 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 5 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [5, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3] []
    (replacement [39, 43, 37, 1, 41, 42] [129, 130, 112, 123, 126, 127]) [161, 3072, 161, 3076, 3074, 161, 3076, 165, 3076, 165, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V6SSlift (n : ℕ) : Path (ring6 1 2 3 2 2 2) (ring6 1 (n+5) 3 1 3 2) all8 all8 ([5] : List ℕ) ([n+6] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 2 2 2)) (m:=((ring6 1 (n+5) 3 1 3 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5]) (J:=[n+6]) (true,33) n (ring6 1 2 3 2 2 2) [165, 6148]
    (replacement [4, 33, 32, 1, 2, 3] [99, 100, 97, 1, 2, 3]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem V6SSpay (n : ℕ) : Path (ring6 1 (n+7) 3 1 3 2) (ring6 1 (n+5) 3 1 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 (n+7) 3 1 3 2)) (m:=((ring6 1 (n+5) 3 1 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 1 7 3 1 3 2) [165, 3076, 3076, 161, 3076, 165, 3072, 3074, 165, 3072]
    (replacement [32, 1, 37, 38, 40, 41] [97, 111, 114, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem V6SSstop : Path (ring6 1 5 3 1 3 2) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 5 3 1 3 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [40, 44, 43, 1, 38, 41] [132, 133, 130, 114, 123, 124]) [3074, 163, 3076, 165, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V7RSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 (n+6) 1 2 2 2) all8 all8 ([5] : List ℕ) ([3, n+7] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 (n+6) 1 2 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5]) (J:=[3, n+7]) (true,34) n (ring6 1 2 2 2 3 2) [165, 3076, 7170]
    (replacement [32, 34, 2, 3, 4, 33] [102, 103, 2, 3, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem V7RSpay (n : ℕ) : Path (ring6 2 (n+8) 1 2 2 2) (ring6 2 (n+6) 1 2 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 (n+8) 1 2 2 2)) (m:=((ring6 2 (n+6) 1 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 2 8 1 2 2 2) [161, 3072, 161, 3072, 3076, 163, 3076, 165, 3076, 3074]
    (replacement [37, 1, 32, 40, 39, 41] [112, 96, 120, 121, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem V7RSstop : Path (ring6 2 6 1 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5, 5, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 6 1 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5, 5, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [44, 48, 47, 1, 41, 46] [144, 145, 142, 123, 138, 139]) [161, 3072, 161, 3076, 3074, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3072, 3076, 163, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

theorem V7SRlift (n : ℕ) : Path (ring6 1 2 3 2 2 2) (ring6 1 (n+6) 3 1 3 2) all8 all8 ([5] : List ℕ) ([n+7] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 2 2 2)) (m:=((ring6 1 (n+6) 3 1 3 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5]) (J:=[n+7]) (true,33) n (ring6 1 2 3 2 2 2) [165, 7172]
    (replacement [4, 33, 32, 1, 2, 3] [99, 100, 97, 1, 2, 3]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem V7SRpay (n : ℕ) : Path (ring6 1 (n+8) 3 1 3 2) (ring6 1 (n+6) 3 1 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 (n+8) 3 1 3 2)) (m:=((ring6 1 (n+6) 3 1 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 1 8 3 1 3 2) [165, 3076, 3076, 161, 3076, 165, 3072, 3074, 165, 3072]
    (replacement [32, 1, 37, 38, 40, 41] [97, 111, 114, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem V7SRstop : Path (ring6 1 6 3 1 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 6 3 1 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [5, 5, 5, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [45, 49, 43, 1, 47, 48] [147, 148, 130, 141, 144, 145]) [3074, 163, 3076, 165, 3072, 3076, 165, 3072, 161, 3072, 3076, 163, 3076, 165, 3076, 165, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

def Duo (y : ℕ) (I J : Bag) :=
  Path R R [] all8 I J {(2,y)} ∧ Path R S [] all8 I J {(2,y)}
def Seed (y : ℕ) (A B : Bag) (f t : ℕ) :=
  Duo y ({2}+A+Multiset.replicate f 5) (B+Multiset.replicate t 3)
def Step (I J : Bag) := ∀ (y : ℕ) (K L : Bag), Duo y K L → Duo y (K+I) (L+J)

variable {I J K L : Bag} {y : ℕ} {b : Mask}
theorem extend {p q : List Slot} (a : Path R p [] all8 I J {(2,y)})
    (h : Path p q all8 all8 K L ∅) :
    Path R q [] all8 (I+K) (J+L) {(2,y)} := by
  simpa only [Set.union_empty] using a.append h

theorem along (a : Path R R all8 all8 I J ∅) (h : Path S S all8 all8 I J ∅) :
    Step I J := fun _ _ _ w => ⟨extend w.1 a,extend w.2 h⟩
theorem across (a : Path R S all8 all8 I J ∅) (h : Path S R all8 all8 I J ∅) :
    Step I J := fun _ _ _ w => ⟨extend w.2 h,extend w.1 a⟩

theorem rearrange {p q : List Slot} {D : Demand} (a : Path p q b all8 I J D)
    (e : K=I) (f : L=J) : Path p q b all8 K L D := by rwa [e,f]

theorem extraX (r : ℕ) : Step ({r+6}+Multiset.replicate r 5) (Multiset.replicate (2*r+2) 3) := by
  have h {p q} (a : From p q (Group r 0)) :
      Path p q all8 all8 ({r+6}+Multiset.replicate r 5) (Multiset.replicate (2*r+2) 3) ∅ := by
    unfold From Track at a
    apply rearrange (a.restrict (by decide) (fun _ h => h))
    · simp [Group]
    simp [Group,Nat.mul_add,add_comm]
  by_cases e : r%2 = 0
  · exact along (h (evenR _ _ e)) (h (evenS _ _ e))
  have o : r%2 = 1 := by omega
  exact across (h (oddR _ _ o)) (h (oddS _ _ o))

theorem V4RR : Path R R all8 all8
    (Multiset.replicate (2) 5) ({4}+Multiset.replicate (2) 3) ∅ := by
  apply rearrange V4RRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V4SS : Path S S all8 all8
    (Multiset.replicate (2) 5) ({4}+Multiset.replicate (2) 3) ∅ := by
  apply rearrange V4SSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V5RS : Path R S all8 all8
    (Multiset.replicate (4) 5) ({5}+Multiset.replicate (5) 3) ∅ := by
  apply rearrange V5RSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V5SR : Path S R all8 all8
    (Multiset.replicate (4) 5) ({5}+Multiset.replicate (5) 3) ∅ := by
  apply rearrange V5SRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V6RR (t : ℕ) : Path R R all8 all8
    (Multiset.replicate (4*t+6) 5) ({2*t+6}+Multiset.replicate (6*t+8) 3) ∅ := by
  have h := repeat2 (l:=fun n => (ring6 2 (n+5) 1 2 2 2)) (a:=all8) (k:=4) (j:=6) V6RRpay t
  have a := ((V6RRlift (2*t)).append h).append V6RRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V6SS (t : ℕ) : Path S S all8 all8
    (Multiset.replicate (4*t+6) 5) ({2*t+6}+Multiset.replicate (6*t+8) 3) ∅ := by
  have h := repeat2 (l:=fun n => (ring6 1 (n+5) 3 1 3 2)) (a:=all8) (k:=4) (j:=6) V6SSpay t
  have a := ((V6SSlift (2*t)).append h).append V6SSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V7RS (t : ℕ) : Path R S all8 all8
    (Multiset.replicate (4*t+8) 5) ({2*t+7}+Multiset.replicate (6*t+11) 3) ∅ := by
  have h := repeat2 (l:=fun n => (ring6 2 (n+6) 1 2 2 2)) (a:=all8) (k:=4) (j:=6) V7RSpay t
  have a := ((V7RSlift (2*t)).append h).append V7RSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem V7SR (t : ℕ) : Path S R all8 all8
    (Multiset.replicate (4*t+8) 5) ({2*t+7}+Multiset.replicate (6*t+11) 3) ∅ := by
  have h := repeat2 (l:=fun n => (ring6 1 (n+6) 3 1 3 2)) (a:=all8) (k:=4) (j:=6) V7SRpay t
  have a := ((V7SRlift (2*t)).append h).append V7SRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

def Build (y : ℕ) (A B : Bag) : Prop :=
  ∃ f t, Seed y A B f t ∧ A.sum + 2*B.sum = f + 4 + 6*A.card + 6*B.card ∧
    t + 2 + 4*A.card + 4*B.card = f + A.sum + B.sum

variable {A B : Bag}
theorem Build.more (h : Build y A B) {C D : Bag} {k j : ℕ}
    (s : Step (C+Multiset.replicate k 5) (D+Multiset.replicate j 3))
    (a : C.sum + 2*D.sum = k + 6*C.card + 6*D.card)
    (b : j + 4*C.card + 4*D.card = k + C.sum + D.sum) : Build y (A+C) (B+D) := by
  obtain ⟨f,t,h,u,v⟩ := h
  refine ⟨f+k,t+j,?_,?_,?_⟩
  · unfold Seed at *
    rw [Multiset.replicate_add,Multiset.replicate_add]
    convert s y _ _ h using 1 <;> ac_rfl
  all_goals rw [Multiset.card_add,Multiset.card_add,Multiset.sum_add,Multiset.sum_add]; omega

theorem Build.x (h : Build y A B) (a : ℕ) (ha : 6≤a) : Build y (A+{a}) B := by
  obtain ⟨r,rfl⟩ : ∃ r, a=r+6 := ⟨a-6,by omega⟩
  have z := h.more (C:={r+6}) (D:=0) (k:=r) (j:=2*r+2)
    (by rw [zero_add]; exact extraX r) (by simp <;> omega) (by simp <;> omega)
  simpa using z

theorem Build.xs (h : Build y A B) (L : Bag) (lo : ∀ a ∈ L, 6 ≤ a) : Build y (A+L) B := by
  induction L using Multiset.induction_on with
  | empty => simpa using h
  | @cons a L ih =>
    rw [← Multiset.singleton_add,add_comm ({a} : Bag),← add_assoc]
    exact (ih (fun i e => lo i (Multiset.mem_cons_of_mem e))).x a (lo a (Multiset.mem_cons_self _ _))

theorem Build.face (h : Build y A B) (d : ℕ) (hd : 4≤d) : Build y A (B+{d}) := by
  have go {j k : ℕ} (s : Step (Multiset.replicate k 5) ({d}+Multiset.replicate j 3))
      (a : 2*d=k+6) (b : j+4=k+d) : Build y A (B+{d}) := by
    have z := h.more (C:=0) (D:={d}) (k:=k) (j:=j) (by rwa [zero_add])
      (by simp <;> omega) (by simp <;> omega)
    simpa using z
  by_cases e : d=4
  · subst d
    exact go (along V4RR V4SS) rfl rfl
  by_cases f : d=5
  · subst d
    exact go (across V5RS V5SR) rfl rfl
  obtain ⟨r,u⟩ : ∃ r, d=2*r+6 ∨ d=2*r+7 := ⟨(d-6)/2,by omega⟩
  rcases u with rfl|rfl
  · exact go (along (V6RR r) (V6SS r)) (by omega) (by omega)
  exact go (across (V7RS r) (V7SR r)) (by omega) (by omega)

theorem Build.ys (h : Build y A B) (L : Bag) (lo : ∀ a ∈ L, 4 ≤ a) : Build y A (B+L) := by
  induction L using Multiset.induction_on with
  | empty => simpa using h
  | @cons a L ih =>
    rw [← Multiset.singleton_add,add_comm ({a} : Bag),← add_assoc]
    exact (ih (fun i e => lo i (Multiset.mem_cons_of_mem e))).face a (lo a (Multiset.mem_cons_self _ _))


set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZIRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 1 2 2 (n+2)) [] all8 ([5, 5, 2, 5, 5, 5, 5, 4] : List ℕ) ([4, 3, n+8, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 2, 5, 5, 5, 5, 4]) (J:=[4, 3, n+8, 3, 3, 3, 3, 3, 3, 3]) (true,36) n (ring6 1 2 2 2 3 2) [165, 4100, 3074, 161, 8196, 3074, 67, 163, 0, 3074, 163, 3072, 161, 3074, 3235, 129, 3072, 3076]
    (replacement [46, 49, 47, 48, 44, 36] [147, 148, 144, 145, 133, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14ZIRpay (n : ℕ) : Path (ring6 3 2 1 2 2 (n+4)) (ring6 3 2 1 2 2 (n+2)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 1 2 2 (n+4))) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 3 2 1 2 2 4) [161, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [40, 41, 37, 39, 35, 5] [123, 124, 117, 118, 106, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14ZIRstop : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZIR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({4}+{2*t+8}+Multiset.replicate (6*t+8) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 1 2 2 (n+2))) (a:=all8) (k:=4) (j:=6) start14ZIRpay t
  have a := ((start14ZIRlift (2*t)).append h).append start14ZIRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZISlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+2)) [] all8 ([4, 5, 5, 5, 5, 5, 5, 2] : List ℕ) ([n+8, 3, 3, 3, 3, 3, 4, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+2)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 5, 2]) (J:=[n+8, 3, 3, 3, 3, 3, 4, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 8196, 3074, 161, 3, 3072, 161, 3074, 163, 3072, 3234, 165, 4100, 3074, 3235, 65, 6, 3072]
    (replacement [46, 49, 43, 45, 42, 33] [147, 148, 135, 136, 128, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14ZISpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+4)) (ring6 2 2 1 2 3 (n+2)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+4))) (m:=((ring6 2 2 1 2 3 (n+2)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 4) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14ZISstop : Path (ring6 2 2 1 2 3 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZIS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({4}+{2*t+8}+Multiset.replicate (6*t+8) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+2))) (a:=all8) (k:=4) (j:=6) start14ZISpay t
  have a := ((start14ZISlift (2*t)).append h).append start14ZISstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZJRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+3)) [] all8 ([4, 5, 5, 5, 5, 5, 5, 2] : List ℕ) ([3, n+9, 3, 3, 3, 4, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 5, 2]) (J:=[3, n+9, 3, 3, 3, 4, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 3072, 9220, 161, 0, 3072, 161, 3074, 163, 3072, 4256, 3074, 161, 3076, 3235, 65, 6, 3072]
    (replacement [46, 49, 42, 45, 44, 34] [147, 148, 135, 136, 133, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14ZJRpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+5)) (ring6 2 2 1 2 3 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+5))) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 5) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14ZJRstop : Path (ring6 2 2 1 2 3 3) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 3) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 36, 4, 5, 34, 35] [108, 109, 4, 102, 105, 106]) [161, 3076, 165, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZJR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({4}+{2*t+9}+Multiset.replicate (6*t+11) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+3))) (a:=all8) (k:=4) (j:=6) start14ZJRpay t
  have a := ((start14ZJRlift (2*t)).append h).append start14ZJRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZJSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 1 2 2 (n+3)) [] all8 ([5, 5, 5, 2, 5, 5, 5, 4] : List ℕ) ([3, 4, 3, 3, n+9, 3, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 1 2 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 2, 5, 5, 5, 4]) (J:=[3, 4, 3, 3, n+9, 3, 3, 3, 3, 3]) (true,39) n (ring6 1 2 2 2 3 2) [165, 3076, 4098, 161, 3072, 161, 3076, 9218, 65, 5, 163, 3072, 161, 3074, 3235, 129, 3072, 3076]
    (replacement [46, 49, 47, 48, 44, 39] [147, 148, 144, 145, 133, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14ZJSpay (n : ℕ) : Path (ring6 3 2 1 2 2 (n+5)) (ring6 3 2 1 2 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 1 2 2 (n+5))) (m:=((ring6 3 2 1 2 2 (n+3)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 3 2 1 2 2 5) [161, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [40, 41, 37, 39, 35, 5] [123, 124, 117, 118, 106, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14ZJSstop : Path (ring6 3 2 1 2 2 3) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 3) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 36, 35, 5, 0, 34] [108, 109, 106, 5, 102, 103]) [161, 3072, 3076, 163, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZJS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({4}+{2*t+9}+Multiset.replicate (6*t+11) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 1 2 2 (n+3))) (a:=all8) (k:=4) (j:=6) start14ZJSpay t
  have a := ((start14ZJSlift (2*t)).append h).append start14ZJSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZIRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 (n+2) 3 2) [] all8 ([4, 5, 5, 5, 5, 5, 5, 5, 5, 2] : List ℕ) ([3, n+8, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 2]) (J:=[3, n+8, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 3076, 8194, 161, 3072, 161, 0, 3074, 3234, 165, 3072, 3076, 165, 3072, 161, 5120, 3076, 3237, 161, 3078, 3074, 65, 6]
    (replacement [50, 47, 40, 34, 49, 51] [162, 142, 122, 147, 153, 154]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start15ZIRpay (n : ℕ) : Path (ring6 1 2 2 (n+4) 3 2) (ring6 1 2 2 (n+2) 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 (n+4) 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 2 4 3 2) [165, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [37, 39, 35, 3, 40, 41] [117, 118, 106, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start15ZIRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZIR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({5}+{2*t+8}+Multiset.replicate (6*t+11) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 (n+2) 3 2)) (a:=all8) (k:=4) (j:=6) start15ZIRpay t
  have a := ((start15ZIRlift (2*t)).append h).append start15ZIRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZISlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 (n+2) 2 2) [] all8 ([4, 5, 5, 5, 5, 5, 5, 5, 5, 2] : List ℕ) ([3, n+8, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 2]) (J:=[3, n+8, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 3076, 8194, 161, 163, 3076, 4, 3072, 3234, 165, 3072, 3076, 165, 3072, 161, 5124, 3074, 3234, 167, 3078, 71, 7, 3072]
    (replacement [50, 54, 49, 34, 44, 47] [162, 163, 149, 132, 141, 159]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start15ZISpay (n : ℕ) : Path (ring6 1 2 3 (n+4) 2 2) (ring6 1 2 3 (n+2) 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 (n+4) 2 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 3 4 2 2) [165, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [37, 41, 40, 3, 35, 38] [123, 124, 121, 105, 114, 115]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start15ZISstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZIS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({5}+{2*t+8}+Multiset.replicate (6*t+11) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 (n+2) 2 2)) (a:=all8) (k:=4) (j:=6) start15ZISpay t
  have a := ((start15ZISlift (2*t)).append h).append start15ZISstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZJRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 (n+2) 3 2) [] all8 ([5, 5, 5, 5, 2, 5, 5, 5, 5, 5, 4, 5] : List ℕ) ([5, n+9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 5, 2, 5, 5, 5, 5, 5, 4, 5]) (J:=[5, n+9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [165, 5120, 9220, 163, 3072, 161, 3076, 3233, 3078, 71, 7, 3076, 165, 0, 3072, 161, 3074, 163, 3072, 3235, 3232, 3074, 129, 3078, 3074, 167, 0, 3076]
    (replacement [52, 59, 57, 34, 51, 52] [177, 178, 174, 153, 156, 157]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start15ZJRpay (n : ℕ) : Path (ring6 1 2 2 (n+4) 3 2) (ring6 1 2 2 (n+2) 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 (n+4) 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 2 4 3 2) [165, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [37, 39, 35, 3, 40, 41] [117, 118, 106, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start15ZJRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZJR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+10) 5) ({5}+{2*t+9}+Multiset.replicate (6*t+14) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 (n+2) 3 2)) (a:=all8) (k:=4) (j:=6) start15ZJRpay t
  have a := ((start15ZJRlift (2*t)).append h).append start15ZJRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start15ZJSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+6)) [] all8 ([5, 5, 5, 2, 5] : List ℕ) ([n+9, 5, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+6)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 2, 5]) (J:=[n+9, 5, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [165, 9220, 5122, 161, 3072, 161, 3076, 3140, 167, 0, 3072]
    (replacement [40, 42, 35, 38, 37, 33] [126, 127, 114, 115, 112, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start15ZJSpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+8)) (ring6 2 2 1 2 3 (n+6)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+8))) (m:=((ring6 2 2 1 2 3 (n+6)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 8) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZJSstop : Path (ring6 2 2 1 2 3 6) (ring6 1 2 3 2 2 2) all8 all8 ([5, 4, 5, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 6) ((ring6 1 2 3 2 2 2).rotate 2) all8 all8 [5, 4, 5, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [42, 5, 47, 48, 45, 45] [129, 141, 144, 145, 136, 137]) [161, 3072, 3076, 133, 3072, 161, 3076, 165, 3072, 3074, 165, 0, 3074, 3233, 3076, 165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZJS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+10) 5) ({5}+{2*t+9}+Multiset.replicate (6*t+14) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+6))) (a:=all8) (k:=4) (j:=6) start15ZJSpay t
  have a := ((start15ZJSlift (2*t)).append h).append start15ZJSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start19ZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 2 (n+3)) [] all8 ([5, 5, 5, 4, 5, 5, 2] : List ℕ) ([3, 3, 3, n+9, 3, 3, 3, 3, 3] : List ℕ) {(2,n+9)} := by
  have h := tagged (y:=9) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 2 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 4, 5, 5, 2]) (J:=[3, 3, 3, n+9, 3, 3, 3, 3, 3]) (true,38) n (ring6 1 2 2 2 3 2) [165, 3076, 3074, 161, 3072, 161, 9218, 4, 3074, 131, 3072, 161, 3074, 163, 3072, 3139]
    (replacement [47, 47, 45, 46, 43, 38] [142, 143, 138, 139, 130, 141]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start19ZRpay (n : ℕ) : Path (ring6 1 2 2 2 2 (n+5)) (ring6 1 2 2 2 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 2 (n+5))) (m:=((ring6 1 2 2 2 2 (n+3)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 1 2 2 2 2 5) [165, 3072, 161, 3072, 3076, 163, 3076, 165, 3076, 3074]
    (replacement [32, 40, 39, 41, 37, 5] [120, 121, 123, 124, 112, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start19ZRstop : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 3 2) all8 all8 ([5] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5] [3] []
    (replacement [2, 3, 4, 5, 32, 33] [2, 3, 4, 96, 99, 100]) [165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start19ZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({2*t+9}+Multiset.replicate (6*t+9) 3) {(2,2*t+9)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 2 2 (n+3))) (a:=all8) (k:=4) (j:=6) start19ZRpay t
  have a := ((start19ZRlift (2*t)).append h).append start19ZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start19ZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+2)) [] all8 ([4, 5, 5, 5, 5, 5, 2, 5] : List ℕ) ([n+9, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,n+9)} := by
  have h := tagged (y:=9) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+2)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 2, 5]) (J:=[n+9, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 9220, 3074, 165, 0, 3072, 161, 3074, 163, 3072, 3234, 165, 3076, 3074, 3139, 167, 0, 3072]
    (replacement [47, 49, 43, 45, 42, 33] [147, 148, 135, 136, 128, 141]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start19ZSpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+4)) (ring6 2 2 1 2 3 (n+2)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+4))) (m:=((ring6 2 2 1 2 3 (n+2)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 4) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start19ZSstop : Path (ring6 2 2 1 2 3 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start19ZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({2*t+9}+Multiset.replicate (6*t+9) 3) {(2,2*t+9)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+2))) (a:=all8) (k:=4) (j:=6) start19ZSpay t
  have a := ((start19ZSlift (2*t)).append h).append start19ZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start110ZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+3)) [] all8 ([4, 5, 5, 5, 5, 5, 2, 5] : List ℕ) ([n+10, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,n+10)} := by
  have h := tagged (y:=10) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 2, 5]) (J:=[n+10, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 10244, 3074, 165, 0, 3072, 161, 3074, 163, 3072, 3234, 165, 3072, 3076, 3141, 167, 0, 3072]
    (replacement [47, 49, 43, 44, 42, 33] [147, 148, 132, 133, 128, 141]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start110ZRpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+5)) (ring6 2 2 1 2 3 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+5))) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 5) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start110ZRstop : Path (ring6 2 2 1 2 3 3) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 3) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 34, 4, 5, 35, 36] [102, 103, 4, 105, 108, 109]) [161, 3076, 3074, 163, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start110ZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({2*t+10}+Multiset.replicate (6*t+12) 3) {(2,2*t+10)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+3))) (a:=all8) (k:=4) (j:=6) start110ZRpay t
  have a := ((start110ZRlift (2*t)).append h).append start110ZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start110ZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 (n+3) 2 2 2 2) [] all8 ([5, 5, 5, 5, 5, 4, 5, 5, 2] : List ℕ) ([3, 3, 3, 3, n+10, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,n+10)} := by
  have h := tagged (y:=10) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 (n+3) 2 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 5, 5, 4, 5, 5, 2]) (J:=[3, 3, 3, 3, n+10, 3, 3, 3, 3, 3, 3, 3]) (true,39) n (ring6 1 2 2 2 3 2) [165, 3076, 3074, 161, 3076, 165, 3072, 10242, 1, 161, 3074, 163, 3072, 3203, 3232, 3074, 161, 3078, 3074, 65, 6]
    (replacement [48, 39, 45, 46, 46, 49] [156, 135, 138, 139, 147, 148]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start110ZSpay (n : ℕ) : Path (ring6 1 (n+5) 2 2 2 2) (ring6 1 (n+3) 2 2 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 (n+5) 2 2 2 2)) (m:=((ring6 1 (n+3) 2 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 1 5 2 2 2 2) [165, 3076, 165, 3072, 3076, 165, 3072, 161, 3076, 3074]
    (replacement [32, 1, 37, 40, 39, 41] [97, 111, 120, 121, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start110ZSstop : Path (ring6 1 3 2 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([5] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5] [3] []
    (replacement [4, 33, 32, 1, 2, 3] [99, 100, 97, 1, 2, 3]) [165, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start110ZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({2*t+10}+Multiset.replicate (6*t+12) 3) {(2,2*t+10)} := by
  have h := repeat2 (l:=fun n => (ring6 1 (n+3) 2 2 2 2)) (a:=all8) (k:=4) (j:=6) start110ZSpay t
  have a := ((start110ZSlift (2*t)).append h).append start110ZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start24ZIRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 (n+2) 3 2) [] all8 ([5, 4, 4, 5, 5, 5, 2] : List ℕ) ([3, n+8, 3, 3, 3, 3, 4, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 4, 4, 5, 5, 5, 2]) (J:=[3, n+8, 3, 3, 3, 3, 4, 3]) (true,34) n (ring6 1 2 2 2 3 2) [165, 3076, 8194, 129, 3072, 129, 3076, 165, 3072, 1, 2, 3232, 163, 4096, 3137]
    (replacement [46, 46, 43, 34, 44, 45] [139, 140, 131, 132, 135, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start24ZIRpay (n : ℕ) : Path (ring6 1 2 2 (n+4) 3 2) (ring6 1 2 2 (n+2) 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 (n+4) 3 2)) (m:=((ring6 1 2 2 (n+2) 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 2 4 3 2) [165, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [37, 39, 35, 3, 40, 41] [117, 118, 106, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24ZIRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZIR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({4}+{2*t+8}+Multiset.replicate (6*t+6) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 (n+2) 3 2)) (a:=all8) (k:=4) (j:=6) start24ZIRpay t
  have a := ((start24ZIRlift (2*t)).append h).append start24ZIRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start24ZISlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 (n+2) 2 2 1 2) [] all8 ([4, 5, 4, 5, 5, 5, 2] : List ℕ) ([n+8, 3, 3, 3, 3, 3, 3, 4] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 (n+2) 2 2 1 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 4, 5, 5, 5, 2]) (J:=[n+8, 3, 3, 3, 3, 3, 3, 4]) (true,33) n (ring6 1 2 2 2 3 2) [133, 8196, 3074, 165, 0, 3072, 129, 3074, 163, 3072, 161, 3074, 3234, 4160, 1]
    (replacement [44, 33, 40, 43, 42, 45] [134, 120, 129, 130, 135, 138]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start24ZISpay (n : ℕ) : Path (ring6 3 (n+4) 2 2 1 2) (ring6 3 (n+2) 2 2 1 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 (n+4) 2 2 1 2)) (m:=((ring6 3 (n+2) 2 2 1 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 3 4 2 2 1 2) [163, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [40, 1, 35, 38, 37, 41] [121, 105, 114, 115, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24ZISstop : Path (ring6 3 2 2 2 1 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 2 2 1 2) ((ring6 1 2 3 2 2 2).rotate 2) all8 all8 [] [] []
    (replacement [4, 5, 0, 1, 2, 3] [4, 5, 0, 1, 2, 3]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZIS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({4}+{2*t+8}+Multiset.replicate (6*t+6) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 3 (n+2) 2 2 1 2)) (a:=all8) (k:=4) (j:=6) start24ZISpay t
  have a := ((start24ZISlift (2*t)).append h).append start24ZISstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start24ZJRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 3 1 2 (n+4)) [] all8 ([4, 5, 2, 5, 5, 4] : List ℕ) ([4, n+9, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 3 1 2 (n+4)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 2, 5, 5, 4]) (J:=[4, n+9, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 4096, 9220, 163, 67, 5, 3072, 161, 3074, 163, 3072, 3200]
    (replacement [41, 43, 43, 42, 39, 34] [129, 130, 131, 127, 118, 123]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start24ZJRpay (n : ℕ) : Path (ring6 2 2 3 1 2 (n+6)) (ring6 2 2 3 1 2 (n+4)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 3 1 2 (n+6))) (m:=((ring6 2 2 3 1 2 (n+4)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 3 1 2 6) [3074, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3076]
    (replacement [37, 41, 40, 39, 33, 5] [123, 124, 121, 118, 100, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24ZJRstop : Path (ring6 2 2 3 1 2 4) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 3 1 2 4) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5, 5] [3, 3, 3, 3, 3] []
    (replacement [35, 36, 33, 5, 38, 39] [108, 109, 100, 114, 117, 118]) [3074, 161, 3076, 165, 3072, 3076, 165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZJR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({4}+{2*t+9}+Multiset.replicate (6*t+9) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 3 1 2 (n+4))) (a:=all8) (k:=4) (j:=6) start24ZJRpay t
  have a := ((start24ZJRlift (2*t)).append h).append start24ZJRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start24ZJSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 (n+3) 2 2 3 1) [] all8 ([4, 4, 5, 5, 5, 5, 5, 2] : List ℕ) ([n+9, 3, 3, 3, 3, 3, 3, 4, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 (n+3) 2 2 3 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 4, 5, 5, 5, 5, 5, 2]) (J:=[n+9, 3, 3, 3, 3, 3, 3, 4, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 9220, 3074, 133, 0, 3072, 161, 1, 3232, 3232, 165, 3074, 3076, 4257, 3078, 67, 7]
    (replacement [40, 33, 42, 46, 45, 45] [122, 126, 138, 139, 136, 144]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start24ZJSpay (n : ℕ) : Path (ring6 2 (n+5) 2 2 3 1) (ring6 2 (n+3) 2 2 3 1) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 (n+5) 2 2 3 1)) (m:=((ring6 2 (n+3) 2 2 3 1).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,1) n (ring6 2 5 2 2 3 1) [3076, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3076]
    (replacement [33, 1, 37, 41, 40, 39] [100, 111, 123, 124, 121, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24ZJSstop : Path (ring6 2 3 2 2 3 1) (ring6 1 2 3 2 2 2) all8 all8 ([5] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 3 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5] [3, 3] []
    (replacement [4, 34, 33, 1, 2, 3] [102, 103, 100, 1, 2, 3]) [3076, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZJS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({4}+{2*t+9}+Multiset.replicate (6*t+9) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 2 (n+3) 2 2 3 1)) (a:=all8) (k:=4) (j:=6) start24ZJSpay t
  have a := ((start24ZJSlift (2*t)).append h).append start24ZJSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZIRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+3)) [] all8 ([4, 5, 4, 5, 5, 5, 2] : List ℕ) ([3, n+8, 3, 5, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 4, 5, 5, 5, 2]) (J:=[3, n+8, 3, 5, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 3076, 8194, 165, 3076, 131, 0, 5120, 163, 3233, 161, 3076, 3141, 6, 3072]
    (replacement [40, 46, 41, 43, 42, 34] [138, 139, 129, 130, 127, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start25ZIRpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+5)) (ring6 2 2 1 2 3 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+5))) (m:=((ring6 2 2 1 2 3 (n+3)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 5) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start25ZIRstop : Path (ring6 2 2 1 2 3 3) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 3) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 34, 4, 5, 35, 36] [102, 103, 4, 105, 108, 109]) [161, 3076, 3074, 163, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZIR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({5}+{2*t+8}+Multiset.replicate (6*t+9) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+3))) (a:=all8) (k:=4) (j:=6) start25ZIRpay t
  have a := ((start25ZIRlift (2*t)).append h).append start25ZIRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZISlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 (n+2) 2 2) [] all8 ([4, 5, 5, 5, 5, 5, 4, 5, 2] : List ℕ) ([3, 3, n+8, 3, 3, 5, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 4, 5, 2]) (J:=[3, 3, n+8, 3, 3, 5, 3, 3, 3, 3, 3]) (true,37) n (ring6 1 2 2 2 3 2) [133, 3076, 3074, 165, 0, 8194, 2, 161, 3232, 3232, 5122, 3235, 129, 3078, 3074, 167, 3078, 3074, 65, 6]
    (replacement [47, 42, 40, 37, 43, 48] [153, 127, 122, 129, 144, 145]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start25ZISpay (n : ℕ) : Path (ring6 1 2 3 (n+4) 2 2) (ring6 1 2 3 (n+2) 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 (n+4) 2 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 3 4 2 2) [165, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [37, 41, 40, 3, 35, 38] [123, 124, 121, 105, 114, 115]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start25ZISstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZIS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({5}+{2*t+8}+Multiset.replicate (6*t+9) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 (n+2) 2 2)) (a:=all8) (k:=4) (j:=6) start25ZISpay t
  have a := ((start25ZISlift (2*t)).append h).append start25ZISstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZJRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 3 1 2 (n+4)) [] all8 ([4, 5, 5, 5, 5, 5, 2, 4] : List ℕ) ([n+9, 3, 3, 3, 3, 3, 3, 5, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 3 1 2 (n+4)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 5, 2, 4]) (J:=[n+9, 3, 3, 3, 3, 3, 3, 5, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 9216, 161, 3072, 3074, 161, 3, 3074, 3232, 3074, 161, 3076, 163, 5120, 65, 5, 3202]
    (replacement [44, 48, 48, 45, 42, 33] [144, 145, 146, 141, 127, 132]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start25ZJRpay (n : ℕ) : Path (ring6 2 2 3 1 2 (n+6)) (ring6 2 2 3 1 2 (n+4)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 3 1 2 (n+6))) (m:=((ring6 2 2 3 1 2 (n+4)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 3 1 2 6) [3074, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3076]
    (replacement [37, 41, 40, 39, 33, 5] [123, 124, 121, 118, 100, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start25ZJRstop : Path (ring6 2 2 3 1 2 4) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 3 1 2 4) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5, 5] [3, 3, 3, 3, 3] []
    (replacement [35, 37, 33, 5, 38, 39] [111, 112, 100, 114, 117, 118]) [3074, 161, 3076, 165, 3076, 3074, 163, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZJR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+8) 5) ({5}+{2*t+9}+Multiset.replicate (6*t+12) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 3 1 2 (n+4))) (a:=all8) (k:=4) (j:=6) start25ZJRpay t
  have a := ((start25ZJRlift (2*t)).append h).append start25ZJRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZJSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+5)) [] all8 ([5, 4, 5, 5, 5, 2] : List ℕ) ([3, n+9, 5, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := tagged (y:=5) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+5)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 4, 5, 5, 5, 2]) (J:=[3, n+9, 5, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [165, 3076, 9218, 129, 5120, 161, 3072, 161, 3076, 3235, 65, 6, 3072]
    (replacement [41, 44, 37, 40, 39, 34] [132, 133, 120, 121, 118, 123]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start25ZJSpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+7)) (ring6 2 2 1 2 3 (n+5)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+7))) (m:=((ring6 2 2 1 2 3 (n+5)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 7) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZJSstop : Path (ring6 2 2 1 2 3 5) (ring6 1 2 3 2 2 2) all8 all8 ([4, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 5) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [4, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3] []
    (replacement [38, 43, 42, 42, 40, 41] [129, 130, 127, 128, 123, 124]) [129, 3076, 165, 3074, 4, 3072, 161, 3074, 163, 3072, 3235, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZJS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+8) 5) ({5}+{2*t+9}+Multiset.replicate (6*t+12) 3) {(2,5)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+5))) (a:=all8) (k:=4) (j:=6) start25ZJSpay t
  have a := ((start25ZJSlift (2*t)).append h).append start25ZJSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start29ZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 2 (n+3)) [] all8 ([4, 5, 4, 5, 5, 2] : List ℕ) ([3, n+9, 3, 3, 3, 3, 3] : List ℕ) {(2,n+9)} := by
  have h := tagged (y:=9) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 2 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 4, 5, 5, 2]) (J:=[3, n+9, 3, 3, 3, 3, 3]) (true,34) n (ring6 1 2 2 2 3 2) [133, 3076, 9218, 161, 131, 3074, 1, 3074, 161, 3074, 163, 3072, 3139]
    (replacement [44, 44, 42, 43, 40, 34] [133, 134, 129, 130, 121, 132]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start29ZRpay (n : ℕ) : Path (ring6 1 2 2 2 2 (n+5)) (ring6 1 2 2 2 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 2 (n+5))) (m:=((ring6 1 2 2 2 2 (n+3)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 1 2 2 2 2 5) [165, 3072, 161, 3072, 3076, 163, 3076, 165, 3076, 3074]
    (replacement [32, 40, 39, 41, 37, 5] [120, 121, 123, 124, 112, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start29ZRstop : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 3 2) all8 all8 ([5] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5] [3] []
    (replacement [2, 3, 4, 5, 32, 33] [2, 3, 4, 96, 99, 100]) [165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start29ZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({2*t+9}+Multiset.replicate (6*t+7) 3) {(2,2*t+9)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 2 2 (n+3))) (a:=all8) (k:=4) (j:=6) start29ZRpay t
  have a := ((start29ZRlift (2*t)).append h).append start29ZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start29ZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 3 1 2 (n+3)) [] all8 ([4, 5, 5, 2, 5, 4] : List ℕ) ([3, 3, n+9, 3, 3, 3] : List ℕ) {(2,n+9)} := by
  have h := tagged (y:=9) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 3 1 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 2, 5, 4]) (J:=[3, 3, n+9, 3, 3, 3]) (true,37) n (ring6 1 2 2 2 3 2) [133, 3072, 161, 3076, 4, 9216, 2, 161, 3137, 163, 3072, 3200]
    (replacement [41, 43, 43, 42, 39, 37] [129, 130, 131, 127, 118, 123]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start29ZSpay (n : ℕ) : Path (ring6 2 2 3 1 2 (n+5)) (ring6 2 2 3 1 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 3 1 2 (n+5))) (m:=((ring6 2 2 3 1 2 (n+3)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 3 1 2 5) [3074, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3076]
    (replacement [37, 41, 40, 39, 33, 5] [123, 124, 121, 118, 100, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start29ZSstop : Path (ring6 2 2 3 1 2 3) (ring6 1 2 3 2 2 2) all8 all8 ([5] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 3 1 2 3) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5] [3, 3] []
    (replacement [2, 34, 33, 5, 0, 1] [102, 103, 100, 5, 0, 1]) [3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start29ZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({2*t+9}+Multiset.replicate (6*t+7) 3) {(2,2*t+9)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 3 1 2 (n+3))) (a:=all8) (k:=4) (j:=6) start29ZSpay t
  have a := ((start29ZSlift (2*t)).append h).append start29ZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start210ZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 2 (n+3) 2 1) [] all8 ([4, 5, 5, 5, 5, 2, 5, 4] : List ℕ) ([n+10, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,n+10)} := by
  have h := tagged (y:=10) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 2 (n+3) 2 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 2, 5, 4]) (J:=[n+10, 3, 3, 3, 3, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 10240, 3076, 161, 161, 3074, 4, 3072, 3235, 161, 3076, 3074, 65, 4, 163, 3074, 3201]
    (replacement [48, 48, 46, 33, 40, 47] [145, 146, 139, 120, 141, 144]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start210ZRpay (n : ℕ) : Path (ring6 3 2 2 (n+5) 2 1) (ring6 3 2 2 (n+3) 2 1) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 2 (n+5) 2 1)) (m:=((ring6 3 2 2 (n+3) 2 1).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 3 2 2 5 2 1) [3076, 165, 3072, 161, 3076, 3074, 161, 3076, 165, 3072]
    (replacement [40, 41, 38, 3, 33, 36] [123, 124, 115, 99, 108, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start210ZRstop : Path (ring6 3 2 2 3 2 1) (ring6 1 2 2 2 3 2) all8 all8 ([5] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 2 3 2 1) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5] [3, 3] []
    (replacement [0, 1, 2, 3, 33, 34] [0, 1, 2, 99, 102, 103]) [3076, 165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start210ZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({2*t+10}+Multiset.replicate (6*t+10) 3) {(2,2*t+10)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 2 (n+3) 2 1)) (a:=all8) (k:=4) (j:=6) start210ZRpay t
  have a := ((start210ZRlift (2*t)).append h).append start210ZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start210ZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 1 3 (n+4)) [] all8 ([4, 5, 5, 2, 5, 4] : List ℕ) ([3, 3, n+10, 3, 3, 3] : List ℕ) {(2,n+10)} := by
  have h := tagged (y:=10) (bump:=true) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 1 3 (n+4)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 2, 5, 4]) (J:=[3, 3, n+10, 3, 3, 3]) (true,37) n (ring6 1 2 2 2 3 2) [133, 3072, 161, 3074, 1, 10242, 2, 161, 3136, 161, 3074, 3200]
    (replacement [39, 43, 43, 42, 41, 37] [129, 130, 131, 127, 124, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start210ZSpay (n : ℕ) : Path (ring6 1 2 3 1 3 (n+6)) (ring6 1 2 3 1 3 (n+4)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 1 3 (n+6))) (m:=((ring6 1 2 3 1 3 (n+4)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 1 2 3 1 3 6) [165, 3072, 3074, 165, 3076, 3074, 161, 3076, 165, 3076]
    (replacement [32, 41, 40, 39, 38, 5] [123, 124, 121, 118, 115, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start210ZSstop : Path (ring6 1 2 3 1 3 4) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 1 3 4) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5, 5] [3, 3, 3, 3, 3] []
    (replacement [35, 39, 38, 5, 33, 36] [117, 118, 115, 99, 108, 109]) [3074, 163, 3072, 161, 3076, 3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start210ZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({2*t+10}+Multiset.replicate (6*t+10) 3) {(2,2*t+10)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 1 3 (n+4))) (a:=all8) (k:=4) (j:=6) start210ZSpay t
  have a := ((start210ZSlift (2*t)).append h).append start210ZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 1 2 2 (n+2)) [] all8 ([5, 5, 5, 5, 5, 2, 5, 4] : List ℕ) ([6, 3, 3, 3, 3, 3, 3, n+6, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 5, 5, 2, 5, 4]) (J:=[6, 3, 3, 3, 3, 3, 3, n+6, 3, 3]) (true,44) n (ring6 1 2 2 2 3 2) [165, 6148, 3074, 161, 3076, 3074, 161, 3076, 163, 0, 3072, 3232, 6146, 65, 165, 0, 3072, 3203]
    (replacement [49, 49, 46, 48, 43, 44] [148, 149, 144, 145, 132, 147]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16ZGRpay (n : ℕ) : Path (ring6 3 2 1 2 2 (n+4)) (ring6 3 2 1 2 2 (n+2)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 1 2 2 (n+4))) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 3 2 1 2 2 4) [161, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [40, 41, 37, 39, 35, 5] [123, 124, 117, 118, 106, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16ZGRstop : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({6}+{2*t+6}+Multiset.replicate (6*t+8) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 1 2 2 (n+2))) (a:=all8) (k:=4) (j:=6) start16ZGRpay t
  have a := ((start16ZGRlift (2*t)).append h).append start16ZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 (n+2) 2 2) [] all8 ([5, 5, 5, 5, 5, 2, 5, 4] : List ℕ) ([3, 6, 3, 3, 3, 3, n+6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 5, 5, 5, 2, 5, 4]) (J:=[3, 6, 3, 3, 3, 3, n+6, 3, 3, 3]) (true,43) n (ring6 1 2 2 2 3 2) [165, 3072, 161, 6146, 3074, 165, 3074, 161, 3074, 1, 3074, 6305, 65, 3074, 163, 0, 3072, 3202]
    (replacement [43, 49, 49, 43, 46, 48] [147, 148, 149, 138, 144, 145]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16ZGSpay (n : ℕ) : Path (ring6 1 2 3 (n+4) 2 2) (ring6 1 2 3 (n+2) 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 (n+4) 2 2)) (m:=((ring6 1 2 3 (n+2) 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 3 4 2 2) [165, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [37, 41, 40, 3, 35, 38] [123, 124, 121, 105, 114, 115]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16ZGSstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+6) 5) ({6}+{2*t+6}+Multiset.replicate (6*t+8) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 (n+2) 2 2)) (a:=all8) (k:=4) (j:=6) start16ZGSpay t
  have a := ((start16ZGSlift (2*t)).append h).append start16ZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZHRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 (n+4) 3 2) [] all8 ([4, 5, 5, 5, 5, 2] : List ℕ) ([3, 6, n+7, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 (n+4) 3 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 5, 2]) (J:=[3, 6, n+7, 3, 3, 3, 3]) (true,36) n (ring6 1 2 2 2 3 2) [133, 3076, 6146, 161, 7168, 163, 3, 3235, 3232, 3074, 65, 6, 3072]
    (replacement [40, 44, 35, 36, 39, 40] [132, 133, 108, 117, 120, 121]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16ZHRpay (n : ℕ) : Path (ring6 1 2 2 (n+6) 3 2) (ring6 1 2 2 (n+4) 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 (n+6) 3 2)) (m:=((ring6 1 2 2 (n+4) 3 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 2 6 3 2) [165, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [37, 39, 35, 3, 40, 41] [117, 118, 106, 120, 123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16ZHRstop : Path (ring6 1 2 2 4 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 4 3 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5, 5, 5] [3, 3, 3, 3, 3, 3] []
    (replacement [37, 39, 35, 3, 40, 41] [117, 118, 106, 120, 123, 124]) [165, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZHR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({6}+{2*t+7}+Multiset.replicate (6*t+11) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 (n+4) 3 2)) (a:=all8) (k:=4) (j:=6) start16ZHRpay t
  have a := ((start16ZHRlift (2*t)).append h).append start16ZHRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZHSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 1 2 2 (n+3)) [] all8 ([5, 5, 4, 5, 5, 5, 5, 2] : List ℕ) ([n+7, 3, 3, 6, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 1 2 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, 4, 5, 5, 5, 5, 2]) (J:=[n+7, 3, 3, 6, 3, 3, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [165, 7172, 3074, 161, 3072, 6148, 131, 161, 3074, 165, 3072, 161, 3076, 3232, 3074, 69, 7, 3076]
    (replacement [39, 49, 45, 46, 43, 33] [147, 148, 138, 139, 130, 117]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16ZHSpay (n : ℕ) : Path (ring6 3 2 1 2 2 (n+5)) (ring6 3 2 1 2 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 1 2 2 (n+5))) (m:=((ring6 3 2 1 2 2 (n+3)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 3 2 1 2 2 5) [161, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [40, 41, 37, 39, 35, 5] [123, 124, 117, 118, 106, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16ZHSstop : Path (ring6 3 2 1 2 2 3) (ring6 1 2 3 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 3) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 36, 35, 5, 0, 33] [108, 109, 106, 5, 99, 100]) [161, 3076, 3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZHS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4*t+8) 5) ({6}+{2*t+7}+Multiset.replicate (6*t+11) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 1 2 2 (n+3))) (a:=all8) (k:=4) (j:=6) start16ZHSpay t
  have a := ((start16ZHSlift (2*t)).append h).append start16ZHSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26ZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 1 2 2 (n+2)) [] all8 ([4, 5, 5, 2, 5, 5, 4] : List ℕ) ([6, 3, 3, n+6, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 2, 5, 5, 4]) (J:=[6, 3, 3, n+6, 3, 3, 3, 3]) (true,39) n (ring6 1 2 2 2 3 2) [133, 6148, 3074, 161, 3, 3072, 161, 6146, 67, 163, 3074, 3235, 129, 3072, 3076]
    (replacement [43, 46, 44, 45, 41, 39] [138, 139, 135, 136, 124, 129]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26ZGRpay (n : ℕ) : Path (ring6 3 2 1 2 2 (n+4)) (ring6 3 2 1 2 2 (n+2)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 1 2 2 (n+4))) (m:=((ring6 3 2 1 2 2 (n+2)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 3 2 1 2 2 4) [161, 3076, 3074, 161, 3076, 165, 3076, 3074, 163, 3072]
    (replacement [40, 41, 37, 39, 35, 5] [123, 124, 117, 118, 106, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26ZGRstop : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({6}+{2*t+6}+Multiset.replicate (6*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 1 2 2 (n+2))) (a:=all8) (k:=4) (j:=6) start26ZGRpay t
  have a := ((start26ZGRlift (2*t)).append h).append start26ZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26ZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 3 1 2 (n+3)) [] all8 ([4, 5, 5, 5, 2, 4] : List ℕ) ([6, 3, n+6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 3 1 2 (n+3)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, 2, 4]) (J:=[6, 3, n+6, 3, 3, 3]) (true,37) n (ring6 1 2 2 2 3 2) [133, 6148, 3074, 161, 3, 6144, 161, 3232, 3138, 1, 4, 3202]
    (replacement [38, 43, 43, 39, 39, 37] [129, 130, 131, 118, 126, 114]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26ZGSpay (n : ℕ) : Path (ring6 2 2 3 1 2 (n+5)) (ring6 2 2 3 1 2 (n+3)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 3 1 2 (n+5))) (m:=((ring6 2 2 3 1 2 (n+3)).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 3 1 2 5) [3074, 161, 3076, 165, 3076, 165, 3072, 3074, 165, 3076]
    (replacement [37, 41, 40, 39, 33, 5] [123, 124, 121, 118, 100, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26ZGSstop : Path (ring6 2 2 3 1 2 3) (ring6 1 2 3 2 2 2) all8 all8 ([5] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 3 1 2 3) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [5] [3, 3] []
    (replacement [2, 34, 33, 5, 0, 1] [102, 103, 100, 5, 0, 1]) [3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+4) 5) ({6}+{2*t+6}+Multiset.replicate (6*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 3 1 2 (n+3))) (a:=all8) (k:=4) (j:=6) start26ZGSpay t
  have a := ((start26ZGSlift (2*t)).append h).append start26ZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26ZHRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 (n+3) 2 2) [] all8 ([4, 5, 4, 5, 5, 5, 2] : List ℕ) ([n+7, 6, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 (n+3) 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 4, 5, 5, 5, 2]) (J:=[n+7, 6, 3, 3, 3, 3, 3, 3]) (true,33) n (ring6 1 2 2 2 3 2) [133, 7168, 6148, 161, 129, 3072, 161, 3076, 165, 3072, 3232, 3074, 65, 6, 3072]
    (replacement [42, 46, 35, 33, 40, 42] [138, 139, 106, 120, 126, 127]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26ZHRpay (n : ℕ) : Path (ring6 1 2 3 (n+5) 2 2) (ring6 1 2 3 (n+3) 2 2) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 (n+5) 2 2)) (m:=((ring6 1 2 3 (n+3) 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,3) n (ring6 1 2 3 5 2 2) [165, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [37, 41, 40, 3, 35, 38] [123, 124, 121, 105, 114, 115]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26ZHRstop : Path (ring6 1 2 3 3 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 3 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [5, 5] [3, 3, 3] []
    (replacement [32, 34, 2, 3, 35, 36] [102, 103, 2, 105, 108, 109]) [165, 3076, 3074, 163, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZHR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({6}+{2*t+7}+Multiset.replicate (6*t+9) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 (n+3) 2 2)) (a:=all8) (k:=4) (j:=6) start26ZHRpay t
  have a := ((start26ZHRlift (2*t)).append h).append start26ZHRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26ZHSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 3 (n+5)) [] all8 ([4, 5, 5, 2] : List ℕ) ([3, 6, n+7, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 3 (n+5)).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 2]) (J:=[3, 6, n+7, 3]) (true,37) n (ring6 1 2 2 2 3 2) [133, 3076, 6146, 165, 161, 7170, 4, 3138]
    (replacement [35, 39, 39, 34, 36, 37] [117, 118, 119, 108, 114, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26ZHSpay (n : ℕ) : Path (ring6 2 2 1 2 3 (n+7)) (ring6 2 2 1 2 3 (n+5)) all8 all8 ([5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 3 (n+7))) (m:=((ring6 2 2 1 2 3 (n+5)).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (true,5) n (ring6 2 2 1 2 3 7) [161, 3076, 3074, 163, 3072, 161, 3076, 3074, 161, 3076]
    (replacement [35, 38, 37, 41, 40, 5] [114, 115, 123, 124, 121, 105]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26ZHSstop : Path (ring6 2 2 1 2 3 5) (ring6 1 2 3 2 2 2) all8 all8 ([4, 5, 5, 5, 5] : List ℕ) ([3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 5) ((ring6 1 2 3 2 2 2).rotate 2) all8 all8 [4, 5, 5, 5, 5] [3, 3, 3, 3, 3, 3, 3] []
    (replacement [38, 42, 42, 43, 40, 41] [126, 127, 129, 130, 123, 124]) [129, 3072, 3076, 165, 0, 3072, 161, 3074, 163, 3072, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZHS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4*t+6) 5) ({6}+{2*t+7}+Multiset.replicate (6*t+9) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 3 (n+5))) (a:=all8) (k:=4) (j:=6) start26ZHSpay t
  have a := ((start26ZHSlift (2*t)).append h).append start26ZHSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start14GZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 1 (n+4) 2) [] all8 ([5, 2, 5, n+6, 4] : List ℕ) ([6, 4, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 3 1 (n+4) 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 2, 5, n+6, 4]) (J:=[6, 4, 3, 3, 3]) (false,39) n (ring6 1 2 2 2 3 2) [165, 6148, 4098, 65, 5, 2, 161, 3264, 3074, 3202]
    (replacement [38, 41, 41, 39, 39, 40] [123, 124, 125, 118, 120, 121]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14GZGRpay (n : ℕ) : Path (ring6 1 2 3 1 (n+6) 2) (ring6 1 2 3 1 (n+4) 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 3 1 (n+6) 2)) (m:=((ring6 1 2 3 1 (n+4) 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,4) n (ring6 1 2 3 1 6 2) [165, 3076, 3074, 3074, 165, 3076]
    (replacement [32, 37, 36, 35, 4, 33] [111, 112, 109, 106, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14GZGRstop : Path (ring6 1 2 3 1 4 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 1 4 2) ((ring6 1 2 2 2 3 2).rotate 2) all8 all8 [] [3] []
    (replacement [0, 1, 2, 32, 4, 5] [0, 1, 96, 97, 4, 5]) [3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14GZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+6})+Multiset.replicate (2*t+2) 5) ({4}+{6}+Multiset.replicate (4*t+4) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 3 1 (n+4) 2)) (a:=all8) (k:=2) (j:=4) start14GZGRpay t
  have a := ((start14GZGRlift (2*t)).append h).append start14GZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start14GZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14GZGSpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14GZGSstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 3 2 2 2) [0] all8 ([2, 4, 5, 5] : List ℕ) ([4, 6, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 2) [0] all8 [2, 4, 5, 5] [4, 6, 3, 3, 3, 3] [(2,4)]
    (replacement [37, 40, 40, 41, 38, 39] [120, 121, 123, 124, 117, 118]) [4096, 6148, 67, 5, 2, 3200, 163, 3072, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14GZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+6})+Multiset.replicate (2*t+2) 5) ({4}+{6}+Multiset.replicate (4*t+4) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start14GZGSpay t
  have a := ((start14GZGSlift (2*t)).append h).append start14GZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14HZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+4) 2 1 2 3 1) [] all8 ([4, 5, 5, 5, n+7, 2] : List ℕ) ([6, 3, 3, 3, 4, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+4) 2 1 2 3 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, 5, n+7, 2]) (J:=[6, 3, 3, 3, 4, 3, 3]) (false,41) n (ring6 1 2 2 2 3 2) [133, 6144, 3076, 161, 3076, 163, 0, 3072, 4259, 225, 3072, 3140, 1]
    (replacement [41, 42, 35, 33, 40, 43] [126, 127, 106, 120, 129, 132]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14HZGRpay (n : ℕ) : Path (ring6 (n+6) 2 1 2 3 1) (ring6 (n+4) 2 1 2 3 1) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+6) 2 1 2 3 1)) (m:=((ring6 (n+4) 2 1 2 3 1).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 6 2 1 2 3 1) [161, 3076, 3074, 3074, 165, 3076]
    (replacement [0, 33, 32, 37, 36, 35] [99, 100, 111, 112, 109, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14HZGRstop : Path (ring6 4 2 1 2 3 1) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 4 2 1 2 3 1) ((ring6 1 2 2 2 3 2).rotate 2) all8 all8 [] [3] []
    (replacement [2, 3, 4, 32, 0, 1] [2, 3, 96, 97, 0, 1]) [3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14HZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+3) 5) ({4}+{6}+Multiset.replicate (4*t+6) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+4) 2 1 2 3 1)) (a:=all8) (k:=2) (j:=4) start14HZGRpay t
  have a := ((start14HZGRlift (2*t)).append h).append start14HZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14HZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 (n+3) 2 2 2) [] all8 ([5, 4, 5, 5, n+7, 2] : List ℕ) ([6, 3, 3, 3, 3, 4, 3, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 4, 5, 5, n+7, 2]) (J:=[6, 3, 3, 3, 3, 4, 3, 3]) (false,42) n (ring6 1 2 2 2 3 2) [165, 6148, 3074, 129, 3076, 3074, 163, 0, 0, 3233, 225, 4098, 3074, 3139]
    (replacement [45, 45, 42, 44, 41, 43] [136, 137, 132, 133, 129, 135]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start14HZGSpay (n : ℕ) : Path (ring6 1 2 (n+5) 2 2 2) (ring6 1 2 (n+3) 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 (n+5) 2 2 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,2) n (ring6 1 2 5 2 2 2) [165, 3076, 3074, 163, 3076, 3074]
    (replacement [32, 34, 2, 36, 35, 37] [102, 103, 108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start14HZGSstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14HZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+3) 5) ({4}+{6}+Multiset.replicate (4*t+6) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 (n+3) 2 2 2)) (a:=all8) (k:=2) (j:=4) start14HZGSpay t
  have a := ((start14HZGSlift (2*t)).append h).append start14HZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16HZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+3) 2 1 2 2 2) [] all8 ([4, n+7, 5, 2] : List ℕ) ([3, 6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+3) 2 1 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+7, 5, 2]) (J:=[3, 6, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 3076, 6146, 229, 161, 3072, 1, 3074, 3138]
    (replacement [35, 40, 40, 34, 36, 39] [120, 121, 122, 108, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16HZRpay (n : ℕ) : Path (ring6 (n+5) 2 1 2 2 2) (ring6 (n+3) 2 1 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+5) 2 1 2 2 2)) (m:=((ring6 (n+3) 2 1 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 5 2 1 2 2 2) [161, 3076, 3074, 161, 3076, 3074]
    (replacement [0, 33, 32, 36, 35, 37] [99, 100, 108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16HZRstop : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16HZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({6}+Multiset.replicate (4*t+4) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+3) 2 1 2 2 2)) (a:=all8) (k:=2) (j:=4) start16HZRpay t
  have a := ((start16HZRlift (2*t)).append h).append start16HZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16HZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 2 2 1 2 (n+3) 2) [] all8 ([4, n+7, 5, 2] : List ℕ) ([6, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 2 2 1 2 (n+3) 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+7, 5, 2]) (J:=[6, 3, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 6148, 3074, 229, 0, 3072, 161, 3074, 3138]
    (replacement [38, 40, 40, 33, 35, 39] [120, 121, 122, 105, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16HZSpay (n : ℕ) : Path (ring6 2 2 1 2 (n+5) 2) (ring6 2 2 1 2 (n+3) 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 2 2 1 2 (n+5) 2)) (m:=((ring6 2 2 1 2 (n+3) 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,4) n (ring6 2 2 1 2 5 2) [161, 3076, 3074, 163, 3076, 3074]
    (replacement [35, 37, 32, 34, 4, 36] [111, 112, 102, 103, 108, 109]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16HZSstop : Path (ring6 2 2 1 2 3 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 2 2 1 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16HZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({6}+Multiset.replicate (4*t+4) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 2 2 1 2 (n+3) 2)) (a:=all8) (k:=2) (j:=4) start16HZSpay t
  have a := ((start16HZSlift (2*t)).append h).append start16HZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16IZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+3) 2 1 2 2 2) [] all8 ([5, 5, n+8, 4, 2] : List ℕ) ([3, 6, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+3) 2 1 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 5, n+8, 4, 2]) (J:=[3, 6, 3, 3, 3, 3, 3]) (false,38) n (ring6 1 2 2 2 3 2) [165, 3072, 161, 6148, 3074, 3074, 261, 0, 3074, 131, 3072, 3138]
    (replacement [38, 43, 43, 35, 41, 42] [129, 130, 131, 123, 126, 127]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16IZRpay (n : ℕ) : Path (ring6 (n+5) 2 1 2 2 2) (ring6 (n+3) 2 1 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+5) 2 1 2 2 2)) (m:=((ring6 (n+3) 2 1 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 5 2 1 2 2 2) [161, 3076, 3074, 161, 3076, 3074]
    (replacement [0, 33, 32, 36, 35, 37] [99, 100, 108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16IZRstop : Path (ring6 3 2 1 2 2 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 1 2 2 2) ((ring6 1 2 2 2 3 2).rotate 4) all8 all8 [] [] []
    (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16IZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+8})+Multiset.replicate (2*t+2) 5) ({6}+Multiset.replicate (4*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+3) 2 1 2 2 2)) (a:=all8) (k:=2) (j:=4) start16IZRpay t
  have a := ((start16IZRlift (2*t)).append h).append start16IZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16IZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 (n+3) 2 2 2) [] all8 ([5, n+8, 4, 5, 2] : List ℕ) ([3, 6, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, n+8, 4, 5, 2]) (J:=[3, 6, 3, 3, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [165, 3076, 6146, 257, 3072, 129, 3072, 3076, 163, 3, 3074, 3139]
    (replacement [43, 43, 35, 42, 40, 34] [130, 131, 126, 127, 121, 129]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start16IZSpay (n : ℕ) : Path (ring6 1 2 (n+5) 2 2 2) (ring6 1 2 (n+3) 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 (n+5) 2 2 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,2) n (ring6 1 2 5 2 2 2) [165, 3076, 3074, 163, 3076, 3074]
    (replacement [32, 34, 2, 36, 35, 37] [102, 103, 108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start16IZSstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16IZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+8})+Multiset.replicate (2*t+2) 5) ({6}+Multiset.replicate (4*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 (n+3) 2 2 2)) (a:=all8) (k:=2) (j:=4) start16IZSpay t
  have a := ((start16IZSlift (2*t)).append h).append start16IZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start17GZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start17GZRpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start17GZRstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 2 2 3 2) [0] all8 ([5, 2, 5, 4] : List ℕ) ([7, 3, 3, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 2 2 3 2).rotate 2) [0] all8 [5, 2, 5, 4] [7, 3, 3, 3, 3, 3] [(2,7)]
    (replacement [0, 40, 39, 41, 41, 32] [120, 121, 123, 124, 125, 97]) [7172, 3074, 161, 3076, 3074, 65, 4, 163, 3074, 3202] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,7)] : List (ℕ × ℕ))} = {(2,7)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start17GZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+6})+Multiset.replicate (2*t+2) 5) ({7}+Multiset.replicate (4*t+5) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start17GZRpay t
  have a := ((start17GZRlift (2*t)).append h).append start17GZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start17GZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 (n+3) 2 2 2) [] all8 ([4, 5, 5, n+6, 2] : List ℕ) ([7, 3, 3, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := tagged (y:=7) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 5, 5, n+6, 2]) (J:=[7, 3, 3, 3, 3, 3]) (false,40) n (ring6 1 2 2 2 3 2) [133, 7172, 3074, 161, 3, 3072, 161, 3074, 195, 3072, 3139]
    (replacement [42, 42, 40, 41, 38, 33] [127, 128, 123, 124, 115, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start17GZSpay (n : ℕ) : Path (ring6 1 2 (n+5) 2 2 2) (ring6 1 2 (n+3) 2 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 (n+5) 2 2 2)) (m:=((ring6 1 2 (n+3) 2 2 2).rotate 4)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,2) n (ring6 1 2 5 2 2 2) [165, 3076, 3074, 163, 3076, 3074]
    (replacement [32, 34, 2, 36, 35, 37] [102, 103, 108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start17GZSstop : Path (ring6 1 2 3 2 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 3 2 2 2) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start17GZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+6})+Multiset.replicate (2*t+2) 5) ({7}+Multiset.replicate (4*t+5) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 (n+3) 2 2 2)) (a:=all8) (k:=2) (j:=4) start17GZSpay t
  have a := ((start17GZSlift (2*t)).append h).append start17GZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start17HZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+6) 1 2 2 3 1) [] [0] ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+6) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+7]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [229]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start17HZRpay (n : ℕ) : Path (ring6 (n+8) 1 2 2 3 1) (ring6 (n+6) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+8) 1 2 2 3 1)) (m:=((ring6 (n+6) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 8 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start17HZRstop : Path (ring6 6 1 2 2 3 1) (ring6 1 2 2 2 3 2) [0] all8 ([5, 2, 4, 5, 5] : List ℕ) ([7, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := @frozen_sound (ring6 6 1 2 2 3 1) ((ring6 1 2 2 2 3 2).rotate 2) [0] all8 [5, 2, 4, 5, 5] [7, 3, 3, 3, 3, 3, 3, 3] [(2,7)]
    (replacement [0, 43, 42, 44, 41, 32] [129, 130, 132, 133, 125, 97]) [7172, 3074, 161, 3076, 3074, 65, 4, 131, 3074, 3234, 165, 3076, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,7)] : List (ℕ × ℕ))} = {(2,7)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start17HZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+3) 5) ({7}+Multiset.replicate (4*t+7) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+6) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start17HZRpay t
  have a := ((start17HZRlift (2*t)).append h).append start17HZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start17HZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 1 (n+4) 2 3 1) [] all8 ([5, 2, 5, n+7, 5, 4] : List ℕ) ([3, 7, 3, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := tagged (y:=7) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 1 (n+4) 2 3 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 2, 5, n+7, 5, 4]) (J:=[3, 7, 3, 3, 3, 3]) (false,39) n (ring6 1 2 2 2 3 2) [165, 3076, 7170, 65, 5, 163, 3072, 225, 3074, 3235, 3076, 131]
    (replacement [43, 40, 39, 42, 41, 41] [130, 121, 126, 127, 124, 129]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start17HZSpay (n : ℕ) : Path (ring6 3 1 (n+6) 2 3 1) (ring6 3 1 (n+4) 2 3 1) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 1 (n+6) 2 3 1)) (m:=((ring6 3 1 (n+4) 2 3 1).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,2) n (ring6 3 1 6 2 3 1) [3072, 3076, 161, 3076, 165, 3076]
    (replacement [34, 32, 2, 37, 36, 35] [103, 97, 111, 112, 109, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start17HZSstop : Path (ring6 3 1 4 2 3 1) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 1 4 2 3 1) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [3, 3] []
    (replacement [0, 33, 2, 3, 4, 32] [99, 100, 2, 3, 96, 97]) [3076, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start17HZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{2*t+7})+Multiset.replicate (2*t+3) 5) ({7}+Multiset.replicate (4*t+7) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 3 1 (n+4) 2 3 1)) (a:=all8) (k:=2) (j:=4) start17HZSpay t
  have a := ((start17HZSlift (2*t)).append h).append start17HZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24GZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24GZGRpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24GZGRstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 2 2 3 2) [0] all8 ([2, 4, 4] : List ℕ) ([6, 4, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 2 2 3 2).rotate 2) [0] all8 [2, 4, 4] [6, 4, 3, 3] [(2,4)]
    (replacement [0, 37, 37, 38, 38, 32] [111, 112, 114, 115, 116, 97]) [6148, 4098, 65, 5, 2, 3200, 3202] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24GZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+6})+Multiset.replicate (2*t+0) 5) ({4}+{6}+Multiset.replicate (4*t+2) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start24GZGRpay t
  have a := ((start24GZGRlift (2*t)).append h).append start24GZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24GZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24GZGSpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24GZGSstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 3 2 2 2) [0] all8 ([2, 4, 4] : List ℕ) ([6, 4, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 2) [0] all8 [2, 4, 4] [6, 4, 3, 3] [(2,4)]
    (replacement [0, 32, 38, 38, 37, 37] [108, 114, 115, 116, 112, 113]) [6148, 4098, 65, 5, 2, 3201, 3203] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24GZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+6})+Multiset.replicate (2*t+0) 5) ({4}+{6}+Multiset.replicate (4*t+2) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start24GZGSpay t
  have a := ((start24GZGSlift (2*t)).append h).append start24GZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24HZGRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 (n+3) 2) [] all8 ([4, 4, n+7, 5, 2] : List ℕ) ([6, 3, 3, 3, 4, 3] : List ℕ) {(2,4)} := by
  have h := tagged (y:=4) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, 4, n+7, 5, 2]) (J:=[6, 3, 3, 3, 4, 3]) (false,36) n (ring6 1 2 2 2 3 2) [133, 6144, 3076, 129, 225, 3072, 1, 3074, 161, 4098, 3137]
    (replacement [42, 42, 40, 33, 36, 41] [127, 128, 121, 108, 123, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start24HZGRpay (n : ℕ) : Path (ring6 1 2 2 2 (n+5) 2) (ring6 1 2 2 2 (n+3) 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 (n+5) 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,4) n (ring6 1 2 2 2 5 2) [165, 3076, 3074, 161, 3076, 3074]
    (replacement [32, 36, 35, 37, 4, 33] [108, 109, 111, 112, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24HZGRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24HZGR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({4}+{6}+Multiset.replicate (4*t+4) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 2 (n+3) 2)) (a:=all8) (k:=2) (j:=4) start24HZGRpay t
  have a := ((start24HZGRlift (2*t)).append h).append start24HZGRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24HZGSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+6) 1 2 2 3 1) [] [0] ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+6) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+7]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [229]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24HZGSpay (n : ℕ) : Path (ring6 (n+8) 1 2 2 3 1) (ring6 (n+6) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+8) 1 2 2 3 1)) (m:=((ring6 (n+6) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 8 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start24HZGSstop : Path (ring6 6 1 2 2 3 1) (ring6 1 2 3 2 2 2) [0] all8 ([4, 2, 5, 4] : List ℕ) ([4, 3, 6, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 6 1 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 0) [0] all8 [4, 2, 5, 4] [4, 3, 6, 3, 3, 3] [(2,4)]
    (replacement [0, 41, 38, 35, 39, 40] [123, 124, 115, 117, 120, 121]) [4100, 3074, 129, 6144, 65, 3074, 161, 129, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24HZGS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({4}+{6}+Multiset.replicate (4*t+4) 3) {(2,4)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+6) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start24HZGSpay t
  have a := ((start24HZGSlift (2*t)).append h).append start24HZGSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26IZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 (n+3) 2) [] all8 ([4, n+8, 4, 2] : List ℕ) ([3, 3, 6, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+8, 4, 2]) (J:=[3, 3, 6, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 3076, 3074, 261, 0, 6146, 2, 3201, 3139]
    (replacement [40, 40, 39, 39, 35, 37] [121, 122, 118, 119, 114, 120]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26IZRpay (n : ℕ) : Path (ring6 1 2 2 2 (n+5) 2) (ring6 1 2 2 2 (n+3) 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 (n+5) 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,4) n (ring6 1 2 2 2 5 2) [165, 3076, 3074, 161, 3076, 3074]
    (replacement [32, 36, 35, 37, 4, 33] [108, 109, 111, 112, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26IZRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26IZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+8})+Multiset.replicate (2*t+0) 5) ({6}+Multiset.replicate (4*t+4) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 2 (n+3) 2)) (a:=all8) (k:=2) (j:=4) start26IZRpay t
  have a := ((start26IZRlift (2*t)).append h).append start26IZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26IZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+7) 1 2 2 3 1) [] [0] ([n+8] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+7) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+8]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [261]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26IZSpay (n : ℕ) : Path (ring6 (n+9) 1 2 2 3 1) (ring6 (n+7) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+9) 1 2 2 3 1)) (m:=((ring6 (n+7) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 9 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26IZSstop : Path (ring6 7 1 2 2 3 1) (ring6 1 2 3 2 2 2) [0] all8 ([2, 4, 4] : List ℕ) ([6, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 7 1 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 2) [0] all8 [2, 4, 4] [6, 3, 3, 3, 3] [(2,6)]
    (replacement [36, 37, 0, 39, 38, 38] [111, 112, 117, 118, 115, 116]) [6144, 65, 5, 3072, 131, 3072, 3203, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26IZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+8})+Multiset.replicate (2*t+0) 5) ({6}+Multiset.replicate (4*t+4) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+7) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start26IZSpay t
  have a := ((start26IZSlift (2*t)).append h).append start26IZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26JZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 3 2 (n+3) 2 2 1) [] all8 ([4, n+9, 5, 4, 2] : List ℕ) ([3, 3, 6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 3 2 (n+3) 2 2 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+9, 5, 4, 2]) (J:=[3, 3, 6, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 3076, 3074, 293, 0, 6144, 1, 3233, 3202, 3138, 1]
    (replacement [39, 39, 35, 40, 40, 41] [118, 119, 120, 121, 123, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26JZRpay (n : ℕ) : Path (ring6 3 2 (n+5) 2 2 1) (ring6 3 2 (n+3) 2 2 1) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 3 2 (n+5) 2 2 1)) (m:=((ring6 3 2 (n+3) 2 2 1).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,2) n (ring6 3 2 5 2 2 1) [3076, 165, 3076, 3074, 161, 3072]
    (replacement [36, 37, 2, 34, 33, 35] [111, 112, 102, 103, 105, 108]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26JZRstop : Path (ring6 3 2 3 2 2 1) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 3 2 2 1) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [3] []
    (replacement [4, 32, 0, 1, 2, 3] [96, 97, 0, 1, 2, 3]) [3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26JZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+9})+Multiset.replicate (2*t+1) 5) ({6}+Multiset.replicate (4*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 3 2 (n+3) 2 2 1)) (a:=all8) (k:=2) (j:=4) start26JZRpay t
  have a := ((start26JZRlift (2*t)).append h).append start26JZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26JZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+4) 2 2 2 2 1) [] all8 ([4, n+9, 5, 4, 2] : List ℕ) ([6, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := tagged (y:=6) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+4) 2 2 2 2 1).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+9, 5, 4, 2]) (J:=[6, 3, 3, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 6148, 3074, 293, 0, 3072, 161, 3074, 3202, 3138, 1]
    (replacement [35, 39, 38, 40, 40, 41] [117, 118, 120, 121, 123, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start26JZSpay (n : ℕ) : Path (ring6 (n+6) 2 2 2 2 1) (ring6 (n+4) 2 2 2 2 1) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+6) 2 2 2 2 1)) (m:=((ring6 (n+4) 2 2 2 2 1).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 6 2 2 2 2 1) [3076, 165, 3076, 165, 3076, 3074]
    (replacement [0, 36, 35, 37, 33, 32] [108, 109, 111, 112, 100, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start26JZSstop : Path (ring6 4 2 2 2 2 1) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 4 2 2 2 2 1) ((ring6 1 2 3 2 2 2).rotate 0) all8 all8 [] [3] []
    (replacement [4, 32, 0, 1, 2, 3] [96, 97, 0, 1, 2, 3]) [3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26JZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+9})+Multiset.replicate (2*t+1) 5) ({6}+Multiset.replicate (4*t+6) 3) {(2,6)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+4) 2 2 2 2 1)) (a:=all8) (k:=2) (j:=4) start26JZSpay t
  have a := ((start26JZSlift (2*t)).append h).append start26JZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start27GZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27GZRpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27GZRstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 2 2 3 2) [0] all8 ([2, 4, 4] : List ℕ) ([3, 7, 3, 3] : List ℕ) {(2,7)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 2 2 3 2).rotate 4) [0] all8 [2, 4, 4] [3, 7, 3, 3] [(2,7)]
    (replacement [36, 37, 0, 33, 38, 38] [111, 112, 99, 114, 115, 116]) [3076, 7170, 65, 5, 131, 3072, 3203] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,7)] : List (ℕ × ℕ))} = {(2,7)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start27GZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+6})+Multiset.replicate (2*t+0) 5) ({7}+Multiset.replicate (4*t+3) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start27GZRpay t
  have a := ((start27GZRlift (2*t)).append h).append start27GZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start27GZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+5) 1 2 2 3 1) [] [0] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 0)) (a:=[]) (b:=[0])
    (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 3 2) [197]
    (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27GZSpay (n : ℕ) : Path (ring6 (n+7) 1 2 2 3 1) (ring6 (n+5) 1 2 2 3 1) [0] [0] ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+7) 1 2 2 3 1)) (m:=((ring6 (n+5) 1 2 2 3 1).rotate 2)) (a:=[0]) (b:=[0])
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 7 1 2 2 3 1) [3072, 3076, 163, 3072, 161, 3076]
    (replacement [0, 32, 34, 37, 36, 33] [96, 102, 111, 112, 109, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27GZSstop : Path (ring6 5 1 2 2 3 1) (ring6 1 2 3 2 2 2) [0] all8 ([2, 4, 4] : List ℕ) ([7, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := @frozen_sound (ring6 5 1 2 2 3 1) ((ring6 1 2 3 2 2 2).rotate 0) [0] all8 [2, 4, 4] [7, 3, 3, 3] [(2,7)]
    (replacement [0, 38, 38, 32, 36, 37] [114, 115, 116, 108, 111, 112]) [7168, 3076, 67, 5, 131, 3072, 3202] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,7)] : List (ℕ × ℕ))} = {(2,7)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start27GZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+6})+Multiset.replicate (2*t+0) 5) ({7}+Multiset.replicate (4*t+3) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+5) 1 2 2 3 1)) (a:=[0]) (k:=2) (j:=4) start27GZSpay t
  have a := ((start27GZSlift (2*t)).append h).append start27GZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start27HZRlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 (n+3) 2) [] all8 ([4, n+7, 4, 5, 2] : List ℕ) ([3, 7, 3, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := tagged (y:=7) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[4, n+7, 4, 5, 2]) (J:=[3, 7, 3, 3, 3, 3]) (false,35) n (ring6 1 2 2 2 3 2) [133, 3076, 7170, 229, 3076, 133, 3, 3072, 163, 3072, 3139]
    (replacement [42, 42, 40, 41, 35, 34] [127, 128, 123, 124, 106, 126]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start27HZRpay (n : ℕ) : Path (ring6 1 2 2 2 (n+5) 2) (ring6 1 2 2 2 (n+3) 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 1 2 2 2 (n+5) 2)) (m:=((ring6 1 2 2 2 (n+3) 2).rotate 2)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,4) n (ring6 1 2 2 2 5 2) [165, 3076, 3074, 161, 3076, 3074]
    (replacement [32, 36, 35, 37, 4, 33] [108, 109, 111, 112, 99, 100]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27HZRstop : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) all8 all8 [] [] []
    (replacement [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start27HZR (t : ℕ) : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({7}+Multiset.replicate (4*t+5) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 1 2 2 2 (n+3) 2)) (a:=all8) (k:=2) (j:=4) start27HZRpay t
  have a := ((start27HZRlift (2*t)).append h).append start27HZRstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start27HZSlift (n : ℕ) : Path (ring6 1 2 2 2 3 2) (ring6 (n+3) 2 3 1 2 2) [] all8 ([5, 2, n+7, 4, 4] : List ℕ) ([3, 7, 3, 3, 3] : List ℕ) {(2,7)} := by
  have h := tagged (y:=7) (bump:=false) (l:=(ring6 1 2 2 2 3 2)) (m:=((ring6 (n+3) 2 3 1 2 2).rotate 0)) (a:=[]) (b:=all8)
    (I:=[5, 2, n+7, 4, 4]) (J:=[3, 7, 3, 3, 3]) (false,37) n (ring6 1 2 2 2 3 2) [165, 3076, 7170, 65, 5, 227, 3072, 129, 3074, 3200]
    (replacement [37, 41, 41, 40, 39, 34] [123, 124, 125, 121, 118, 111]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl (by decide)
  exact h.turn (List.rotate_perm _ _)

theorem start27HZSpay (n : ℕ) : Path (ring6 (n+5) 2 3 1 2 2) (ring6 (n+3) 2 3 1 2 2) all8 all8 ([5, 5] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  have h := flex (l:=(ring6 (n+5) 2 3 1 2 2)) (m:=((ring6 (n+3) 2 3 1 2 2).rotate 0)) (a:=all8) (b:=all8)
    (I:=[5, 5]) (J:=[3, 3, 3, 3]) (false,0) n (ring6 5 2 3 1 2 2) [3074, 161, 3076, 3074, 163, 3076]
    (replacement [0, 37, 36, 34, 33, 35] [111, 112, 109, 103, 105, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem start27HZSstop : Path (ring6 3 2 3 1 2 2) (ring6 1 2 3 2 2 2) all8 all8 ([] : List ℕ) ([3] : List ℕ) ∅ := by
  have h := @frozen_sound (ring6 3 2 3 1 2 2) ((ring6 1 2 3 2 2 2).rotate 4) all8 all8 [] [3] []
    (replacement [4, 5, 0, 1, 2, 32] [4, 5, 0, 1, 96, 97]) [3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start27HZS (t : ℕ) : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{2*t+7})+Multiset.replicate (2*t+1) 5) ({7}+Multiset.replicate (4*t+5) 3) {(2,7)} := by
  have h := repeat2 (l:=fun n => (ring6 (n+3) 2 3 1 2 2)) (a:=all8) (k:=2) (j:=4) start27HZSpay t
  have a := ((start27HZSlift (2*t)).append h).append start27HZSstop
  simp only [Set.empty_union,Set.union_empty] at a
  apply rearrange a
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZHRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([5, 5, 5, 2, 5, 4] : List ℕ) ([4, 7, 3, 3, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 2) [] all8 [5, 5, 5, 2, 5, 4] [4, 7, 3, 3, 3, 3, 3] [(2,4)]
    (replacement [35, 43, 42, 44, 44, 34] [129, 130, 132, 133, 134, 105]) [165, 4100, 7170, 161, 3072, 161, 3076, 3138, 1, 4, 163, 3074, 3202] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZHR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({4}+{7}+Multiset.replicate (5) 3) {(2,4)} := by
  apply rearrange start14ZHRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start14ZHSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([5, 4, 5, 5, 5, 2] : List ℕ) ([7, 3, 3, 3, 3, 4, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) [] all8 [5, 4, 5, 5, 5, 2] [7, 3, 3, 3, 3, 4, 3] [(2,4)]
    (replacement [44, 43, 41, 33, 42, 44] [134, 130, 125, 126, 132, 133]) [165, 7172, 3074, 129, 3072, 161, 3076, 4, 3, 3232, 163, 4096, 3136] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start14ZHS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({4}+{7}+Multiset.replicate (5) 3) {(2,4)} := by
  apply rearrange start14ZHSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZGRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 5, 2, 5, 5] : List ℕ) ([6, 5, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 5, 5, 2, 5, 5] [6, 5, 3, 3, 3, 3, 3] [(2,5)]
    (replacement [35, 33, 41, 43, 43, 44] [106, 123, 129, 130, 132, 133]) [133, 6144, 5124, 161, 161, 3072, 65, 4, 3072, 163, 3072, 3232, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZGR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({5}+{6}+Multiset.replicate (5) 3) {(2,5)} := by
  apply rearrange start15ZGRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZGSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([5, 4, 5, 2, 5, 5] : List ℕ) ([3, 6, 3, 5, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 2) [] all8 [5, 4, 5, 2, 5, 5] [3, 6, 3, 5, 3, 3, 3] [(2,5)]
    (replacement [38, 43, 43, 44, 41, 42] [129, 130, 132, 133, 126, 127]) [165, 3072, 129, 6146, 3076, 5124, 163, 3, 65, 163, 3072, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZGS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({5}+{6}+Multiset.replicate (5) 3) {(2,5)} := by
  apply rearrange start15ZGSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZHRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([5, 4, 5, 5, 5, 2, 5, 5] : List ℕ) ([3, 3, 5, 7, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [5, 4, 5, 5, 5, 2, 5, 5] [3, 3, 5, 7, 3, 3, 3, 3, 3, 3] [(2,5)]
    (replacement [45, 47, 41, 48, 48, 49] [141, 142, 144, 145, 147, 148]) [165, 3072, 129, 3074, 5122, 7170, 163, 3, 161, 3232, 3140, 1, 3076, 165, 0, 3072, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZHR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (6) 5) ({5}+{7}+Multiset.replicate (8) 3) {(2,5)} := by
  apply rearrange start15ZHRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start15ZHSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 5, 5, 5, 5, 2, 5, 5] : List ℕ) ([7, 3, 5, 3, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [4, 5, 5, 5, 5, 2, 5, 5] [7, 3, 5, 3, 3, 3, 3, 3, 3, 3] [(2,5)]
    (replacement [45, 49, 48, 33, 39, 46] [147, 148, 145, 117, 138, 139]) [133, 7172, 3074, 165, 0, 5120, 161, 3233, 161, 3076, 3138, 1, 3076, 165, 3076, 3074, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start15ZHS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (6) 5) ({5}+{7}+Multiset.replicate (8) 3) {(2,5)} := by
  apply rearrange start15ZHSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start18ZRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 5, 2, 5, 5] : List ℕ) ([3, 3, 8, 3, 3, 3, 3] : List ℕ) {(2,8)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 5, 5, 2, 5, 5] [3, 3, 8, 3, 3, 3, 3] [(2,8)]
    (replacement [39, 42, 41, 43, 43, 44] [126, 127, 129, 130, 132, 133]) [133, 3076, 3074, 165, 0, 8192, 1, 161, 3136, 161, 3074, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,8)] : List (ℕ × ℕ))} = {(2,8)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start18ZR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({8}+Multiset.replicate (6) 3) {(2,8)} := by
  apply rearrange start18ZRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start18ZSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 5, 5, 5, 5, 2] : List ℕ) ([3, 3, 8, 3, 3, 3, 3] : List ℕ) {(2,8)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) [] all8 [4, 5, 5, 5, 5, 2] [3, 3, 8, 3, 3, 3, 3] [(2,8)]
    (replacement [39, 40, 40, 41, 41, 44] [120, 121, 123, 124, 132, 133]) [133, 3072, 161, 3076, 4, 8192, 2, 161, 3232, 3234, 3139, 6, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,8)] : List (ℕ × ℕ))} = {(2,8)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start18ZS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({8}+Multiset.replicate (6) 3) {(2,8)} := by
  apply rearrange start18ZSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24ZHRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 4, 5, 5, 2] : List ℕ) ([7, 3, 3, 4, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 4, 5, 5, 2] [7, 3, 3, 4, 3] [(2,4)]
    (replacement [41, 40, 38, 33, 40, 41] [125, 122, 117, 120, 123, 124]) [133, 7172, 3074, 129, 3, 3072, 163, 0, 4257, 3136] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZHR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({4}+{7}+Multiset.replicate (3) 3) {(2,4)} := by
  apply rearrange start24ZHRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start24ZHSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([5, 2, 4, 5, 4] : List ℕ) ([7, 4, 3, 3, 3] : List ℕ) {(2,4)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) [] all8 [5, 2, 4, 5, 4] [7, 4, 3, 3, 3] [(2,4)]
    (replacement [38, 33, 39, 40, 40, 41] [115, 117, 120, 121, 123, 124]) [165, 7172, 4098, 65, 5, 2, 129, 3233, 3200, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,4)] : List (ℕ × ℕ))} = {(2,4)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start24ZHS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({4}+{7}+Multiset.replicate (3) 3) {(2,4)} := by
  apply rearrange start24ZHSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start25ZGRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 2, 5, 4] : List ℕ) ([3, 6, 5, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) [] all8 [4, 5, 2, 5, 4] [3, 6, 5, 3, 3] [(2,5)]
    (replacement [35, 41, 40, 40, 39, 34] [123, 124, 121, 122, 118, 108]) [133, 3072, 6148, 163, 3, 5120, 65, 163, 3203, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZGR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({5}+{6}+Multiset.replicate (3) 3) {(2,5)} := by
  apply rearrange start25ZGRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start25ZGSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 4, 5, 5, 2] : List ℕ) ([3, 6, 3, 5, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [4, 4, 5, 5, 2] [3, 6, 3, 5, 3] [(2,5)]
    (replacement [41, 41, 40, 34, 36, 39] [124, 125, 121, 108, 117, 123]) [133, 3076, 6146, 133, 161, 3072, 1, 5122, 161, 3139] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZGS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({5}+{6}+Multiset.replicate (3) 3) {(2,5)} := by
  apply rearrange start25ZGSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZHRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 4, 2, 5, 5, 5] : List ℕ) ([7, 3, 5, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) [] all8 [4, 5, 4, 2, 5, 5, 5] [7, 3, 5, 3, 3, 3, 3, 3] [(2,5)]
    (replacement [42, 46, 40, 33, 44, 45] [138, 139, 121, 132, 135, 136]) [133, 7168, 161, 3072, 5122, 133, 3076, 67, 165, 3076, 165, 3076, 165, 3072, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZHR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4) 5) ({5}+{7}+Multiset.replicate (6) 3) {(2,5)} := by
  apply rearrange start25ZHRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start25ZHSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([5, 2, 4, 4, 5, 5, 5] : List ℕ) ([5, 7, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,5)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 2) [] all8 [5, 2, 4, 4, 5, 5, 5] [5, 7, 3, 3, 3, 3, 3, 3] [(2,5)]
    (replacement [41, 45, 45, 46, 43, 44] [135, 136, 138, 139, 132, 133]) [165, 5120, 7172, 67, 5, 131, 3074, 131, 3072, 161, 3074, 163, 3072, 3234, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,5)] : List (ℕ × ℕ))} = {(2,5)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start25ZHS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (4) 5) ({5}+{7}+Multiset.replicate (6) 3) {(2,5)} := by
  apply rearrange start25ZHSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start28ZRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 4, 5, 5, 2] : List ℕ) ([3, 8, 3, 3, 3] : List ℕ) {(2,8)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 4, 5, 5, 2] [3, 8, 3, 3, 3] [(2,8)]
    (replacement [41, 34, 38, 40, 40, 41] [125, 114, 120, 121, 123, 124]) [133, 3072, 8196, 129, 0, 3072, 163, 0, 3232, 3138] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,8)] : List (ℕ × ℕ))} = {(2,8)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start28ZR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({8}+Multiset.replicate (4) 3) {(2,8)} := by
  apply rearrange start28ZRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start28ZSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 4, 5, 5, 2] : List ℕ) ([8, 3, 3, 3, 3] : List ℕ) {(2,8)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [4, 4, 5, 5, 2] [8, 3, 3, 3, 3] [(2,8)]
    (replacement [41, 41, 40, 40, 38, 33] [124, 125, 121, 122, 115, 123]) [133, 8196, 3074, 129, 3, 3072, 161, 1, 3233, 3139] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,8)] : List (ℕ × ℕ))} = {(2,8)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start28ZS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({8}+Multiset.replicate (4) 3) {(2,8)} := by
  apply rearrange start28ZSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26HHZRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 7, 7, 4, 2] : List ℕ) ([3, 6, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) [] all8 [4, 7, 7, 4, 2] [3, 6, 3, 3, 3, 3, 3] [(2,6)]
    (replacement [40, 43, 37, 39, 35, 40] [129, 130, 117, 118, 120, 121]) [133, 3076, 6146, 229, 3076, 227, 0, 3072, 3202, 3138, 1, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26HHZR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{7}+{7})+Multiset.replicate (0) 5) ({6}+Multiset.replicate (6) 3) {(2,6)} := by
  apply rearrange start26HHZRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start26HHZSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([7, 7, 4, 4, 2] : List ℕ) ([6, 3, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [7, 7, 4, 4, 2] [6, 3, 3, 3, 3, 3, 3] [(2,6)]
    (replacement [40, 33, 32, 37, 35, 40] [129, 100, 111, 112, 120, 121]) [229, 6148, 3074, 225, 3072, 3076, 131, 3076, 3200, 3074, 65, 6] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26HHZS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{7}+{7})+Multiset.replicate (0) 5) ({6}+Multiset.replicate (6) 3) {(2,6)} := by
  apply rearrange start26HHZSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16GGZRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 6, 6, 2] : List ℕ) ([6, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 6, 6, 2] [6, 3, 3, 3, 3] [(2,6)]
    (replacement [40, 33, 35, 39, 38, 40] [122, 108, 117, 118, 120, 121]) [133, 6148, 3074, 193, 3, 3072, 193, 3074, 3138] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16GGZR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4+{6}+{6})+Multiset.replicate (0) 5) ({6}+Multiset.replicate (4) 3) {(2,6)} := by
  apply rearrange start16GGZRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16GGZSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 6, 6, 2] : List ℕ) ([3, 6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) [] all8 [4, 6, 6, 2] [3, 6, 3, 3, 3] [(2,6)]
    (replacement [40, 34, 36, 39, 35, 40] [122, 108, 117, 118, 120, 121]) [133, 3076, 6146, 197, 193, 3074, 4, 3072, 3138] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16GGZS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4+{6}+{6})+Multiset.replicate (0) 5) ({6}+Multiset.replicate (4) 3) {(2,6)} := by
  apply rearrange start16GGZSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16ZERfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 5, 2] : List ℕ) ([3, 6, 4, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) [] all8 [4, 5, 5, 2] [3, 6, 4, 3] [(2,6)]
    (replacement [39, 39, 37, 36, 35, 34] [118, 119, 114, 109, 106, 117]) [133, 3076, 6146, 165, 4100, 163, 0, 3139] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZER : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (2) 5) ({6}+{4}+Multiset.replicate (2) 3) {(2,6)} := by
  apply rearrange start16ZERfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start16ZESfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 5, 5, 2] : List ℕ) ([6, 3, 4, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 4) [] all8 [4, 5, 5, 2] [6, 3, 4, 3] [(2,6)]
    (replacement [39, 33, 36, 37, 35, 39] [119, 108, 111, 114, 117, 118]) [133, 6144, 3076, 161, 161, 4096, 1, 3136] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZES : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (2) 5) ({6}+{4}+Multiset.replicate (2) 3) {(2,6)} := by
  apply rearrange start16ZESfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZFRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 5, 5, 5, 5, 2] : List ℕ) ([6, 5, 3, 3, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 5, 5, 5, 5, 2] [6, 5, 3, 3, 3, 3, 3] [(2,6)]
    (replacement [40, 40, 38, 34, 35, 44] [121, 122, 115, 105, 132, 133]) [133, 6144, 5124, 161, 161, 3072, 161, 3076, 3233, 3078, 71, 7, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZFR : Path R R [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({6}+{5}+Multiset.replicate (5) 3) {(2,6)} := by
  apply rearrange start16ZFRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem start16ZFSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 5, 5, 2, 5, 5] : List ℕ) ([6, 3, 3, 5, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 2) [] all8 [4, 5, 5, 2, 5, 5] [6, 3, 3, 5, 3, 3, 3] [(2,6)]
    (replacement [38, 43, 43, 44, 41, 39] [129, 130, 132, 133, 124, 118]) [133, 6148, 3074, 161, 3, 3072, 161, 5122, 67, 163, 3074, 3232, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start16ZFS : Path R S [] all8
    ({2}+(Multiset.replicate 1 4)+Multiset.replicate (4) 5) ({6}+{5}+Multiset.replicate (5) 3) {(2,6)} := by
  apply rearrange start16ZFSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26GZERfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 6, 4, 2] : List ℕ) ([3, 6, 4, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 6, 4, 2] [3, 6, 4, 3] [(2,6)]
    (replacement [39, 34, 36, 37, 35, 39] [119, 108, 111, 114, 117, 118]) [133, 3076, 6146, 197, 129, 4096, 1, 3136] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26GZER : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{6})+Multiset.replicate (0) 5) ({6}+{4}+Multiset.replicate (2) 3) {(2,6)} := by
  apply rearrange start26GZERfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26GZESfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([6, 4, 2, 4] : List ℕ) ([3, 4, 6, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [6, 4, 2, 4] [3, 4, 6, 3] [(2,6)]
    (replacement [35, 39, 39, 36, 32, 34] [117, 118, 119, 114, 102, 105]) [197, 3076, 4098, 129, 6144, 65, 5, 3202] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26GZES : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{6})+Multiset.replicate (0) 5) ({6}+{4}+Multiset.replicate (2) 3) {(2,6)} := by
  apply rearrange start26GZESfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26HZERfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([5, 7, 4, 4, 2] : List ℕ) ([3, 3, 6, 3, 4, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 0) [] all8 [5, 7, 4, 4, 2] [3, 3, 6, 3, 4, 3] [(2,6)]
    (replacement [42, 42, 35, 40, 41, 36] [127, 128, 120, 123, 124, 126]) [165, 3076, 3074, 225, 6148, 3074, 129, 0, 4098, 129, 3137] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26HZER : Path R R [] all8
    ({2}+(Multiset.replicate 2 4+{7})+Multiset.replicate (1) 5) ({6}+{4}+Multiset.replicate (4) 3) {(2,6)} := by
  apply rearrange start26HZERfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26HZESfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([7, 4, 4, 2, 5] : List ℕ) ([4, 3, 6, 3, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [7, 4, 4, 2, 5] [4, 3, 6, 3, 3, 3] [(2,6)]
    (replacement [32, 42, 41, 36, 38, 33] [126, 127, 124, 114, 117, 100]) [229, 4100, 3074, 129, 6148, 3074, 133, 0, 3138, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26HZES : Path R S [] all8
    ({2}+(Multiset.replicate 2 4+{7})+Multiset.replicate (1) 5) ({6}+{4}+Multiset.replicate (4) 3) {(2,6)} := by
  apply rearrange start26HZESfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26ZFRfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 2 2 3 2) [] all8 ([4, 4, 5, 2, 5] : List ℕ) ([5, 3, 6, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 2 2 3 2).rotate 4) [] all8 [4, 4, 5, 2, 5] [5, 3, 6, 3, 3] [(2,6)]
    (replacement [37, 33, 35, 36, 40, 41] [114, 105, 108, 120, 123, 124]) [133, 5120, 3076, 131, 6144, 161, 0, 3139, 165, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZFR : Path R R [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({6}+{5}+Multiset.replicate (3) 3) {(2,6)} := by
  apply rearrange start26ZFRfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start26ZFSfixed : Path (ring6 1 2 2 2 3 2) (ring6 1 2 3 2 2 2) [] all8 ([4, 4, 5, 2, 5] : List ℕ) ([5, 3, 6, 3, 3] : List ℕ) {(2,6)} := by
  have h := @frozen_sound (ring6 1 2 2 2 3 2) ((ring6 1 2 3 2 2 2).rotate 0) [] all8 [4, 4, 5, 2, 5] [5, 3, 6, 3, 3] [(2,6)]
    (replacement [37, 41, 40, 36, 35, 33] [123, 124, 121, 109, 106, 114]) [133, 5120, 3076, 129, 6148, 165, 3, 3136, 161, 3076] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([(2,6)] : List (ℕ × ℕ))} = {(2,6)} by ext; simp] at h
  exact h.turn (List.rotate_perm _ _)

set_option maxHeartbeats 1500000 in
theorem start26ZFS : Path R S [] all8
    ({2}+(Multiset.replicate 2 4)+Multiset.replicate (2) 5) ({6}+{5}+Multiset.replicate (3) 3) {(2,6)} := by
  apply rearrange start26ZFSfixed
  all_goals simp only [coe_push,coe_empty,Multiset.replicate_add,Multiset.replicate_succ,
    Multiset.replicate_zero,← Multiset.singleton_add,add_zero,zero_add]
  all_goals ac_rfl

theorem start14ZI (t : ℕ) : Build (4) (Multiset.replicate 1 4) ({4}+{2*t+8}) := by
  exact ⟨4*t+6,6*t+8,⟨start14ZIR t,start14ZIS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start14ZJ (t : ℕ) : Build (4) (Multiset.replicate 1 4) ({4}+{2*t+9}) := by
  exact ⟨4*t+8,6*t+11,⟨start14ZJR t,start14ZJS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start15ZI (t : ℕ) : Build (5) (Multiset.replicate 1 4) ({5}+{2*t+8}) := by
  exact ⟨4*t+8,6*t+11,⟨start15ZIR t,start15ZIS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start15ZJ (t : ℕ) : Build (5) (Multiset.replicate 1 4) ({5}+{2*t+9}) := by
  exact ⟨4*t+10,6*t+14,⟨start15ZJR t,start15ZJS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start19Z (t : ℕ) : Build (2*t+9) (Multiset.replicate 1 4) ({2*t+9}) := by
  exact ⟨4*t+6,6*t+9,⟨start19ZR t,start19ZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start110Z (t : ℕ) : Build (2*t+10) (Multiset.replicate 1 4) ({2*t+10}) := by
  exact ⟨4*t+8,6*t+12,⟨start110ZR t,start110ZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start24ZI (t : ℕ) : Build (4) (Multiset.replicate 2 4) ({4}+{2*t+8}) := by
  exact ⟨4*t+4,6*t+6,⟨start24ZIR t,start24ZIS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start24ZJ (t : ℕ) : Build (4) (Multiset.replicate 2 4) ({4}+{2*t+9}) := by
  exact ⟨4*t+6,6*t+9,⟨start24ZJR t,start24ZJS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start25ZI (t : ℕ) : Build (5) (Multiset.replicate 2 4) ({5}+{2*t+8}) := by
  exact ⟨4*t+6,6*t+9,⟨start25ZIR t,start25ZIS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start25ZJ (t : ℕ) : Build (5) (Multiset.replicate 2 4) ({5}+{2*t+9}) := by
  exact ⟨4*t+8,6*t+12,⟨start25ZJR t,start25ZJS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start29Z (t : ℕ) : Build (2*t+9) (Multiset.replicate 2 4) ({2*t+9}) := by
  exact ⟨4*t+4,6*t+7,⟨start29ZR t,start29ZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start210Z (t : ℕ) : Build (2*t+10) (Multiset.replicate 2 4) ({2*t+10}) := by
  exact ⟨4*t+6,6*t+10,⟨start210ZR t,start210ZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16ZG (t : ℕ) : Build (6) (Multiset.replicate 1 4) ({6}+{2*t+6}) := by
  exact ⟨4*t+6,6*t+8,⟨start16ZGR t,start16ZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16ZH (t : ℕ) : Build (6) (Multiset.replicate 1 4) ({6}+{2*t+7}) := by
  exact ⟨4*t+8,6*t+11,⟨start16ZHR t,start16ZHS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26ZG (t : ℕ) : Build (6) (Multiset.replicate 2 4) ({6}+{2*t+6}) := by
  exact ⟨4*t+4,6*t+6,⟨start26ZGR t,start26ZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26ZH (t : ℕ) : Build (6) (Multiset.replicate 2 4) ({6}+{2*t+7}) := by
  exact ⟨4*t+6,6*t+9,⟨start26ZHR t,start26ZHS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start14GZG (t : ℕ) : Build (4) (Multiset.replicate 1 4+{2*t+6}) ({4}+{6}) := by
  exact ⟨2*t+2,4*t+4,⟨start14GZGR t,start14GZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start14HZG (t : ℕ) : Build (4) (Multiset.replicate 1 4+{2*t+7}) ({4}+{6}) := by
  exact ⟨2*t+3,4*t+6,⟨start14HZGR t,start14HZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16HZ (t : ℕ) : Build (6) (Multiset.replicate 1 4+{2*t+7}) ({6}) := by
  exact ⟨2*t+1,4*t+4,⟨start16HZR t,start16HZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16IZ (t : ℕ) : Build (6) (Multiset.replicate 1 4+{2*t+8}) ({6}) := by
  exact ⟨2*t+2,4*t+6,⟨start16IZR t,start16IZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start17GZ (t : ℕ) : Build (7) (Multiset.replicate 1 4+{2*t+6}) ({7}) := by
  exact ⟨2*t+2,4*t+5,⟨start17GZR t,start17GZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start17HZ (t : ℕ) : Build (7) (Multiset.replicate 1 4+{2*t+7}) ({7}) := by
  exact ⟨2*t+3,4*t+7,⟨start17HZR t,start17HZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start24GZG (t : ℕ) : Build (4) (Multiset.replicate 2 4+{2*t+6}) ({4}+{6}) := by
  exact ⟨2*t+0,4*t+2,⟨start24GZGR t,start24GZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start24HZG (t : ℕ) : Build (4) (Multiset.replicate 2 4+{2*t+7}) ({4}+{6}) := by
  exact ⟨2*t+1,4*t+4,⟨start24HZGR t,start24HZGS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26IZ (t : ℕ) : Build (6) (Multiset.replicate 2 4+{2*t+8}) ({6}) := by
  exact ⟨2*t+0,4*t+4,⟨start26IZR t,start26IZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26JZ (t : ℕ) : Build (6) (Multiset.replicate 2 4+{2*t+9}) ({6}) := by
  exact ⟨2*t+1,4*t+6,⟨start26JZR t,start26JZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start27GZ (t : ℕ) : Build (7) (Multiset.replicate 2 4+{2*t+6}) ({7}) := by
  exact ⟨2*t+0,4*t+3,⟨start27GZR t,start27GZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start27HZ (t : ℕ) : Build (7) (Multiset.replicate 2 4+{2*t+7}) ({7}) := by
  exact ⟨2*t+1,4*t+5,⟨start27HZR t,start27HZS t⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start14ZH : Build (4) (Multiset.replicate 1 4) ({4}+{7}) := by
  exact ⟨4,5,⟨start14ZHR,start14ZHS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start15ZG : Build (5) (Multiset.replicate 1 4) ({5}+{6}) := by
  exact ⟨4,5,⟨start15ZGR,start15ZGS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start15ZH : Build (5) (Multiset.replicate 1 4) ({5}+{7}) := by
  exact ⟨6,8,⟨start15ZHR,start15ZHS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start18Z : Build (8) (Multiset.replicate 1 4) ({8}) := by
  exact ⟨4,6,⟨start18ZR,start18ZS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start24ZH : Build (4) (Multiset.replicate 2 4) ({4}+{7}) := by
  exact ⟨2,3,⟨start24ZHR,start24ZHS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start25ZG : Build (5) (Multiset.replicate 2 4) ({5}+{6}) := by
  exact ⟨2,3,⟨start25ZGR,start25ZGS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start25ZH : Build (5) (Multiset.replicate 2 4) ({5}+{7}) := by
  exact ⟨4,6,⟨start25ZHR,start25ZHS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start28Z : Build (8) (Multiset.replicate 2 4) ({8}) := by
  exact ⟨2,4,⟨start28ZR,start28ZS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26HHZ : Build (6) (Multiset.replicate 2 4+{7}+{7}) ({6}) := by
  exact ⟨0,6,⟨start26HHZR,start26HHZS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16GGZ : Build (6) (Multiset.replicate 1 4+{6}+{6}) ({6}) := by
  exact ⟨0,4,⟨start16GGZR,start16GGZS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16ZE : Build (6) (Multiset.replicate 1 4) ({6}+{4}) := by
  exact ⟨2,2,⟨start16ZER,start16ZES⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start16ZF : Build (6) (Multiset.replicate 1 4) ({6}+{5}) := by
  exact ⟨4,5,⟨start16ZFR,start16ZFS⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26GZE : Build (6) (Multiset.replicate 2 4+{6}) ({6}+{4}) := by
  exact ⟨0,2,⟨start26GZER,start26GZES⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26HZE : Build (6) (Multiset.replicate 2 4+{7}) ({6}+{4}) := by
  exact ⟨1,4,⟨start26HZER,start26HZES⟩,
    by simp <;> omega,by simp <;> omega⟩

theorem start26ZF : Build (6) (Multiset.replicate 2 4) ({6}+{5}) := by
  exact ⟨2,3,⟨start26ZFR,start26ZFS⟩,
    by simp <;> omega,by simp <;> omega⟩

variable {e : ℕ}
theorem source8 (ee : e=1 ∨ e=2) (hy : 8≤y) : Build y (Multiset.replicate e 4) {y} := by
  by_cases a : y=8
  · subst y
    rcases ee with rfl|rfl
    · exact start18Z
    · exact start28Z
  obtain ⟨r,u⟩ : ∃ r, y=2*r+9 ∨ y=2*r+10 := ⟨(y-9)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start19Z r
    · exact start29Z r
  · rcases ee with rfl|rfl
    · exact start110Z r
    · exact start210Z r

theorem source7 (ee : e=1 ∨ e=2) {a : ℕ} (ha : 6≤a) :
    Build 7 (Multiset.replicate e 4+{a}) {7} := by
  obtain ⟨r,u⟩ : ∃ r, a=2*r+6 ∨ a=2*r+7 := ⟨(a-6)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start17GZ r
    · exact start27GZ r
  · rcases ee with rfl|rfl
    · exact start17HZ r
    · exact start27HZ r

theorem source46 (ee : e=1 ∨ e=2) {a : ℕ} (ha : 6≤a) :
    Build 4 (Multiset.replicate e 4+{a}) ({4}+{6}) := by
  obtain ⟨r,u⟩ : ∃ r, a=2*r+6 ∨ a=2*r+7 := ⟨(a-6)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start14GZG r
    · exact start24GZG r
  · rcases ee with rfl|rfl
    · exact start14HZG r
    · exact start24HZG r

theorem source4 (ee : e=1 ∨ e=2) {d : ℕ} (hd : 7≤d) :
    Build 4 (Multiset.replicate e 4) ({4}+{d}) := by
  by_cases a7 : d=7
  · subst d
    rcases ee with rfl|rfl
    · exact start14ZH
    · exact start24ZH
  obtain ⟨r,u⟩ : ∃ r, d=2*r+8 ∨ d=2*r+9 := ⟨(d-8)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start14ZI r
    · exact start24ZI r
  · rcases ee with rfl|rfl
    · exact start14ZJ r
    · exact start24ZJ r

theorem source5 (ee : e=1 ∨ e=2) {d : ℕ} (hd : 6≤d) :
    Build 5 (Multiset.replicate e 4) ({5}+{d}) := by
  by_cases a6 : d=6
  · subst d
    rcases ee with rfl|rfl
    · exact start15ZG
    · exact start25ZG
  by_cases a7 : d=7
  · subst d
    rcases ee with rfl|rfl
    · exact start15ZH
    · exact start25ZH
  obtain ⟨r,u⟩ : ∃ r, d=2*r+8 ∨ d=2*r+9 := ⟨(d-8)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start15ZI r
    · exact start25ZI r
  · rcases ee with rfl|rfl
    · exact start15ZJ r
    · exact start25ZJ r

theorem source6 (ee : e=1 ∨ e=2) {d : ℕ} (hd : 5≤d) :
    Build 6 (Multiset.replicate e 4) ({6}+{d}) := by
  by_cases h : d=5
  · subst d
    rcases ee with rfl|rfl
    · exact start16ZF
    · exact start26ZF
  obtain ⟨r,u⟩ : ∃ r, d=2*r+6 ∨ d=2*r+7 := ⟨(d-6)/2,by omega⟩
  rcases u with rfl|rfl
  · rcases ee with rfl|rfl
    · exact start16ZG r
    · exact start26ZG r
  · rcases ee with rfl|rfl
    · exact start16ZH r
    · exact start26ZH r

theorem prefix1 {a : ℕ} (ha : 7≤a) :
    Build 6 (Multiset.replicate 1 4+{a}) {6} := by
  obtain ⟨r,u⟩ : ∃ r, a=2*r+7 ∨ a=2*r+8 := ⟨(a-7)/2,by omega⟩
  rcases u with rfl|rfl
  · exact start16HZ r
  · exact start16IZ r

theorem prefix2 {a : ℕ} (ha : 8≤a) :
    Build 6 (Multiset.replicate 2 4+{a}) {6} := by
  obtain ⟨r,u⟩ : ∃ r, a=2*r+8 ∨ a=2*r+9 := ⟨(a-8)/2,by omega⟩
  rcases u with rfl|rfl
  · exact start26IZ r
  · exact start26JZ r
theorem pickOne {M : Bag} (h : M≠0) : ∃ d L, M=d ::ₘ L := by
  obtain ⟨d,hd⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr h)
  exact ⟨d,Multiset.exists_cons_of_mem hd⟩

theorem Build.addOne {a : ℕ} (ha : 6≤a) (h : Build y (I+{a}) J)
    (lo : ∀ i ∈ A, 6≤ i) : Build y (I+(a ::ₘ A)) J := by
  rw [← Multiset.singleton_add,← add_assoc]
  exact h.xs A lo

theorem Build.addFace {a : ℕ} (h : Build y I (J+{a}))
    (lo : ∀ i ∈ B, 4≤ i) : Build y I (J+(a ::ₘ B)) := by
  rw [← Multiset.singleton_add,← add_assoc]
  exact h.ys B lo

theorem other (ee : e=1 ∨ e=2) (lo : 4 ≤ y) (ne : y≠6)
    (ha : ∀ a ∈ A, 6≤a) (hb : ∀ b ∈ B, 4≤b)
    (ma : ∃ a ∈ A, 6≤a) (mb : ∃ b ∈ y ::ₘ B, 6≤b) :
    Build y (Multiset.replicate e 4 + A) ({y}+B) := by
  by_cases h : 8≤y
  · exact ((source8 ee h).xs A ha).ys B hb
  obtain ⟨a,ea,u⟩ := ma
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ea
  have l : ∀ i ∈ K, 6≤ i := fun i e => ha _ (Multiset.mem_cons_of_mem e)
  by_cases q : y=7
  · subst y
    exact ((source7 ee u).addOne u l).ys B hb
  obtain ⟨b,eb,v⟩ := mb
  have w := (Multiset.mem_cons.mp eb).resolve_left (by omega)
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem w
  have r : ∀ i ∈ L, 4≤ i := fun i e => hb _ (Multiset.mem_cons_of_mem e)
  rcases show y=4 ∨ y=5 by omega with rfl|rfl
  · by_cases d : b=6
    · subst b
      exact ((source46 ee u).addOne u l).addFace r
    exact ((source4 ee (show 7≤b by omega)).xs _ ha).addFace r
  exact ((source5 ee v).xs _ ha).addFace r

theorem singleSix (ha : ∀ a ∈ A, 6≤a) (hb : ∀ b ∈ B, 4≤b)
    (ma : ∃ a ∈ A, 6≤a) (ne : A ≠ {6} ∨ B≠0) :
    Build 6 (Multiset.replicate 1 4 + A) ({6}+B) := by
  by_cases h : B≠0
  · obtain ⟨d,L,rfl⟩ := pickOne h
    have u := hb _ (Multiset.mem_cons_self d L)
    have r : ∀ i ∈ L, 4≤ i := fun i z => hb _ (Multiset.mem_cons_of_mem z)
    by_cases p : d=4
    · subst d
      exact (start16ZE.xs _ ha).addFace r
    exact ((source6 (.inl rfl) (show 5≤d by omega)).xs _ ha).addFace r
  obtain ⟨a,ea,u⟩ := ma
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ea
  have l : ∀ i ∈ K, 6≤ i := fun i e => ha _ (Multiset.mem_cons_of_mem e)
  by_cases aa : a=6
  · subst a
    have z : K≠0 := by
      intro k
      subst K
      exact ne.elim (fun w => w rfl) h
    obtain ⟨b,L,rfl⟩ := pickOne z
    have v := l _ (Multiset.mem_cons_self b L)
    by_cases bb : b=6
    · subst b
      rw [← Multiset.singleton_add,← Multiset.singleton_add 6 L,← add_assoc,← add_assoc]
      exact (start16GGZ.xs L (fun i e => l _ (Multiset.mem_cons_of_mem e))).ys B hb
    rw [Multiset.cons_swap]
    have low : ∀ i ∈ (6 ::ₘ L), 6≤ i := by
      intro i e
      rcases Multiset.mem_cons.mp e with rfl|k
      · exact le_rfl
      exact l i (Multiset.mem_cons_of_mem k)
    exact ((prefix1 (show 7≤b by omega)).addOne v low).ys B hb
  exact ((prefix1 (show 7≤a by omega)).addOne u l).ys B hb

theorem seven {M : Bag} (lo : ∀ i ∈ M, 6≤ i) (large : 6*M.card<M.sum) :
    ∃ a ∈ M, 7≤a := by
  by_contra no
  have eq : ∀ i ∈ M, i=6 := by
    intro i e
    have := lo i e
    by_contra c
    exact no ⟨i,e,by omega⟩
  have r : M.sum=6*M.card := by
    clear large no lo
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons i M ih =>
      specialize ih (fun j h => eq j (Multiset.mem_cons_of_mem h))
      have := eq _ (Multiset.mem_cons_self _ _)
      simp only [Multiset.sum_cons,Multiset.card_cons]
      omega
  omega

theorem doubleSix (ha : ∀ a ∈ A, 6≤a) (hb : ∀ b ∈ B, 4≤b)
    (ma : ∃ a ∈ A, 6≤a) (pay : B=0 → 6*A.card+2 ≤ A.sum) :
    Build 6 (Multiset.replicate 2 4 + A) ({6}+B) := by
  by_cases h : ∃ a ∈ A, 8≤a
  · obtain ⟨a,ea,u⟩ := h
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ea
    exact ((prefix2 u).addOne (by omega)
      (fun i e => ha _ (Multiset.mem_cons_of_mem e))).ys B hb
  have low : ∀ i ∈ A, i=6 ∨ i=7 := by
    intro i e
    have := ha i e
    by_contra n
    exact h ⟨i,e,by omega⟩
  by_cases z : B=0
  · specialize pay z
    obtain ⟨a,ea,u⟩ := seven ha (by omega)
    have := low a ea
    obtain rfl : a=7 := by omega
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ea
    rw [Multiset.sum_cons,Multiset.card_cons] at pay
    have l : ∀ i ∈ K, 6≤ i := fun i e => ha _ (Multiset.mem_cons_of_mem e)
    obtain ⟨b,eb,v⟩ := seven l (by omega)
    have := low b (Multiset.mem_cons_of_mem eb)
    obtain rfl : b=7 := by omega
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem eb
    rw [← Multiset.singleton_add,← Multiset.singleton_add 7 L,← add_assoc,← add_assoc]
    exact (start26HHZ.xs L (fun i e => l _ (Multiset.mem_cons_of_mem e))).ys B hb
  obtain ⟨d,L,rfl⟩ := pickOne z
  have u := hb _ (Multiset.mem_cons_self d L)
  have r : ∀ i ∈ L, 4≤ i := fun i e => hb _ (Multiset.mem_cons_of_mem e)
  by_cases p : d=4
  · subst d
    obtain ⟨a,ea,u⟩ := ma
    have aa := low a ea
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ea
    have l : ∀ i ∈ K, 6≤ i := fun i e => ha _ (Multiset.mem_cons_of_mem e)
    rcases aa with rfl|rfl
    · exact (start26GZE.addOne u l).addFace r
    exact (start26HZE.addOne u l).addFace r
  exact ((source6 (.inr rfl) (show 5≤d by omega)).xs _ ha).addFace r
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

theorem fulfill (h : Build y A ({y}+B)) {f t : ℕ}
    (ei : I=Multiset.replicate f 5+A) (ej : J=Multiset.replicate t 3+B)
    (sx : 2+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=2+I.sum) :
    P 2 y I J := by
  obtain ⟨k,j,g,u,v⟩ := h
  rw [ei,ej] at sx sy
  simp only [Multiset.sum_add,Multiset.sum_singleton,Multiset.card_add,
    Multiset.card_singleton,Multiset.card_replicate,Multiset.sum_replicate,
    smul_eq_mul] at sx sy u v
  obtain ⟨rfl,rfl⟩ : k=f ∧ j=t := by omega
  have z : Duo y (2 ::ₘ I) (y ::ₘ J) := by
    rw [ei,ej,← Multiset.singleton_add,← Multiset.singleton_add]
    unfold Seed at g
    convert g using 1 <;> ac_rfl
  exact (Path.harden z.2 (by decide)).marked (close6 1 2 2 2 3 2) rfl

theorem keepHigh {z k : ℕ} (low : k<6) (e : I=Multiset.replicate z k+A)
    (m : ∃ i ∈ I, 6≤ i) : ∃ i ∈ A, 6≤ i := by
  obtain ⟨i,hi,h⟩ := m
  rw [e] at hi
  refine ⟨i,(Multiset.mem_add.mp hi).resolve_left ?_,h⟩
  intro g
  have := (Multiset.mem_replicate.mp g).2
  omega

theorem bare : P 2 6 (4 ::ₘ 6 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  have z := @frozen_sound (ring2 2 2) (ring2 2 2) [] all8 [6,4,2] [3,6,3] [(2,6)]
    (replacement [35,34] [107,111]) [3265,1,6144,3200,67,3] (by decide)
  rw [show (↑([6,4,2] : List ℕ) : Bag)=2 ::ₘ 4 ::ₘ 6 ::ₘ 0 by decide,
    show (↑([3,6,3] : List ℕ) : Bag)=6 ::ₘ 3 ::ₘ 3 ::ₘ 0 by decide] at z
  exact (z.harden (by decide)).marked (close2 2 2) (by simp)

theorem plan6 {f t : ℕ} (ee : e=1 ∨ e=2) (ha : ∀ a ∈ A, 6≤a)
    (hb : ∀ b ∈ B, 4≤b) (ma : ∃ a ∈ A, 6≤a)
    (ei : I=Multiset.replicate f 5+(Multiset.replicate e 4+A))
    (ej : J=Multiset.replicate t 3+B) (sx : 2+I.sum=2*(I.card+J.card+2))
    (sy : 6+J.sum=2+I.sum) : P 2 6 I J := by
  have ux := sx
  have uy := sy
  rw [ei,ej] at ux uy
  simp only [Multiset.sum_add,Multiset.card_add,Multiset.card_replicate,
    Multiset.sum_replicate,smul_eq_mul] at ux uy
  rcases ee with rfl|rfl
  · by_cases ne : A ≠ {6} ∨ B≠0
    · exact fulfill (singleSix ha hb ma ne) ei ej sx sy
    push Not at ne
    obtain ⟨rfl,rfl⟩ := ne
    simp at ux uy
    obtain ⟨rfl,rfl⟩ : f=0 ∧ t=2 := by omega
    rw [ei,ej]
    exact bare
  apply fulfill (doubleSix ha hb ma ?_) ei ej sx sy
  intro h
  subst B
  simp at ux uy
  omega

theorem realizeMore (hy : 4 ≤ y) (hi : ∀ a ∈ I, 4≤a) (hj : ∀ b ∈ J, 3≤b)
    (mx : ∃ a ∈ I, 6≤a) (my : ∃ b ∈ y ::ₘ J, 6≤b)
    (sx : 2+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=2+I.sum)
    (le : 1≤I.count 4) (ge : I.count 4≤2) : P 2 y I J := by
  obtain ⟨K,ek,hk⟩ := peelLow 4 hi
  obtain ⟨A,ea,ha⟩ := peelLow 5 hk
  obtain ⟨B,eb,hb⟩ := peelLow 3 hj
  have a := keepHigh (by decide) ea (keepHigh (by decide) ek mx)
  have b : ∃ i ∈ y ::ₘ B, 6≤ i := by
    refine keepHigh (k:=3) (z:=J.count 3) ?_ ?_ my
    · decide
    rw [Multiset.add_cons,← eb]
  have ee : I.count 4=1 ∨ I.count 4=2 := by omega
  have ei : I=Multiset.replicate (K.count 5) 5+(Multiset.replicate (I.count 4) 4 + A) := by
    conv_lhs => rw [ek,ea]
    ac_rfl
  by_cases h : y=6
  · subst y
    exact plan6 ee ha hb a ei eb sx sy
  exact fulfill (other ee hy h ha hb a b) ei eb sx sy

end Triangle
end Tape
end Flux

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3.Flux.Tape.Triangle in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro y I J hy hi hj mx my sx sy le ge
  exact realizeMore hy hi hj mx my sx sy le ge
