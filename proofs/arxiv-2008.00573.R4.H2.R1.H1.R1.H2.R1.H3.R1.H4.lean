import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1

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

end Triangle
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
theorem rotated {Q : Demand} {l r : List Slot} {a b : Mask} {I J : List ℕ} (i : ℕ)
    (h : Path l (r.rotate i) a b I J Q) :
    Path l r a b I J Q := h.turn (List.rotate_perm _ _)

theorem repeatD {l : ℕ → List Slot}
    (h : ∀ n, Path (l (n+6)) (l n) all8 all8 (Multiset.replicate 2 3) (Multiset.replicate 4 3) ∅)
    (t : ℕ) : Path (l (6*t)) (l 0) all8 all8 (Multiset.replicate (2*t) 3) (Multiset.replicate (4*t) 3) ∅ := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    simp only [Nat.mul_succ,Multiset.replicate_add]
    rw [add_comm (Multiset.replicate (2*t) 3),add_comm (Multiset.replicate (4*t) 3)]
    exact (h _).plus ih
end Path
namespace Triangle
abbrev GateA := gate 0
abbrev B := twin 3 1
def Atom (r n : ℕ) : Bag := {6*n+(r+6)} + Multiset.replicate (2*n) 3
def Bare : Bag := ({7}+{7}+{7}+{3} : Bag)
def Walk (l m : List Slot) (I : Bag) := Open3 l m all8 I
def Lead (m : List Slot) (I : Bag) := Walk GateA m I ∧ Launch m I (Multiset.replicate (2*I.card) 3)
theorem first {m : List Slot} {I J K : Bag} (n : ℕ)
    (h : Path (gate n) m all8 all8 I J ∅)
    (e : K = {n+6} + I) (f : Multiset.replicate (2*K.card) 3 = {3}+{3}+J) :
    Lead m K := by
  unfold Lead Walk Open3
  rw [f,e]
  exact ⟨((load6 n).restrict (List.nil_subset _) (fun _ h => h)).plus h,(startCC n).more h⟩
theorem rest {l m : List Slot} {a : Mask} {I J K : Bag}
    (h : Path l m a all8 I J ∅) (e : K = I) (f : Multiset.replicate (2*K.card) 3 = J) :
    Open3 l m a K := by
  unfold Open3
  rwa [f,e]
theorem sHHHBBp0 : Path (ring4 3 2 1 2) (ring4 3 2 1 2) [] all8 ([7, 7, 3, 7] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7, 7, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 2
  have h := @frozen_sound (ring4 3 2 1 2) ((ring4 3 2 1 2).rotate 2) [] all8 [7, 7, 3, 7] [3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [40, 41, 35, 43] [123, 124, 129, 130]) [3296, 2, 3072, 3296, 2, 3072, 3168, 3074, 225, 3072, 3, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem sHHHBB : Three B B (Bare) := by
  have h := sHHHBBp0
  apply rest h
  all_goals simp only [Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Nat.reduceAdd,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm]
theorem s0AAL (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s0AA (x0 : ℕ) : Lead GateA (Atom 0 x0) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s0AAL x0)
  apply first (6*x0+0) h
  all_goals simp only [Atom,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]

theorem s0BBp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([n+6] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+6]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 0) (I:=[n+6]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3264, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s0BBp0s (n : ℕ) : Path (ring4 (n+9) 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+9) 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 9 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s0BB (x0 : ℕ) : Walk B B (Atom 0 x0) := by
  have h := ((s0BBp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+3) 2 1 2)) s0BBp0s x0))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
theorem s3ABL (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s3ABp0 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s3AB (x0 : ℕ) : Lead B (Atom 3 x0 + {3}) := by
  have h := ((Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s3ABL x0).plus s3ABp0)
  apply first (6*x0+3) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s3BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+6) 2 1 2) all8 all8 ([n+9] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+9]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+6) 2 1 2).rotate 0) (I:=[n+9]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3360, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s3BAp0s (n : ℕ) : Path (ring4 (n+12) 2 1 2) (ring4 (n+6) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+12) 2 1 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 12 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s3BAp1 : Path (ring4 6 2 1 2) (ring2 2 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 0
  have h := @frozen_sound (ring4 6 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3] [3, 3] []
    (replacement [0, 35] [105, 106]) [3168, 2, 3, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s3BA (x0 : ℕ) : Walk B GateA (Atom 3 x0 + {3}) := by
  have h := (((s3BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+6) 2 1 2)) s3BAp0s x0)).plus s3BAp1)
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm]
theorem s12AAL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s12AAp0 (n : ℕ) : Path (ring2 3 2) (ring2 (n+2) 2) all8 all8 ([n+8,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+8,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3328, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s12AAp0s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s12AA (x0 x1 : ℕ) : Lead GateA (Atom 1 x0 + Atom 2 x1 + {3}) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s12AAL x0).plus (s12AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s12AAp0s x1))
  apply first (6*x0+1) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s15ABL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15ABp0 (n : ℕ) : Path (ring2 3 2) (ring2 (n+5) 2) all8 all8 ([n+11,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+11,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3424, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15ABp0s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15ABp1 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s15AB (x0 x1 : ℕ) : Lead B (Atom 1 x0 + Atom 5 x1 + {3} + {3}) := by
  have h := ((((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s15ABL x0).plus (s15ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s15ABp0s x1)).plus s15ABp1)
  apply first (6*x0+1) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s15BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+8) 2 1 2) all8 all8 ([n+11] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+8) 2 1 2).rotate 0) (I:=[n+11]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3424, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15BAp0s (n : ℕ) : Path (ring4 (n+14) 2 1 2) (ring4 (n+8) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+14) 2 1 2)) (m:=(ring4 (n+8) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 14 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15BAp1 (n : ℕ) : Path (ring4 8 2 1 2) (ring2 (n+2) 2) all8 all8 ([3,3,n+7] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,n+7]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 8 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3,3,n+7]) (J:=[3, 3, 3, 3, 3, 3]) (false,37) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3296, 3074, 1, 2, 3072]
    (replacement [37, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s15BAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s15BA (x1 x0 : ℕ) : Walk B GateA (Atom 1 x1 + Atom 5 x0 + {3} + {3}) := by
  have h := ((((s15BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+8) 2 1 2)) s15BAp0s x0)).plus (s15BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s15BAp1s x1))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s24ABL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24ABp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+5) 2) all8 all8 ([3,n+10] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+10]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3,n+10]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3392, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24ABp0s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24ABp1 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s24AB (x0 x1 : ℕ) : Lead B (Atom 2 x0 + Atom 4 x1 + {3} + {3}) := by
  have h := ((((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s24ABL x0).plus (s24ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s24ABp0s x1)).plus s24ABp1)
  apply first (6*x0+2) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s24BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+8] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+8]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3328, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24BAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24BAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+2) 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3392, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s24BAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s24BA (x0 x1 : ℕ) : Walk B GateA (Atom 2 x0 + Atom 4 x1 + {3} + {3}) := by
  have h := ((((s24BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s24BAp0s x0)).plus (s24BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s24BAp1s x1))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s45AAL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45AAp0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+6) 2 1 2) all8 all8 ([n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3424, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45AAp0s (n : ℕ) : Path (ring4 (n+12) 2 1 2) (ring4 (n+6) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+12) 2 1 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 12 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45AAp1 : Path (ring4 6 2 1 2) (ring2 2 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 0
  have h := @frozen_sound (ring4 6 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3] [3, 3] []
    (replacement [0, 35] [105, 106]) [3171, 3, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s45AA (x0 x1 : ℕ) : Lead GateA (Atom 4 x0 + Atom 5 x1 + {3} + {3} + {3}) := by
  have h := ((((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) s45AAL x0).plus (s45AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+6) 2 1 2)) s45AAp0s x1)).plus s45AAp1)
  apply first (6*x0+4) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s45BBp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([n+10] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 0) (I:=[n+10]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3392, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45BBp0s (n : ℕ) : Path (ring4 (n+13) 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+13) 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 13 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45BBp1 (n : ℕ) : Path (ring4 7 2 1 2) (ring2 (n+5) 2) all8 all8 ([3,n+11,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 7 2 1 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3,n+11,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,36) n (ring4 7 2 1 2) [3168, 2, 3, 3072, 3424, 3168, 3074, 2, 0, 3072]
    (replacement [36, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45BBp1s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s45BBp2 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s45BB (x0 x1 : ℕ) : Walk B B (Atom 4 x0 + Atom 5 x1 + {3} + {3} + {3}) := by
  have h := (((((s45BBp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+7) 2 1 2)) s45BBp0s x0)).plus (s45BBp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s45BBp1s x1)).plus s45BBp2)
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s114AAL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s114AAp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s114AAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s114AAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+2) 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3392, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s114AAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s114AA (x0 x1 x2 : ℕ) : Lead GateA (Atom 1 x0 + Atom 1 x1 + Atom 4 x2 + {3} + {3}) := by
  have h := (((((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s114AAL x0).plus (s114AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s114AAp0s x1)).plus (s114AAp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s114AAp1s x2))
  apply first (6*x0+1) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s144ABL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144ABp0 (n : ℕ) : Path (ring2 3 2) (ring2 (n+4) 2) all8 all8 ([n+10,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[n+10,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3392, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144ABp0s (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144ABp1 (n : ℕ) : Path (ring2 4 2) (ring2 (n+5) 2) all8 all8 ([3,n+10] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+10]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3,n+10]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3392, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144ABp1s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144ABp2 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s144AB (x0 x1 x2 : ℕ) : Lead B (Atom 1 x0 + Atom 4 x1 + Atom 4 x2 + {3} + {3} + {3}) := by
  have h := ((((((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s144ABL x0).plus (s144ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s144ABp0s x1)).plus (s144ABp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s144ABp1s x2)).plus s144ABp2)
  apply first (6*x0+1) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s144BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([n+10] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 0) (I:=[n+10]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3392, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144BAp0s (n : ℕ) : Path (ring4 (n+13) 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+13) 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 13 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144BAp1 (n : ℕ) : Path (ring4 7 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3,n+7] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+7]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 7 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[3,n+7]) (J:=[3, 3, 3, 3]) (false,36) n (ring4 7 2 1 2) [3168, 2, 3, 3072, 3296, 3074]
    (replacement [36, 37, 0, 36] [111, 112, 108, 109]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144BAp1s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144BAp2 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+2) 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3392, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s144BAp2s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s144BA (x1 x0 x2 : ℕ) : Walk B GateA (Atom 1 x1 + Atom 4 x0 + Atom 4 x2 + {3} + {3} + {3}) := by
  have h := ((((((s144BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+7) 2 1 2)) s144BAp0s x0)).plus (s144BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s144BAp1s x1)).plus (s144BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s144BAp2s x2))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s222AAL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s222AAp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+3) 2) all8 all8 ([3,n+8] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+8]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3328, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s222AAp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s222AAp1 (n : ℕ) : Path (ring2 3 2) (ring2 (n+2) 2) all8 all8 ([n+8,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+8,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3328, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s222AAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s222AA (x0 x1 x2 : ℕ) : Lead GateA (Atom 2 x0 + Atom 2 x1 + Atom 2 x2 + {3} + {3}) := by
  have h := (((((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s222AAL x0).plus (s222AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s222AAp0s x1)).plus (s222AAp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s222AAp1s x2))
  apply first (6*x0+2) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s225ABL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225ABp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+3) 2) all8 all8 ([3,n+8] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+8]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3328, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225ABp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225ABp1 (n : ℕ) : Path (ring2 3 2) (ring2 (n+5) 2) all8 all8 ([n+11,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+11,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3424, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225ABp1s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225ABp2 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s225AB (x0 x1 x2 : ℕ) : Lead B (Atom 2 x0 + Atom 2 x1 + Atom 5 x2 + {3} + {3} + {3}) := by
  have h := ((((((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s225ABL x0).plus (s225ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s225ABp0s x1)).plus (s225ABp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s225ABp1s x2)).plus s225ABp2)
  apply first (6*x0+2) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s225BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+8] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+8]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3328, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225BAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225BAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+3) 2) all8 all8 ([n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3424, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225BAp1s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225BAp2 (n : ℕ) : Path (ring2 3 2) (ring2 (n+2) 2) all8 all8 ([n+8,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+8,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3328, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s225BAp2s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s225BA (x0 x2 x1 : ℕ) : Walk B GateA (Atom 2 x0 + Atom 2 x2 + Atom 5 x1 + {3} + {3} + {3}) := by
  have h := ((((((s225BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s225BAp0s x0)).plus (s225BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s225BAp1s x1)).plus (s225BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s225BAp2s x2))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s255AAL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255AAp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+6) 2) all8 all8 ([3,n+11] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3,n+11]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3424, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255AAp0s (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255AAp1 (n : ℕ) : Path (ring2 6 2) (ring4 (n+6) 2 1 2) all8 all8 ([n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3424, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255AAp1s (n : ℕ) : Path (ring4 (n+12) 2 1 2) (ring4 (n+6) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+12) 2 1 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 12 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255AAp2 : Path (ring4 6 2 1 2) (ring2 2 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 0
  have h := @frozen_sound (ring4 6 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3] [3, 3] []
    (replacement [0, 35] [105, 106]) [3171, 3, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s255AA (x0 x1 x2 : ℕ) : Lead GateA (Atom 2 x0 + Atom 5 x1 + Atom 5 x2 + {3} + {3} + {3} + {3}) := by
  have h := ((((((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s255AAL x0).plus (s255AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) s255AAp0s x1)).plus (s255AAp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring4 (n+6) 2 1 2)) s255AAp1s x2)).plus s255AAp2)
  apply first (6*x0+2) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s255BBp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+8] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+8]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3328, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+3) 2) all8 all8 ([n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3424, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp1s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp2 (n : ℕ) : Path (ring2 3 2) (ring2 (n+5) 2) all8 all8 ([n+11,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+11,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3424, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp2s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s255BBp3 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s255BB (x0 x1 x2 : ℕ) : Walk B B (Atom 2 x0 + Atom 5 x1 + Atom 5 x2 + {3} + {3} + {3} + {3}) := by
  have h := (((((((s255BBp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s255BBp0s x0)).plus (s255BBp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s255BBp1s x1)).plus (s255BBp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s255BBp2s x2)).plus s255BBp3)
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s444AAL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444AAp0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3392, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444AAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444AAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+2) 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3395, 3, 3168, 3074, 3074, 99, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444AAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s444AA (x0 x1 x2 : ℕ) : Lead GateA (Atom 4 x0 + Atom 4 x1 + Atom 4 x2 + {3} + {3} + {3} + {3}) := by
  have h := (((((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) s444AAL x0).plus (s444AAp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s444AAp0s x1)).plus (s444AAp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s444AAp1s x2))
  apply first (6*x0+4) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s444BBp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([n+10] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 0) (I:=[n+10]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3392, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp0s (n : ℕ) : Path (ring4 (n+13) 2 1 2) (ring4 (n+7) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+13) 2 1 2)) (m:=(ring4 (n+7) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 13 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp1 (n : ℕ) : Path (ring4 7 2 1 2) (ring2 (n+4) 2) all8 all8 ([3,n+10,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+10,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 7 2 1 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3,n+10,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,36) n (ring4 7 2 1 2) [3168, 2, 3, 3072, 3392, 3168, 3074, 2, 0, 3072]
    (replacement [36, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp1s (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp2 (n : ℕ) : Path (ring2 4 2) (ring2 (n+5) 2) all8 all8 ([3,n+10] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+10]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3,n+10]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3392, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp2s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s444BBp3 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s444BB (x0 x1 x2 : ℕ) : Walk B B (Atom 4 x0 + Atom 4 x1 + Atom 4 x2 + {3} + {3} + {3} + {3}) := by
  have h := (((((((s444BBp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+7) 2 1 2)) s444BBp0s x0)).plus (s444BBp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) s444BBp1s x1)).plus (s444BBp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s444BBp2s x2)).plus s444BBp3)
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s555ABL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555ABp0 (n : ℕ) : Path (ring2 7 2) (ring2 (n+3) 2) all8 all8 ([3,n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 7 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,33) n (ring2 7 2) [3168, 3424, 3074, 1, 3168, 3074, 3074, 99, 3072, 4, 3, 3072]
    (replacement [33, 43] [129, 130]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555ABp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555ABp1 (n : ℕ) : Path (ring2 3 2) (ring2 (n+5) 2) all8 all8 ([n+11,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+11,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3424, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555ABp1s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555ABp2 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s555AB (x0 x1 x2 : ℕ) : Lead B (Atom 5 x0 + Atom 5 x1 + Atom 5 x2 + {3} + {3} + {3} + {3} + {3}) := by
  have h := ((((((Path.repeatD (l:=fun n => (ring2 (n+7) 2)) s555ABL x0).plus (s555ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s555ABp0s x1)).plus (s555ABp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s555ABp1s x2)).plus s555ABp2)
  apply first (6*x0+5) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s555BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+8) 2 1 2) all8 all8 ([n+11] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+8) 2 1 2).rotate 0) (I:=[n+11]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3424, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp0s (n : ℕ) : Path (ring4 (n+14) 2 1 2) (ring4 (n+8) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+14) 2 1 2)) (m:=(ring4 (n+8) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 14 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp1 (n : ℕ) : Path (ring4 8 2 1 2) (ring2 (n+6) 2) all8 all8 ([3,3,n+11] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,n+11]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 8 2 1 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3,3,n+11]) (J:=[3, 3, 3, 3, 3, 3]) (false,37) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3424, 3074, 1, 2, 3072]
    (replacement [37, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp1s (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp2 (n : ℕ) : Path (ring2 6 2) (ring4 (n+6) 2 1 2) all8 all8 ([n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3424, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp2s (n : ℕ) : Path (ring4 (n+12) 2 1 2) (ring4 (n+6) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+12) 2 1 2)) (m:=(ring4 (n+6) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 12 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s555BAp3 : Path (ring4 6 2 1 2) (ring2 2 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 0
  have h := @frozen_sound (ring4 6 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3] [3, 3] []
    (replacement [0, 35] [105, 106]) [3171, 3, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s555BA (x0 x1 x2 : ℕ) : Walk B GateA (Atom 5 x0 + Atom 5 x1 + Atom 5 x2 + {3} + {3} + {3} + {3} + {3}) := by
  have h := (((((((s555BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+8) 2 1 2)) s555BAp0s x0)).plus (s555BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) s555BAp1s x1)).plus (s555BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring4 (n+6) 2 1 2)) s555BAp2s x2)).plus s555BAp3)
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s117ABL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117ABp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117ABp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117ABp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+5) 2) all8 all8 ([n+13,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+13,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+13,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring4 5 2 1 2) [3488, 2, 3072, 3168, 3074, 101, 3072, 4, 0, 3072]
    (replacement [32, 41] [123, 124]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117ABp1s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117ABp2 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem s117AB (x0 x1 x2 : ℕ) : Lead B (Atom 1 x0 + Atom 1 x1 + Atom 7 x2 + {3} + {3} + {3}) := by
  have h := ((((((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) s117ABL x0).plus (s117ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) s117ABp0s x1)).plus (s117ABp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) s117ABp1s x2)).plus s117ABp2)
  apply first (6*x0+1) h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem s117BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+10) 2 1 2) all8 all8 ([n+13] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+13]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+10) 2 1 2).rotate 0) (I:=[n+13]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3488, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117BAp0s (n : ℕ) : Path (ring4 (n+16) 2 1 2) (ring4 (n+10) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+16) 2 1 2)) (m:=(ring4 (n+10) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 16 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117BAp1 (n : ℕ) : Path (ring4 10 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([3,n+7,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 10 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[3,n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,36) n (ring4 10 2 1 2) [3168, 2, 3, 3072, 3296, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [36, 39, 0, 43] [117, 118, 129, 130]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117BAp1s (n : ℕ) : Path (ring4 (n+8) 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+8) 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117BAp2 (n : ℕ) : Path (ring4 2 2 1 2) (ring2 (n+2) 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 2 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring4 2 2 1 2) [3299, 3, 1, 3072]
    (replacement [32, 35] [105, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem s117BAp2s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem s117BA (x1 x2 x0 : ℕ) : Walk B GateA (Atom 1 x1 + Atom 1 x2 + Atom 7 x0 + {3} + {3} + {3}) := by
  have h := ((((((s117BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+10) 2 1 2)) s117BAp0s x0)).plus (s117BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+2) 2 1 2)) s117BAp1s x1)).plus (s117BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) s117BAp2s x2))
  apply rest h
  all_goals simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH12ABp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12ABp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12ABp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([7,3,7,n+8,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,3,7,n+8,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 0) (I:=[7,3,7,n+8,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (false,39) n (ring4 5 2 1 2) [3296, 2, 3072, 3168, 3074, 229, 3072, 257, 3072, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [39, 46, 37, 42] [138, 139, 126, 127]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12ABp1s (n : ℕ) : Path (ring4 (n+9) 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+9) 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 9 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem sHHH12AB (x0 x1 : ℕ) : Lead B (Atom 1 x0 + Atom 2 x1 + {3} + Bare) := by
  have h := ((((sHHH12ABp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) sHHH12ABp0s x0)).plus (sHHH12ABp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+3) 2 1 2)) sHHH12ABp1s x1))
  apply first 1 h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH12BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+8] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+8]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3328, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12BAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12BAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+2) 2) all8 all8 ([7,3,7,7,3,n+7] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,3,7,7,3,n+7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[7,3,7,7,3,n+7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (false,47) n (ring4 5 2 1 2) [3296, 2, 3072, 3168, 3074, 229, 3072, 225, 3072, 3074, 3074, 99, 3072, 4, 3072, 3296, 2, 0, 3072]
    (replacement [47, 50] [150, 151]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH12BAp1s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem sHHH12BA (x1 x0 : ℕ) : Walk B GateA (Atom 1 x1 + Atom 2 x0 + {3} + Bare) := by
  have h := ((((sHHH12BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) sHHH12BAp0s x0)).plus (sHHH12BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) sHHH12BAp1s x1))
  apply rest h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH114ABp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([7,3,7,n+7,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,3,7,n+7,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 0) (I:=[7,3,7,n+7,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (false,39) n (ring4 5 2 1 2) [3296, 2, 3072, 3168, 3074, 229, 3072, 225, 3072, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [39, 46, 37, 42] [138, 139, 126, 127]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp1s (n : ℕ) : Path (ring4 (n+8) 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+8) 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp2 (n : ℕ) : Path (ring4 2 2 1 2) (ring2 (n+5) 2) all8 all8 ([n+10] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 2 2 1 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[n+10]) (J:=[3, 3]) (false,32) n (ring4 2 2 1 2) [3392, 2, 0, 3072]
    (replacement [32, 35] [105, 106]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp2s (n : ℕ) : Path (ring2 (n+11) 2) (ring2 (n+5) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+11) 2)) (m:=(ring2 (n+5) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 11 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114ABp3 : Path (ring2 5 2) (ring4 3 2 1 2) all8 all8 ([3] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[3, 3]) 2
  have h := @frozen_sound (ring2 5 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3] [3, 3] []
    (replacement [0, 32, 32, 33] [96, 97, 99, 100]) [3168, 3074] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
set_option maxHeartbeats 500000 in
theorem sHHH114AB (x0 x1 x2 : ℕ) : Lead B (Atom 1 x0 + Atom 1 x1 + Atom 4 x2 + {3} + {3} + Bare) := by
  have h := (((((((sHHH114ABp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) sHHH114ABp0s x0)).plus (sHHH114ABp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+2) 2 1 2)) sHHH114ABp1s x1)).plus (sHHH114ABp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+5) 2)) sHHH114ABp2s x2)).plus sHHH114ABp3)
  apply first 1 h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH114BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([7,7,3,n+7] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,7,3,n+7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[7,7,3,n+7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,40) n (ring4 3 2 1 2) [3296, 2, 3072, 3296, 2, 3072, 3168, 3074, 225, 3072, 3, 3074]
    (replacement [40, 41, 35, 43] [123, 124, 129, 130]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114BAp0s (n : ℕ) : Path (ring4 (n+9) 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+9) 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 9 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114BAp1 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+4) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+4) 2 1 2).rotate 2) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3299, 3, 3074]
    (replacement [32, 32, 0, 34] [97, 98, 102, 103]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114BAp1s (n : ℕ) : Path (ring4 (n+10) 2 1 2) (ring4 (n+4) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+10) 2 1 2)) (m:=(ring4 (n+4) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 10 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114BAp2 (n : ℕ) : Path (ring4 4 2 1 2) (ring2 (n+2) 2) all8 all8 ([7,3,n+10,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,3,n+10,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 4 2 1 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[7,3,n+10,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,37) n (ring4 4 2 1 2) [3299, 3, 3168, 3074, 3074, 323, 0, 3072, 3168, 3074, 1, 1, 3072]
    (replacement [37, 44] [132, 133]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH114BAp2s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem sHHH114BA (x0 x1 x2 : ℕ) : Walk B GateA (Atom 1 x0 + Atom 1 x1 + Atom 4 x2 + {3} + {3} + Bare) := by
  have h := ((((((sHHH114BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+3) 2 1 2)) sHHH114BAp0s x0)).plus (sHHH114BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+4) 2 1 2)) sHHH114BAp1s x1)).plus (sHHH114BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) sHHH114BAp2s x2))
  apply rest h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH222ABL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222ABp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+3) 2) all8 all8 ([3,n+8] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+8]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3328, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222ABp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222ABp1 (n : ℕ) : Path (ring2 3 2) (ring4 (n+3) 2 1 2) all8 all8 ([7,7,3,7,n+8,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,7,3,7,n+8,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[7,7,3,7,n+8,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (false,42) n (ring2 3 2) [3296, 3296, 3074, 2, 3072, 3168, 3074, 229, 3072, 3076, 261, 3072, 3076, 101, 3072, 4, 3072]
    (replacement [42, 43, 39, 48] [129, 130, 144, 145]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222ABp1s (n : ℕ) : Path (ring4 (n+9) 2 1 2) (ring4 (n+3) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+9) 2 1 2)) (m:=(ring4 (n+3) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 9 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem sHHH222AB (x0 x1 x2 : ℕ) : Lead B (Atom 2 x0 + Atom 2 x1 + Atom 2 x2 + {3} + {3} + Bare) := by
  have h := (((((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) sHHH222ABL x0).plus (sHHH222ABp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) sHHH222ABp0s x1)).plus (sHHH222ABp1 (6*x2))).plus (Path.repeatD (l:=fun n => (ring4 (n+3) 2 1 2)) sHHH222ABp1s x2))
  apply first (6*x0+2) h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]
theorem sHHH222BAp0 (n : ℕ) : Path (ring4 3 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+8] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 3 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+8]) (J:=[3, 3]) (false,32) n (ring4 3 2 1 2) [3328, 2, 3072]
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222BAp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222BAp1 (n : ℕ) : Path (ring4 5 2 1 2) (ring2 (n+3) 2) all8 all8 ([7,3,7,7,3,n+8] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[7,3,7,7,3,n+8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring4 5 2 1 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[7,3,7,7,3,n+8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (false,47) n (ring4 5 2 1 2) [3296, 2, 3072, 3168, 3074, 229, 3072, 225, 3072, 3074, 3074, 99, 3072, 4, 3072, 3328, 2, 0, 3072]
    (replacement [47, 50] [150, 151]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222BAp1s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222BAp2 (n : ℕ) : Path (ring2 3 2) (ring2 (n+2) 2) all8 all8 ([n+8,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[n+8,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3328, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem sHHH222BAp2s (n : ℕ) : Path (ring2 (n+8) 2) (ring2 (n+2) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+8) 2)) (m:=(ring2 (n+2) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 8 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
set_option maxHeartbeats 500000 in
theorem sHHH222BA (x0 x1 x2 : ℕ) : Walk B GateA (Atom 2 x0 + Atom 2 x1 + Atom 2 x2 + {3} + {3} + Bare) := by
  have h := ((((((sHHH222BAp0 (6*x0)).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) sHHH222BAp0s x0)).plus (sHHH222BAp1 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) sHHH222BAp1s x1)).plus (sHHH222BAp2 (6*x2))).plus (Path.repeatD (l:=fun n => (ring2 (n+2) 2)) sHHH222BAp2s x2))
  apply rest h
  all_goals simp only [Atom,Bare,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
  all_goals simp only [add_comm,add_left_comm,add_assoc]

theorem Walk.join {l m r : List Slot} {I J : Bag} (h : Walk l m I)
    (k : Walk m r J) : Walk l r (I+J) := Open3.join h k

theorem Lead.join {m r : List Slot} {I J : Bag} (h : Lead m I)
    (k : Walk m r J) : Lead r (I+J) := by
  refine ⟨h.1.join k,?_⟩
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
  exact h.2.more k

def Double (I : Bag) := Lead GateA I ∧ Walk B B I
def Flip (I : Bag) := Lead B I ∧ Walk B GateA I
def Single (I : Bag) := Lead GateA I ∧ Flip (I+Bare)
def Ready (I : Bag) := Double I ∨ Flip I ∨ Single I

variable {I J : Bag}
theorem Double.flip (h : Double I) (k : Flip J) : Flip (I+J) :=
  ⟨h.1.join k.1.1,h.2.join k.2⟩
theorem Single.flip (h : Single I) (k : Flip J) : Flip (I+J) := by
  refine ⟨h.1.join k.1.1,?_⟩
  rw [add_comm]
  exact k.2.join h.1.1
theorem Double.ready (h : Double I) (k : Ready J) : Ready (I+J) := by
  rcases k with k|k|k
  · exact Or.inl ⟨h.1.join k.1.1,h.2.join k.2⟩
  · exact Or.inr (Or.inl (h.flip k))
  · exact Or.inr (Or.inr ⟨h.1.join k.1.1,by rw [add_assoc]; exact h.flip k.2⟩)
theorem Flip.ready (h : Flip I) (k : Ready J) : Ready (I+J) := by
  rcases k with k|k|k
  · rw [add_comm]
    exact Or.inr (Or.inl (k.flip h))
  · exact Or.inl ⟨h.1.join k.2,h.2.join k.1.1⟩
  · rw [add_comm]
    exact Or.inr (Or.inl (k.flip h))
theorem Ready.add (h : Ready I) (k : Ready J) : Ready (I+J) := by
  rcases h with h|h|h
  · exact h.ready k
  · exact h.ready k
  rcases k with k|k|k
  · rw [add_comm]
    exact k.ready (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl (h.flip k))
  · refine Or.inr (Or.inr ⟨h.1.join k.1.1,?_⟩)
    rw [add_assoc]
    exact h.flip k.2

def Biz (I : Bag) := ∃ J : Bag, ∃ n : ℕ, I = J + n • Bare ∧ (J=0 ∨ Ready J)
theorem Ready.biz (h : Ready I) : Biz I := ⟨I,0,by simp,Or.inr h⟩
theorem bareBiz : Biz Bare := ⟨0,1,by rw [one_nsmul,zero_add],Or.inl rfl⟩
theorem zeroBiz : Biz 0 := ⟨0,0,by simp,Or.inl rfl⟩
theorem Biz.add (h : Biz I) (k : Biz J) : Biz (I+J) := by
  obtain ⟨I',m,rfl,hi⟩ := h
  obtain ⟨J',n,rfl,hj⟩ := k
  refine ⟨I'+J',m+n,by rw [add_nsmul]; ac_rfl,?_⟩
  rcases hi with rfl|hi
  · rwa [zero_add]
  rcases hj with rfl|hj
  · rw [add_zero]
    exact Or.inr hi
  exact Or.inr (hi.add hj)

theorem bares (n : ℕ) : Walk B B (n • Bare) := by
  induction n with
  | zero =>
    simp only [Walk,Open3,zero_nsmul,Multiset.card_zero,Nat.mul_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.join (Path.restrict sHHHBB (List.nil_subset _) (fun _ h => h))

theorem Biz.endings (h : Biz I) (ne : I ≠ 0) : Lead GateA I ∨ Lead B I ∨ Three B B I := by
  obtain ⟨J,n,rfl,hj⟩ := h
  cases n with
  | zero =>
    simp only [zero_nsmul,add_zero] at ne ⊢
    rcases hj with h|h|h|h
    · exact (ne h).elim
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inl h.1
  | succ n =>
    rw [succ_nsmul,add_comm (n • Bare),← add_assoc]
    rcases hj with h|h|h|h
    · rw [h,zero_add]
      exact Or.inr (Or.inr (Open3.join sHHHBB (bares n)))
    · rw [add_comm J]
      exact Or.inr (Or.inr (Open3.join (Open3.join sHHHBB h.2) (bares n)))
    · exact Or.inr (Or.inl ((h.1.join (by simpa only [one_nsmul] using bares 1 : Walk B B Bare)).join (bares n)))
    · exact Or.inr (Or.inl (h.2.1.join (bares n)))

theorem Biz.finish {x y : ℕ} (h : Biz (x ::ₘ I))
    (eq : Multiset.replicate (2*(x ::ₘ I).card) 3 = y ::ₘ J)
    (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  rcases h.endings (by simp) with h|h|h
  · exact Launch.close (eq ▸ h.2) stopCC hx hy
  · exact Launch.close (eq ▸ h.2) stopDB hx hy
  · have r := Path.harden h (by decide)
    rw [eq] at r
    exact r.uniform (close4 3 2 1 2) hx hy
theorem biz0 (a : ℕ) : Biz (Atom 0 a) :=
  Ready.biz (Or.inl ⟨s0AA a, s0BB a⟩)
theorem biz3 (a : ℕ) : Biz (Atom 3 a + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s3AB a, s3BA a⟩))
theorem biz12 (a b : ℕ) : Biz (Atom 1 a + Atom 2 b + {3}) :=
  Ready.biz (Or.inr (Or.inr ⟨s12AA a b, sHHH12AB a b, sHHH12BA a b⟩))
theorem biz15 (a b : ℕ) : Biz (Atom 1 a + Atom 5 b + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s15AB a b, s15BA a b⟩))
theorem biz24 (a b : ℕ) : Biz (Atom 2 a + Atom 4 b + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s24AB a b, s24BA a b⟩))
theorem biz45 (a b : ℕ) : Biz (Atom 4 a + Atom 5 b + {3} + {3} + {3}) :=
  Ready.biz (Or.inl ⟨s45AA a b, s45BB a b⟩)
theorem biz117 (a b c : ℕ) : Biz (Atom 1 a + Atom 1 b + Atom 7 c + {3} + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s117AB a b c, s117BA a b c⟩))
theorem biz114 (a b c : ℕ) : Biz (Atom 1 a + Atom 1 b + Atom 4 c + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inr ⟨s114AA a b c, sHHH114AB a b c, sHHH114BA a b c⟩))
theorem biz144 (a b c : ℕ) : Biz (Atom 1 a + Atom 4 b + Atom 4 c + {3} + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s144AB a b c, s144BA a b c⟩))
theorem biz222 (a b c : ℕ) : Biz (Atom 2 a + Atom 2 b + Atom 2 c + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inr ⟨s222AA a b c, sHHH222AB a b c, sHHH222BA a b c⟩))
theorem biz225 (a b c : ℕ) : Biz (Atom 2 a + Atom 2 b + Atom 5 c + {3} + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s225AB a b c, s225BA a b c⟩))
theorem biz255 (a b c : ℕ) : Biz (Atom 2 a + Atom 5 b + Atom 5 c + {3} + {3} + {3} + {3}) :=
  Ready.biz (Or.inl ⟨s255AA a b c, s255BB a b c⟩)
theorem biz444 (a b c : ℕ) : Biz (Atom 4 a + Atom 4 b + Atom 4 c + {3} + {3} + {3} + {3}) :=
  Ready.biz (Or.inl ⟨s444AA a b c, s444BB a b c⟩)
theorem biz555 (a b c : ℕ) : Biz (Atom 5 a + Atom 5 b + Atom 5 c + {3} + {3} + {3} + {3} + {3}) :=
  Ready.biz (Or.inr (Or.inl ⟨s555AB a b c, s555BA a b c⟩))

theorem bump (c : ℕ) : Atom 1 (c+1) = Atom 7 c + {3} + {3} := by
  simp only [Atom,Nat.mul_succ,Multiset.replicate_succ,
    ← Multiset.singleton_add,Nat.add_assoc,Nat.reduceAdd]
  ac_rfl

theorem biz111 (a b c : ℕ) : Biz (Atom 1 a + Atom 1 b + Atom 1 c + {3}) := by
  cases c with
  | succ c =>
    rw [bump]
    convert biz117 a b c using 1
    ac_rfl
  | zero =>
    cases b with
    | succ b =>
      rw [bump]
      convert biz117 a 0 b using 1
      ac_rfl
    | zero =>
      cases a with
      | succ a =>
        rw [bump]
        convert biz117 0 0 a using 1
        ac_rfl
      | zero =>
        simpa [Atom,Bare] using bareBiz

def Block (r : ℕ) (I : Bag) := ∃ d : ℕ, r=3*d ∧ Biz (I + Multiset.replicate d 3)

theorem sing (a   r : ℕ)
    (hr : r = 0 ∨ r = 3) :
    Block (r) (Atom r a) := by
  rcases hr with rfl|rfl
  · refine ⟨0,rfl,?_⟩
    have b := biz0 a
    simp only [Multiset.replicate_zero,add_zero]
    exact b
  · refine ⟨1,rfl,?_⟩
    have b := biz3 a
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    exact b
theorem pair (a b   r s : ℕ)
    (hr : r = 1 ∨ r = 4)    (hs : s = 2 ∨ s = 5) :
    Block (r+s) (Atom r a + Atom s b) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · refine ⟨1,rfl,?_⟩
    have b := biz12 a b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    exact b
  · refine ⟨2,rfl,?_⟩
    have b := biz15 a b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨2,rfl,?_⟩
    have b := biz24 b a
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz45 a b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
theorem trio1 (a b c   r s t : ℕ)
    (hr : r = 1 ∨ r = 4)    (hs : s = 1 ∨ s = 4)    (ht : t = 1 ∨ t = 4) :
    Block (r+s+t) (Atom r a + Atom s b + Atom t c) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · refine ⟨1,rfl,?_⟩
    have b := biz111 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    exact b
  · refine ⟨2,rfl,?_⟩
    have b := biz114 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨2,rfl,?_⟩
    have b := biz114 a c b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz144 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨2,rfl,?_⟩
    have b := biz114 b c a
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz144 b a c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz144 c a b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨4,rfl,?_⟩
    have b := biz444 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
theorem trio2 (a b c   r s t : ℕ)
    (hr : r = 2 ∨ r = 5)    (hs : s = 2 ∨ s = 5)    (ht : t = 2 ∨ t = 5) :
    Block (r+s+t) (Atom r a + Atom s b + Atom t c) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · refine ⟨2,rfl,?_⟩
    have b := biz222 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz225 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz225 a c b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨4,rfl,?_⟩
    have b := biz255 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨3,rfl,?_⟩
    have b := biz225 b c a
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨4,rfl,?_⟩
    have b := biz255 b a c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨4,rfl,?_⟩
    have b := biz255 c a b
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl
  · refine ⟨5,rfl,?_⟩
    have b := biz555 a b c
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    convert b using 1
    ac_rfl

theorem Block.add {r s : ℕ} (a : Block r I) (b : Block s J) : Block (r+s) (I+J) := by
  obtain ⟨d,rfl,h⟩ := a
  obtain ⟨e,rfl,k⟩ := b
  refine ⟨d+e,by omega,?_⟩
  rw [Multiset.replicate_add]
  convert h.add k using 1
  ac_rfl
theorem blockZero : Block 0 0 := ⟨0,rfl,by simpa using zeroBiz⟩

def One (g : ℕ) (r : ℕ) (I : Bag) :=
  ∃ t, I = Atom r t ∧ (r=g ∨ r=g+3)
def Rem (r : ℕ) (I : Bag) :=
  (r=0 ∧ I=0) ∨ (∃ g, (g=1 ∨ g=2) ∧
  (One g r I ∨ ∃ s t J K, r=s+t ∧ I=J+K ∧ One g s J ∧ One g t K))
def Packed (r : ℕ) (I : Bag) :=
  ∃ u v J K, r=u+v ∧ I=J+K ∧ Block u J ∧ Rem v K

theorem Packed.plus {r s : ℕ} (a : Packed r I) (b : Block s J) : Packed (r+s) (I+J) := by
  obtain ⟨u,v,X,Y,rfl,rfl,h,k⟩ := a
  exact ⟨u+s,v,X+J,Y,by omega,by ac_rfl,h.add b,k⟩

theorem endBlock {u : ℕ} (h : Block u I) : Packed u I :=
  ⟨u,0,I,0,by simp,by simp,h,Or.inl ⟨rfl,rfl⟩⟩
theorem partialPack {u : ℕ} (h : Rem u I) : Packed u I :=
  ⟨0,u,0,I,by simp,by simp,blockZero,h⟩

theorem One.rem {g r : ℕ} (hg : g=1 ∨ g=2) (h : One g r I) : Rem r I :=
  Or.inr ⟨g,hg,Or.inl h⟩

theorem pairOne {g h r s : ℕ} (a : One g r I) (b : One h s J)
    (hg : g=1 ∨ g=2) (hh : h=1 ∨ h=2) (ne : g ≠ h) : Block (r+s) (I+J) := by
  obtain ⟨x,rfl,p⟩ := a
  obtain ⟨y,rfl,q⟩ := b
  rcases hg with rfl|rfl <;> rcases hh with rfl|rfl
  · exact (ne rfl).elim
  · exact pair x y r s p q
  · rw [add_comm r,add_comm (Atom r x)]
    exact pair y x s r q p
  · exact (ne rfl).elim
theorem Rem.push {g r s : ℕ} (h : Rem r I) (hg : g=1 ∨ g=2) (b : One g s J) :
    Packed (r+s) (I+J) := by
  rcases h with ⟨rfl,rfl⟩|⟨f,hf,a|⟨u,v,X,Y,rfl,rfl,a,k⟩⟩
  · rw [zero_add,zero_add]
    exact partialPack (One.rem hg b)
  · by_cases e : f = g
    · subst f
      exact partialPack (Or.inr ⟨g,hg,Or.inr ⟨r,s,I,J,rfl,rfl,a,b⟩⟩)
    exact endBlock (pairOne a b hf hg e)
  · by_cases e : f = g
    · subst f
      obtain ⟨x,rfl,p⟩ := a
      obtain ⟨y,rfl,q⟩ := k
      obtain ⟨z,rfl,w⟩ := b
      apply endBlock
      rcases hg with rfl|rfl
      · exact trio1 x y z u v s p q w
      · exact trio2 x y z u v s p q w
    · rw [add_assoc,add_assoc X]
      exact (partialPack (One.rem hf a)).plus (pairOne k b hf hg e)

theorem Packed.atom {s : ℕ} (h : Packed s I) (r a : ℕ) (hr : r < 6) :
    Packed (s+r) (I+Atom r a) := by
  by_cases e : r=0 ∨ r=3
  · exact h.plus (sing a r e)
  obtain ⟨u,v,X,Y,rfl,rfl,k,w⟩ := h
  have t : Packed (v+r) (Y+Atom r a) := by
    by_cases p : r=1 ∨ r=4
    · exact w.push (g:=1) (Or.inl rfl) ⟨a,rfl,p⟩
    · exact w.push (g:=2) (Or.inr rfl) ⟨a,rfl,by omega⟩
  rw [add_assoc,add_assoc X,add_comm u,add_comm X]
  exact t.plus k

theorem Packed.block {r d : ℕ} (h : Packed r I) (e : r = 3*d) :
    Biz (I + Multiset.replicate d 3) := by
  obtain ⟨u,v,X,Y,rfl,rfl,⟨m,rfl,b⟩,w⟩ := h
  rcases w with ⟨rfl,rfl⟩|⟨g,hg,⟨a,_,p⟩|⟨s,t,J,K,rfl,_,⟨a,_,p⟩,⟨c,_,q⟩⟩⟩
  · rw [add_zero,show d = m by omega]
    exact b
  · omega
  · omega

theorem arrange (L : Bag) (h : ∀ x ∈ L, x = 3 ∨ 6 ≤ x) :
    ∃ (I : Bag) (a b r : ℕ), Packed r I ∧ L + Multiset.replicate a 3 = I + Multiset.replicate b 3 ∧
      I.sum = 6*I.card+r := by
  induction L using Multiset.induction_on with
  | empty =>
    exact ⟨0,0,0,0,endBlock blockZero,rfl,by simp⟩
  | @cons x L ih =>
    obtain ⟨I,a,b,r,g,e,s⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    rcases h x (Multiset.mem_cons_self _ _) with hx|hx
    · subst x
      refine ⟨I,a,b+1,r,g,?_,s⟩
      rw [Multiset.cons_add,e,Multiset.replicate_succ,Multiset.add_cons]
    · let t := (x-6)/6
      let v := (x-6)%6
      have ex : x = 6*t+(v+6) := by dsimp [t,v]; omega
      refine ⟨I+Atom v t,a+2*t,b,r+v,g.atom _ _ (Nat.mod_lt _ (by decide)),?_,?_⟩
      · rw [ex,Multiset.replicate_add,Multiset.cons_add,← add_assoc L,e,← Multiset.singleton_add,
          Atom]
        ac_rfl
      · simp [Atom,s]
        omega

theorem rich (L : Bag) (h : ∀ x ∈ L, x = 3 ∨ 6 ≤ x) (tot : L.sum = 6*L.card) :
    Biz L := by
  obtain ⟨I,a,b,r,g,e,s⟩ := arrange L h
  have se := congrArg Multiset.sum e
  have ce := congrArg Multiset.card e
  simp at se ce
  have b' := g.block (d:=b-a) (by omega)
  have eq : L = I + Multiset.replicate (b-a) 3 := by
    suffices L + Multiset.replicate a 3 = I + Multiset.replicate (b-a) 3 + Multiset.replicate a 3 from add_right_cancel this
    rw [e,add_assoc,← Multiset.replicate_add,show b-a+a=b by omega]
  rwa [eq]

def Carry (Q : Demand) (l : List Slot) (I J : Bag) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∃ hi : ℕ, ∃ z : Env V F, Fit all8 z hi ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Start T (z.cut l) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧
      Covers T d t Q

theorem Launch.carry {Q : Demand} {l m : List Slot} {I J K L : Bag}
    (h : Launch l I J) (g : Path l m all8 all8 K L Q) : Carry Q m (I+K) (J+L) := by
  intro V F _ _ _ _ d t M N hm hn ex ey
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,x,hx,T,R,r,s,u,nd,bR,hr,hs⟩ := h V F d t a p ha hb ea eb
  obtain ⟨hi,mh,z,fz,s2⟩ := g V F d t c e hc he ec ee mid x hx
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',cov⟩ := s2 x (fun _ _ => ⟨rfl,rfl,rfl⟩)
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun i x => x.1.1.2 = i) hs hs'
  have fw : Fit all8 w hi := by
    unfold Fit at *
    exact ⟨fun i a => (hw i a).2.2.symm ▸ fz.1 i a,
      fun i a j b e => fz.2 i a j b (((hw i a).2.2.symm.trans e).trans (hw j b).2.2)⟩
  refine ⟨hi,w,fw,T++U,R+S,v,f,?_,?_,?_,hv,hf,?_⟩
  · rw [ev,ef]; exact u.next u'
  · rw [Multiset.nodup_add]
    exact ⟨nd,nd',Multiset.disjoint_left.mpr fun {i} h k => (Nat.not_lt.mpr (bS i k).1) (bR i h)⟩
  · intro i h
    rcases Multiset.mem_add.mp h with h|h
    · exact lt_of_lt_of_le (bR i h) mh
    · exact (bS i h).2
  · intro p hp
    obtain ⟨i,j,ei,ej,q,hq,u,v,e,f⟩ := cov p hp
    exact ⟨i,j,ei,ej,q,List.mem_append_right _ hq,u,v,e,f⟩

theorem Carry.close {Q : Demand} {l : List Slot} {x y : ℕ} {I J : Bag}
    (h : Carry Q l (x ::ₘ I) (y ::ₘ J)) (hc : Stop l)
    (hq : (x,y) ∈ Q) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have vx : Nonempty (Fin (x ::ₘ I).toList.length) := ⟨⟨0,by simp⟩⟩
  have vy : Nonempty (Fin (y ::ₘ J).toList.length) := ⟨⟨0,by simp⟩⟩
  obtain ⟨hi,z,_,T,R,r,s,u,nd,bR,hr,hs,cov⟩ := h _ _ d t _ _ univ.nodup univ.nodup ed et
  obtain ⟨U,S,g,ns,bS⟩ := hc z hi
  have nd' : (R+S).Nodup := Multiset.nodup_add.mpr ⟨nd,ns,Multiset.disjoint_left.mpr
    fun {i} a b => (Nat.not_lt.mpr (bS i b)) (bR i a)⟩
  have web := Start.web (d:=d) (t:=t) (r:=r) (s:=s) u g nd'
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  obtain ⟨i,j,ei,ej,q,hq',a,b,h1,h2⟩ := cov _ hq
  change d i = x at ei
  change t j = y at ej
  have ed' := ed.trans (congrArg (fun a => a ::ₘ I) ei.symm)
  have et' := et.trans (congrArg (fun a => a ::ₘ J) ej.symm)
  have result := web.marked (i:=i) (j:=j) ⟨q,List.mem_append_left _ hq',a,b,h1,h2⟩ ed' et'
  rwa [ei,ej] at result

def need (y : ℕ) : Demand := {p | p ∈ [(y,3),(y,4)]}
def Side (I : Bag) := {4} + Multiset.replicate (2*I.card - 2) 3
def Loaded (y : ℕ) (l : List Slot) (I : Bag) :=
  ∃ a K L U V, Launch a K L ∧ Path a l all8 all8 U V (need y) ∧ I=K+U ∧ Side I=L+V
def Choice (y : ℕ) (I : Bag) := Loaded y GateA I ∧ Loaded y B I
theorem loaded {l : List Slot} {I J K : Bag} {y : ℕ} (n : ℕ)
    (h : Path (gate n) l all8 all8 I J (need y))
    (e : K = {n+6}+I) (f : Side K = {3}+{3}+J) : Loaded y l K :=
  ⟨_,_,_,_,_,startCC n,h,e,f⟩

theorem Loaded.walk {l m : List Slot} {I J : Bag} {y : ℕ}
    (h : Loaded y l I) (pos : 1 ≤ I.card) (k : Walk l m J) : Loaded y m (I+J) := by
  obtain ⟨a,K,L,U,V,u,v,e,f⟩ := h
  have r := v.append k
  rw [Set.union_empty] at r
  refine ⟨_,_,_,_,_,u,r,by rw [e,add_assoc],?_⟩
  rw [← add_assoc,← f,Side,Side,Multiset.card_add,
    show 2*(I.card+J.card)-2 = 2*I.card-2+2*J.card by omega,Multiset.replicate_add,add_assoc]

theorem Loaded.real {l : List Slot} {x y : ℕ} {I J : Bag}
    (h : Loaded y l (y ::ₘ I)) (g : Stop l) (hx : x=3 ∨ x=4)
    (e : Side (y ::ₘ I) = x ::ₘ J) : P y x I J := by
  obtain ⟨a,K,L,U,V,u,v,w,f⟩ := h
  have t := u.carry v
  rw [← w,← f,e] at t
  exact t.close g (by rcases hx with rfl|rfl <;> simp [need])

theorem obtainMarked {x y : ℕ} {I J K L : Bag}
    (u : Choice y K) (pos : 1 ≤ K.card) (g : Biz L)
    (eq : y ::ₘ I=K+L) (hx : x=3 ∨ x=4)
    (e : Side (y ::ₘ I) = x ::ₘ J) : P y x I J := by
  by_cases n : L=0
  · rw [n,add_zero] at eq
    exact Loaded.real (eq.symm ▸ u.1) stopCC hx e
  rcases g.endings n with h|h|h
  · exact Loaded.real (eq.symm ▸ u.1.walk pos h.1) stopCC hx e
  · exact Loaded.real (eq.symm ▸ u.1.walk pos h.1) stopDB hx e
  · exact Loaded.real (eq.symm ▸ u.2.walk pos (Path.restrict h (List.nil_subset _) (fun _ a => a))) stopDB hx e

theorem sideOne (k : ℕ) (M : Bag) :
    Side ({k}+M) = {4}+Multiset.replicate (2*M.card) 3 := by
  unfold Side
  rw [Multiset.card_add,Multiset.card_singleton,show 2*(1+M.card)-2=2*M.card by omega]
theorem rF2AL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF2Ap0 : Path (ring2 4 2) (ring2 2 2) all8 all8 ([3, 5] : List ℕ) ([3, 4, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[3, 4, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring2 2 2).rotate 0) all8 all8 [3, 5] [3, 4, 3] [(5,3),(5,4)]
    (replacement [33, 33] [108, 100]) [3168, 4256, 3074, 1, 2] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF2A (x0 : ℕ) : Loaded 5 GateA ({5} + (Atom 2 x0 + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rF2AL x0).append rF2Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF2BL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF2Bp0 : Path (ring2 4 2) (ring4 3 2 1 2) all8 all8 ([3, 5] : List ℕ) ([4, 3, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 5] [4, 3, 3] [(5,3),(5,4)]
    (replacement [33, 35, 0, 32] [105, 106, 96, 99]) [4192, 3233, 1, 3074] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF2B (x0 : ℕ) : Loaded 5 B ({5} + (Atom 2 x0 + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rF2BL x0).append rF2Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF5AL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF5Ap0 : Path (ring2 7 2) (ring2 2 2) all8 all8 ([5, 3, 3] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[5, 3, 3]) (J:=[4, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 7 2) ((ring2 2 2).rotate 0) all8 all8 [5, 3, 3] [4, 3, 3, 3, 3] [(5,3),(5,4)]
    (replacement [0, 32] [96, 117]) [4256, 3074, 3168, 3074, 101, 3072, 4, 3] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF5A (x0 : ℕ) : Loaded 5 GateA ({5} + (Atom 5 x0 + {3} + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rF5AL x0).append rF5Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF5BL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF5Bp0 : Path (ring2 7 2) (ring4 3 2 1 2) all8 all8 ([5, 3, 3] : List ℕ) ([3, 3, 3, 3, 4] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[5, 3, 3]) (J:=[3, 3, 3, 3, 4]) 0
  have h := @frozen_sound (ring2 7 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [5, 3, 3] [3, 3, 3, 3, 4] [(5,3),(5,4)]
    (replacement [0, 37, 32, 35] [114, 112, 105, 106]) [3232, 3168, 3074, 3074, 99, 4096, 4] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF5B (x0 : ℕ) : Loaded 5 B ({5} + (Atom 5 x0 + {3} + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rF5BL x0).append rF5Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF11AL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Ap0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Ap0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Ap1 : Path (ring4 5 2 1 2) (ring2 2 2) all8 all8 ([3, 5] : List ℕ) ([3, 4, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[3, 4, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3, 5] [3, 4, 3] [(5,3),(5,4)]
    (replacement [36, 37] [111, 112]) [3168, 2, 3, 4096, 161, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF11A (x0 x1 : ℕ) : Loaded 5 GateA ({5} + (Atom 1 x0 + Atom 1 x1 + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rF11AL x0).plus (rF11Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rF11Ap0s x1)).append rF11Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+7 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF11BL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Bp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Bp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF11Bp1 : Path (ring4 5 2 1 2) (ring4 3 2 1 2) all8 all8 ([3, 5] : List ℕ) ([4, 3, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 5] [4, 3, 3] [(5,3),(5,4)]
    (replacement [34, 36, 0, 34] [108, 109, 102, 103]) [4192, 2, 3234, 3, 3074] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF11B (x0 x1 : ℕ) : Loaded 5 B ({5} + (Atom 1 x0 + Atom 1 x1 + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rF11BL x0).plus (rF11Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rF11Bp0s x1)).append rF11Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+7 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF14AL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Ap0 (n : ℕ) : Path (ring2 3 2) (ring2 (n+4) 2) all8 all8 ([n+10,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[n+10,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3392, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Ap0s (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Ap1 : Path (ring2 4 2) (ring2 2 2) all8 all8 ([3, 5] : List ℕ) ([3, 4, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[3, 4, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring2 2 2).rotate 0) all8 all8 [3, 5] [3, 4, 3] [(5,3),(5,4)]
    (replacement [33, 33] [108, 100]) [3168, 4256, 3074, 1, 2] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF14A (x0 x1 : ℕ) : Loaded 5 GateA ({5} + (Atom 1 x0 + Atom 4 x1 + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rF14AL x0).plus (rF14Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rF14Ap0s x1)).append rF14Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF14BL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Bp0 (n : ℕ) : Path (ring2 3 2) (ring2 (n+4) 2) all8 all8 ([n+10,3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[n+10,3]) (J:=[3, 3, 3, 3]) (false,32) n (ring2 3 2) [3392, 3168, 3074, 2, 0, 3072]
    (replacement [32, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Bp0s (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF14Bp1 : Path (ring2 4 2) (ring4 3 2 1 2) all8 all8 ([3, 5] : List ℕ) ([4, 3, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 5] [4, 3, 3] [(5,3),(5,4)]
    (replacement [33, 35, 0, 32] [105, 106, 96, 99]) [4192, 3233, 1, 3074] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF14B (x0 x1 : ℕ) : Loaded 5 B ({5} + (Atom 1 x0 + Atom 4 x1 + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rF14BL x0).plus (rF14Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rF14Bp0s x1)).append rF14Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF44AL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Ap0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3392, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Ap0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Ap1 : Path (ring4 5 2 1 2) (ring2 2 2) all8 all8 ([3, 5] : List ℕ) ([3, 4, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[3, 4, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [3, 5] [3, 4, 3] [(5,3),(5,4)]
    (replacement [36, 37] [111, 112]) [3171, 3, 2, 4096, 161, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF44A (x0 x1 : ℕ) : Loaded 5 GateA ({5} + (Atom 4 x0 + Atom 4 x1 + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rF44AL x0).plus (rF44Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rF44Ap0s x1)).append rF44Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rF44BL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Bp0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3392, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Bp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rF44Bp1 : Path (ring4 5 2 1 2) (ring4 3 2 1 2) all8 all8 ([3, 5] : List ℕ) ([4, 3, 3] : List ℕ) (need 5) := by
  apply Path.rotated (I:=[3, 5]) (J:=[4, 3, 3]) 2
  have h := @frozen_sound (ring4 5 2 1 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [3, 5] [4, 3, 3] [(5,3),(5,4)]
    (replacement [34, 34, 0, 36] [103, 104, 108, 109]) [4195, 3, 3233, 2, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rF44B (x0 x1 : ℕ) : Loaded 5 B ({5} + (Atom 4 x0 + Atom 4 x1 + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rF44BL x0).plus (rF44Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rF44Bp0s x1)).append rF44Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG1AL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG1Ap0 : Path (ring2 3 2) (ring2 2 2) all8 all8 ([6, 3] : List ℕ) ([3, 3, 4] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[3, 3, 4]) 0
  have h := @frozen_sound (ring2 3 2) ((ring2 2 2).rotate 0) all8 all8 [6, 3] [3, 3, 4] [(6,3),(6,4)]
    (replacement [32, 34] [108, 103]) [3264, 3168, 4098, 2, 0] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG1A (x0 : ℕ) : Loaded 6 GateA ({6} + (Atom 1 x0 + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG1AL x0).append rG1Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG1BL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG1Bp0 : Path (ring2 3 2) (ring4 3 2 1 2) all8 all8 ([6, 3] : List ℕ) ([4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring2 3 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6, 3] [4, 3, 3] [(6,3),(6,4)]
    (replacement [32, 35, 33, 32] [105, 106, 101, 97]) [4288, 3168, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG1B (x0 : ℕ) : Loaded 6 B ({6} + (Atom 1 x0 + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG1BL x0).append rG1Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG4AL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG4Ap0 : Path (ring2 6 2) (ring2 2 2) all8 all8 ([3, 3, 6] : List ℕ) ([3, 4, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[3, 3, 6]) (J:=[3, 4, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 6 2) ((ring2 2 2).rotate 0) all8 all8 [3, 3, 6] [3, 4, 3, 3, 3] [(6,3),(6,4)]
    (replacement [36, 39] [117, 118]) [3168, 4192, 3074, 1, 3264, 3, 2, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG4A (x0 : ℕ) : Loaded 6 GateA ({6} + (Atom 4 x0 + {3} + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rG4AL x0).append rG4Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG4BL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG4Bp0 : Path (ring2 6 2) (ring4 3 2 1 2) all8 all8 ([3, 6, 3] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[3, 6, 3]) (J:=[4, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 6 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 6, 3] [4, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [33, 38, 0, 33] [114, 115, 99, 100]) [4192, 3264, 3076, 101, 3072, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG4B (x0 : ℕ) : Loaded 6 B ({6} + (Atom 4 x0 + {3} + {3})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rG4BL x0).append rG4Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG22AL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Ap0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+3) 2) all8 all8 ([3,n+8] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+8]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3328, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Ap0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Ap1 : Path (ring2 3 2) (ring2 2 2) all8 all8 ([6, 3] : List ℕ) ([3, 3, 4] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[3, 3, 4]) 0
  have h := @frozen_sound (ring2 3 2) ((ring2 2 2).rotate 0) all8 all8 [6, 3] [3, 3, 4] [(6,3),(6,4)]
    (replacement [32, 34] [108, 103]) [3264, 3168, 4098, 2, 0] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG22A (x0 x1 : ℕ) : Loaded 6 GateA ({6} + (Atom 2 x0 + Atom 2 x1 + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rG22AL x0).plus (rG22Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG22Ap0s x1)).append rG22Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    generalize 6*x1+8 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG22BL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Bp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+3) 2) all8 all8 ([3,n+8] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+8]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3328, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Bp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG22Bp1 : Path (ring2 3 2) (ring4 3 2 1 2) all8 all8 ([6, 3] : List ℕ) ([4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring2 3 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6, 3] [4, 3, 3] [(6,3),(6,4)]
    (replacement [32, 35, 33, 32] [105, 106, 101, 97]) [4288, 3168, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG22B (x0 x1 : ℕ) : Loaded 6 B ({6} + (Atom 2 x0 + Atom 2 x1 + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rG22BL x0).plus (rG22Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG22Bp0s x1)).append rG22Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    generalize 6*x1+8 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG25AL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Ap0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+6) 2) all8 all8 ([3,n+11] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3,n+11]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3424, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Ap0s (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Ap1 : Path (ring2 6 2) (ring2 2 2) all8 all8 ([3, 3, 6] : List ℕ) ([3, 4, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[3, 3, 6]) (J:=[3, 4, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 6 2) ((ring2 2 2).rotate 0) all8 all8 [3, 3, 6] [3, 4, 3, 3, 3] [(6,3),(6,4)]
    (replacement [36, 39] [117, 118]) [3168, 4192, 3074, 1, 3264, 3, 2, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG25A (x0 x1 : ℕ) : Loaded 6 GateA ({6} + (Atom 2 x0 + Atom 5 x1 + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rG25AL x0).plus (rG25Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rG25Ap0s x1)).append rG25Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    generalize 6*x1+11 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG25BL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Bp0 (n : ℕ) : Path (ring2 4 2) (ring2 (n+6) 2) all8 all8 ([3,n+11] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 4 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3,n+11]) (J:=[3, 3, 3, 3]) (false,33) n (ring2 4 2) [3168, 3424, 3074, 1, 2, 3072]
    (replacement [33, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Bp0s (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG25Bp1 : Path (ring2 6 2) (ring4 3 2 1 2) all8 all8 ([3, 6, 3] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[3, 6, 3]) (J:=[4, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 6 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 6, 3] [4, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [33, 38, 0, 33] [114, 115, 99, 100]) [4192, 3264, 3076, 101, 3072, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG25B (x0 x1 : ℕ) : Loaded 6 B ({6} + (Atom 2 x0 + Atom 5 x1 + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rG25BL x0).plus (rG25Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rG25Bp0s x1)).append rG25Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    generalize 6*x1+11 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG55AL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Ap0 (n : ℕ) : Path (ring2 7 2) (ring2 (n+3) 2) all8 all8 ([3,n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 7 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,33) n (ring2 7 2) [3168, 3424, 3074, 1, 3168, 3074, 3074, 99, 3072, 4, 3, 3072]
    (replacement [33, 43] [129, 130]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Ap0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Ap1 : Path (ring2 3 2) (ring2 2 2) all8 all8 ([6, 3] : List ℕ) ([3, 3, 4] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[3, 3, 4]) 0
  have h := @frozen_sound (ring2 3 2) ((ring2 2 2).rotate 0) all8 all8 [6, 3] [3, 3, 4] [(6,3),(6,4)]
    (replacement [32, 34] [108, 103]) [3264, 3168, 4098, 2, 0] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG55A (x0 x1 : ℕ) : Loaded 6 GateA ({6} + (Atom 5 x0 + Atom 5 x1 + {3} + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rG55AL x0).plus (rG55Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG55Ap0s x1)).append rG55Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    generalize 6*x1+11 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rG55BL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Bp0 (n : ℕ) : Path (ring2 7 2) (ring2 (n+3) 2) all8 all8 ([3,n+11,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 7 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3,n+11,3,3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (false,33) n (ring2 7 2) [3168, 3424, 3074, 1, 3168, 3074, 3074, 99, 3072, 4, 3, 3072]
    (replacement [33, 43] [129, 130]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Bp0s (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rG55Bp1 : Path (ring2 3 2) (ring4 3 2 1 2) all8 all8 ([6, 3] : List ℕ) ([4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring2 3 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6, 3] [4, 3, 3] [(6,3),(6,4)]
    (replacement [32, 35, 33, 32] [105, 106, 101, 97]) [4288, 3168, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rG55B (x0 x1 : ℕ) : Loaded 6 B ({6} + (Atom 5 x0 + Atom 5 x1 + {3} + {3} + {3} + {3})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rG55BL x0).plus (rG55Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rG55Bp0s x1)).append rG55Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    generalize 6*x1+11 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG2AL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG2Ap0 : Path (ring2 4 2) (ring2 2 2) all8 all8 ([5, 6, 3] : List ℕ) ([3, 3, 4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 6, 3]) (J:=[3, 3, 4, 3, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring2 2 2).rotate 0) all8 all8 [5, 6, 3] [3, 3, 4, 3, 3] [(6,3),(6,4)]
    (replacement [33, 34] [102, 117]) [3232, 3264, 4098, 3074, 97, 3072, 4, 3] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG2A (x0 : ℕ) : Loaded 6 GateA ({6} + (Atom 2 x0 + {3} + {5})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rFG2AL x0).append rFG2Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG2BL (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+4) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+10) 2)) (m:=(ring2 (n+4) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 10 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG2Bp0 : Path (ring2 4 2) (ring4 3 2 1 2) all8 all8 ([5, 6, 3] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 6, 3]) (J:=[4, 3, 3, 3, 3]) 2
  have h := @frozen_sound (ring2 4 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [5, 6, 3] [4, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [33, 32, 32, 38] [101, 97, 114, 115]) [4256, 3264, 3076, 97, 3072, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG2B (x0 : ℕ) : Loaded 6 B ({6} + (Atom 2 x0 + {3} + {5})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+4) 2)) rFG2BL x0).append rFG2Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+2) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+8 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG5AL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG5Ap0 : Path (ring2 7 2) (ring2 2 2) all8 all8 ([5, 3, 3, 6] : List ℕ) ([4, 3, 3, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 3, 3, 6]) (J:=[4, 3, 3, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 7 2) ((ring2 2 2).rotate 0) all8 all8 [5, 3, 3, 6] [4, 3, 3, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [39, 42] [126, 127]) [4256, 3074, 3168, 3074, 101, 3072, 4, 3266, 3, 2, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG5A (x0 : ℕ) : Loaded 6 GateA ({6} + (Atom 5 x0 + {3} + {3} + {5})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rFG5AL x0).append rFG5Ap0
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG5BL (n : ℕ) : Path (ring2 (n+13) 2) (ring2 (n+7) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+13) 2)) (m:=(ring2 (n+7) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 13 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG5Bp0 : Path (ring2 7 2) (ring4 3 2 1 2) all8 all8 ([6, 3, 3, 5] : List ℕ) ([4, 3, 3, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 3, 3, 5]) (J:=[4, 3, 3, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 7 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6, 3, 3, 5] [4, 3, 3, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [40, 40, 0, 32] [121, 122, 96, 123]) [4288, 3074, 3168, 3074, 101, 3072, 4, 3072, 3233, 3] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG5B (x0 : ℕ) : Loaded 6 B ({6} + (Atom 5 x0 + {3} + {3} + {5})) := by
  have h := (Path.repeatD (l:=fun n => (ring2 (n+7) 2)) rFG5BL x0).append rFG5Bp0
  rw [Set.empty_union] at h
  apply loaded (6*x0+5) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+11 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG11AL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Ap0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Ap0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Ap1 : Path (ring4 5 2 1 2) (ring2 2 2) all8 all8 ([5, 6, 3] : List ℕ) ([3, 3, 3, 4, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 6, 3]) (J:=[3, 3, 3, 4, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [5, 6, 3] [3, 3, 3, 4, 3] [(6,3),(6,4)]
    (replacement [35, 36] [108, 120]) [3232, 2, 3072, 3264, 4098, 99, 3072, 4, 3] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG11A (x0 x1 : ℕ) : Loaded 6 GateA ({6} + (Atom 1 x0 + Atom 1 x1 + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rFG11AL x0).plus (rFG11Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rFG11Ap0s x1)).append rFG11Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+7 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG11BL (n : ℕ) : Path (ring2 (n+9) 2) (ring2 (n+3) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+9) 2)) (m:=(ring2 (n+3) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 9 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Bp0 (n : ℕ) : Path (ring2 3 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+7] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 3 2)) (m:=(ring4 (n+5) 2 1 2).rotate 0) (I:=[n+7]) (J:=[3, 3]) (false,32) n (ring2 3 2) [3296, 3074]
    (replacement [32, 33, 0, 32] [99, 100, 96, 97]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Bp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG11Bp1 : Path (ring4 5 2 1 2) (ring4 3 2 1 2) all8 all8 ([5, 3, 6] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 3, 6]) (J:=[4, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [5, 3, 6] [4, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [37, 39, 0, 32] [117, 118, 96, 111]) [4256, 2, 3072, 3168, 3074, 195, 0, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG11B (x0 x1 : ℕ) : Loaded 6 B ({6} + (Atom 1 x0 + Atom 1 x1 + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+3) 2)) rFG11BL x0).plus (rFG11Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rFG11Bp0s x1)).append rFG11Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+1) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+7 = high0
    generalize 6*x1+7 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG14AL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Ap0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+2) 2 1 2) all8 all8 ([n+7,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3296, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Ap0s (n : ℕ) : Path (ring4 (n+8) 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+8) 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Ap1 : Path (ring4 2 2 1 2) (ring2 2 2) all8 all8 ([6, 5] : List ℕ) ([3, 4, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 5]) (J:=[3, 4, 3]) 0
  have h := @frozen_sound (ring4 2 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [6, 5] [3, 4, 3] [(6,3),(6,4)]
    (replacement [36, 37] [111, 112]) [3267, 3, 1, 4096, 161, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG14A (x1 x0 : ℕ) : Loaded 6 GateA ({6} + (Atom 1 x1 + Atom 4 x0 + {3} + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rFG14AL x0).plus (rFG14Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+2) 2 1 2)) rFG14Ap0s x1)).append rFG14Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x1+7 = high1
    generalize 6*x0+10 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG14BL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Bp0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+2) 2 1 2) all8 all8 ([n+7,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[n+7,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3296, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Bp0s (n : ℕ) : Path (ring4 (n+8) 2 1 2) (ring4 (n+2) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+8) 2 1 2)) (m:=(ring4 (n+2) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 8 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG14Bp1 : Path (ring4 2 2 1 2) (ring4 3 2 1 2) all8 all8 ([6, 5] : List ℕ) ([4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[6, 5]) (J:=[4, 3, 3]) 0
  have h := @frozen_sound (ring4 2 2 1 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6, 5] [4, 3, 3] [(6,3),(6,4)]
    (replacement [34, 36, 32, 34] [108, 109, 102, 103]) [4291, 3, 3232, 3, 3074] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG14B (x1 x0 : ℕ) : Loaded 6 B ({6} + (Atom 1 x1 + Atom 4 x0 + {3} + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rFG14BL x0).plus (rFG14Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+2) 2 1 2)) rFG14Bp0s x1)).append rFG14Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x1+7 = high1
    generalize 6*x0+10 = high0
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG44AL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Ap0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3392, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Ap0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Ap1 : Path (ring4 5 2 1 2) (ring2 2 2) all8 all8 ([5, 6, 3] : List ℕ) ([3, 3, 4, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 6, 3]) (J:=[3, 3, 4, 3, 3]) 0
  have h := @frozen_sound (ring4 5 2 1 2) ((ring2 2 2).rotate 0) all8 all8 [5, 6, 3] [3, 3, 4, 3, 3] [(6,3),(6,4)]
    (replacement [34, 35] [105, 120]) [3235, 3, 3264, 4098, 3074, 97, 3072, 4, 3] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG44A (x0 x1 : ℕ) : Loaded 6 GateA ({6} + (Atom 4 x0 + Atom 4 x1 + {3} + {3} + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rFG44AL x0).plus (rFG44Ap0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rFG44Ap0s x1)).append rFG44Ap1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem rFG44BL (n : ℕ) : Path (ring2 (n+12) 2) (ring2 (n+6) 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 0
  exact flex (a:=all8) (b:=all8) (l:=(ring2 (n+12) 2)) (m:=(ring2 (n+6) 2).rotate 0) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring2 12 2) [3168, 3168, 3074, 1, 1, 3072]
    (replacement [0, 37] [111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Bp0 (n : ℕ) : Path (ring2 6 2) (ring4 (n+5) 2 1 2) all8 all8 ([n+10,3,3] : List ℕ) ([3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring2 6 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[n+10,3,3]) (J:=[3, 3, 3, 3, 3, 3]) (false,32) n (ring2 6 2) [3392, 3168, 3074, 3074, 99, 3072, 4, 3072]
    (replacement [32, 35, 0, 39] [105, 106, 117, 118]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Bp0s (n : ℕ) : Path (ring4 (n+11) 2 1 2) (ring4 (n+5) 2 1 2) all8 all8 ([3, 3] : List ℕ) ([3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[3, 3, 3, 3]) 2
  exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+11) 2 1 2)) (m:=(ring4 (n+5) 2 1 2).rotate 2) (I:=[3, 3]) (J:=[3, 3, 3, 3]) (false,0) n (ring4 11 2 1 2) [3168, 2, 3, 3072, 3168, 3074]
    (replacement [0, 36, 36, 37] [108, 109, 111, 112]) rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
theorem rFG44Bp1 : Path (ring4 5 2 1 2) (ring4 3 2 1 2) all8 all8 ([5, 6, 3] : List ℕ) ([4, 3, 3, 3, 3] : List ℕ) (need 6) := by
  apply Path.rotated (I:=[5, 6, 3]) (J:=[4, 3, 3, 3, 3]) 2
  have h := @frozen_sound (ring4 5 2 1 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [5, 6, 3] [4, 3, 3, 3, 3] [(6,3),(6,4)]
    (replacement [34, 32, 0, 39] [104, 98, 117, 118]) [4259, 3, 3264, 3076, 97, 3072, 4, 3072] (by decide)
  exact h
set_option maxHeartbeats 650000 in
theorem rFG44B (x0 x1 : ℕ) : Loaded 6 B ({6} + (Atom 4 x0 + Atom 4 x1 + {3} + {3} + {3} + {5})) := by
  have h := (((Path.repeatD (l:=fun n => (ring2 (n+6) 2)) rFG44BL x0).plus (rFG44Bp0 (6*x1))).plus (Path.repeatD (l:=fun n => (ring4 (n+5) 2 1 2)) rFG44Bp0s x1)).append rFG44Bp1
  rw [Set.empty_union] at h
  apply loaded (6*x0+4) h
  · simp only [Atom,coe_push,coe_empty,add_zero,Nat.add_assoc,Nat.reduceAdd]
    generalize 6*x0+10 = high0
    generalize 6*x1+10 = high1
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add]
    omega
  · rw [sideOne]
    simp only [Atom,coe_push,coe_empty,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
theorem offset {L : Bag} {δ : ℕ} (h : ∀ x ∈ L, x=3 ∨ 6≤x)
    (tot : L.sum + δ = 6*L.card) :
    ∃ (V U : Bag) (v t : ℕ), L = V + Multiset.replicate t 3 + U ∧
      Rem v V ∧ v+δ=3*t ∧ Biz U := by
  obtain ⟨I,a,b,r,⟨u,v,X,V,rfl,rfl,⟨m,rfl,g⟩,w⟩,e,s⟩ := arrange L h
  have se := congrArg Multiset.sum e
  have ce := congrArg Multiset.card e
  simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,
    Multiset.card_add,Multiset.card_replicate] at se ce s
  let t := b-(a+m)
  have eq : v+δ=3*t := by dsimp [t]; omega
  refine ⟨V,X+Multiset.replicate m 3,v,t,?_,w,eq,g⟩
  suffices L + Multiset.replicate a 3 = V + Multiset.replicate t 3 + (X + Multiset.replicate m 3) + Multiset.replicate a 3 from add_right_cancel this
  rw [e,show b=t+m+a by omega,Multiset.replicate_add,Multiset.replicate_add]
  ac_rfl

theorem offsetReal {x y δ : ℕ} {I J L E : Bag} (h : ∀ i ∈ L, i=3 ∨ 6≤ i)
    (tot : L.sum + δ = 6*L.card) (ei : I=L+E) (hx : x=3 ∨ x=4)
    (e : Side (y ::ₘ I) = x ::ₘ J)
    (proof : ∀ {V : Bag} {v t : ℕ}, Rem v V → v+δ=3*t →
      Choice y ({y}+(V+Multiset.replicate t 3+E))) : P y x I J := by
  obtain ⟨V,U,v,t,rfl,w,eq,g⟩ := offset h tot
  exact obtainMarked (proof w eq) (by simp) g
    (by rw [ei,← Multiset.singleton_add]; ac_rfl) hx e
theorem skewF {V : Bag} {v t : ℕ} (h : Rem v V) (e : v+1=3*t) :
    Choice 5 ({5}+(V+Multiset.replicate t 3+0)) := by
  rcases h with ⟨rfl,_⟩|⟨g,hg,h|⟨s,r,J,K,rfl,rfl,h,k⟩⟩
  · omega
  · obtain ⟨a,rfl,p⟩ := h
    have : g=2 := by omega
    subst g
    rcases p with rfl|rfl
    · rw [show t=1 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF2A a,rF2B a⟩)
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF5A a,rF5B a⟩)
  · obtain ⟨a,rfl,p⟩ := h
    obtain ⟨b,rfl,q⟩ := k
    have : g=1 := by omega
    subst g
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · rw [show t=1 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF11A a b,rF11B a b⟩)
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF14A a b,rF14B a b⟩)
    · rw [add_comm (Atom 4 a) (Atom 1 b),show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF14A b a,rF14B b a⟩)
    · rw [show t=3 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 5 _ from ⟨rF44A a b,rF44B a b⟩)
theorem skewG {V : Bag} {v t : ℕ} (h : Rem v V) (e : v+2=3*t) :
    Choice 6 ({6}+(V+Multiset.replicate t 3+0)) := by
  rcases h with ⟨rfl,_⟩|⟨g,hg,h|⟨s,r,J,K,rfl,rfl,h,k⟩⟩
  · omega
  · obtain ⟨a,rfl,p⟩ := h
    have : g=1 := by omega
    subst g
    rcases p with rfl|rfl
    · rw [show t=1 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG1A a,rG1B a⟩)
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG4A a,rG4B a⟩)
  · obtain ⟨a,rfl,p⟩ := h
    obtain ⟨b,rfl,q⟩ := k
    have : g=2 := by omega
    subst g
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG22A a b,rG22B a b⟩)
    · rw [show t=3 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG25A a b,rG25B a b⟩)
    · rw [add_comm (Atom 5 a) (Atom 2 b),show t=3 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG25A b a,rG25B b a⟩)
    · rw [show t=4 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rG55A a b,rG55B a b⟩)
theorem skewFG {V : Bag} {v t : ℕ} (h : Rem v V) (e : v+1=3*t) :
    Choice 6 ({6}+(V+Multiset.replicate t 3+{5})) := by
  rcases h with ⟨rfl,_⟩|⟨g,hg,h|⟨s,r,J,K,rfl,rfl,h,k⟩⟩
  · omega
  · obtain ⟨a,rfl,p⟩ := h
    have : g=2 := by omega
    subst g
    rcases p with rfl|rfl
    · rw [show t=1 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG2A a,rFG2B a⟩)
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG5A a,rFG5B a⟩)
  · obtain ⟨a,rfl,p⟩ := h
    obtain ⟨b,rfl,q⟩ := k
    have : g=1 := by omega
    subst g
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · rw [show t=1 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG11A a b,rFG11B a b⟩)
    · rw [show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG14A a b,rFG14B a b⟩)
    · rw [add_comm (Atom 4 a) (Atom 1 b),show t=2 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG14A b a,rFG14B b a⟩)
    · rw [show t=3 by omega]
      simp only [Multiset.replicate_succ,← Multiset.singleton_add,Multiset.replicate_zero,add_zero]
      simpa only [add_assoc] using (show Choice 6 _ from ⟨rFG44A a b,rFG44B a b⟩)
theorem sparse {x y : ℕ} {I J : Bag}
    (hy : y=5 ∨ y=6) (hx : x=3 ∨ x=4) (hj : ∀ j ∈ J, 3 ≤ j)
    (s : (y ::ₘ J).sum+2=6*(y ::ₘ J).card)
    (e : Side (y ::ₘ J) = x ::ₘ I)
    (h4 : J.count 4=0) (h5 : J.count 5 ≤ y-5) : P y x J I := by
  have b : ∀ j ∈ J, j=3 ∨ j=5 ∨ 6≤j := by
    intro j h
    have n : j≠4 := by rintro rfl; have := Multiset.count_pos.mpr h; omega
    have := hj j h
    omega
  simp only [Multiset.sum_cons,Multiset.card_cons] at s
  by_cases z : 5 ∈ J
  · have := Multiset.count_pos.mpr z
    have : y=6 := by omega
    subst y
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem z
    rw [Multiset.count_cons,if_pos rfl] at h5
    simp only [Multiset.sum_cons,Multiset.card_cons] at s
    have h : ∀ j ∈ L, j=3 ∨ 6≤j := by
      intro j hj'
      have n : j≠5 := by rintro rfl; have := Multiset.count_pos.mpr hj'; omega
      exact (b j (Multiset.mem_cons_of_mem hj')).imp_right (fun g => g.resolve_left n)
    exact offsetReal (δ:=1) (E:={5}) h (by omega) (by rw [add_comm,Multiset.singleton_add]) hx e skewFG
  have h : ∀ j ∈ J, j=3 ∨ 6≤j := by
    intro j h
    rcases b j h with r|rfl|r
    · exact Or.inl r
    · contradiction
    exact Or.inr r
  rcases hy with rfl|rfl
  · exact offsetReal (δ:=1) (E:=0) h (by omega) (add_zero _).symm hx e skewF
  · exact offsetReal (δ:=2) (E:=0) h (by omega) (add_zero _).symm hx e skewG

end Triangle
end Tape
end Flux
namespace Special
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1
abbrev Bag := Multiset ℕ
theorem estimate {L : Bag} (h : ∀ i ∈ L, i≤6) :
    L.sum + 3*L.count 3 ≤ 6*L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    have k := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    have := h i (Multiset.mem_cons_self _ _)
    by_cases w : i=3
    · subst i
      simp
      omega
    simp [Ne.symm w]
    omega

theorem dimensions {X Y : Bag} (h : ∀ i ∈ X, 3 ≤ i ∧ i ≤ 5)
    (s : X.sum=2*(X.card+Y.card)) (r : Y.sum=X.sum)
    (e : X.count 4 ≤ 2) (f : X.count 5=0) (t : 4 ≤ Y.count 3) :
    (∃ i ∈ Y, 7 ≤ i) ∧ 6 ≤ X.count 3 ∧
    X.card + X.count 4 = 2*Y.card ∧ Y.sum+2*X.count 4=6*Y.card := by
  obtain ⟨a,b⟩ := totals h
  have g : ∃ i ∈ Y, 7 ≤ i := by
    by_contra n
    have v : ∀ i ∈ Y, i≤6 := by
      intro i hi
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun p => n ⟨i,hi,p⟩)
    have := estimate v
    omega
  refine ⟨g,?_,by omega,by omega⟩
  obtain ⟨z,hz,u⟩ := g
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  have l : K.count 3 ≤ K.card := Multiset.count_le_card _ _
  rw [Multiset.count_cons,if_neg (show 3≠z by omega),Nat.add_zero] at t
  rw [Multiset.card_cons] at s
  omega

theorem form {X Y : Bag} (h : ∀ i ∈ X, 3 ≤ i ∧ i ≤ 5)
    (e : X.count 4 = 1) (f : X.count 5=0)
    (s : X.card + X.count 4 = 2*Y.card) :
    X = {4}+Multiset.replicate (2*Y.card-2) 3 := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < X.count 4 by omega))
  rw [Multiset.card_cons,e] at s
  rw [Multiset.count_cons,if_pos rfl] at e
  rw [Multiset.count_cons,if_neg (show (5 : ℕ)≠4 by decide)] at f
  have t : ∀ i ∈ K, i=3 := by
    intro i hi
    have := h i (Multiset.mem_cons_of_mem hi)
    have a : i≠4 := by rintro rfl; have := Multiset.count_pos.mpr hi; omega
    have b : i≠5 := by rintro rfl; have := Multiset.count_pos.mpr hi; omega
    omega
  rw [Multiset.singleton_add,show 2*Y.card-2=K.card by omega,← Multiset.eq_replicate_of_mem t]
theorem fitWide {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 5)
    (t : a+2 ≤ n ∧ 7 ≤ n) (g : x ≠ 0) :
    A ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-A, a+2 ≤ i) := by
  obtain ⟨i,hi,h⟩ := m
  rw [if_neg g]
  refine ⟨l,rfl,i,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=A) (a:=i)
    (by intro e; have := u i e; omega)]
  simpa using Multiset.count_pos.mpr hi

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
theorem plug33A : T 1 5 3 3 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1303, 102, 212, 3231, 2123, 3010, 3433] [43, 33, 31, 30, 23, 22, 21, 13, 12, 10, 2, 1, 0]
    [43, 33, 31, 30, 23, 22, 21, 13, 12, 10, 2, 1, 0] [43, 33, 23, 13, 22, 12, 2, 31, 21, 1, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug34A : T 2 4 3 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1010, 2131, 4330, 302, 2012, 4103, 3232] [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0]
    [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0] [43, 33, 23, 13, 32, 22, 2, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug35E : T 2 4 3 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [3412, 4131, 4224, 3202, 443, 3101, 130, 540, 5204] [54, 50, 44, 43, 42, 41, 32, 31, 24, 22, 20, 30, 13, 11, 10, 4, 3, 0]
    [54, 50, 44, 43, 42, 41, 32, 31, 30, 24, 22, 20, 13, 11, 10, 4, 3, 0] [54, 24, 44, 4, 43, 13, 3, 42, 32, 22, 41, 31, 11, 50, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug35YE : T 1 5 3 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [2510, 1440, 403, 3212, 4534, 6144, 3531, 323, 1540, 220] [64, 54, 53, 51, 50, 44, 43, 14, 10, 40, 33, 32, 31, 22, 21, 20, 3, 2, 0]
    [64, 54, 53, 51, 50, 44, 43, 40, 33, 32, 31, 22, 21, 20, 14, 10, 3, 2, 0] [64, 54, 44, 14, 53, 43, 33, 3, 32, 22, 2, 51, 31, 21, 50, 10, 40, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug35YF : T 1 4 3 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [4201, 2103, 332, 530, 3412, 3213, 1543, 4002, 1540, 5644] [64, 54, 53, 50, 42, 41, 40, 33, 23, 14, 13, 10, 20, 21, 31, 32, 3, 2, 0]
    [64, 54, 53, 50, 42, 41, 40, 33, 32, 31, 23, 21, 20, 14, 13, 10, 3, 2, 0] [64, 54, 14, 53, 13, 23, 33, 3, 42, 32, 2, 41, 31, 21, 50, 10, 20, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug36E : T 1 3 3 6 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [3400, 1232, 3131, 112, 3230, 2002, 310, 4404, 4544] [54, 44, 40, 33, 31, 30, 23, 22, 20, 13, 12, 11, 2, 1, 0]
    [54, 44, 40, 33, 31, 30, 23, 22, 20, 13, 12, 11, 2, 1, 0] [54, 44, 33, 23, 13, 22, 12, 2, 31, 11, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug36YE : T 2 4 3 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [2102, 230, 4332, 1321, 101, 4223, 3031] [43, 42, 33, 32, 31, 23, 22, 20, 12, 11, 10, 3, 1, 0]
    [43, 42, 33, 32, 31, 23, 22, 20, 12, 11, 10, 3, 1, 0] [43, 33, 23, 3, 42, 32, 22, 12, 31, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug36YFF : T 1 4 3 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [3120, 1023, 4231, 4532, 2301, 2103, 543, 3421, 542, 5644] [64, 54, 53, 52, 43, 42, 41, 32, 31, 30, 23, 21, 20, 13, 10, 12, 4, 3, 2]
    [64, 54, 53, 52, 43, 42, 41, 32, 31, 30, 23, 21, 20, 13, 12, 10, 4, 3, 2] [64, 54, 4, 53, 43, 23, 13, 3, 52, 42, 32, 12, 2, 41, 31, 21, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug37A : T 1 5 3 0 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1323, 2121, 2001, 3030, 113, 3202, 3433] [43, 33, 32, 30, 22, 21, 20, 13, 12, 11, 3, 1, 0]
    [43, 33, 32, 30, 22, 21, 20, 13, 12, 11, 3, 1, 0] [43, 33, 13, 3, 32, 22, 12, 21, 11, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug43A : T 1 5 4 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1023, 2121, 2301, 330, 3113, 202, 433] [43, 33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [43, 33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [43, 33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug44A : T 2 4 0 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1010, 2131, 4330, 302, 2012, 4103, 3232] [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0]
    [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0] [43, 33, 23, 13, 32, 22, 2, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug45E : T 2 4 0 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [3412, 4131, 4224, 3202, 443, 3101, 130, 540, 5204] [54, 50, 44, 43, 42, 41, 32, 31, 24, 22, 20, 30, 13, 11, 10, 4, 3, 0]
    [54, 50, 44, 43, 42, 41, 32, 31, 30, 24, 22, 20, 13, 11, 10, 4, 3, 0] [54, 24, 44, 4, 43, 13, 3, 42, 32, 22, 41, 31, 11, 50, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug45YE : T 1 5 4 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [3010, 1540, 2503, 4312, 5034, 6144, 4031, 2423, 1040, 2320] [64, 54, 53, 50, 43, 42, 41, 32, 31, 23, 22, 20, 30, 14, 10, 4, 3, 1, 0]
    [64, 54, 53, 50, 43, 42, 41, 32, 31, 30, 23, 22, 20, 14, 10, 4, 3, 1, 0] [64, 54, 14, 4, 53, 23, 43, 3, 42, 32, 22, 41, 31, 1, 50, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug45YF : T 1 4 4 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [4231, 2130, 5302, 5003, 3412, 3210, 1040, 4532, 1043, 644] [64, 53, 52, 50, 43, 42, 41, 32, 31, 30, 23, 21, 20, 14, 13, 10, 4, 3, 0]
    [64, 53, 52, 50, 43, 42, 41, 32, 31, 30, 23, 21, 20, 14, 13, 10, 4, 3, 0] [64, 14, 4, 53, 43, 23, 13, 3, 52, 42, 32, 41, 31, 21, 50, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug46E : T 1 3 4 6 (3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [4000, 1232, 4131, 3112, 4230, 2302, 3410, 4, 544] [54, 43, 41, 32, 31, 30, 23, 13, 11, 12, 22, 20, 40, 4, 0]
    [54, 43, 41, 40, 32, 31, 30, 23, 22, 20, 13, 12, 11, 4, 0] [54, 4, 43, 23, 13, 32, 22, 12, 41, 31, 11, 30, 20, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug46YE : T 2 4 0 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1002, 2130, 4332, 321, 2001, 4123, 3231] [43, 42, 33, 32, 31, 23, 21, 20, 13, 12, 10, 2, 1, 0]
    [43, 42, 33, 32, 31, 23, 21, 20, 13, 12, 10, 2, 1, 0] [43, 33, 23, 13, 42, 32, 12, 2, 31, 21, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug46YFF : T 1 4 4 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 4
    [4220, 2123, 5331, 5032, 3401, 3203, 1043, 4521, 1042, 644] [64, 53, 52, 51, 42, 41, 40, 33, 31, 30, 23, 20, 22, 14, 13, 12, 4, 3, 2]
    [64, 53, 52, 51, 42, 41, 40, 33, 31, 30, 23, 22, 20, 14, 13, 12, 4, 3, 2] [64, 14, 4, 53, 33, 23, 13, 3, 52, 42, 22, 12, 2, 51, 41, 31, 40, 30, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem plug47A : T 1 5 4 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1023, 2121, 2301, 330, 3113, 202, 433] [43, 33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [43, 33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [43, 33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill33 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 3+I.sum)
    (d : 6 ≤ (3 ::ₘ I).count 3) (e : 1 ≤ (3 ::ₘ I).count 4)
    (t : 4 ≤ (3 ::ₘ J).count 3)
    (g : ∃ i ∈ 3 ::ₘ J, 7 ≤ i) : P 3 3 I J := by
  have i3 : 5 ≤ I.count 3 := by simpa using d
  have j3 : 3 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have i4 : 1 ≤ I.count 4 := by simpa using e
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug33A @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill34 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 3+I.sum)
    (d : 6 ≤ (3 ::ₘ I).count 3) (e : 1 ≤ (3 ::ₘ I).count 4)
    (t : 4 ≤ (4 ::ₘ J).count 3)
    (g : ∃ i ∈ 4 ::ₘ J, 7 ≤ i) : P 3 4 I J := by
  have i3 : 5 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have i4 : 1 ≤ I.count 4 := by simpa using e
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug34A @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i4 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill35 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 3+I.sum)
    (other : (3 ::ₘ I).count 4 = 1 → J.count 4=0 → J.count 5 ≤ 0 → P 3 5 I J)
    (d : 6 ≤ (3 ::ₘ I).count 3) (e : 1 ≤ (3 ::ₘ I).count 4)
    (t : 4 ≤ (5 ::ₘ J).count 3)
    (g : ∃ i ∈ 5 ::ₘ J, 7 ≤ i) : P 3 5 I J := by
  have i3 : 5 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have i4 : 1 ≤ I.count 4 := by simpa using e
  by_cases two : 2 ≤ (3 ::ₘ I).count 4
  · have i4 : 2 ≤ I.count 4 := by simpa using two
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug35E @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i4 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j4 : 1 ≤ J.count 4
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug35YE @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) j4 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j5 : 1 ≤ J.count 5
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug35YF @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) j5 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  exact other (by omega) (by omega) (by omega)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill36 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 6+J.sum = 3+I.sum)
    (other : (3 ::ₘ I).count 4 = 1 → J.count 4=0 → J.count 5 ≤ 1 → P 3 6 I J)
    (d : 6 ≤ (3 ::ₘ I).count 3) (e : 1 ≤ (3 ::ₘ I).count 4)
    (t : 4 ≤ (6 ::ₘ J).count 3)
    (g : ∃ i ∈ 6 ::ₘ J, 7 ≤ i) : P 3 6 I J := by
  have i3 : 5 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have i4 : 1 ≤ I.count 4 := by simpa using e
  by_cases two : 2 ≤ (3 ::ₘ I).count 4
  · have i4 : 2 ≤ I.count 4 := by simpa using two
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug36E @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j4 : 1 ≤ J.count 4
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug36YE @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i4 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) j4 (by decide)) j3 (by decide)) j3 (by decide)),by simp⟩ (by decide)
  by_cases j5 : 2 ≤ J.count 5
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug36YFF @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) j5 (by decide)) j5 (by decide)) j3 (by decide)) j3 (by decide)),by simp⟩ (by decide)
  exact other (by omega) (by omega) (by omega)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill37 {I J : Bag} {y : ℕ} (hy : 7 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 3+I.sum)
    (d : 6 ≤ (3 ::ₘ I).count 3) (e : 1 ≤ (3 ::ₘ I).count 4)
    (t : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 7 ≤ i) : P 3 y I J := by
  have i3 : 5 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3≠y by omega),Nat.add_zero] at t; exact t
  have i4 : 1 ≤ I.count 4 := by simpa using e
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug37A @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill43 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 4+I.sum)
    (d : 6 ≤ (4 ::ₘ I).count 3) (_e : 1 ≤ (4 ::ₘ I).count 4)
    (t : 4 ≤ (3 ::ₘ J).count 3)
    (g : ∃ i ∈ 3 ::ₘ J, 7 ≤ i) : P 4 3 I J := by
  have i3 : 6 ≤ I.count 3 := by simpa using d
  have j3 : 3 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug43A @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill44 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 4+I.sum)
    (d : 6 ≤ (4 ::ₘ I).count 3) (_e : 1 ≤ (4 ::ₘ I).count 4)
    (t : 4 ≤ (4 ::ₘ J).count 3)
    (g : ∃ i ∈ 4 ::ₘ J, 7 ≤ i) : P 4 4 I J := by
  have i3 : 6 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug44A @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)),by simp⟩
      (fitWide high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill45 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 4+I.sum)
    (other : (4 ::ₘ I).count 4 = 1 → J.count 4=0 → J.count 5 ≤ 0 → P 4 5 I J)
    (d : 6 ≤ (4 ::ₘ I).count 3) (e : 1 ≤ (4 ::ₘ I).count 4)
    (t : 4 ≤ (5 ::ₘ J).count 3)
    (g : ∃ i ∈ 5 ::ₘ J, 7 ≤ i) : P 4 5 I J := by
  have i3 : 6 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  by_cases two : 2 ≤ (4 ::ₘ I).count 4
  · have i4 : 1 ≤ I.count 4 := by simpa using two
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug45E @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)),by simp⟩
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j4 : 1 ≤ J.count 4
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug45YE @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) j4 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j5 : 1 ≤ J.count 5
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug45YF @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) j5 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  exact other (by omega) (by omega) (by omega)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill46 {I J : Bag} 
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 6+J.sum = 4+I.sum)
    (other : (4 ::ₘ I).count 4 = 1 → J.count 4=0 → J.count 5 ≤ 1 → P 4 6 I J)
    (d : 6 ≤ (4 ::ₘ I).count 3) (e : 1 ≤ (4 ::ₘ I).count 4)
    (t : 4 ≤ (6 ::ₘ J).count 3)
    (g : ∃ i ∈ 6 ::ₘ J, 7 ≤ i) : P 4 6 I J := by
  have i3 : 6 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by simpa using t
  have high : ∃ z ∈ J, 7 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  by_cases two : 2 ≤ (4 ::ₘ I).count 4
  · have i4 : 1 ≤ I.count 4 := by simpa using two
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug46E @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) i4 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      (fitWide high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)) (by simp) (by decide) (by decide)) (by decide)
  by_cases j4 : 1 ≤ J.count 4
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug46YE @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)),by simp⟩
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) j4 (by decide)) j3 (by decide)) j3 (by decide)),by simp⟩ (by decide)
  by_cases j5 : 2 ≤ J.count 5
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug46YFF @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) j5 (by decide)) j5 (by decide)) j3 (by decide)) j3 (by decide)),by simp⟩ (by decide)
  exact other (by omega) (by omega) (by omega)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem fill47 {I J : Bag} {y : ℕ} (hy : 7 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 4+I.sum)
    (d : 6 ≤ (4 ::ₘ I).count 3) (_e : 1 ≤ (4 ::ₘ I).count 4)
    (t : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 7 ≤ i) : P 4 y I J := by
  have i3 : 6 ≤ I.count 3 := by simpa using d
  have j3 : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3≠y by omega),Nat.add_zero] at t; exact t
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (plug47A @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) i3 (by decide)) i3 (by decide)) i3 (by decide)) i3 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) j3 (by decide)) j3 (by decide)) j3 (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
end
end Special
open Special Finset
set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro x y I J ih hx hy hi hj sx sy bx nx mx g _ t f e
  have bound : ∀ i ∈ x ::ₘ I, 3 ≤ i ∧ i ≤ 5 := by
    intro i h
    exact ⟨(Multiset.mem_cons.mp h).elim (fun q => q.symm ▸ hx) (hi i),bx i h⟩
  have s : (x ::ₘ I).sum = 2*((x ::ₘ I).card+(y ::ₘ J).card) := by
    simp only [Multiset.sum_cons,Multiset.card_cons]; omega
  have r : (y ::ₘ J).sum = (x ::ₘ I).sum := by simp only [Multiset.sum_cons]; exact sy
  have no : ∀ i ∈ x ::ₘ I, i=3 ∨ i=4 := by
    intro i h
    have m : i≠5 := by rintro rfl; have := Multiset.count_pos.mpr h; omega
    have := bound i h
    omega
  have e1 : 1 ≤ (x ::ₘ I).count 4 := by
    obtain ⟨i,h,mi⟩ := mx
    exact Multiset.count_pos.mpr (((no i h).resolve_left mi) ▸ h)
  obtain ⟨high,d,u,v⟩ := dimensions bound s r e f t
  have px := no x (Multiset.mem_cons_self _ _)
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  have other : (y=5 ∨ y=6) → (x ::ₘ I).count 4 = 1 → J.count 4=0 → J.count 5 ≤ y-5 → P x y I J := by
    intro yp a b c
    have q : Flux.Tape.Triangle.Side (y ::ₘ J) = x ::ₘ I := (form bound a f u).symm
    have vv : (y ::ₘ J).sum+2=6*(y ::ₘ J).card := by omega
    exact OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) y x J I (Flux.Tape.Triangle.sparse yp px hj vv q b c)
  rcases px with rfl|rfl <;>
    rcases show y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ 7≤y by omega with rfl|rfl|rfl|rfl|h
  · exact fill33 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy d e1 t high
  · exact fill34 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy d e1 t high
  · exact fill35 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy (other (Or.inl rfl)) d e1 t high
  · exact fill36 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy (other (Or.inr rfl)) d e1 t high
  · exact fill37 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) h ih i1 j1 sx sy d e1 t high
  · exact fill43 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy d e1 t high
  · exact fill44 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy d e1 t high
  · exact fill45 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy (other (Or.inl rfl)) d e1 t high
  · exact fill46 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy (other (Or.inr rfl)) d e1 t high
  · exact fill47 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) h ih i1 j1 sx sy d e1 t high
