import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
# Bivalent vertices and no trivalent vertices, with faces of size four and five

For constant face degree five, divide vertex degrees above two into
four residue classes. Two seam types and a simultaneous payment on
two outstanding odd labels suffice. A marked vertex of degree four
opposite one quadrangle uses an extra pair of fours on either seam.

For mixed face sizes three small spheres handle the cases with many
bivalent vertices. The terminal cases use six initial inventories
with arbitrarily many further pairs of fours.

Uses gp10's strip proof, program reader and payment lemma, gp4's flux
and insertion method and gp11's leaf and tile lemmas extending xa1's
marked formulation in #400782. Flag methods follow r3 (#397520)
and Cameron and Lyons.
-/
namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2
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

theorem Path.plus {l m r : List Slot} {a b c : Mask} {I J K L : Multiset ℕ}
    (h : Path l m a b I J ∅) (k : Path m r b c K L ∅) :
    Path l r a c (I+K) (J+L) ∅ := by
  simpa only [Set.empty_union] using h.append k

theorem Path.series {m : ℕ → List Slot} {a : Mask} {I J : Multiset ℕ}
    {k : ℕ} (h : ∀ n, Path (m (n+k)) (m n) a a I J ∅) (t n : ℕ) :
    Path (m (n+k*t)) (m n) a a (t • I) (t • J) ∅ := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,zero_nsmul,zero_nsmul]
    exact Path.empty _ _
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,succ_nsmul,succ_nsmul,add_comm (t • I),add_comm (t • J)]
    exact (h _).plus ih

def double (x y : Label) (n : ℕ) : Shift := fun z => if z=x ∨ z=y then n else 0
theorem fork {l m : List Slot} {a b : Mask} {I J : List ℕ} (x y : Label) (n r : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done ∧ y ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (double x y n)) = l)
    (f : ((record L p).dst.map (Slot.raiseBy (double x y n))).rotate r = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (double x y n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (double x y n)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  let d := double x y n
  have run := boost h d (fun z hz => by
    unfold d double
    exact if_neg (fun h : z=x ∨ z=y => Or.elim h (fun e => free.1 (e ▸ hz)) (fun e => free.2 (e ▸ hz))))
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  have rr := run.perm (List.Perm.refl _) (List.rotate_perm _ r).symm
  rw [e,f] at rr
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) rr low own (clear_raised d valid) (by simp)

def firstCut (n : ℕ) := ring4 1 4 (n+5) 2
def joint (n : ℕ) := ring4 (n+3) 3 (n+4) 4

theorem openOdd (n : ℕ) : Path (ring4 1 3 2 2) (firstCut n) [] [1,2] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1,2]) (I:=[n+7]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [227, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem payOdd (n : ℕ) : Path (firstCut (n+4)) (firstCut n) [1,2] [1,2] ([2,2,2] : List ℕ) ([5,5] : List ℕ) ∅ := by
  exact fork (a:=[1,2]) (b:=[1,2]) (I:=[2,2,2]) (J:=[5,5]) (false,2) (false,2) n 0
    (ring4 1 4 9 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem nextOdd (n : ℕ) : Path (firstCut n) (joint n) [1,2] [0,1,2,3] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[1,2]) (b:=[0,1,2,3]) (I:=[n+5]) (J:=[5]) (false,2) (false,32) n 2
    (ring4 1 4 5 2) [163, 5122] (replacement [32, 1, 2, 33] [97, 1, 99, 100])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem payJoint (n : ℕ) : Path (joint (n+2)) (joint n) [0,1,2,3] [0,1,2,3] ([2,2,2] : List ℕ) ([5,5] : List ℕ) ∅ := by
  exact fork (a:=[0,1,2,3]) (b:=[0,1,2,3]) (I:=[2,2,2]) (J:=[5,5]) (false,0) (false,2) n 2
    (ring4 5 3 6 4) [5184, 65, 5, 5186, 1] (replacement [0, 35, 2, 3] [105, 108, 2, 3])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem lastOdd : Path (joint 0) (ring4 1 2 2 3) [0,1,2,3] all8 ([2,2,2,2] : List ℕ) ([5,5] : List ℕ) ∅ := by
  exact fork (a:=[0,1,2,3]) (b:=all8) (I:=[2,2,2,2]) (J:=[5,5]) (false,9) (false,9) 0 0
    (ring4 3 3 4 4) [5184, 65, 5, 5186, 1, 65] (replacement [37, 35, 2, 3] [112, 108, 2, 111])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem consOne (i : ℕ) (A : Multiset ℕ) : i ::ₘ A = ({i} : Multiset ℕ) + A := by simp

abbrev stepX := (([2,2,2] : List ℕ) : Multiset ℕ)
abbrev stepY := (([5,5] : List ℕ) : Multiset ℕ)

theorem stepX_eq (c : ℕ) : c • stepX = Multiset.replicate (3*c) 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [succ_nsmul,ih,Nat.mul_succ,Multiset.replicate_add]
    rfl

theorem stepY_eq (c : ℕ) : c • stepY = Multiset.replicate (2*c) 5 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [succ_nsmul,ih,Nat.mul_succ,Multiset.replicate_add]
    rfl

theorem Path.clear {l m : List Slot} {b : Mask} {I J : Multiset ℕ}
    (h : Path l m [] b I J ∅) : Path l m [] [] I J ∅ := by
  intro V F _ _ _ _ d t M N hm hn ex ey lo a ha
  obtain ⟨hi,r,w,_,u⟩ := h V F d t M N hm hn ex ey lo a ha
  refine ⟨hi,r,w,by simp [Fit],?_⟩
  intro y hy
  obtain ⟨z,_,q⟩ := u y hy
  exact ⟨z,by simp [Fixed],q⟩

def Packet (l m : List Slot) (b : Mask) (A : Multiset ℕ) : Prop :=
  ∃ c p : ℕ, A.card + c = 3*p ∧ A.sum = 2*A.card + 4*p ∧
    Path l m [] b (A + Multiset.replicate c 2) (Multiset.replicate (2*p) 5) ∅

theorem Packet.add {l m r : List Slot} {a b : Mask} {A B : Multiset ℕ}
    (h : Packet l m a A) (k : Packet m r b B) : Packet l r b (A+B) := by
  obtain ⟨c,p,eq,d,t⟩ := h
  obtain ⟨u,v,eq',d',t'⟩ := k
  refine ⟨c+u,p+v,by rw [Multiset.card_add]; omega,
    by rw [Multiset.card_add,Multiset.sum_add]; omega,?_⟩
  rw [Multiset.replicate_add,Nat.mul_add,Multiset.replicate_add,
    show A+B+(Multiset.replicate c 2+Multiset.replicate u 2) =
      A+Multiset.replicate c 2+(B+Multiset.replicate u 2) by ac_rfl]
  exact t.clear.plus t'

def port (b : Bool) := if b then ring2 2 2 else ring4 1 3 2 2
def mask (b : Bool) := if b then all8 else ([] : Mask)
def Grouped (b : Bool) (A : Multiset ℕ) := A=0 ∨ Packet (port b) (port b) (mask b) A

theorem Grouped.add {b : Bool} {A B : Multiset ℕ} (h : Grouped b A) (k : Grouped b B) :
    Grouped b (A+B) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases k with rfl|k
  · rw [add_zero]; exact Or.inr h
  exact Or.inr (h.add k)

theorem oddPacket (a b : ℕ) :
    Packet (port false) (ring4 1 2 2 3) all8
      ((2*b+4*a+7) ::ₘ (2*b+5) ::ₘ 0) := by
  have f := Path.series (m:=firstCut) (k:=4) (I:=stepX) (J:=stepY) (a:=[1,2]) payOdd a (2*b)
  have g := Path.series (m:=joint) (k:=2) (I:=stepX) (J:=stepY) (a:=[0,1,2,3]) payJoint b 0
  rw [zero_add] at g
  have q := (openOdd (2*b+4*a)).plus (f.plus ((nextOdd (2*b)).plus (g.plus lastOdd)))
  rw [stepX_eq,stepX_eq,stepY_eq,stepY_eq] at q
  refine ⟨4+3*a+3*b,2+a+b,by simp; omega,by simp; omega,?_⟩
  rw [Nat.mul_add 2 (2+a),Nat.mul_add 2 2,show 2*2=4 by decide]
  simp only [Multiset.replicate_add]
  change Path (ring4 1 3 2 2) (ring4 1 2 2 3) [] all8 _ _ _
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
       coe_empty,consOne,zero_add,add_zero] <;> ac_rfl



theorem CG0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+5) 1) [] [1, 2] ([n+6] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+6]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5312] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CG0p (n : ℕ) : Path (ring4 1 4 (n+9) 1) (ring4 1 4 (n+5) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 9 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CG0q (a : ℕ) : Path (ring4 1 4 (4*a+5) 1) (ring4 1 4 5 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+5) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CG0p a 0
  rw [zero_add] at u
  exact u

theorem CG1 (n : ℕ) : Path (ring4 1 4 5 1) (ring2 2 2) [1, 2] all8 ([2, 2] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=all8) (I:=[2, 2]) (J:=[5]) (false,20) (false,20) n 0
    (ring4 1 4 5 1) [2, 5184, 65, 3] (replacement [2, 33] [99, 105])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCG (a0 : ℕ) : Grouped true ((4*a0+6) ::ₘ 0) := by
  have q := (((CG0 (4*a0)).plus (CG0q a0)).plus (CG1 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨2+3*a0,1+a0,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(1+a0) = 2+2*a0 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CFGH0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+4) 1) [] [1, 2] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5280] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH0p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH0q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CFGH0p a 0
  rw [zero_add] at u
  exact u

theorem CFGH1 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+4) 4) [1, 2] [0, 1, 2, 3] ([2, n+6] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1, 2, 3]) (I:=[2, n+6]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 193, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH1p (n : ℕ) : Path (ring4 1 3 (n+8) 4) (ring4 1 3 (n+4) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 8 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH1q (a : ℕ) : Path (ring4 1 3 (4*a+4) 4) (ring4 1 3 4 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+4) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFGH1p a 0
  rw [zero_add] at u
  exact u

theorem CFGH2 (n : ℕ) : Path (ring4 1 3 4 4) (ring2 (n+6) 2) [0, 1, 2, 3] [0, 1] ([2, 2, n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1]) (I:=[2, 2, n+7]) (J:=[5]) (false,36) (false,36) n 0
    (ring4 1 3 4 4) [67, 67, 3, 5120, 225] (replacement [36, 35] [109, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH2p (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+6) 2) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 10 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFGH2q (a : ℕ) : Path (ring2 (4*a+6) 2) (ring2 6 2) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+6) 2)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CFGH2p a 0
  rw [zero_add] at u
  exact u

theorem CFGH3 (n : ℕ) : Path (ring2 6 2) (ring2 2 2) [0, 1] all8 ([2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=all8) (I:=[2, 2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring2 6 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCFGH (a0 a1 a2 : ℕ) : Grouped true ((4*a0+5) ::ₘ (4*a1+6) ::ₘ (4*a2+7) ::ₘ 0) := by
  have q := (((((((CFGH0 (4*a0)).plus (CFGH0q a0)).plus (CFGH1 (4*a1))).plus (CFGH1q a1)).plus (CFGH2 (4*a2))).plus (CFGH2q a2)).plus (CFGH3 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨6+3*a0+3*a1+3*a2,3+a0+a1+a2,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(3+a0+a1+a2) = 6+2*a0+2*a1+2*a2 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CEE0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+3) 1) [] [1, 2] ([n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+4]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5248] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEE0p (n : ℕ) : Path (ring4 1 4 (n+7) 1) (ring4 1 4 (n+3) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 7 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEE0q (a : ℕ) : Path (ring4 1 4 (4*a+3) 1) (ring4 1 4 3 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+3) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CEE0p a 0
  rw [zero_add] at u
  exact u

theorem CEE1 (n : ℕ) : Path (ring4 1 4 3 1) (ring4 1 1 (n+3) 3) [1, 2] [0, 1, 2, 3] ([2, n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1, 2, 3]) (I:=[2, n+4]) (J:=[5]) (false,34) (false,34) n 2
    (ring4 1 4 3 1) [2, 5184, 131] (replacement [33, 1, 34, 33] [101, 102, 103, 100])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEE1p (n : ℕ) : Path (ring4 1 1 (n+7) 3) (ring4 1 1 (n+3) 3) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 1 7 3) [3, 5184, 1, 5184, 65] (replacement [36, 33, 2, 35] [109, 102, 105, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEE1q (a : ℕ) : Path (ring4 1 1 (4*a+3) 3) (ring4 1 1 3 3) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 1 (n+3) 3)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CEE1p a 0
  rw [zero_add] at u
  exact u

theorem CEE2 (n : ℕ) : Path (ring4 1 1 3 3) (ring2 2 2) [0, 1, 2, 3] all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=all8) (I:=[]) (J:=[]) (false,20) (false,20) n 0
    (ring4 1 1 3 3) [3] (replacement [2, 3] [2, 96])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCEE (a0 a1 : ℕ) : Grouped true ((4*a0+4) ::ₘ (4*a1+4) ::ₘ 0) := by
  have q := (((((CEE0 (4*a0)).plus (CEE0q a0)).plus (CEE1 (4*a1))).plus (CEE1q a1)).plus (CEE2 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨1+3*a0+3*a1,1+a0+a1,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(1+a0+a1) = 2+2*a0+2*a1 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CEFF0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+4) 1) [] [1, 2] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5280] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF0p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF0q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CEFF0p a 0
  rw [zero_add] at u
  exact u

theorem CEFF1 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+2) 4) [1, 2] [0, 1, 2, 3] ([2, n+4] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1, 2, 3]) (I:=[2, n+4]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 129, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF1p (n : ℕ) : Path (ring4 1 3 (n+6) 4) (ring4 1 3 (n+2) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 6 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF1q (a : ℕ) : Path (ring4 1 3 (4*a+2) 4) (ring4 1 3 2 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+2) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CEFF1p a 0
  rw [zero_add] at u
  exact u

theorem CEFF2 (n : ℕ) : Path (ring4 1 3 2 4) (ring4 1 2 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] ([2, n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, n+5]) (J:=[5]) (false,33) (false,33) n 2
    (ring4 1 3 2 4) [67, 163, 5120] (replacement [2, 3, 33, 34] [2, 99, 102, 103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF2p (n : ℕ) : Path (ring4 1 2 (n+7) 4) (ring4 1 2 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 2 7 4) [67, 3, 5184, 1, 5184] (replacement [36, 34, 2, 36] [110, 105, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEFF2q (a : ℕ) : Path (ring4 1 2 (4*a+3) 4) (ring4 1 2 3 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 2 (n+3) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CEFF2p a 0
  rw [zero_add] at u
  exact u

theorem CEFF3 (n : ℕ) : Path (ring4 1 2 3 4) (ring2 2 2) [0, 1, 2, 3] all8 ([2] : List ℕ) ([] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=all8) (I:=[2]) (J:=[]) (false,20) (false,20) n 0
    (ring4 1 2 3 4) [67, 3] (replacement [2, 3] [2, 99])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCEFF (a0 a1 a2 : ℕ) : Grouped true ((4*a0+4) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ 0) := by
  have q := (((((((CEFF0 (4*a1)).plus (CEFF0q a1)).plus (CEFF1 (4*a0))).plus (CEFF1q a0)).plus (CEFF2 (4*a2))).plus (CEFF2q a2)).plus (CEFF3 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨3+3*a0+3*a1+3*a2,2+a0+a1+a2,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(2+a0+a1+a2) = 4+2*a0+2*a1+2*a2 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CEHH0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+6) 1) [] [1, 2] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+7]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5344] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH0p (n : ℕ) : Path (ring4 1 4 (n+10) 1) (ring4 1 4 (n+6) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 10 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH0q (a : ℕ) : Path (ring4 1 4 (4*a+6) 1) (ring4 1 4 6 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+6) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CEHH0p a 0
  rw [zero_add] at u
  exact u

theorem CEHH1 (n : ℕ) : Path (ring4 1 4 6 1) (ring2 (n+3) 1) [1, 2] [0, 1] ([2, 2, 2, n+4] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1]) (I:=[2, 2, 2, n+4]) (J:=[5, 5]) (false,38) (false,38) n 0
    (ring4 1 4 6 1) [2, 5184, 65, 3, 5184, 1, 129] (replacement [38, 36] [115, 114])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH1p (n : ℕ) : Path (ring2 (n+7) 1) (ring2 (n+3) 1) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 7 1) [5120, 5184, 65, 67, 3] (replacement [0, 33] [99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH1q (a : ℕ) : Path (ring2 (4*a+3) 1) (ring2 3 1) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+3) 1)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CEHH1p a 0
  rw [zero_add] at u
  exact u

theorem CEHH2 (n : ℕ) : Path (ring2 3 1) (ring2 (n+6) 2) [0, 1] [0, 1] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[n+7]) (J:=[5]) (false,33) (false,33) n 0
    (ring2 3 1) [5120, 225] (replacement [33, 32] [100, 99])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH2p (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+6) 2) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 10 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CEHH2q (a : ℕ) : Path (ring2 (4*a+6) 2) (ring2 6 2) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+6) 2)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CEHH2p a 0
  rw [zero_add] at u
  exact u

theorem CEHH3 (n : ℕ) : Path (ring2 6 2) (ring2 2 2) [0, 1] all8 ([2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=all8) (I:=[2, 2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring2 6 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCEHH (a0 a1 a2 : ℕ) : Grouped true ((4*a0+4) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ 0) := by
  have q := (((((((CEHH0 (4*a1)).plus (CEHH0q a1)).plus (CEHH1 (4*a0))).plus (CEHH1q a0)).plus (CEHH2 (4*a2))).plus (CEHH2q a2)).plus (CEHH3 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨6+3*a0+3*a1+3*a2,3+a0+a1+a2,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(3+a0+a1+a2) = 6+2*a0+2*a1+2*a2 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CFFFF0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+4) 1) [] [1, 2] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5280] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF0p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF0q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CFFFF0p a 0
  rw [zero_add] at u
  exact u

theorem CFFFF1 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+3) 4) [1, 2] [0, 1, 2, 3] ([2, n+5] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1, 2, 3]) (I:=[2, n+5]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 161, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF1p (n : ℕ) : Path (ring4 1 3 (n+7) 4) (ring4 1 3 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 7 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF1q (a : ℕ) : Path (ring4 1 3 (4*a+3) 4) (ring4 1 3 3 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+3) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFFFF1p a 0
  rw [zero_add] at u
  exact u

theorem CFFFF2 (n : ℕ) : Path (ring4 1 3 3 4) (ring4 1 3 (n+2) 4) [0, 1, 2, 3] [0, 1, 2, 3] ([2, n+5, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, n+5, 2]) (J:=[5, 5]) (false,33) (false,33) n 2
    (ring4 1 3 3 4) [67, 163, 5120, 5186, 1] (replacement [2, 35, 33, 34] [105, 108, 102, 103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF2p (n : ℕ) : Path (ring4 1 3 (n+6) 4) (ring4 1 3 (n+2) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 6 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF2q (a : ℕ) : Path (ring4 1 3 (4*a+2) 4) (ring4 1 3 2 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+2) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFFFF2p a 0
  rw [zero_add] at u
  exact u

theorem CFFFF3 (n : ℕ) : Path (ring4 1 3 2 4) (ring4 1 2 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] ([2, n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, n+5]) (J:=[5]) (false,33) (false,33) n 2
    (ring4 1 3 2 4) [67, 163, 5120] (replacement [2, 3, 33, 34] [2, 99, 102, 103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF3p (n : ℕ) : Path (ring4 1 2 (n+7) 4) (ring4 1 2 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 2 7 4) [67, 3, 5184, 1, 5184] (replacement [36, 34, 2, 36] [110, 105, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFFF3q (a : ℕ) : Path (ring4 1 2 (4*a+3) 4) (ring4 1 2 3 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 2 (n+3) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFFFF3p a 0
  rw [zero_add] at u
  exact u

theorem CFFFF4 (n : ℕ) : Path (ring4 1 2 3 4) (ring2 2 2) [0, 1, 2, 3] all8 ([2] : List ℕ) ([] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=all8) (I:=[2]) (J:=[]) (false,20) (false,20) n 0
    (ring4 1 2 3 4) [67, 3] (replacement [2, 3] [2, 99])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCFFFF (a0 a1 a2 a3 : ℕ) : Grouped true ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ (4*a3+5) ::ₘ 0) := by
  have q := (((((((((CFFFF0 (4*a0)).plus (CFFFF0q a0)).plus (CFFFF1 (4*a1))).plus (CFFFF1q a1)).plus (CFFFF2 (4*a2))).plus (CFFFF2q a2)).plus (CFFFF3 (4*a3))).plus (CFFFF3q a3)).plus (CFFFF4 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨5+3*a0+3*a1+3*a2+3*a3,3+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(3+a0+a1+a2+a3) = 6+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CHHHH0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+6) 1) [] [1, 2] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+7]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5344] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH0p (n : ℕ) : Path (ring4 1 4 (n+10) 1) (ring4 1 4 (n+6) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 10 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH0q (a : ℕ) : Path (ring4 1 4 (4*a+6) 1) (ring4 1 4 6 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+6) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CHHHH0p a 0
  rw [zero_add] at u
  exact u

theorem CHHHH1 (n : ℕ) : Path (ring4 1 4 6 1) (ring2 (n+6) 1) [1, 2] [0, 1] ([2, 2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1]) (I:=[2, 2, 2, n+7]) (J:=[5, 5]) (false,38) (false,38) n 0
    (ring4 1 4 6 1) [2, 5184, 65, 3, 5184, 1, 225] (replacement [38, 36] [115, 114])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH1p (n : ℕ) : Path (ring2 (n+10) 1) (ring2 (n+6) 1) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 10 1) [5120, 5184, 65, 67, 3] (replacement [0, 33] [99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH1q (a : ℕ) : Path (ring2 (4*a+6) 1) (ring2 6 1) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+6) 1)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CHHHH1p a 0
  rw [zero_add] at u
  exact u

theorem CHHHH2 (n : ℕ) : Path (ring2 6 1) (ring4 1 3 (n+4) 4) [0, 1] [0, 1, 2, 3] ([2, 2, n+7, 2] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1, 2, 3]) (I:=[2, 2, n+7, 2]) (J:=[5, 5, 5, 5]) (false,35) (false,35) n 2
    (ring2 6 1) [5120, 5184, 65, 227, 5120, 5186, 1] (replacement [0, 37, 35, 36] [111, 114, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH2p (n : ℕ) : Path (ring4 1 3 (n+8) 4) (ring4 1 3 (n+4) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 8 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH2q (a : ℕ) : Path (ring4 1 3 (4*a+4) 4) (ring4 1 3 4 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+4) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CHHHH2p a 0
  rw [zero_add] at u
  exact u

theorem CHHHH3 (n : ℕ) : Path (ring4 1 3 4 4) (ring2 (n+6) 2) [0, 1, 2, 3] [0, 1] ([2, 2, n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1]) (I:=[2, 2, n+7]) (J:=[5]) (false,36) (false,36) n 0
    (ring4 1 3 4 4) [67, 67, 3, 5120, 225] (replacement [36, 35] [109, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH3p (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+6) 2) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 10 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CHHHH3q (a : ℕ) : Path (ring2 (4*a+6) 2) (ring2 6 2) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+6) 2)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CHHHH3p a 0
  rw [zero_add] at u
  exact u

theorem CHHHH4 (n : ℕ) : Path (ring2 6 2) (ring2 2 2) [0, 1] all8 ([2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=all8) (I:=[2, 2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring2 6 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCHHHH (a0 a1 a2 a3 : ℕ) : Grouped true ((4*a0+7) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  have q := (((((((((CHHHH0 (4*a0)).plus (CHHHH0q a0)).plus (CHHHH1 (4*a1))).plus (CHHHH1q a1)).plus (CHHHH2 (4*a2))).plus (CHHHH2q a2)).plus (CHHHH3 (4*a3))).plus (CHHHH3q a3)).plus (CHHHH4 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨11+3*a0+3*a1+3*a2+3*a3,5+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(5+a0+a1+a2+a3) = 10+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem CFFHH0 (n : ℕ) : Path (ring2 2 2) (ring4 1 4 (n+4) 1) [] [1, 2] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[1, 2]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring2 2 2) [5280] (replacement [0, 32, 32, 1] [96, 97, 98, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH0p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [1, 2] [1, 2] stepX stepY ∅ := by
  exact fork (a:=[1, 2]) (b:=[1, 2]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH0q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [1, 2] [1, 2] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[1, 2]) (I:=stepX) (J:=stepY) CFFHH0p a 0
  rw [zero_add] at u
  exact u

theorem CFFHH1 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+3) 4) [1, 2] [0, 1, 2, 3] ([2, n+5] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[1, 2]) (b:=[0, 1, 2, 3]) (I:=[2, n+5]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 161, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH1p (n : ℕ) : Path (ring4 1 3 (n+7) 4) (ring4 1 3 (n+3) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 7 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH1q (a : ℕ) : Path (ring4 1 3 (4*a+3) 4) (ring4 1 3 3 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+3) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFFHH1p a 0
  rw [zero_add] at u
  exact u

theorem CFFHH2 (n : ℕ) : Path (ring4 1 3 3 4) (ring4 1 3 (n+4) 4) [0, 1, 2, 3] [0, 1, 2, 3] ([2, n+7, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, n+7, 2]) (J:=[5, 5]) (false,33) (false,33) n 2
    (ring4 1 3 3 4) [67, 227, 5120, 5186, 1] (replacement [2, 35, 33, 34] [105, 108, 102, 103])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH2p (n : ℕ) : Path (ring4 1 3 (n+8) 4) (ring4 1 3 (n+4) 4) [0, 1, 2, 3] [0, 1, 2, 3] stepX stepY ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 8 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH2q (a : ℕ) : Path (ring4 1 3 (4*a+4) 4) (ring4 1 3 4 4) [0, 1, 2, 3] [0, 1, 2, 3] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+4) 4)) (k:=4) (a:=[0, 1, 2, 3]) (I:=stepX) (J:=stepY) CFFHH2p a 0
  rw [zero_add] at u
  exact u

theorem CFFHH3 (n : ℕ) : Path (ring4 1 3 4 4) (ring2 (n+6) 2) [0, 1, 2, 3] [0, 1] ([2, 2, n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1, 2, 3]) (b:=[0, 1]) (I:=[2, 2, n+7]) (J:=[5]) (false,36) (false,36) n 0
    (ring4 1 3 4 4) [67, 67, 3, 5120, 225] (replacement [36, 35] [109, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH3p (n : ℕ) : Path (ring2 (n+10) 2) (ring2 (n+6) 2) [0, 1] [0, 1] stepX stepY ∅ := by
  exact fork (a:=[0, 1]) (b:=[0, 1]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,0) (false,0) n 0
    (ring2 10 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem CFFHH3q (a : ℕ) : Path (ring2 (4*a+6) 2) (ring2 6 2) [0, 1] [0, 1] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring2 (n+6) 2)) (k:=4) (a:=[0, 1]) (I:=stepX) (J:=stepY) CFFHH3p a 0
  rw [zero_add] at u
  exact u

theorem CFFHH4 (n : ℕ) : Path (ring2 6 2) (ring2 2 2) [0, 1] all8 ([2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[0, 1]) (b:=all8) (I:=[2, 2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring2 6 2) [5184, 1, 5184, 65, 3] (replacement [0, 34] [102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetCFFHH (a0 a1 a2 a3 : ℕ) : Grouped true ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  have q := (((((((((CFFHH0 (4*a0)).plus (CFFHH0q a0)).plus (CFFHH1 (4*a1))).plus (CFFHH1q a1)).plus (CFFHH2 (4*a2))).plus (CFFHH2q a2)).plus (CFFHH3 (4*a3))).plus (CFFHH3q a3)).plus (CFFHH4 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨8+3*a0+3*a1+3*a2+3*a3,4+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(4+a0+a1+a2+a3) = 8+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem REE0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+2) 2) [] [] ([n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+4]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [131, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REE0p (n : ℕ) : Path (ring4 1 4 (n+6) 2) (ring4 1 4 (n+2) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 6 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REE0q (a : ℕ) : Path (ring4 1 4 (4*a+2) 2) (ring4 1 4 2 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+2) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REE0p a 0
  rw [zero_add] at u
  exact u

theorem REE1 (n : ℕ) : Path (ring4 1 4 2 2) (ring4 1 4 (n+2) 3) [] [] ([n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+4]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 4 2 2) [131, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REE1p (n : ℕ) : Path (ring4 1 4 (n+6) 3) (ring4 1 4 (n+2) 3) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 6 3) [67, 67, 2, 5120, 5185] (replacement [36, 36, 2, 35] [109, 110, 105, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REE1q (a : ℕ) : Path (ring4 1 4 (4*a+2) 3) (ring4 1 4 2 3) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+2) 3)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REE1p a 0
  rw [zero_add] at u
  exact u

theorem REE2 (n : ℕ) : Path (ring4 1 4 2 3) (ring4 1 3 2 2) [] [] ([2] : List ℕ) ([] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2]) (J:=[]) (false,20) (false,20) n 0
    (ring4 1 4 2 3) [67] (replacement [32, 1, 2, 3] [97, 1, 2, 96])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetREE (a0 a1 : ℕ) : Grouped false ((4*a0+4) ::ₘ (4*a1+4) ::ₘ 0) := by
  have q := (((((REE0 (4*a0)).plus (REE0q a0)).plus (REE1 (4*a1))).plus (REE1q a1)).plus (REE2 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨1+3*a0+3*a1,1+a0+a1,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(1+a0+a1) = 2+2*a0+2*a1 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem REFF0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+2) 2) [] [] ([n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+4]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [131, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF0p (n : ℕ) : Path (ring4 1 4 (n+6) 2) (ring4 1 4 (n+2) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 6 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF0q (a : ℕ) : Path (ring4 1 4 (4*a+2) 2) (ring4 1 4 2 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+2) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REFF0p a 0
  rw [zero_add] at u
  exact u

theorem REFF1 (n : ℕ) : Path (ring4 1 4 2 2) (ring4 1 4 (n+3) 3) [] [] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 4 2 2) [163, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF1p (n : ℕ) : Path (ring4 1 4 (n+7) 3) (ring4 1 4 (n+3) 3) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 7 3) [67, 67, 2, 5120, 5185] (replacement [36, 36, 2, 35] [109, 110, 105, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF1q (a : ℕ) : Path (ring4 1 4 (4*a+3) 3) (ring4 1 4 3 3) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+3) 3)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REFF1p a 0
  rw [zero_add] at u
  exact u

theorem REFF2 (n : ℕ) : Path (ring4 1 4 3 3) (ring4 1 3 (n+2) 2) [] [] ([2, n+5, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, n+5, 2, 2]) (J:=[5, 5]) (false,33) (false,33) n 2
    (ring4 1 4 3 3) [67, 163, 5122, 5184, 69, 4] (replacement [35, 34, 33, 35] [107, 103, 111, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF2p (n : ℕ) : Path (ring4 1 3 (n+6) 2) (ring4 1 3 (n+2) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 3 6 2) [67, 2, 5120, 5185, 67] (replacement [36, 35, 2, 34] [109, 107, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REFF2q (a : ℕ) : Path (ring4 1 3 (4*a+2) 2) (ring4 1 3 2 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+2) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REFF2p a 0
  rw [zero_add] at u
  exact u

set_option maxHeartbeats 2000000 in
theorem packetREFF (a0 a1 a2 : ℕ) : Grouped false ((4*a0+4) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ 0) := by
  have q := ((((((REFF0 (4*a0)).plus (REFF0q a0)).plus (REFF1 (4*a1))).plus (REFF1q a1)).plus (REFF2 (4*a2))).plus (REFF2q a2))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨3+3*a0+3*a1+3*a2,2+a0+a1+a2,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(2+a0+a1+a2) = 4+2*a0+2*a1+2*a2 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem REHH0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+2) 2) [] [] ([n+4] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+4]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [131, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH0p (n : ℕ) : Path (ring4 1 4 (n+6) 2) (ring4 1 4 (n+2) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 6 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH0q (a : ℕ) : Path (ring4 1 4 (4*a+2) 2) (ring4 1 4 2 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+2) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REHH0p a 0
  rw [zero_add] at u
  exact u

theorem REHH1 (n : ℕ) : Path (ring4 1 4 2 2) (ring4 1 4 (n+5) 3) [] [] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+7]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 4 2 2) [227, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH1p (n : ℕ) : Path (ring4 1 4 (n+9) 3) (ring4 1 4 (n+5) 3) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 9 3) [67, 67, 2, 5120, 5185] (replacement [36, 36, 2, 35] [109, 110, 105, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH1q (a : ℕ) : Path (ring4 1 4 (4*a+5) 3) (ring4 1 4 5 3) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+5) 3)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REHH1p a 0
  rw [zero_add] at u
  exact u

theorem REHH2 (n : ℕ) : Path (ring4 1 4 5 3) (ring4 1 1 (n+6) 2) [] [] ([2, 2, 2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2, 2, n+7]) (J:=[5, 5]) (false,38) (false,38) n 2
    (ring4 1 4 5 3) [67, 67, 2, 5120, 5184, 67, 227] (replacement [36, 35, 38, 36] [110, 114, 115, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH2p (n : ℕ) : Path (ring4 1 1 (n+10) 2) (ring4 1 1 (n+6) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 1 10 2) [3, 5120, 5184, 65, 67] (replacement [36, 33, 2, 34] [109, 100, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem REHH2q (a : ℕ) : Path (ring4 1 1 (4*a+6) 2) (ring4 1 1 6 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 1 (n+6) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) REHH2p a 0
  rw [zero_add] at u
  exact u

theorem REHH3 (n : ℕ) : Path (ring4 1 1 6 2) (ring4 1 3 2 2) [] [] ([2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring4 1 1 6 2) [3, 5120, 5185, 67] (replacement [35, 34, 2, 33] [106, 104, 99, 105])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetREHH (a0 a1 a2 : ℕ) : Grouped false ((4*a0+4) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ 0) := by
  have q := (((((((REHH0 (4*a0)).plus (REHH0q a0)).plus (REHH1 (4*a1))).plus (REHH1q a1)).plus (REHH2 (4*a2))).plus (REHH2q a2)).plus (REHH3 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨6+3*a0+3*a1+3*a2,3+a0+a1+a2,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(3+a0+a1+a2) = 6+2*a0+2*a1+2*a2 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem RFFFF0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+3) 2) [] [] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [163, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF0p (n : ℕ) : Path (ring4 1 4 (n+7) 2) (ring4 1 4 (n+3) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 7 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF0q (a : ℕ) : Path (ring4 1 4 (4*a+3) 2) (ring4 1 4 3 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+3) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFFF0p a 0
  rw [zero_add] at u
  exact u

theorem RFFFF1 (n : ℕ) : Path (ring4 1 4 3 2) (ring4 1 4 (n+4) 1) [] [] ([2, n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, n+5]) (J:=[5]) (false,34) (false,34) n 0
    (ring4 1 4 3 2) [67, 2, 5280] (replacement [2, 34, 34, 1] [102, 103, 104, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF1p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF1q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFFF1p a 0
  rw [zero_add] at u
  exact u

theorem RFFFF2 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+3) 4) [] [] ([2, n+5] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, n+5]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 161, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF2p (n : ℕ) : Path (ring4 1 3 (n+7) 4) (ring4 1 3 (n+3) 4) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 7 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF2q (a : ℕ) : Path (ring4 1 3 (4*a+3) 4) (ring4 1 3 3 4) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+3) 4)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFFF2p a 0
  rw [zero_add] at u
  exact u

theorem RFFFF3 (n : ℕ) : Path (ring4 1 3 3 4) (ring4 1 3 (n+2) 2) [] [] ([n+5, 2, 2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+5, 2, 2, 2]) (J:=[5, 5]) (false,32) (false,32) n 2
    (ring4 1 3 3 4) [163, 5186, 65, 5, 5186, 1] (replacement [2, 36, 32, 1] [108, 111, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF3p (n : ℕ) : Path (ring4 1 3 (n+6) 2) (ring4 1 3 (n+2) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 3 6 2) [67, 2, 5120, 5185, 67] (replacement [36, 35, 2, 34] [109, 107, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFFF3q (a : ℕ) : Path (ring4 1 3 (4*a+2) 2) (ring4 1 3 2 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+2) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFFF3p a 0
  rw [zero_add] at u
  exact u

set_option maxHeartbeats 2000000 in
theorem packetRFFFF (a0 a1 a2 a3 : ℕ) : Grouped false ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ (4*a3+5) ::ₘ 0) := by
  have q := ((((((((RFFFF0 (4*a0)).plus (RFFFF0q a0)).plus (RFFFF1 (4*a1))).plus (RFFFF1q a1)).plus (RFFFF2 (4*a2))).plus (RFFFF2q a2)).plus (RFFFF3 (4*a3))).plus (RFFFF3q a3))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨5+3*a0+3*a1+3*a2+3*a3,3+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(3+a0+a1+a2+a3) = 6+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem RHHHH0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+5) 2) [] [] ([n+7] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+7]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [227, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH0p (n : ℕ) : Path (ring4 1 4 (n+9) 2) (ring4 1 4 (n+5) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 9 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH0q (a : ℕ) : Path (ring4 1 4 (4*a+5) 2) (ring4 1 4 5 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+5) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RHHHH0p a 0
  rw [zero_add] at u
  exact u

theorem RHHHH1 (n : ℕ) : Path (ring4 1 4 5 2) (ring4 1 1 (n+6) 3) [] [] ([2, 2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2, n+7]) (J:=[5, 5]) (false,37) (false,37) n 2
    (ring4 1 4 5 2) [67, 2, 5184, 1, 5184, 227] (replacement [36, 34, 37, 36] [110, 111, 112, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH1p (n : ℕ) : Path (ring4 1 1 (n+10) 3) (ring4 1 1 (n+6) 3) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 1 10 3) [3, 5184, 1, 5184, 65] (replacement [36, 33, 2, 35] [109, 102, 105, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH1q (a : ℕ) : Path (ring4 1 1 (4*a+6) 3) (ring4 1 1 6 3) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 1 (n+6) 3)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RHHHH1p a 0
  rw [zero_add] at u
  exact u

theorem RHHHH2 (n : ℕ) : Path (ring4 1 1 6 3) (ring4 1 3 (n+5) 4) [] [] ([2, 2, n+7] : List ℕ) ([5, 5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, n+7]) (J:=[5, 5, 5]) (false,36) (false,36) n 2
    (ring4 1 1 6 3) [3, 5184, 1, 5184, 225, 5120] (replacement [2, 35, 36, 37] [105, 108, 111, 112])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH2p (n : ℕ) : Path (ring4 1 3 (n+9) 4) (ring4 1 3 (n+5) 4) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 9 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH2q (a : ℕ) : Path (ring4 1 3 (4*a+5) 4) (ring4 1 3 5 4) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+5) 4)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RHHHH2p a 0
  rw [zero_add] at u
  exact u

theorem RHHHH3 (n : ℕ) : Path (ring4 1 3 5 4) (ring4 1 1 (n+6) 2) [] [] ([2, 2, 2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2, 2, n+7]) (J:=[5, 5]) (false,38) (false,38) n 2
    (ring4 1 3 5 4) [67, 67, 3, 5120, 5184, 67, 227] (replacement [36, 35, 38, 36] [110, 114, 115, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH3p (n : ℕ) : Path (ring4 1 1 (n+10) 2) (ring4 1 1 (n+6) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 1 10 2) [3, 5120, 5184, 65, 67] (replacement [36, 33, 2, 34] [109, 100, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RHHHH3q (a : ℕ) : Path (ring4 1 1 (4*a+6) 2) (ring4 1 1 6 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 1 (n+6) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RHHHH3p a 0
  rw [zero_add] at u
  exact u

theorem RHHHH4 (n : ℕ) : Path (ring4 1 1 6 2) (ring4 1 3 2 2) [] [] ([2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring4 1 1 6 2) [3, 5120, 5185, 67] (replacement [35, 34, 2, 33] [106, 104, 99, 105])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetRHHHH (a0 a1 a2 a3 : ℕ) : Grouped false ((4*a0+7) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  have q := (((((((((RHHHH0 (4*a0)).plus (RHHHH0q a0)).plus (RHHHH1 (4*a1))).plus (RHHHH1q a1)).plus (RHHHH2 (4*a2))).plus (RHHHH2q a2)).plus (RHHHH3 (4*a3))).plus (RHHHH3q a3)).plus (RHHHH4 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨11+3*a0+3*a1+3*a2+3*a3,5+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(5+a0+a1+a2+a3) = 10+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

theorem RFFHH0 (n : ℕ) : Path (ring4 1 3 2 2) (ring4 1 4 (n+3) 2) [] [] ([n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[n+5]) (J:=[5]) (false,32) (false,32) n 0
    (ring4 1 3 2 2) [163, 5122] (replacement [2, 33, 32, 1] [99, 100, 97, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH0p (n : ℕ) : Path (ring4 1 4 (n+7) 2) (ring4 1 4 (n+3) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 7 2) [67, 2, 5184, 1, 5185] (replacement [36, 36, 2, 34] [109, 110, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH0q (a : ℕ) : Path (ring4 1 4 (4*a+3) 2) (ring4 1 4 3 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+3) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFHH0p a 0
  rw [zero_add] at u
  exact u

theorem RFFHH1 (n : ℕ) : Path (ring4 1 4 3 2) (ring4 1 4 (n+4) 1) [] [] ([2, n+5] : List ℕ) ([5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, n+5]) (J:=[5]) (false,34) (false,34) n 0
    (ring4 1 4 3 2) [67, 2, 5280] (replacement [2, 34, 34, 1] [102, 103, 104, 1])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH1p (n : ℕ) : Path (ring4 1 4 (n+8) 1) (ring4 1 4 (n+4) 1) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 4 8 1) [2, 5184, 65, 3, 5185] (replacement [36, 36, 2, 33] [109, 110, 99, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH1q (a : ℕ) : Path (ring4 1 4 (4*a+4) 1) (ring4 1 4 4 1) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 4 (n+4) 1)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFHH1p a 0
  rw [zero_add] at u
  exact u

theorem RFFHH2 (n : ℕ) : Path (ring4 1 4 4 1) (ring4 1 3 (n+5) 4) [] [] ([2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, n+7]) (J:=[5, 5]) (false,34) (false,34) n 2
    (ring4 1 4 4 1) [2, 5184, 225, 5120] (replacement [2, 33, 34, 35] [99, 102, 105, 106])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH2p (n : ℕ) : Path (ring4 1 3 (n+9) 4) (ring4 1 3 (n+5) 4) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 2
    (ring4 1 3 9 4) [67, 67, 3, 5120, 5184] (replacement [36, 35, 2, 36] [110, 106, 108, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH2q (a : ℕ) : Path (ring4 1 3 (4*a+5) 4) (ring4 1 3 5 4) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 3 (n+5) 4)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFHH2p a 0
  rw [zero_add] at u
  exact u

theorem RFFHH3 (n : ℕ) : Path (ring4 1 3 5 4) (ring4 1 1 (n+6) 2) [] [] ([2, 2, 2, 2, n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2, 2, n+7]) (J:=[5, 5]) (false,38) (false,38) n 2
    (ring4 1 3 5 4) [67, 67, 3, 5120, 5184, 67, 227] (replacement [36, 35, 38, 36] [110, 114, 115, 109])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH3p (n : ℕ) : Path (ring4 1 1 (n+10) 2) (ring4 1 1 (n+6) 2) [] [] stepX stepY ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2, 2]) (J:=[5, 5]) (false,2) (false,2) n 0
    (ring4 1 1 10 2) [3, 5120, 5184, 65, 67] (replacement [36, 33, 2, 34] [109, 100, 102, 108])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem RFFHH3q (a : ℕ) : Path (ring4 1 1 (4*a+6) 2) (ring4 1 1 6 2) [] [] (a • stepX) (a • stepY) ∅ := by
  have u := Path.series (m:=fun n => (ring4 1 1 (n+6) 2)) (k:=4) (a:=[]) (I:=stepX) (J:=stepY) RFFHH3p a 0
  rw [zero_add] at u
  exact u

theorem RFFHH4 (n : ℕ) : Path (ring4 1 1 6 2) (ring4 1 3 2 2) [] [] ([2, 2] : List ℕ) ([5, 5] : List ℕ) ∅ := by
  exact fork (a:=[]) (b:=[]) (I:=[2, 2]) (J:=[5, 5]) (false,20) (false,20) n 0
    (ring4 1 1 6 2) [3, 5120, 5185, 67] (replacement [35, 34, 2, 33] [106, 104, 99, 105])
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

set_option maxHeartbeats 2000000 in
theorem packetRFFHH (a0 a1 a2 a3 : ℕ) : Grouped false ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  have q := (((((((((RFFHH0 (4*a0)).plus (RFFHH0q a0)).plus (RFFHH1 (4*a1))).plus (RFFHH1q a1)).plus (RFFHH2 (4*a2))).plus (RFFHH2q a2)).plus (RFFHH3 (4*a3))).plus (RFFHH3q a3)).plus (RFFHH4 0))
  simp only [stepX_eq,stepY_eq] at q
  refine Or.inr ⟨8+3*a0+3*a1+3*a2+3*a3,4+a0+a1+a2+a3,by simp <;> omega,by simp <;> omega,?_⟩
  rw [show 2*(4+a0+a1+a2+a3) = 8+2*a0+2*a1+2*a2+2*a3 by omega]
  simp only [Multiset.replicate_add,port,mask,if_true,Bool.false_eq_true,if_false]
  convert q using 1 <;>
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,coe_push,
      coe_empty,consOne,add_zero,zero_add] <;> ac_rfl

abbrev Pop := Multiset ℕ
def breed (d : ℕ) (M : Pop) : Pop := M.map fun i => 4*i+d
def parts (E F H : Pop) := breed 4 E + breed 5 F + breed 7 H

theorem arrange {A : Pop} (h : ∀ x ∈ A, 4 ≤ x) :
    ∃ E F G H : Pop, A = parts E F H + breed 6 G := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [parts,breed]⟩
  | @cons x A ih =>
    have hx := h _ (Multiset.mem_cons_self x A)
    obtain ⟨E,F,G,H,rfl⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    let a := (x-4)/4
    have : x=4*a+4 ∨ x=4*a+5 ∨ x=4*a+6 ∨ x=4*a+7 := by unfold a; omega
    rcases this with r|r|r|r
    · exact ⟨a ::ₘ E,F,G,H,by simp [parts,breed,r]⟩
    · exact ⟨E,a ::ₘ F,G,H,by simp [parts,breed,r]⟩
    · exact ⟨E,F,a ::ₘ G,H,by simp [parts,breed,r]⟩
    exact ⟨E,F,G,a ::ₘ H,by simp [parts,breed,r]⟩

theorem stamp (d : ℕ) (M : Pop) : (breed d M).sum = 4*M.sum+d*M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [breed]
  | @cons a M ih =>
    simp only [breed,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at ih ⊢
    rw [ih]
    ring

theorem two {M : Pop} (h : 2 ≤ M.card) : ∃ a b K, M=a ::ₘ b ::ₘ K := by
  cases M using Multiset.induction_on with
  | empty => simp at h
  | @cons a M _ =>
    cases M using Multiset.induction_on with
    | empty => simp at h
    | @cons b K _ => exact ⟨a,b,K,rfl⟩

theorem four {M : Pop} (h : 4 ≤ M.card) : ∃ a b c d K, M=a ::ₘ b ::ₘ c ::ₘ d ::ₘ K := by
  obtain ⟨a,b,U,rfl⟩ := two (M:=M) (by omega)
  simp only [Multiset.card_cons] at h
  obtain ⟨c,d,K,rfl⟩ := two (M:=U) (by omega)
  exact ⟨a,b,c,d,K,rfl⟩

theorem one {M : Pop} (h : 0 < M.card) : ∃ a K, M=a ::ₘ K := by
  cases M using Multiset.induction_on with
  | empty => simp at h
  | @cons a K _ => exact ⟨a,K,rfl⟩

theorem packEE (b : Bool) (a0 a1 : ℕ) :
    Grouped b ((4*a0+4) ::ₘ (4*a1+4) ::ₘ 0) := by
  cases b
  · exact packetREE a0 a1
  exact packetCEE a0 a1

theorem packFFFF (b : Bool) (a0 a1 a2 a3 : ℕ) :
    Grouped b ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ (4*a3+5) ::ₘ 0) := by
  cases b
  · exact packetRFFFF a0 a1 a2 a3
  exact packetCFFFF a0 a1 a2 a3

theorem packHHHH (b : Bool) (a0 a1 a2 a3 : ℕ) :
    Grouped b ((4*a0+7) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  cases b
  · exact packetRHHHH a0 a1 a2 a3
  exact packetCHHHH a0 a1 a2 a3

theorem packEFF (b : Bool) (a0 a1 a2 : ℕ) :
    Grouped b ((4*a0+4) ::ₘ (4*a1+5) ::ₘ (4*a2+5) ::ₘ 0) := by
  cases b
  · exact packetREFF a0 a1 a2
  exact packetCEFF a0 a1 a2

theorem packEHH (b : Bool) (a0 a1 a2 : ℕ) :
    Grouped b ((4*a0+4) ::ₘ (4*a1+7) ::ₘ (4*a2+7) ::ₘ 0) := by
  cases b
  · exact packetREHH a0 a1 a2
  exact packetCEHH a0 a1 a2

theorem packFFHH (b : Bool) (a0 a1 a2 a3 : ℕ) :
    Grouped b ((4*a0+5) ::ₘ (4*a1+5) ::ₘ (4*a2+7) ::ₘ (4*a3+7) ::ₘ 0) := by
  cases b
  · exact packetRFFHH a0 a1 a2 a3
  exact packetCFFHH a0 a1 a2 a3

set_option maxHeartbeats 2000000 in
theorem evenPack (b : Bool) (n : ℕ) (E F H : Pop) (size : E.card+F.card+H.card=n)
    (hf : 2 ∣ F.card) (hh : 2 ∣ H.card)
    (he : 4 ∣ 2*E.card+3*F.card+5*H.card) : Grouped b (parts E F H) := by
  induction n using Nat.strong_induction_on generalizing E F H with
  | h n ih =>
    have cases :
      (2 ≤ E.card) ∨
      (4 ≤ F.card) ∨
      (4 ≤ H.card) ∨
      (1 ≤ E.card ∧ 2 ≤ F.card) ∨
      (1 ≤ E.card ∧ 2 ≤ H.card) ∨
      (2 ≤ F.card ∧ 2 ≤ H.card) ∨
      (E.card=0 ∧ F.card=0 ∧ H.card=0) := by omega
    rcases cases with h|h|h|h|h|h|⟨e,f,g⟩
    · obtain ⟨a0,a1,E,rfl⟩ := two h
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packEE b a0 a1).add u
    · obtain ⟨a0,a1,a2,a3,F,rfl⟩ := four h
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packFFFF b a0 a1 a2 a3).add u
    · obtain ⟨a0,a1,a2,a3,H,rfl⟩ := four h
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packHHHH b a0 a1 a2 a3).add u
    · obtain ⟨a0,E,rfl⟩ := one h.1
      obtain ⟨a1,a2,F,rfl⟩ := two h.2
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packEFF b a0 a1 a2).add u
    · obtain ⟨a0,E,rfl⟩ := one h.1
      obtain ⟨a1,a2,H,rfl⟩ := two h.2
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packEHH b a0 a1 a2).add u
    · obtain ⟨a0,a1,F,rfl⟩ := two h.1
      obtain ⟨a2,a3,H,rfl⟩ := two h.2
      simp only [Multiset.card_cons] at size hf hh he
      have u := ih (E.card+F.card+H.card) (by omega) E F H rfl (by omega) (by omega) (by omega)
      simpa only [parts,breed,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,zero_add,Multiset.cons_swap] using
        (packFFHH b a0 a1 a2 a3).add u
    exact Or.inl (by simp [parts,breed,Multiset.card_eq_zero.mp e,
      Multiset.card_eq_zero.mp f,Multiset.card_eq_zero.mp g])

theorem sixPack (G : Pop) : Grouped true (breed 6 G) := by
  induction G using Multiset.induction_on with
  | empty => exact Or.inl (by simp [breed])
  | @cons a G ih =>
    simpa only [breed,Multiset.map_cons,Multiset.cons_add,zero_add] using (packetCG a).add ih



def QuadStart (l : List Slot) :=
  Path l l [] [] ([4] : List ℕ) ([4] : List ℕ) {q | q ∈ ([(4,4)] : List (ℕ × ℕ))}

theorem quadStart (b : Bool) : QuadStart (port b) := by
  cases b
  · exact frozen_sound (l:=ring4 1 3 2 2) (m:=ring4 1 3 2 2) (p₀:=[]) (p₁:=[])
      (I:=[4]) (J:=[4]) (Q:=[(4,4)]) (replacement [2,33,32,1] [99,100,97,1])
      [131,4098] (by decide)
  exact frozen_sound (l:=ring2 2 2) (m:=ring2 2 2) (p₀:=[]) (p₁:=[])
    (I:=[4]) (J:=[4]) (Q:=[(4,4)]) (replacement [32,32] [99,97])
    [4224,2] (by decide)


def Returns (A : Pop) := ∃ l m, Packet l m all8 A ∧ Span.Closing l m ∧
    (∀ x ∈ m, Inside all8 x) ∧ QuadStart l

theorem regular {A : Pop} (n : A ≠ 0) (r : Grouped true A) : Returns A := by
  exact ⟨_,_,r.resolve_left n,close2 2 2,by decide,quadStart true⟩

theorem opposite (a b : ℕ) :
    Packet (port false) (ring4 1 2 2 3) all8 ((4*a+5) ::ₘ (4*b+7) ::ₘ 0) := by
  by_cases h : a ≤ b
  · have p := oddPacket (b-a) (2*a)
    rw [show 2*(2*a)+4*(b-a)+7 = 4*b+7 by omega,show 2*(2*a)+5=4*a+5 by omega,
      Multiset.cons_swap] at p
    exact p
  have p := oddPacket (a-b-1) (2*b+1)
  rw [show 2*(2*b+1)+4*(a-b-1)+7=4*a+5 by omega,show 2*(2*b+1)+5=4*b+7 by omega] at p
  exact p

theorem oddEnd {A B : Pop} (h : Grouped false A)
    (u : Packet (port false) (ring4 1 2 2 3) all8 B) : Returns (A+B) := by
  refine ⟨_,_,?_,close4 1 3 2 2,by decide,quadStart false⟩
  rcases h with rfl|h
  · rwa [zero_add]
  exact h.add u

set_option maxHeartbeats 2000000 in
theorem classify {A : Pop} {p : ℕ} (h : ∀ x ∈ A, 4≤x) (n : A≠0)
    (r : A.sum=2*A.card+4*p) : Returns A := by
  obtain ⟨E,F,G,H,rfl⟩ := arrange h
  simp only [parts,Multiset.sum_add,Multiset.card_add,stamp] at r
  simp only [breed,Multiset.card_map] at r
  by_cases w : 2 ∣ F.card
  · exact regular n ((evenPack true _ E F H rfl w (by omega) (by omega)).add (sixPack G))
  obtain ⟨a,F,rfl⟩ := one (M:=F) (by omega)
  obtain ⟨b,H,rfl⟩ := one (M:=H) (by omega)
  simp only [Multiset.card_cons,Multiset.sum_cons] at r w
  have ev (i) := evenPack i _ E F H rfl (by omega) (by omega) (by omega)
  by_cases hg : G.card = 0
  · have e := Multiset.card_eq_zero.mp hg
    subst G
    have s := oddEnd (ev false) (opposite a b)
    convert s using 1
    simp only [parts,breed,Multiset.map_cons,Multiset.map_zero,add_zero]
    simp only [consOne,add_zero]
    ac_rfl
  obtain ⟨g,G,rfl⟩ := one (M:=G) (by omega)
  apply regular n
  have s := ((ev true).add (packetCFGH a g b)).add (sixPack G)
  convert s using 1
  simp only [parts,breed,Multiset.map_cons]
  simp only [consOne,add_zero]
  ac_rfl

theorem finishPent {x : ℕ} {I J A : Pop} {p c : ℕ}
    (r : Returns A) (h : A.sum=2*A.card+4*p) (d : A.card+c=3*p)
    (X : x ::ₘ I = A + Multiset.replicate c 2)
    (Y : 5 ::ₘ J = Multiset.replicate (2*p) 5) (hx : 0 < x) : P x 5 I J := by
  obtain ⟨l,m,⟨u,v,b,e,t⟩,cl,ok,_⟩ := r
  have pv : p=v := by omega
  have cu : c=u := by omega
  subst v u
  rw [← X,← Y] at t
  apply (t.harden ok).uniform cl hx
  intro j hj
  have w : j ∈ 5 ::ₘ J := Multiset.mem_cons_of_mem hj
  rw [Y] at w
  exact (Multiset.mem_replicate.mp w).2

theorem peelLow {I : Pop} (k : ℕ) (h : ∀ i ∈ I, k ≤ i) :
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

theorem noThree {x : ℕ} {I J : Pop} (hx : 2 ≤ x) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, b=5)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : 5+J.sum=x+I.sum)
    (nd : 3 ∉ x ::ₘ I) : P x 5 I J := by
  have up : ∀ a ∈ x ::ₘ I, 2 ≤ a := fun a h =>
    (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hx) (hi a)
  obtain ⟨A,eq,lo⟩ := peelLow 2 up
  rw [add_comm] at eq
  have le : ∀ a ∈ A, 4 ≤ a := by
    intro a ha
    have h := lo _ ha
    have h' : a ≠ 3 := by
      intro e
      subst a
      apply nd
      rw [eq]
      exact Multiset.mem_add.mpr (Or.inl ha)
    omega
  have z := congrArg Multiset.card eq
  have s := congrArg Multiset.sum eq
  have v : J.sum=J.card*5 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hj]
    simp
  simp only [Multiset.sum_cons,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at s
  simp only [Multiset.card_cons,Multiset.card_add,Multiset.card_replicate] at z
  let p := (J.card+1)/2
  have y : J.card+1=2*p := by unfold p; omega
  have n : A≠0 := by intro e; simp [e] at s z; omega
  have g : A.sum=2*A.card+4*p := by omega
  apply finishPent (c:=(x ::ₘ I).count 2) (classify le n g) g (by omega) eq _ (by omega)
  rw [← y,Multiset.replicate_succ]
  exact congrArg (fun K => 5 ::ₘ K) (Multiset.eq_replicate_of_mem hj)

theorem oneQuad {I J : Pop} (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, b=5)
    (sx : 4+I.sum=2*(I.card+J.card+2)) (sy : 4+J.sum=4+I.sum)
    (nd : 3 ∉ I) (nz : J≠0) : P 4 4 I J := by
  obtain ⟨A,eq,lo⟩ := peelLow 2 hi
  rw [add_comm] at eq
  have le : ∀ a ∈ A, 4 ≤ a := by
    intro a ha
    have h := lo _ ha
    have h' : a ≠ 3 := by
      intro e
      subst a
      apply nd
      rw [eq]
      exact Multiset.mem_add.mpr (Or.inl ha)
    omega
  have z := congrArg Multiset.card eq
  have s := congrArg Multiset.sum eq
  have v : J.sum=J.card*5 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem hj]
    simp
  simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at s
  simp only [Multiset.card_add,Multiset.card_replicate] at z
  have nJ : J.card≠0 := mt Multiset.card_eq_zero.mp nz
  let p := J.card/2
  have y : J.card=2*p := by unfold p; omega
  have n : A≠0 := by intro e; simp [e] at s z; omega
  have g : A.sum=2*A.card+4*p := by omega
  obtain ⟨l,m,⟨u,w,b,e,t⟩,cl,ok,start⟩ := classify le n g
  have pw : p=w := by omega
  have cu : I.count 2=u := by omega
  subst w u
  have ej := Multiset.eq_replicate_of_mem hj
  rw [y] at ej
  rw [← eq,← ej] at t
  unfold QuadStart at start
  have R := (start.append t).harden ok
  simp only [coe_push,coe_empty,Multiset.cons_add,zero_add] at R
  exact R.marked cl (Or.inl (by simp))

theorem equalCost {α : Type} (a b : α → ℕ) (L : List α)
    (h : ∀ r ∈ L, a r ≤ b r) (eq : (L.map a).sum = (L.map b).sum) :
    ∀ r ∈ L, a r = b r := by
  induction L with
  | nil => simp
  | cons r l ih =>
    have v := h r (List.mem_cons_self)
    have u : ∀ s ∈ l, a s ≤ b s := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have z : (l.map a).sum ≤ (l.map b).sum := by
      clear eq h ih
      induction l with
      | nil => simp
      | cons t l ih =>
        have ht := u _ List.mem_cons_self
        specialize ih (fun s hs => u _ (List.mem_cons_of_mem _ hs))
        simp only [List.map_cons,List.sum_cons]
        omega
    simp only [List.map_cons,List.sum_cons] at eq
    intro s hs
    rcases List.mem_cons.mp hs with rfl|m
    · omega
    exact ih u (by omega) s m

set_option maxHeartbeats 1400000 in
theorem nearby {I J : Pop} (p : P 4 4 I (5 ::ₘ J)) (hj : ∀ a ∈ J, a=5) :
    P 4 5 I (4 ::ₘ J) := by
  obtain ⟨V,F,v,f,m,n,L,C,i,j,e,g,ei,ej,t,w,o⟩ := p
  let a := fun r : Rect V F => wt r.1 i
  let b := fun r : Rect V F => wt r.2 j
  let d := fun u => (L.map fun r => wt r.2 u).sum
  have dg : univ.val.map d=4 ::ₘ 5 ::ₘ J := g
  have far (k) (h : k≠j) : d k=5 := by
    obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem (show j ∈ univ.val by simp)
    rw [hK,Multiset.map_cons,show d j=4 from ej] at dg
    have q : K.map d = 5 ::ₘ J := by simpa using dg
    have hk : k ∈ K := by
      have u : k ∈ univ.val := by simp
      rw [hK] at u
      exact (Multiset.mem_cons.mp u).resolve_left h
    have r : d k ∈ K.map d := Multiset.mem_map.mpr ⟨k,hk,rfl⟩
    rw [q] at r
    exact (Multiset.mem_cons.mp r).elim id (hj _)
  by_cases hit : ∃ k, C i k ∧ k≠j
  · obtain ⟨k,h,h'⟩ := hit
    rw [Multiset.cons_swap 4 5] at g
    exact ⟨V,F,v,f,m,n,L,C,i,k,e,g,ei,far k h',h,w,o⟩
  have alone (r : Rect V F) (hr : r∈L) (s u : Bool) (h : r.1 s=i) : r.2 u=j := by
    by_contra ne
    exact hit ⟨r.2 u,h ▸ w.2.1 r hr s u,ne⟩
  have bound : ∀ r ∈ L, a r ≤ b r := by
    intro r hr
    have t := alone r hr
    have p := t false false
    have q := t true true
    unfold a b wt
    apply Nat.add_le_add
    · by_cases u : r.1 false=i
      · simp [u,p u]
      simp [u]
    by_cases u : r.1 true=i
    · simp [u,q u]
    simp [u]
  have cost := equalCost a b L bound (ei.trans ej.symm)
  have same : ∀ r ∈ L, ∀ u, r.2 u=j ↔ r.2 false=j := by
    intro r hr u
    have h := cost r hr
    have l := alone r hr
    have h₁ := l false false
    have h₂ := l true false
    have h₃ := l false true
    have h₄ := l true true
    cases u
    · rfl
    unfold a b wt at h
    split_ifs at h <;> simp_all only [not_false_eq_true,not_true_eq_false,iff_self] <;> omega
  have ht : 5 ∈ univ.val.map d := by rw [dg]; simp
  obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp ht
  have ne : k≠j := by intro z; subst k; exact absurd (hk.symm.trans ej) (by decide)
  have ex : ∃ r ∈ L, ∃ s, r.2 s = k := by
    by_contra hn
    have he : d k=0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      simp [wt,show r.2 false≠k from fun h => hn ⟨r,hr,false,h⟩,
        show r.2 true≠k from fun h => hn ⟨r,hr,true,h⟩]
    omega
  obtain ⟨r,hr,s,h⟩ := ex
  have hk' : C (r.1 false) k := h ▸ w.2.1 r hr false s
  have bad := w.2.2.2.2 (fun _ y => decide (y=j))
    (fun r hr _ u => by simp [same r hr u]) _ _ _ _ t hk'
  simp [ne] at bad

open Band

def leftBag (c e : ℕ) (Z : Pop) := Multiset.replicate c 2 + (Multiset.replicate e 4 + Z)
def rightBag (q p : ℕ) := Multiset.replicate q 4 + Multiset.replicate (2*p) 5

def Can (x y : ℕ) (A B : Pop) := ∃ Q, Chunk A B Q ∧ (x,y) ∈ Q

theorem Can.more {x y : ℕ} {A B : Pop} (h : Can x y A B) (k : ℕ) :
    Can x y (A+Multiset.replicate k 4) (B+Multiset.replicate k 4) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨Q,u,v⟩ := ih
    have w : Chunk ([4] : List ℕ) ([4] : List ℕ) {q | q ∈ ([] : List (ℕ × ℕ))} :=
      check_sound (I:=[4]) (J:=[4]) (Q:=[]) [4224,2] (by decide)
    rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.add_cons,
      ← Multiset.singleton_add,← Multiset.singleton_add]
    exact ⟨_,w.append u,Or.inr v⟩

theorem Can.close {x y c e q p : ℕ} {I J Z : Pop}
    (h : Can x y (leftBag c e Z) (rightBag q p)) (k : ℕ)
    (a : x ::ₘ I = leftBag c (e+k) Z) (b : y ::ₘ J = rightBag (q+k) p) :
    P x y I J := by
  obtain ⟨Q,u,v⟩ := h.more k
  have l : leftBag c e Z + Multiset.replicate k 4 = x ::ₘ I := by
    rw [a]; unfold leftBag; rw [Multiset.replicate_add]; ac_rfl
  have r : rightBag q p + Multiset.replicate k 4 = y ::ₘ J := by
    rw [b]; unfold rightBag; rw [Multiset.replicate_add]; ac_rfl
  rw [l,r] at u
  exact u.close v

set_option maxHeartbeats 2500000 in
theorem seed0_0 {x y : ℕ} (h : (x,y) ∈ ([(2, 4), (2, 5), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 2 1 (↑([6] : List ℕ))) (rightBag 1 1) := by
  rw [show leftBag 2 1 (↑([6] : List ℕ)) = (↑([4, 2, 6, 2] : List ℕ) : Pop) by decide,
    show rightBag 1 1 = (↑([5, 5, 4] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 2, 6, 2]) (J:=[5, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 5), (6, 4), (6, 5)]) [5248, 2, 5184, 195, 1, 4160, 1] (by decide),h⟩

set_option maxHeartbeats 2500000 in
theorem seed0_1 {x y : ℕ} (h : (x,y) ∈ ([(2, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 2 1 (↑([6] : List ℕ))) (rightBag 1 1) := by
  rw [show leftBag 2 1 (↑([6] : List ℕ)) = (↑([4, 6, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 1 1 = (↑([4, 5, 5] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 6, 2, 2]) (J:=[4, 5, 5]) (Q:=[(2, 5), (4, 4), (4, 5), (6, 4), (6, 5)]) [4224, 2, 5312, 2, 5184, 65, 3] (by decide),h⟩

theorem small0 {x y : ℕ} (hx : x=2 ∨ x=4 ∨ x=6) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 2 1 (↑([6] : List ℕ))) (rightBag 1 1) := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact seed0_0 (by decide) | exact seed0_1 (by decide)

set_option maxHeartbeats 2500000 in
theorem seed1_1 {x y : ℕ} (h : (x,y) ∈ ([(2, 4), (2, 5), (4, 4), (4, 5), (8, 4), (8, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 3 1 (↑([8] : List ℕ))) (rightBag 2 1) := by
  rw [show leftBag 3 1 (↑([8] : List ℕ)) = (↑([4, 8, 2, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 2 1 = (↑([4, 5, 5, 4] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 8, 2, 2, 2]) (J:=[4, 5, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (8, 4), (8, 5)]) [4224, 2, 5376, 2, 5184, 65, 3, 4160, 1] (by decide),h⟩

theorem small1 {x y : ℕ} (hx : x=4) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 3 1 (↑([8] : List ℕ))) (rightBag 2 1) := by
  subst x
  rcases hy with rfl|rfl <;> exact seed1_1 (by decide)

set_option maxHeartbeats 2500000 in
theorem seed2_1 {x y : ℕ} (h : (x,y) ∈ ([(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5), (7, 4), (7, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 3 1 (↑([5, 7] : List ℕ))) (rightBag 3 1) := by
  rw [show leftBag 3 1 (↑([5, 7] : List ℕ)) = (↑([4, 5, 2, 7, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 3 1 = (↑([4, 5, 4, 5, 4] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 5, 2, 7, 2, 2]) (J:=[4, 5, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5), (7, 4), (7, 5)]) [4224, 2, 5280, 2, 4160, 225, 5120, 65, 3, 4160, 1] (by decide),h⟩

theorem small2 {x y : ℕ} (hx : x=4) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 3 1 (↑([5, 7] : List ℕ))) (rightBag 3 1) := by
  subst x
  rcases hy with rfl|rfl <;> exact seed2_1 (by decide)

set_option maxHeartbeats 2500000 in
theorem seed3_1 {x y : ℕ} (h : (x,y) ∈ ([(2, 4), (2, 5), (4, 4), (4, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 3 1 (↑([6, 6] : List ℕ))) (rightBag 3 1) := by
  rw [show leftBag 3 1 (↑([6, 6] : List ℕ)) = (↑([4, 6, 2, 6, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 3 1 = (↑([4, 5, 4, 5, 4] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 6, 2, 6, 2, 2]) (J:=[4, 5, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (6, 4), (6, 5)]) [4224, 2, 5312, 2, 4160, 193, 5120, 4162, 1, 65, 3] (by decide),h⟩

theorem small3 {x y : ℕ} (hx : x=4) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 3 1 (↑([6, 6] : List ℕ))) (rightBag 3 1) := by
  subst x
  rcases hy with rfl|rfl <;> exact seed3_1 (by decide)

set_option maxHeartbeats 2500000 in
theorem seed4_1 {x y : ℕ} (h : (x,y) ∈ ([(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 3 1 (↑([5, 5, 6] : List ℕ))) (rightBag 4 1) := by
  rw [show leftBag 3 1 (↑([5, 5, 6] : List ℕ)) = (↑([4, 5, 2, 5, 6, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 4 1 = (↑([4, 5, 4, 4, 5, 4] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 5, 2, 5, 6, 2, 2]) (J:=[4, 5, 4, 4, 5, 4]) (Q:=[(2, 4), (2, 5), (4, 4), (4, 5), (5, 4), (5, 5), (6, 4), (6, 5)]) [4224, 2, 5280, 2, 4160, 161, 4096, 193, 5120, 4162, 1, 65, 3] (by decide),h⟩

theorem small4 {x y : ℕ} (hx : x=4) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 3 1 (↑([5, 5, 6] : List ℕ))) (rightBag 4 1) := by
  subst x
  rcases hy with rfl|rfl <;> exact seed4_1 (by decide)

set_option maxHeartbeats 2500000 in
theorem seed5_0 {x y : ℕ} (h : (x,y) ∈ ([(2, 5), (4, 4), (4, 5), (6, 5)] : List (ℕ × ℕ))) :
    Can x y (leftBag 3 4 (↑([6] : List ℕ))) (rightBag 2 2) := by
  rw [show leftBag 3 4 (↑([6] : List ℕ)) = (↑([4, 4, 4, 2, 4, 6, 2, 2] : List ℕ) : Pop) by decide,
    show rightBag 2 2 = (↑([4, 4, 5, 5, 5, 5] : List ℕ) : Pop) by decide]
  exact ⟨_,check_sound (I:=[4, 4, 4, 2, 4, 6, 2, 2]) (J:=[4, 4, 5, 5, 5, 5]) (Q:=[(2, 5), (4, 4), (4, 5), (6, 5)]) [4224, 2, 4224, 2, 5248, 2, 5184, 131, 1, 5312, 2, 5184, 65, 3] (by decide),h⟩

theorem small5 {x y : ℕ} (hx : x=4) (hy : y=4 ∨ y=5) :
    Can x y (leftBag 3 4 (↑([6] : List ℕ))) (rightBag 2 2) := by
  subst x
  rcases hy with rfl|rfl <;> exact seed5_0 (by decide)

theorem excess {Z : Pop} (lo : ∀ z ∈ Z, 5 ≤ z) (hi : ∃ z ∈ Z, 6 ≤ z)
    (w : Z.sum ≤ 4*Z.card+4) :
    Z = (↑([6] : List ℕ)) ∨ Z = (↑([7] : List ℕ)) ∨ Z = (↑([8] : List ℕ)) ∨
    Z = (↑([5,6] : List ℕ)) ∨ Z = (↑([5,7] : List ℕ)) ∨
    Z = (↑([6,6] : List ℕ)) ∨ Z = (↑([5,5,6] : List ℕ)) := by
  obtain ⟨z,hz,g⟩ := hi
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  have lower (a) (h : a ∈ K) := lo a (Multiset.mem_cons_of_mem h)
  have sh (M : Pop) (h : ∀ i ∈ M, 5 ≤ i) : 5*M.card ≤ M.sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons i R ih =>
      have u := h _ (Multiset.mem_cons_self _ _)
      specialize ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have le := sh _ lower
  simp only [Multiset.card_cons,Multiset.sum_cons] at w
  cases K using Multiset.induction_on with
  | empty =>
    simp at w
    rcases show z=6 ∨ z=7 ∨ z=8 by omega with rfl|rfl|rfl <;> decide
  | @cons u R _ =>
    have lu := lower _ (Multiset.mem_cons_self _ _)
    have lr := sh R (fun a h => lower _ (Multiset.mem_cons_of_mem h))
    simp only [Multiset.card_cons,Multiset.sum_cons] at w le
    cases R using Multiset.induction_on with
    | empty =>
      simp at w
      rcases show (z=6 ∧ u=5) ∨ (z=7 ∧ u=5) ∨ (z=6 ∧ u=6) by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    | @cons a S _ =>
      have la := lower _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Multiset.card_cons,Multiset.sum_cons] at lr w
      have s : S=0 := Multiset.card_eq_zero.mp (by omega)
      subst S
      simp at w
      obtain ⟨rfl,rfl,rfl⟩ : z=6 ∧ u=5 ∧ a=5 := by omega
      decide

set_option maxHeartbeats 2200000 in
theorem residual {x y c e q p : ℕ} {I J Z : Pop}
    (X : x ::ₘ I = leftBag c e Z) (Y : y ::ₘ J = rightBag q p)
    (lo : ∀ z ∈ Z, 5 ≤ z) (hi : ∃ z ∈ Z, 6 ≤ z)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (mark : y=4 ∨ y=5) (m : c ≤ 2 ∨ (c=3 ∧ x=4 ∧ 2 ≤ q))
    (hq : 1≤q) (hp : 1≤p) : P x y I J := by
  have x1 := congrArg Multiset.card X
  have y1 := congrArg Multiset.card Y
  have x2 := congrArg Multiset.sum X
  have y2 := congrArg Multiset.sum Y
  simp [leftBag,rightBag] at x1 y1 x2 y2
  have hw : Z.sum+2*p = 4*Z.card+2*c := by omega
  have he : c+e+Z.card=q+3*p := by omega
  have hm : x ∈ leftBag c e Z := X ▸ Multiset.mem_cons_self _ _
  rcases excess lo hi (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [leftBag,Multiset.mem_replicate] at hw he hm
  · by_cases h : c ≤ 2
    · have mx : x=2 ∨ x=4 ∨ x=6 := by omega
      apply (small0 mx mark).close (q-1)
      · rwa [show 1+(q-1)=e by omega,← show c=2 by omega]
      rwa [show 1+(q-1)=q by omega,← show p=1 by omega]
    have mx : x=4 := by omega
    apply (small5 mx mark).close (q-2)
    · rwa [show 4+(q-2)=e by omega,← show c=3 by omega]
    rwa [show 2+(q-2)=q by omega,← show p=2 by omega]
  · omega
  · apply (small1 (show x=4 by omega) mark).close (q-2)
    · rwa [show 1+(q-2)=e by omega,← show c=3 by omega]
    rwa [show 2+(q-2)=q by omega,← show p=1 by omega]
  · omega
  · apply (small2 (show x=4 by omega) mark).close (q-3)
    · rwa [show 1+(q-3)=e by omega,← show c=3 by omega]
    rwa [show 3+(q-3)=q by omega,← show p=1 by omega]
  · apply (small3 (show x=4 by omega) mark).close (q-3)
    · rwa [show 1+(q-3)=e by omega,← show c=3 by omega]
    rwa [show 3+(q-3)=q by omega,← show p=1 by omega]
  apply (small4 (show x=4 by omega) mark).close (q-4)
  · rwa [show 1+(q-4)=e by omega,← show c=3 by omega]
  rwa [show 4+(q-4)=q by omega,← show p=1 by omega]

end Tape
end Flux
open Flux Flux.Tape Finset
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
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycletwo4 : T 2 4 2 4 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1201, 1010, 3210, 3010] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycletwo5 : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1201, 1010, 3210, 3010] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclefive4 : T 4 1 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1301, 1001, 3321, 210, 2301] [32, 31, 30, 21, 20, 11, 10, 1, 0]
    [32, 31, 30, 21, 20, 11, 10, 1, 0] [32, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclefive5 : T 4 1 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1301, 1001, 3321, 210, 2301] [32, 31, 30, 21, 20, 11, 10, 1, 0]
    [32, 31, 30, 21, 20, 11, 10, 1, 0] [32, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclehigh4 : T 2 4 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1201, 1010, 3210, 3010] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclehigh5 : T 2 4 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1201, 1010, 3210, 3010] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclequad4 : T 4 3 4 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [430, 5031, 2121, 4530, 212, 1521, 3002, 3520] [53, 52, 51, 50, 43, 40, 32, 30, 22, 12, 11, 21, 3, 1, 2, 0]
    [53, 51, 52, 50, 43, 40, 32, 30, 22, 21, 12, 11, 3, 1, 2, 0] [53, 43, 3, 52, 32, 12, 22, 2, 51, 11, 21, 1, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cyclequad5 : T 4 3 4 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [430, 5031, 2121, 4530, 212, 1521, 3002, 3520] [53, 52, 51, 50, 43, 40, 32, 30, 22, 12, 11, 21, 3, 1, 2, 0]
    [53, 51, 52, 50, 43, 40, 32, 30, 22, 21, 12, 11, 3, 1, 2, 0] [53, 43, 3, 52, 32, 12, 22, 2, 51, 11, 21, 1, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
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

variable {M : ℕ}

theorem placetwo4 (hm : 6 ≤ M) (d : Ready 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J)) :
    P 2 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cycletwo4 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 (5 ::ₘ J) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨5,by simp,by decide⟩)

theorem placetwo5 (hm : 6 ≤ M) (d : Ready 2 5 (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ J)) :
    P 2 5 (2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cycletwo5 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 (5 ::ₘ J) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨5,by simp,by decide⟩)

theorem placefive4 (hm : 6 ≤ M) (d : Ready 5 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J)) :
    P 5 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=1) (r:=4)
    (More.cyclefive4 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide 5 (M ::ₘ I) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨M,by simp,by omega⟩)
  · exact provide 5 J (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem placefive5 (hm : 6 ≤ M) (d : Ready 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ J)) :
    P 5 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=1) (r:=4)
    (More.cyclefive5 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide 5 (M ::ₘ I) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨M,by simp,by omega⟩)
  · exact provide 5 J (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem placehigh4 (hm : 6 ≤ x) (d : Ready x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ 5 ::ₘ J)) :
    P x 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cyclehigh4 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 (5 ::ₘ J) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨5,by simp,by decide⟩)

theorem placehigh5 (hm : 6 ≤ x) (d : Ready x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ 5 ::ₘ J)) :
    P x 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ I) (4 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
    (More.cyclehigh5 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 (5 ::ₘ J) (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (fun _ => ⟨5,by simp,by decide⟩)

theorem placequad4 (hm : 6 ≤ M) (d : Ready 4 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ 5 ::ₘ J)) :
    P 4 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 5 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cyclequad4 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 J (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem placequad5 (hm : 6 ≤ M) (d : Ready 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 4 ::ₘ 5 ::ₘ J)) :
    P 4 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ M ::ₘ I) (4 ::ₘ 4 ::ₘ 5 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
    (More.cyclequad5 @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M I (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 5 J (by omega) (by simp)
      (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem takeN {a : ℕ} {K : Pop} (j : ℕ) (h : j ≤ K.count a) :
    ∃ L : Pop, K = Multiset.replicate j a + L := by
  induction j generalizing K with
  | zero => exact ⟨K,by simp⟩
  | succ j ih =>
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < K.count a by omega))
    rw [Multiset.count_cons_self] at h
    obtain ⟨L,e⟩ := ih (K:=K) (by omega)
    exact ⟨L,by rw [Multiset.replicate_succ,Multiset.cons_add,← e]⟩

theorem manyFaces (mark : y=4 ∨ y=5) (q : 1 ≤ (y ::ₘ J).count 4)
    (f : 2 ≤ (y ::ₘ J).count 5) :
    (∃ K, y=4 ∧ J=5 ::ₘ 5 ::ₘ K) ∨ (∃ K, y=5 ∧ J=4 ::ₘ 5 ::ₘ K) := by
  rcases mark with rfl|rfl
  · simp at f
    obtain ⟨K,h⟩ := takeN 2 f
    exact Or.inl ⟨K,rfl,by simpa [Multiset.replicate_succ] using h⟩
  simp only [Multiset.count_cons] at q f
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < J.count 4 by simp at q; omega))
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < K.count 5 by simp at f; omega))
  exact Or.inr ⟨L,rfl,rfl⟩

theorem carry {s c : ℕ} {K : Pop} (h : ∃ z ∈ s ::ₘ (Multiset.replicate c 2 + K), 6 ≤ z)
    (lt : s < 6) : ∃ m L, K=m ::ₘ L ∧ 6 ≤ m := by
  obtain ⟨v,hv,u⟩ := h
  simp only [Multiset.mem_cons,Multiset.mem_add,Multiset.mem_replicate] at hv
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem
    ((hv.resolve_left (by omega)).resolve_left (by omega))
  exact ⟨v,L,rfl,u⟩

set_option maxHeartbeats 1400000 in
theorem plenty (d : Ready x y I J) (mark : y=4 ∨ y=5) (hx : 2 ≤ x) (nd : x≠3)
    (mx : ∃ z ∈ x ::ₘ I, 6 ≤ z) (q : 1 ≤ (y ::ₘ J).count 4)
    (f : 2 ≤ (y ::ₘ J).count 5) (t : 3 ≤ (x ::ₘ I).count 2)
    (hx4 : x=4 → 4 ≤ (x ::ₘ I).count 2 ∧ 2 ≤ (y ::ₘ J).count 4) : P x y I J := by
  have u := manyFaces mark q f
  rcases show x=2 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|big
  · rw [Multiset.count_cons_self] at t
    obtain ⟨K,rfl⟩ := takeN (a:=2) (K:=I) 2 (by omega)
    obtain ⟨m,L,rfl,hm⟩ := carry mx (by decide)
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add] at d ⊢
    rcases u with ⟨J,rfl,rfl⟩|⟨J,rfl,rfl⟩
    · exact placetwo4 hm d
    exact placetwo5 hm d
  · obtain ⟨t',q'⟩ := hx4 rfl
    simp at t'
    obtain ⟨K,rfl⟩ := takeN 4 t'
    obtain ⟨m,L,rfl,hm⟩ := carry mx (by decide)
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add] at d ⊢
    rcases u with ⟨J,rfl,rfl⟩|⟨J,rfl,rfl⟩
    · obtain ⟨L',rfl⟩ := Multiset.exists_cons_of_mem
        (Multiset.count_pos.mp (show 0 < J.count 4 by simp at q'; omega))
      rw [show 5 ::ₘ 5 ::ₘ 4 ::ₘ L'=4 ::ₘ 5 ::ₘ 5 ::ₘ L' by simp [Multiset.cons_swap]] at d ⊢
      exact placequad4 hm d
    obtain ⟨L',rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < J.count 4 by simp at q'; omega))
    rw [show 4 ::ₘ 5 ::ₘ 4 ::ₘ L'=4 ::ₘ 4 ::ₘ 5 ::ₘ L' by simp [Multiset.cons_swap]] at d ⊢
    exact placequad5 hm d
  · simp at t
    obtain ⟨K,rfl⟩ := takeN 3 t
    obtain ⟨m,L,rfl,hm⟩ := carry mx (by decide)
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add] at d ⊢
    rcases u with ⟨J,rfl,rfl⟩|⟨J,rfl,rfl⟩
    · exact placefive4 hm d
    exact placefive5 hm d
  rw [Multiset.count_cons_of_ne (show 2≠x by omega)] at t
  obtain ⟨K,rfl⟩ := takeN 3 t
  simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add] at d ⊢
  rcases u with ⟨J,rfl,rfl⟩|⟨J,rfl,rfl⟩
  · exact placehigh4 big d
  exact placehigh5 big d

set_option maxHeartbeats 2500000 in
theorem all45 (d : Ready x y I J)
    (hx : 2 ≤ x) (hy : 4 ≤ y) (hj : ∀ j ∈ J, 4 ≤ j)
    (nd : 3 ∉ x ::ₘ I) (ff : 5 ∈ y ::ₘ J)
    (mx : ∃ z ∈ x ::ₘ I, 6 ≤ z) (my : ∀ z ∈ y ::ₘ J, z ≤ 5) : P x y I J := by
  have lo : ∀ z ∈ y ::ₘ J, 4 ≤ z := fun z hz =>
    (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ hy) (hj z)
  have mark : y=4 ∨ y=5 := by have := my _ (Multiset.mem_cons_self _ _); omega
  obtain ⟨F,eF,lF⟩ := peelLow 4 lo
  have eqF : F=Multiset.replicate F.card 5 := by
    apply Multiset.eq_replicate_of_mem
    intro z hz
    have h := my z (by rw [eF]; exact Multiset.mem_add.mpr (Or.inr hz))
    exact Nat.le_antisymm h (lF z hz)
  generalize hq : (y ::ₘ J).count 4 = q at eF
  have Y : y ::ₘ J = Multiset.replicate q 4 + Multiset.replicate F.card 5 := by
    conv_rhs => rw [← eqF]
    exact eF
  have fy := congrArg Multiset.sum Y
  have sx := d.sx
  have sy := d.sy
  simp at fy
  obtain ⟨p,ep⟩ : 2 ∣ F.card := by omega
  rw [ep] at Y
  have pos : 1 ≤ p := by
    rw [Y] at ff
    simp [Multiset.mem_replicate] at ff
    omega
  by_cases z : q=0
  · have all (i) (h : i ∈ y ::ₘ J) : i=5 := by
      rw [Y,z] at h
      simp [Multiset.mem_replicate] at h
      exact h.2
    have a := all y (Multiset.mem_cons_self _ _)
    subst y
    exact noThree hx d.hi (fun z hz => all z (Multiset.mem_cons_of_mem hz)) sx sy nd
  by_cases a : x=4 ∧ q=1
  · obtain ⟨rfl,rfl⟩ := a
    have not3 : 3 ∉ I := fun h => nd (Multiset.mem_cons_of_mem h)
    simp only [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.cons_add,zero_add] at Y
    rcases mark with rfl|rfl
    · have e : J=Multiset.replicate (2*p) 5 := by simpa using Y
      apply oneQuad d.hi _ sx sy not3
      · intro h
        have w := congrArg Multiset.card e
        rw [h, Multiset.card_zero, Multiset.card_replicate] at w
        omega
      intro t ht
      rw [e] at ht
      exact (Multiset.mem_replicate.mp ht).2
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.mp (show 0 < J.count 4 by simp at hq; omega))
    rw [Multiset.cons_swap 5 4] at Y
    have e : 5 ::ₘ K=Multiset.replicate (2*p) 5 := by simpa using Y
    have all : ∀ z ∈ 5 ::ₘ K, z=5 := by
      intro z hz; rw [e] at hz; exact (Multiset.mem_replicate.mp hz).2
    simp only [Multiset.card_cons,Multiset.sum_cons] at sx sy
    apply nearby _ (fun i h => all i (Multiset.mem_cons_of_mem h))
    exact oneQuad d.hi all (by simp only [Multiset.card_cons]; omega)
      (by simp only [Multiset.sum_cons]; omega) not3 (by simp)
  by_cases r : (x ::ₘ I).count 2 ≤ 2 ∨ ((x ::ₘ I).count 2=3 ∧ x=4 ∧ 2≤q)
  · have l : ∀ z ∈ x ::ₘ I, 2 ≤ z := fun z hz =>
      (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ hx) (d.hi z)
    obtain ⟨E,hE,lE⟩ := peelLow 2 l
    have up : ∀ z ∈ E, 4 ≤ z := by
      intro z hz
      have h := lE z hz
      have ne : z ≠ 3 := by
        intro e; subst z; apply nd; rw [hE]; exact Multiset.mem_add.mpr (Or.inr hz)
      omega
    obtain ⟨Z,hZ,lZ⟩ := peelLow 4 up
    rw [hZ] at hE
    have hi : ∃ z ∈ Z, 6 ≤ z := by
      obtain ⟨z,hz,g⟩ := mx
      rw [hE] at hz
      simp only [Multiset.mem_add,Multiset.mem_replicate] at hz
      exact ⟨z,(hz.resolve_left (by omega)).resolve_left (by omega),g⟩
    exact residual (c:=(x ::ₘ I).count 2) (e:=E.count 4) (q:=q) (p:=p) hE Y lZ hi sx sy mark r (by omega) pos
  have n5 : (y ::ₘ J).count 5=2*p := by
    conv_lhs => rw [Y]
    simp [Multiset.count_replicate]
  exact plenty d mark hx (by intro e; subst x; simp at nd) mx (by omega) (by omega)
    (by omega) (by omega)

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro x y I J ih hx hy hi hj sx sy _ nd ff mx my
  exact all45 ⟨fun u v K L h a b f g => ih u v K L h a b
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (f i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (g j hj)),
    hi,fun z hz => Nat.le_trans (by decide : 3 ≤ 4) (hj z hz),sx,sy⟩ hx hy hj nd ff mx my
