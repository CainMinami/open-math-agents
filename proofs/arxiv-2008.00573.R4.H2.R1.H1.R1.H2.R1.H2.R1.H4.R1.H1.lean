import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-!
# Mixed triangles with maximum degree nine

A finite strip table is closed under adjoining any minimal balanced
summand. Three exceptional inventories use caps or direct certificates.
Uses the gluing lemma’s incidence trees and gp10's boundary calculus adapted
to xa1's marked predicates.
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

namespace FirstLayer
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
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


theorem checkNine (L : List (Rect (Fin 3) (Fin 6))) (C S R : List (Fin 3 × Fin 6))
    (check :
    let adj := fun p q : (Fin 3) × (Fin 6) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    (∀ u v, (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0)) * ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Fin 3) × (Fin 6))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Fin 3) × (Fin 6))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Fin 3) × (Fin 6))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) :
    W L (fun i j => (i,j) ∈ C) := by
  dsimp only at check
  obtain ⟨he,hcov,htree,h₁,h₂,h₃⟩ := check
  refine ⟨fun u v => Nat.even_iff.mpr (he u v),hcov,?_,?_,?_⟩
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


def nineRect (a b : Fin 3) (i j : Fin 6) : Rect (Fin 3) (Fin 6) :=
  (fun w => if w then b else a,fun w => if w then j else i)
def nine : List (Rect (Fin 3) (Fin 6)) :=
  [nineRect 1 2 1 0,
   nineRect 0 2 0 2,
   nineRect 0 1 3 0,
   nineRect 0 0 4 4,
   nineRect 0 1 5 1,
   nineRect 1 2 3 5,
   nineRect 0 0 2 4,
   nineRect 2 0 1 3,
   nineRect 0 2 5 2]
def usedNine : List (Fin 3 × Fin 6) :=
  [(2, 5), (2, 3), (2, 2), (2, 1), (2, 0), (1, 5), (1, 3), (1, 1), (1, 0), (0, 5), (0, 4), (0, 1), (0, 3), (0, 2), (0, 0)]
set_option maxHeartbeats 2200000 in
theorem validNine : W nine (fun i j => (i,j) ∈ usedNine) := by
  exact checkNine nine usedNine
    [(2, 5), (2, 3), (2, 2), (2, 1), (2, 0), (1, 5), (1, 3), (1, 1), (1, 0), (0, 5), (0, 4), (0, 1), (0, 3), (0, 2), (0, 0)]
    [(2, 5), (1, 5), (0, 5), (0, 4), (2, 3), (1, 3), (0, 3), (2, 2), (0, 2), (2, 1), (1, 1), (0, 1), (2, 0), (1, 0), (0, 0)]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem oddNine : O nine := exSingle _ ⟨3,by decide⟩ rfl

theorem direct0 : P 4 3 (↑([9, 5] : List ℕ)) (↑([3, 3, 3, 3, 3] : List ℕ)) := by
  refine ⟨Fin 3,Fin 6,inferInstance,inferInstance,inferInstance,inferInstance,nine,
    fun i j => (i,j) ∈ usedNine,1,5,?_,?_,?_,?_,?_,validNine,oddNine⟩ <;> decide +kernel

theorem direct1 : P 5 3 (↑([9, 4] : List ℕ)) (↑([3, 3, 3, 3, 3] : List ℕ)) := by
  refine ⟨Fin 3,Fin 6,inferInstance,inferInstance,inferInstance,inferInstance,nine,
    fun i j => (i,j) ∈ usedNine,2,5,?_,?_,?_,?_,?_,validNine,oddNine⟩ <;> decide +kernel

theorem direct2 : P 9 3 (↑([5, 4] : List ℕ)) (↑([3, 3, 3, 3, 3] : List ℕ)) := by
  refine ⟨Fin 3,Fin 6,inferInstance,inferInstance,inferInstance,inferInstance,nine,
    fun i j => (i,j) ∈ usedNine,0,5,?_,?_,?_,?_,?_,validNine,oddNine⟩ <;> decide +kernel

end FirstLayer
variable {V F : Type} (L : List (Rect V F))
abbrev Side := Fin L.length × Bool × Bool
def cell (a : Side L) : V × F := ((L.get a.1).1 a.2.1,(L.get a.1).2 a.2.2)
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
theorem map_list (l : List ℕ) : univ.val.map l.get = (l : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  change ((List.map l.get (List.finRange l.length) : List ℕ) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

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
variable (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ)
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

end
def ring2 (a b : ℕ) : List Slot :=
  [⟨false,0,a,(1,1),(1,0)⟩,⟨true,1,b,(0,0),(0,1)⟩]
def ring4 (a b c d : ℕ) : List Slot :=
  [⟨false,0,a,(3,3),(1,0)⟩,⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,⟨true,3,d,(2,2),(0,3)⟩]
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
theorem Path.plus {l m r : List Slot} {a b c : Mask} {I J K L : Multiset ℕ}
    (h : Path l m a b I J ∅) (k : Path m r b c K L ∅) :
    Path l r a c (I+K) (J+L) ∅ := by
  simpa only [Set.empty_union] using h.append k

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
def gate (n : ℕ) := ring2 (n+2) 2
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

theorem startCC (n : ℕ) (hn : n=1 ∨ n=2) : Launch (gate n) {n+6} ({3}+{3}) := by
  have h : Path (ring2 (n+4) 1) (gate n) all8 all8 0 {3} ∅ := by
    have p := @frozen_sound (ring2 (n+4) 1) (gate n) all8 all8 [] [3] []
      (replacement [0,32] [96,97]) [3072] (by rcases hn with rfl|rfl <;> decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at p
    exact p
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
theorem rotated {l r : List Slot} {a b : Mask} {I J : List ℕ} (i : ℕ)
    (h : Path l (r.rotate i) a b I J ∅) :
    Path l r a b I J ∅ := h.turn (List.rotate_perm _ _)


end Path
namespace Triangle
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
theorem rest {l m : List Slot} {a : Mask} {I J K : Bag}
    (h : Path l m a all8 I J ∅) (e : K = I) (f : Multiset.replicate (2*K.card) 3 = J) :
    Open3 l m a K := by
  unfold Open3
  rwa [f,e]

abbrev R := ring6 1 2 2 2 3 2
abbrev S := ring6 1 2 3 2 2 2

abbrev B := twin 3 1
def Real (I : Bag) := ∀ x A J, I = x ::ₘ A → 0 < x →
    Multiset.replicate (2*I.card) 3 = 3 ::ₘ J → (∀ j ∈ J, j = 3) → P x 3 A J
def Root (I : Bag) := Three R S I
def Ring (I : Bag) := Open3 S S all8 I
variable {I J : Bag}
theorem Root.add (h : Root I) (k : Ring J) : Root (I+J) := Open3.join h k
theorem Root.real (h : Root I) : Real I := by
  intro x A J e hx f g
  unfold Root Three at h
  rw [f,e] at h
  exact (Path.harden h (by decide)).uniform (close6 1 2 2 2 3 2) hx g
theorem Ring.add (h : Ring I) (k : Ring J) : Ring (I+J) := Open3.join h k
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

def enoughData (m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (a : Result) :=
  decide (a.dst = m.map (Slot.sub u) ∧ Own p₀ p₁ u ∧
    fresh a.add a.emit = true ∧ (blacks a.add).map New.deg = I ∧
    (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
def inOrder (l m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (p : List ℕ) :=
  decide (∀ x ∈ l, Below x) && (replay 32 l p).any (enoughData m p₀ p₁ u I J Q)
theorem inOrder_sound {l m : List Slot} {p₀ p₁ : Mask} {I J : List ℕ} {Q : List (ℕ × ℕ)}
    (u : Change) (p : List ℕ) (h : inOrder l m p₀ p₁ u I J Q p = true) :
    Path l m p₀ p₁ I J {q | q ∈ Q} := by
  obtain ⟨hl,h⟩ := Bool.and_eq_true_iff.mp h
  cases e : replay 32 l p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change enoughData m p₀ p₁ u I J Q a = true at h
    obtain ⟨eq,hm,hv,hi,hj,ht⟩ := of_decide_eq_true h
    rw [eq] at run
    rw [← hi,← hj]
    intro V F _ _ _ _ d t
    exact offer (u:=u) (Q:={q | q ∈ Q}) run (of_decide_eq_true hl) hm (fresh_ok hv) ht V F d t
theorem chain {l m : List Slot} {a : Mask} {I J : List ℕ}
    (u : Change) (p : List ℕ) (i : ℕ) (K : List ℕ)
    (test : inOrder l (m.rotate i) a all8 u I J [] p = true ∧
      (K : Bag) = ↑I ∧ Multiset.replicate (2*K.length) 3 = (J : Bag)) :
    Open3 l m a (↑K) := by
  obtain ⟨h,e,g⟩ := test
  have t := @inOrder_sound l (m.rotate i) a all8 I J [] u p h
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at t
  exact rest (Path.rotated i t) e (by simpa using g)
abbrev Cards := List (List ℕ)
theorem eachCons {P : Bag → Prop} {a : List ℕ} {L : Cards}
    (h : P ↑a) (k : ∀ i ∈ L, P (↑i)) : ∀ i ∈ a :: L, P (↑i) := by
  intro i e
  rcases List.mem_cons.mp e with rfl|w
  · exact h
  exact k i w
theorem eachNil {P : Bag → Prop} : ∀ i ∈ ([] : Cards), P (↑i) := by simp
def seeds : Cards := [[3, 4, 8, 9], [3, 5, 7, 9], [3, 5, 8, 8], [4, 5, 7, 8], [3, 5, 5, 8, 9], [4, 5, 5, 7, 9], [4, 5, 5, 8, 8], [4, 5, 7, 7, 7], [3, 5, 7, 7, 8], [3, 4, 7, 7, 9], [4, 4, 5, 8, 9], [3, 4, 5, 9, 9], [3, 3, 5, 8, 8, 9], [4, 5, 5, 7, 7, 8], [4, 4, 5, 7, 8, 8], [3, 5, 5, 7, 7, 9], [3, 5, 5, 7, 8, 8], [3, 4, 7, 7, 7, 8], [4, 4, 5, 5, 9, 9], [3, 4, 4, 8, 8, 9], [3, 4, 4, 7, 9, 9], [4, 5, 5, 5, 8, 9], [3, 4, 5, 7, 8, 9], [3, 3, 5, 7, 9, 9], [4, 4, 5, 7, 7, 9], [3, 5, 5, 5, 9, 9], [3, 4, 5, 8, 8, 8], [3, 3, 4, 8, 9, 9], [3, 4, 7, 7, 7, 7, 7], [3, 4, 4, 5, 8, 9, 9], [3, 4, 4, 4, 9, 9, 9], [4, 5, 5, 5, 7, 7, 9], [3, 4, 5, 5, 7, 9, 9], [3, 3, 5, 7, 7, 8, 9], [3, 3, 4, 5, 9, 9, 9], [3, 5, 5, 7, 7, 7, 8], [4, 4, 4, 5, 7, 9, 9], [4, 4, 4, 5, 8, 8, 9], [4, 4, 5, 5, 7, 8, 9], [3, 4, 4, 7, 8, 8, 8], [4, 5, 5, 7, 7, 7, 7], [3, 3, 4, 7, 8, 8, 9], [3, 3, 5, 7, 8, 8, 8], [3, 3, 5, 5, 8, 9, 9], [4, 4, 5, 5, 8, 8, 8], [4, 5, 5, 5, 5, 9, 9], [3, 3, 4, 7, 7, 9, 9], [3, 3, 4, 8, 8, 8, 8], [4, 4, 4, 4, 5, 9, 9, 9], [3, 5, 5, 5, 5, 7, 9, 9], [3, 4, 4, 4, 7, 8, 9, 9], [4, 4, 5, 5, 5, 7, 9, 9], [3, 4, 4, 5, 5, 9, 9, 9], [3, 3, 4, 7, 7, 8, 8, 8], [3, 3, 5, 7, 7, 7, 7, 9], [3, 3, 5, 5, 5, 9, 9, 9], [3, 5, 5, 7, 7, 7, 7, 7], [4, 4, 4, 5, 5, 8, 9, 9], [3, 3, 4, 7, 7, 7, 8, 9], [3, 3, 5, 7, 7, 7, 8, 8], [3, 4, 4, 7, 7, 7, 8, 8], [3, 3, 4, 4, 7, 9, 9, 9], [3, 3, 4, 7, 7, 7, 7, 7, 9], [3, 3, 5, 7, 7, 7, 7, 7, 8], [3, 4, 5, 7, 7, 7, 7, 7, 7], [3, 3, 4, 4, 7, 8, 8, 8, 9], [3, 4, 5, 5, 5, 5, 9, 9, 9], [3, 4, 4, 4, 7, 8, 8, 8, 8], [4, 5, 5, 5, 5, 5, 7, 9, 9], [4, 4, 4, 5, 5, 5, 9, 9, 9], [3, 3, 3, 4, 7, 8, 8, 9, 9], [3, 3, 4, 7, 7, 7, 7, 8, 8], [3, 3, 4, 4, 8, 8, 8, 8, 8], [3, 3, 4, 4, 4, 9, 9, 9, 9], [3, 5, 5, 5, 5, 5, 5, 9, 9, 9], [4, 4, 5, 5, 5, 5, 5, 9, 9, 9], [3, 5, 5, 5, 7, 7, 7, 7, 7, 7], [3, 3, 5, 5, 7, 7, 7, 7, 7, 9], [3, 3, 5, 7, 7, 7, 7, 7, 7, 7], [3, 3, 4, 7, 7, 7, 7, 7, 7, 8], [3, 3, 3, 4, 7, 8, 8, 8, 8, 8], [4, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9], [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 8], [3, 3, 4, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9], [3, 3, 3, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds0 : Root (↑([3, 4, 8, 9] : List ℕ)) := by
  exact chain (I:=[8, 9, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [32, 35, 35, 42, 42, 43] [105, 106, 126, 127, 129, 130])
    [3329, 5, 3076, 3362, 2, 3072, 3168, 2, 5, 3074, 3200, 3074] 4 [3, 4, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds1 : Root (↑([3, 5, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 43, 35, 38, 38, 42] [129, 130, 114, 115, 126, 127])
    [3233, 5, 3076, 3362, 2, 3072, 3296, 2, 0, 3072, 3168, 3074] 0 [3, 5, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds2 : Root (↑([3, 5, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 8, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 43, 38, 41, 35, 42] [129, 130, 123, 124, 126, 127])
    [3233, 5, 3076, 3330, 2, 3072, 3328, 2, 0, 3072, 3170, 3074] 0 [3, 5, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds3 : Root (↑([4, 5, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 7, 8, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 38, 38, 42, 42, 43] [114, 115, 126, 127, 129, 130])
    [3233, 5, 3076, 3298, 2, 3072, 3328, 2, 0, 3072, 3200, 3074] 4 [4, 5, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds4 : Root (↑([3, 5, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 8, 9, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 38, 38, 46, 44, 44] [114, 115, 138, 139, 133, 134])
    [3233, 5, 3076, 3330, 2, 3072, 3360, 2, 0, 3072, 3168, 3074, 3233, 5, 3076] 2 [3, 5, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds5 : Root (↑([4, 5, 5, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 45, 45, 46, 40, 42] [135, 136, 138, 139, 126, 127])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3296, 3074, 3232, 2, 3072, 3232, 3074] 2 [4, 5, 5, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds6 : Root (↑([4, 5, 5, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 45, 45, 46, 43, 44] [135, 136, 138, 139, 132, 133])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3232, 3074, 3234, 3074] 2 [4, 5, 5, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds7 : Root (↑([4, 5, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 5, 7, 4, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [41, 43, 43, 46, 38, 41] [129, 130, 138, 139, 123, 124])
    [3297, 5, 3076, 3234, 2, 3072, 3296, 2, 3072, 3200, 3074, 3296, 2, 0, 3072] 2 [4, 5, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds8 : Root (↑([3, 5, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[7, 8, 5, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 41, 41, 46, 35, 38] [123, 124, 138, 139, 114, 115])
    [3297, 5, 3076, 3330, 2, 3072, 3232, 2, 3072, 3296, 3074, 3168, 2, 7, 3076] 2 [3, 5, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds9 : Root (↑([3, 4, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 46, 42, 44, 40, 45] [138, 139, 132, 133, 135, 136])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 4, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds10 : Root (↑([4, 4, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 9, 4, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [43, 45, 45, 46, 40, 43] [135, 136, 138, 139, 129, 130])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3360, 2, 3072, 3200, 3074, 3232, 3074] 2 [4, 4, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds11 : Root (↑([3, 4, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 9, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 44, 38, 41, 35, 46] [133, 134, 123, 124, 138, 139])
    [3233, 5, 3076, 3362, 2, 3072, 3360, 2, 0, 3072, 3170, 3074, 3201, 5, 3076] 4 [3, 4, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds12 : Root (↑([3, 3, 5, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 8, 9, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 49, 42, 43, 35, 38] [147, 148, 129, 130, 114, 115])
    [3233, 5, 3076, 3330, 2, 3072, 3360, 2, 0, 3072, 3328, 3074, 3172, 3074, 3169, 7, 6, 3072] 0 [3, 3, 5, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds13 : Root (↑([4, 5, 5, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 48, 48, 49, 43, 45] [144, 145, 147, 148, 135, 136])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3232, 2, 3072, 3232, 3074] 2 [4, 5, 5, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds14 : Root (↑([4, 4, 5, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 8, 5, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 47, 43, 48, 48, 49] [141, 142, 144, 145, 147, 148])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3328, 3074, 3232, 2, 3072, 3202, 3074] 4 [4, 4, 5, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds15 : Root (↑([3, 5, 5, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 47, 43, 48] [147, 148, 141, 142, 144, 145])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 5, 5, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds16 : Root (↑([3, 5, 5, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 8, 5, 8, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 45, 42, 48] [147, 148, 136, 137, 144, 145])
    [3233, 5, 3076, 3330, 2, 3072, 3232, 2, 0, 3072, 3329, 3, 3074, 3297, 3, 3074, 3168, 3074] 0 [3, 5, 5, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds17 : Root (↑([3, 4, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 47, 43, 48] [147, 148, 141, 142, 144, 145])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 4, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds18 : Root (↑([4, 4, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 48, 48, 49, 46, 47] [144, 145, 147, 148, 141, 142])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 4, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds19 : Root (↑([3, 4, 4, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 8, 8, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [47, 47, 42, 44, 40, 49] [142, 143, 132, 133, 147, 148])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3328, 3074, 3328, 2, 3072, 3170, 3074, 3201, 5, 3076] 4 [3, 4, 4, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds20 : Root (↑([3, 4, 4, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 4, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 45, 40, 48] [147, 148, 136, 137, 144, 145])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3360, 3074, 3200, 2, 3072, 3297, 3, 3074, 3168, 3074] 0 [3, 4, 4, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds21 : Root (↑([4, 5, 5, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 8, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 48, 48, 49, 42, 45] [144, 145, 147, 148, 135, 136])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3328, 2, 3072, 3232, 2, 3072, 3232, 3074] 2 [4, 5, 5, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds22 : Root (↑([3, 4, 5, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 9, 7, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 43, 43, 49, 47, 47] [129, 130, 147, 148, 142, 143])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3360, 2, 3072, 3296, 3074, 3168, 3074, 3233, 5, 3076] 2 [3, 4, 5, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds23 : Root (↑([3, 3, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 9, 7, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 41, 35, 42, 42, 49] [123, 124, 126, 127, 147, 148])
    [3233, 5, 3076, 3362, 2, 3072, 3360, 2, 0, 3072, 3298, 3074, 3168, 3074, 3169, 7, 6, 3072] 4 [3, 3, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds24 : Root (↑([4, 4, 5, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 7, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 45, 45, 48, 48, 49] [135, 136, 144, 145, 147, 148])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3296, 2, 3072, 3296, 2, 3072, 3200, 3074] 4 [4, 4, 5, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds25 : Root (↑([3, 5, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[9, 5, 9, 5, 5, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 49, 38, 40, 32, 44] [147, 148, 120, 121, 132, 133])
    [3361, 5, 3076, 3234, 2, 3072, 3360, 2, 3072, 3234, 2, 3072, 3236, 3074, 3168, 2, 7, 3076] 0 [3, 5, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds26 : Root (↑([3, 4, 5, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[8, 8, 5, 8, 4, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 49, 41, 42, 32, 35] [147, 148, 126, 127, 105, 106])
    [3329, 5, 3076, 3330, 2, 3072, 3232, 2, 3072, 3328, 3074, 3204, 2, 3072, 3169, 7, 6, 3072] 0 [3, 4, 5, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds27 : Root (↑([3, 3, 4, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[8, 9, 4, 9, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 49, 41, 41, 32, 35] [147, 148, 124, 125, 105, 106])
    [3329, 5, 3076, 3362, 2, 3072, 3200, 2, 3072, 3361, 5, 3076, 3168, 3074, 3169, 7, 6, 3072] 0 [3, 3, 4, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds28 : Root (↑([3, 4, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 7, 7, 7, 4, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 41, 41, 52, 48, 48] [123, 124, 156, 157, 145, 146])
    [3297, 5, 3076, 3298, 2, 3072, 3296, 2, 3072, 3296, 3074, 3200, 2, 3072, 3170, 3074, 3297, 9, 7, 5, 3076] 2 [3, 4, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds29 : Root (↑([3, 4, 4, 5, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 9, 3, 9, 5, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 48, 45, 51, 51, 52] [145, 146, 153, 154, 156, 157])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3360, 2, 3072, 3168, 3074, 3361, 3, 3074, 3233, 3, 3074, 3200, 3074] 4 [3, 4, 4, 5, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds30 : Root (↑([3, 4, 4, 4, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 9, 3, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 52, 42, 44, 40, 50] [156, 157, 132, 133, 150, 151])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3360, 3074, 3360, 2, 3072, 3170, 3074, 3201, 5, 3076, 3200, 2, 3072] 0 [3, 4, 4, 4, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds31 : Root (↑([4, 5, 5, 5, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 5, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [47, 49, 45, 50, 50, 52] [147, 148, 150, 151, 156, 157])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3296, 3074, 3232, 2, 3072, 3296, 3074, 3234, 2, 3072, 3234, 2, 3072] 4 [4, 5, 5, 5, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds32 : Root (↑([3, 4, 5, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 9, 5, 5, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [47, 52, 42, 45, 45, 47] [156, 157, 135, 136, 141, 142])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3296, 3074, 3360, 2, 3072, 3232, 3074, 3232, 3074, 3168, 2, 7, 3076] 0 [3, 4, 5, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds33 : Root (↑([3, 3, 5, 7, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 8, 9, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 44, 44, 52, 42, 43] [132, 133, 156, 157, 129, 130])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3330, 3074, 3362, 2, 3072, 3168, 3074, 3169, 7, 6, 3072] 2 [3, 3, 5, 7, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds34 : Root (↑([3, 3, 4, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 9, 3, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 51, 51, 52, 42, 50] [153, 154, 156, 157, 150, 151])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3360, 3074, 3360, 2, 3072, 3168, 3074, 3169, 5, 4, 3072, 3234, 3074] 2 [3, 3, 4, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds35 : Root (↑([3, 5, 5, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 5, 8, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 48, 50, 46, 51] [156, 157, 150, 151, 153, 154])
    [3233, 5, 3076, 3234, 2, 3072, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 5, 5, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds36 : Root (↑([4, 4, 4, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 7, 9, 4, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [49, 51, 51, 52, 46, 49] [153, 154, 156, 157, 147, 148])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3296, 2, 0, 3072, 3360, 2, 3072, 3200, 3074, 3232, 3074] 2 [4, 4, 4, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds37 : Root (↑([4, 4, 4, 5, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 8, 8, 5, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 50, 46, 51, 51, 52] [150, 151, 153, 154, 156, 157])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3328, 2, 0, 3072, 3328, 3074, 3232, 2, 3072, 3202, 3074] 4 [4, 4, 4, 5, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds38 : Root (↑([4, 4, 5, 5, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 51, 51, 52, 49, 50] [153, 154, 156, 157, 150, 151])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 4, 5, 5, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds39 : Root (↑([3, 4, 4, 7, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 8, 8, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 50, 45, 47, 43, 52] [151, 152, 141, 142, 156, 157])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3328, 3074, 3328, 2, 3072, 3170, 3074, 3201, 5, 3076] 4 [3, 4, 4, 7, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds40 : Root (↑([4, 5, 5, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 4, 7, 7, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 51, 51, 52, 47, 50] [153, 154, 156, 157, 150, 151])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3200, 3074, 3296, 2, 3072, 3296, 2, 0, 3072, 3234, 3074] 2 [4, 5, 5, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds41 : Root (↑([3, 3, 4, 7, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 9, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 43, 50, 47, 51] [156, 157, 150, 151, 153, 154])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3360, 3074, 3168, 3074, 225, 3072, 3, 3074, 3170, 3074] 0 [3, 3, 4, 7, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds42 : Root (↑([3, 3, 5, 7, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 8, 7, 3, 8, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 47, 47, 44, 51] [156, 157, 142, 143, 153, 154])
    [3233, 5, 3076, 3330, 2, 3072, 3296, 2, 0, 3072, 3168, 3074, 3329, 5, 3076, 3329, 5, 3, 3074, 3168, 3074] 0 [3, 3, 5, 7, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds43 : Root (↑([3, 3, 5, 5, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 8, 9, 9, 3, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 42, 42, 50, 50, 52] [126, 127, 150, 151, 156, 157])
    [3233, 5, 3076, 3330, 2, 3072, 3360, 2, 0, 3072, 3362, 3074, 3168, 3074, 3169, 7, 6, 3072, 3232, 2, 3072] 4 [3, 3, 5, 5, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds44 : Root (↑([4, 4, 5, 5, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 8, 5, 4, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 46, 43, 52, 50, 50] [138, 139, 156, 157, 151, 152])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3328, 3074, 3234, 3074, 3202, 2, 3072, 3233, 5, 3076] 2 [4, 4, 5, 5, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds45 : Root (↑([4, 5, 5, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 51, 51, 52, 49, 50] [153, 154, 156, 157, 150, 151])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 5, 5, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds46 : Root (↑([3, 3, 4, 7, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 3, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 48, 50, 46, 51] [156, 157, 150, 151, 153, 154])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3360, 3074, 3168, 2, 3, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 4, 7, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds47 : Root (↑([3, 3, 4, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 47, 48, 43, 51] [156, 157, 144, 145, 153, 154])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 4, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds48 : Root (↑([4, 4, 4, 4, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 4, 4, 9, 5, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 53, 48, 54, 54, 55] [159, 160, 162, 163, 165, 166])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3360, 3074, 3200, 2, 3072, 3201, 3, 3074, 3360, 2, 3072, 3232, 2, 3072, 3202, 3074] 4 [4, 4, 4, 4, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds49 : Root (↑([3, 5, 5, 5, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 7, 9, 5, 5, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 55, 45, 48, 48, 50] [165, 166, 144, 145, 150, 151])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3296, 3074, 3360, 2, 3072, 3232, 3074, 3232, 3074, 3168, 2, 7, 3076] 0 [3, 5, 5, 5, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds50 : Root (↑([3, 4, 4, 4, 7, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 9, 9, 3, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [53, 55, 45, 47, 43, 53] [165, 166, 141, 142, 159, 160])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3360, 3074, 3360, 2, 3072, 3170, 3074, 3201, 5, 3076, 3200, 2, 3072] 0 [3, 4, 4, 4, 7, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds51 : Root (↑([4, 4, 5, 5, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 5, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 52, 48, 53, 53, 55] [156, 157, 159, 160, 165, 166])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3298, 3074, 3234, 2, 3072, 3234, 2, 3072] 4 [4, 4, 5, 5, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds52 : Root (↑([3, 4, 4, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 3, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 54, 54, 55, 52, 53] [162, 163, 165, 166, 159, 160])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3168, 3074, 3361, 3, 1, 3072, 3232, 3074, 3234, 3074] 2 [3, 4, 4, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds53 : Root (↑([3, 3, 4, 7, 7, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 7, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 55, 48, 49, 43, 45] [165, 166, 147, 148, 135, 136])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3328, 2, 3072, 3328, 3074, 3172, 3074, 3169, 7, 6, 3072] 0 [3, 3, 4, 7, 7, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds54 : Root (↑([3, 3, 5, 7, 7, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 3, 9, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 51, 53, 49, 54] [165, 166, 159, 160, 162, 163])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3168, 3074, 289, 3072, 3, 1, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 5, 7, 7, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds55 : Root (↑([3, 3, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 9, 9, 3, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [43, 54, 54, 55, 45, 53] [162, 163, 165, 166, 159, 160])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3360, 3074, 3360, 2, 3072, 3168, 3074, 3169, 5, 4, 3072, 3234, 3074] 2 [3, 3, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds56 : Root (↑([3, 5, 5, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 5, 7, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 51, 53, 49, 54] [165, 166, 159, 160, 162, 163])
    [3233, 5, 3076, 3298, 2, 3072, 3232, 2, 0, 3072, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 5, 5, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds57 : Root (↑([4, 4, 4, 5, 5, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 8, 4, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 54, 54, 55, 52, 53] [162, 163, 165, 166, 159, 160])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3328, 2, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 4, 4, 5, 5, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds58 : Root (↑([3, 3, 4, 7, 7, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 9, 3, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 51, 53, 49, 54] [165, 166, 159, 160, 162, 163])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3360, 3074, 3168, 2, 3, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 4, 7, 7, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds59 : Root (↑([3, 3, 5, 7, 7, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 7, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 46, 42, 47, 47, 55] [138, 139, 141, 142, 165, 166])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3298, 3074, 3330, 2, 3072, 3330, 2, 3072, 3168, 3074, 3169, 7, 6, 3072] 4 [3, 3, 5, 7, 7, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds60 : Root (↑([3, 4, 4, 7, 7, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 8, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 51, 53, 49, 54] [165, 166, 159, 160, 162, 163])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3200, 3074, 3328, 2, 0, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 4, 4, 7, 7, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds61 : Root (↑([3, 3, 4, 4, 7, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 9, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 46, 53, 50, 54] [165, 166, 159, 160, 162, 163])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3360, 3074, 3168, 3074, 225, 3072, 3, 3074, 3170, 3074] 0 [3, 3, 4, 4, 7, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds62 : Root (↑([3, 3, 4, 7, 7, 7, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 7, 7, 7, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 51, 47, 48, 45, 58] [154, 155, 144, 145, 174, 175])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3296, 3074, 3296, 2, 3072, 3296, 3074, 3300, 3074, 3174, 3074, 3297, 9, 7, 3078, 3169, 7, 6, 3072] 4 [3, 3, 4, 7, 7, 7, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds63 : Root (↑([3, 3, 5, 7, 7, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 3, 8, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 58, 54, 56, 52, 57] [174, 175, 168, 169, 171, 172])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3168, 3074, 257, 3072, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 5, 7, 7, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds64 : Root (↑([3, 4, 5, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 7, 7, 4, 3, 7, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 58, 55, 55, 51, 52] [174, 175, 166, 167, 156, 157])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3298, 3074, 3298, 2, 3072, 3200, 3074, 3174, 3074, 225, 3072, 7, 3078, 3297, 7, 5, 3076] 0 [3, 4, 5, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds65 : Root (↑([3, 3, 4, 4, 7, 8, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 9, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 58, 53, 54, 49, 57] [174, 175, 162, 163, 171, 172])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3200, 3074, 3360, 2, 0, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 4, 4, 7, 8, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds66 : Root (↑([3, 4, 5, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 5, 9, 3, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 57, 57, 58, 55, 56] [171, 172, 174, 175, 168, 169])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3168, 3074, 3361, 3, 1, 3072, 3232, 3074, 3234, 3074] 2 [3, 4, 5, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds67 : Root (↑([3, 4, 4, 4, 7, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 8, 8, 8, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [56, 56, 51, 53, 49, 58] [169, 170, 159, 160, 174, 175])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3200, 3074, 3328, 2, 0, 3072, 3328, 3074, 3328, 2, 3072, 3170, 3074, 3201, 5, 3076] 4 [3, 4, 4, 4, 7, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds68 : Root (↑([4, 5, 5, 5, 5, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 5, 9, 5, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [53, 55, 51, 56, 56, 58] [165, 166, 168, 169, 174, 175])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3298, 3074, 3234, 2, 3072, 3234, 2, 3072] 4 [4, 5, 5, 5, 5, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds69 : Root (↑([4, 4, 4, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 4, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 57, 57, 58, 50, 54] [171, 172, 174, 175, 162, 163])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3200, 3074, 3232, 3074, 3360, 2, 0, 3072, 3232, 2, 3072, 3232, 3074] 2 [4, 4, 4, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds70 : Root (↑([3, 3, 3, 4, 7, 8, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 8, 9, 3, 9, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 58, 50, 50, 43, 45] [174, 175, 151, 152, 135, 136])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3328, 3074, 3360, 2, 3072, 3168, 3074, 3361, 5, 3076, 3168, 3074, 3169, 7, 6, 3072] 0 [3, 3, 3, 4, 7, 8, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds71 : Root (↑([3, 3, 4, 7, 7, 7, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 8, 3, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 58, 54, 56, 52, 57] [174, 175, 168, 169, 171, 172])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3328, 3074, 3168, 2, 3, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 4, 7, 7, 7, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds72 : Root (↑([3, 3, 4, 4, 8, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 3, 8, 8, 8, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [56, 56, 51, 53, 49, 58] [169, 170, 159, 160, 174, 175])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3168, 3074, 3329, 3, 1, 3072, 3328, 3074, 3328, 2, 3072, 3170, 3074, 3201, 5, 3076] 4 [3, 3, 4, 4, 8, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds73 : Root (↑([3, 3, 4, 4, 4, 9, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 9, 3, 9, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [56, 56, 50, 51, 46, 58] [169, 170, 153, 154, 174, 175])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3360, 3074, 3168, 3074, 289, 3072, 3, 3074, 3168, 3074, 3201, 5, 3076] 4 [3, 3, 4, 4, 4, 9, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds74 : Root (↑([3, 5, 5, 5, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 5, 5, 9, 3, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 60, 60, 61, 58, 59] [180, 181, 183, 184, 177, 178])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3168, 3074, 3361, 3, 1, 3072, 3232, 3074, 3234, 3074] 2 [3, 5, 5, 5, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds75 : Root (↑([4, 4, 5, 5, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 5, 9, 5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [53, 54, 48, 61, 59, 59] [162, 163, 183, 184, 178, 179])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3362, 3074, 3234, 2, 3072, 3232, 3074, 3234, 2, 0, 3072, 3233, 5, 3076] 2 [4, 4, 5, 5, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds76 : Root (↑([3, 5, 5, 5, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 5, 7, 7, 7, 7, 3, 7, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 58, 56, 59, 59, 61] [174, 175, 177, 178, 183, 184])
    [3233, 5, 3076, 3298, 2, 3072, 3232, 2, 0, 3072, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3168, 3074, 3297, 5, 3076, 3234, 2, 3072] 4 [3, 5, 5, 5, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds77 : Root (↑([3, 3, 5, 5, 7, 7, 7, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 7, 7, 7, 7, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 54, 50, 51, 48, 61] [163, 164, 153, 154, 183, 184])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3296, 3074, 3296, 2, 3072, 3296, 3074, 3300, 3074, 3174, 3074, 3297, 9, 7, 3078, 3169, 7, 6, 3072] 4 [3, 3, 5, 5, 7, 7, 7, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds78 : Root (↑([3, 3, 5, 7, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 5, 7, 3, 7, 7, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [60, 61, 57, 59, 55, 60] [183, 184, 177, 178, 180, 181])
    [3297, 5, 3076, 3234, 2, 3072, 3296, 2, 3072, 3168, 3074, 225, 0, 3072, 3, 3074, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 5, 7, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds79 : Root (↑([3, 3, 4, 7, 7, 7, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 7, 7, 7, 7, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 54, 50, 51, 48, 61] [163, 164, 153, 154, 183, 184])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3296, 3074, 3300, 3074, 3174, 3074, 3297, 9, 7, 3078, 3169, 7, 6, 3072] 4 [3, 3, 4, 7, 7, 7, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds80 : Root (↑([3, 3, 3, 4, 7, 8, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 8, 3, 8, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [60, 61, 56, 57, 52, 60] [183, 184, 171, 172, 180, 181])
    [3201, 5, 3076, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3328, 3074, 3168, 2, 3, 3072, 3328, 2, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 3, 4, 7, 8, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds81 : Root (↑([4, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 5, 9, 5, 9, 5, 5, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [56, 57, 51, 64, 62, 62] [171, 172, 192, 193, 187, 188])
    [3201, 5, 3076, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3362, 3074, 3234, 2, 3072, 3232, 3074, 3234, 2, 0, 3072, 3233, 5, 3076] 2 [4, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds82 : Root (↑([3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 5, 8, 7, 7, 7, 7, 7, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 57, 53, 54, 51, 64] [172, 173, 162, 163, 192, 193])
    [3233, 5, 3076, 3234, 2, 3072, 3328, 2, 0, 0, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3296, 3074, 3300, 3074, 3174, 3074, 3297, 9, 7, 3078, 3169, 7, 6, 3072] 4 [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds83 : Root (↑([3, 3, 4, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 4, 7, 7, 7, 7, 3, 7, 7, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [52, 64, 61, 62, 55, 55] [192, 193, 186, 187, 166, 167])
    [3297, 5, 3076, 3202, 2, 3072, 225, 3072, 3, 3074, 3297, 3, 3074, 3297, 3, 3074, 3298, 3074, 3172, 3074, 3297, 7, 3078, 3297, 7, 5, 3076, 3172, 3074, 225, 3072, 5, 3076] 0 [3, 3, 4, 7, 7, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds84 : Root (↑([3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 5, 7, 7, 7, 7, 7, 7, 3, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [60, 60, 56, 57, 54, 67] [181, 182, 171, 172, 201, 202])
    [3233, 5, 3076, 3298, 2, 3072, 3232, 2, 0, 3072, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3296, 3074, 3300, 3074, 3174, 3074, 3297, 9, 7, 3078, 3169, 7, 6, 3072] 4 [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds85 : Root (↑([3, 3, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 5, 5, 9, 3, 9, 3, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [60, 66, 66, 67, 64, 65] [198, 199, 201, 202, 195, 196])
    [3233, 5, 3076, 3234, 2, 3072, 3360, 2, 0, 0, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3168, 3074, 3361, 3, 1, 3072, 3168, 3074, 3361, 3, 1, 3072, 3232, 3074, 3234, 3074] 2 [3, 3, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem seeds86 : Root (↑([3, 3, 3, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 7, 7, 7, 3, 7, 3, 7, 7, 7, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 64, 64, 73, 69, 70] [192, 193, 219, 220, 210, 211])
    [3233, 5, 3076, 3298, 2, 3072, 3296, 2, 0, 3072, 3298, 3074, 3298, 2, 3072, 3296, 3074, 3174, 3074, 3297, 9, 3080, 3172, 3074, 3297, 11, 3082, 3298, 2, 0, 0, 3072, 3298, 2, 3072, 3170, 3074, 225, 3072, 7, 5, 3076] 2 [3, 3, 3, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] (by decide)
def seedsTail87 : Cards := []
theorem seedsTail87OK : ∀ i ∈ seedsTail87, Root (↑i) := eachNil
def seedsTail86 : Cards := [3, 3, 3, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] :: seedsTail87
theorem seedsTail86OK : ∀ i ∈ seedsTail86, Root (↑i) := eachCons seeds86 seedsTail87OK
def seedsTail85 : Cards := [3, 3, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9] :: seedsTail86
theorem seedsTail85OK : ∀ i ∈ seedsTail85, Root (↑i) := eachCons seeds85 seedsTail86OK
def seedsTail84 : Cards := [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7] :: seedsTail85
theorem seedsTail84OK : ∀ i ∈ seedsTail84, Root (↑i) := eachCons seeds84 seedsTail85OK
def seedsTail83 : Cards := [3, 3, 4, 7, 7, 7, 7, 7, 7, 7, 7] :: seedsTail84
theorem seedsTail83OK : ∀ i ∈ seedsTail83, Root (↑i) := eachCons seeds83 seedsTail84OK
def seedsTail82 : Cards := [3, 3, 5, 5, 7, 7, 7, 7, 7, 7, 8] :: seedsTail83
theorem seedsTail82OK : ∀ i ∈ seedsTail82, Root (↑i) := eachCons seeds82 seedsTail83OK
def seedsTail81 : Cards := [4, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9] :: seedsTail82
theorem seedsTail81OK : ∀ i ∈ seedsTail81, Root (↑i) := eachCons seeds81 seedsTail82OK
def seedsTail80 : Cards := [3, 3, 3, 4, 7, 8, 8, 8, 8, 8] :: seedsTail81
theorem seedsTail80OK : ∀ i ∈ seedsTail80, Root (↑i) := eachCons seeds80 seedsTail81OK
def seedsTail79 : Cards := [3, 3, 4, 7, 7, 7, 7, 7, 7, 8] :: seedsTail80
theorem seedsTail79OK : ∀ i ∈ seedsTail79, Root (↑i) := eachCons seeds79 seedsTail80OK
def seedsTail78 : Cards := [3, 3, 5, 7, 7, 7, 7, 7, 7, 7] :: seedsTail79
theorem seedsTail78OK : ∀ i ∈ seedsTail78, Root (↑i) := eachCons seeds78 seedsTail79OK
def seedsTail77 : Cards := [3, 3, 5, 5, 7, 7, 7, 7, 7, 9] :: seedsTail78
theorem seedsTail77OK : ∀ i ∈ seedsTail77, Root (↑i) := eachCons seeds77 seedsTail78OK
def seedsTail76 : Cards := [3, 5, 5, 5, 7, 7, 7, 7, 7, 7] :: seedsTail77
theorem seedsTail76OK : ∀ i ∈ seedsTail76, Root (↑i) := eachCons seeds76 seedsTail77OK
def seedsTail75 : Cards := [4, 4, 5, 5, 5, 5, 5, 9, 9, 9] :: seedsTail76
theorem seedsTail75OK : ∀ i ∈ seedsTail75, Root (↑i) := eachCons seeds75 seedsTail76OK
def seedsTail74 : Cards := [3, 5, 5, 5, 5, 5, 5, 9, 9, 9] :: seedsTail75
theorem seedsTail74OK : ∀ i ∈ seedsTail74, Root (↑i) := eachCons seeds74 seedsTail75OK
def seedsTail73 : Cards := [3, 3, 4, 4, 4, 9, 9, 9, 9] :: seedsTail74
theorem seedsTail73OK : ∀ i ∈ seedsTail73, Root (↑i) := eachCons seeds73 seedsTail74OK
def seedsTail72 : Cards := [3, 3, 4, 4, 8, 8, 8, 8, 8] :: seedsTail73
theorem seedsTail72OK : ∀ i ∈ seedsTail72, Root (↑i) := eachCons seeds72 seedsTail73OK
def seedsTail71 : Cards := [3, 3, 4, 7, 7, 7, 7, 8, 8] :: seedsTail72
theorem seedsTail71OK : ∀ i ∈ seedsTail71, Root (↑i) := eachCons seeds71 seedsTail72OK
def seedsTail70 : Cards := [3, 3, 3, 4, 7, 8, 8, 9, 9] :: seedsTail71
theorem seedsTail70OK : ∀ i ∈ seedsTail70, Root (↑i) := eachCons seeds70 seedsTail71OK
def seedsTail69 : Cards := [4, 4, 4, 5, 5, 5, 9, 9, 9] :: seedsTail70
theorem seedsTail69OK : ∀ i ∈ seedsTail69, Root (↑i) := eachCons seeds69 seedsTail70OK
def seedsTail68 : Cards := [4, 5, 5, 5, 5, 5, 7, 9, 9] :: seedsTail69
theorem seedsTail68OK : ∀ i ∈ seedsTail68, Root (↑i) := eachCons seeds68 seedsTail69OK
def seedsTail67 : Cards := [3, 4, 4, 4, 7, 8, 8, 8, 8] :: seedsTail68
theorem seedsTail67OK : ∀ i ∈ seedsTail67, Root (↑i) := eachCons seeds67 seedsTail68OK
def seedsTail66 : Cards := [3, 4, 5, 5, 5, 5, 9, 9, 9] :: seedsTail67
theorem seedsTail66OK : ∀ i ∈ seedsTail66, Root (↑i) := eachCons seeds66 seedsTail67OK
def seedsTail65 : Cards := [3, 3, 4, 4, 7, 8, 8, 8, 9] :: seedsTail66
theorem seedsTail65OK : ∀ i ∈ seedsTail65, Root (↑i) := eachCons seeds65 seedsTail66OK
def seedsTail64 : Cards := [3, 4, 5, 7, 7, 7, 7, 7, 7] :: seedsTail65
theorem seedsTail64OK : ∀ i ∈ seedsTail64, Root (↑i) := eachCons seeds64 seedsTail65OK
def seedsTail63 : Cards := [3, 3, 5, 7, 7, 7, 7, 7, 8] :: seedsTail64
theorem seedsTail63OK : ∀ i ∈ seedsTail63, Root (↑i) := eachCons seeds63 seedsTail64OK
def seedsTail62 : Cards := [3, 3, 4, 7, 7, 7, 7, 7, 9] :: seedsTail63
theorem seedsTail62OK : ∀ i ∈ seedsTail62, Root (↑i) := eachCons seeds62 seedsTail63OK
def seedsTail61 : Cards := [3, 3, 4, 4, 7, 9, 9, 9] :: seedsTail62
theorem seedsTail61OK : ∀ i ∈ seedsTail61, Root (↑i) := eachCons seeds61 seedsTail62OK
def seedsTail60 : Cards := [3, 4, 4, 7, 7, 7, 8, 8] :: seedsTail61
theorem seedsTail60OK : ∀ i ∈ seedsTail60, Root (↑i) := eachCons seeds60 seedsTail61OK
def seedsTail59 : Cards := [3, 3, 5, 7, 7, 7, 8, 8] :: seedsTail60
theorem seedsTail59OK : ∀ i ∈ seedsTail59, Root (↑i) := eachCons seeds59 seedsTail60OK
def seedsTail58 : Cards := [3, 3, 4, 7, 7, 7, 8, 9] :: seedsTail59
theorem seedsTail58OK : ∀ i ∈ seedsTail58, Root (↑i) := eachCons seeds58 seedsTail59OK
def seedsTail57 : Cards := [4, 4, 4, 5, 5, 8, 9, 9] :: seedsTail58
theorem seedsTail57OK : ∀ i ∈ seedsTail57, Root (↑i) := eachCons seeds57 seedsTail58OK
def seedsTail56 : Cards := [3, 5, 5, 7, 7, 7, 7, 7] :: seedsTail57
theorem seedsTail56OK : ∀ i ∈ seedsTail56, Root (↑i) := eachCons seeds56 seedsTail57OK
def seedsTail55 : Cards := [3, 3, 5, 5, 5, 9, 9, 9] :: seedsTail56
theorem seedsTail55OK : ∀ i ∈ seedsTail55, Root (↑i) := eachCons seeds55 seedsTail56OK
def seedsTail54 : Cards := [3, 3, 5, 7, 7, 7, 7, 9] :: seedsTail55
theorem seedsTail54OK : ∀ i ∈ seedsTail54, Root (↑i) := eachCons seeds54 seedsTail55OK
def seedsTail53 : Cards := [3, 3, 4, 7, 7, 8, 8, 8] :: seedsTail54
theorem seedsTail53OK : ∀ i ∈ seedsTail53, Root (↑i) := eachCons seeds53 seedsTail54OK
def seedsTail52 : Cards := [3, 4, 4, 5, 5, 9, 9, 9] :: seedsTail53
theorem seedsTail52OK : ∀ i ∈ seedsTail52, Root (↑i) := eachCons seeds52 seedsTail53OK
def seedsTail51 : Cards := [4, 4, 5, 5, 5, 7, 9, 9] :: seedsTail52
theorem seedsTail51OK : ∀ i ∈ seedsTail51, Root (↑i) := eachCons seeds51 seedsTail52OK
def seedsTail50 : Cards := [3, 4, 4, 4, 7, 8, 9, 9] :: seedsTail51
theorem seedsTail50OK : ∀ i ∈ seedsTail50, Root (↑i) := eachCons seeds50 seedsTail51OK
def seedsTail49 : Cards := [3, 5, 5, 5, 5, 7, 9, 9] :: seedsTail50
theorem seedsTail49OK : ∀ i ∈ seedsTail49, Root (↑i) := eachCons seeds49 seedsTail50OK
def seedsTail48 : Cards := [4, 4, 4, 4, 5, 9, 9, 9] :: seedsTail49
theorem seedsTail48OK : ∀ i ∈ seedsTail48, Root (↑i) := eachCons seeds48 seedsTail49OK
def seedsTail47 : Cards := [3, 3, 4, 8, 8, 8, 8] :: seedsTail48
theorem seedsTail47OK : ∀ i ∈ seedsTail47, Root (↑i) := eachCons seeds47 seedsTail48OK
def seedsTail46 : Cards := [3, 3, 4, 7, 7, 9, 9] :: seedsTail47
theorem seedsTail46OK : ∀ i ∈ seedsTail46, Root (↑i) := eachCons seeds46 seedsTail47OK
def seedsTail45 : Cards := [4, 5, 5, 5, 5, 9, 9] :: seedsTail46
theorem seedsTail45OK : ∀ i ∈ seedsTail45, Root (↑i) := eachCons seeds45 seedsTail46OK
def seedsTail44 : Cards := [4, 4, 5, 5, 8, 8, 8] :: seedsTail45
theorem seedsTail44OK : ∀ i ∈ seedsTail44, Root (↑i) := eachCons seeds44 seedsTail45OK
def seedsTail43 : Cards := [3, 3, 5, 5, 8, 9, 9] :: seedsTail44
theorem seedsTail43OK : ∀ i ∈ seedsTail43, Root (↑i) := eachCons seeds43 seedsTail44OK
def seedsTail42 : Cards := [3, 3, 5, 7, 8, 8, 8] :: seedsTail43
theorem seedsTail42OK : ∀ i ∈ seedsTail42, Root (↑i) := eachCons seeds42 seedsTail43OK
def seedsTail41 : Cards := [3, 3, 4, 7, 8, 8, 9] :: seedsTail42
theorem seedsTail41OK : ∀ i ∈ seedsTail41, Root (↑i) := eachCons seeds41 seedsTail42OK
def seedsTail40 : Cards := [4, 5, 5, 7, 7, 7, 7] :: seedsTail41
theorem seedsTail40OK : ∀ i ∈ seedsTail40, Root (↑i) := eachCons seeds40 seedsTail41OK
def seedsTail39 : Cards := [3, 4, 4, 7, 8, 8, 8] :: seedsTail40
theorem seedsTail39OK : ∀ i ∈ seedsTail39, Root (↑i) := eachCons seeds39 seedsTail40OK
def seedsTail38 : Cards := [4, 4, 5, 5, 7, 8, 9] :: seedsTail39
theorem seedsTail38OK : ∀ i ∈ seedsTail38, Root (↑i) := eachCons seeds38 seedsTail39OK
def seedsTail37 : Cards := [4, 4, 4, 5, 8, 8, 9] :: seedsTail38
theorem seedsTail37OK : ∀ i ∈ seedsTail37, Root (↑i) := eachCons seeds37 seedsTail38OK
def seedsTail36 : Cards := [4, 4, 4, 5, 7, 9, 9] :: seedsTail37
theorem seedsTail36OK : ∀ i ∈ seedsTail36, Root (↑i) := eachCons seeds36 seedsTail37OK
def seedsTail35 : Cards := [3, 5, 5, 7, 7, 7, 8] :: seedsTail36
theorem seedsTail35OK : ∀ i ∈ seedsTail35, Root (↑i) := eachCons seeds35 seedsTail36OK
def seedsTail34 : Cards := [3, 3, 4, 5, 9, 9, 9] :: seedsTail35
theorem seedsTail34OK : ∀ i ∈ seedsTail34, Root (↑i) := eachCons seeds34 seedsTail35OK
def seedsTail33 : Cards := [3, 3, 5, 7, 7, 8, 9] :: seedsTail34
theorem seedsTail33OK : ∀ i ∈ seedsTail33, Root (↑i) := eachCons seeds33 seedsTail34OK
def seedsTail32 : Cards := [3, 4, 5, 5, 7, 9, 9] :: seedsTail33
theorem seedsTail32OK : ∀ i ∈ seedsTail32, Root (↑i) := eachCons seeds32 seedsTail33OK
def seedsTail31 : Cards := [4, 5, 5, 5, 7, 7, 9] :: seedsTail32
theorem seedsTail31OK : ∀ i ∈ seedsTail31, Root (↑i) := eachCons seeds31 seedsTail32OK
def seedsTail30 : Cards := [3, 4, 4, 4, 9, 9, 9] :: seedsTail31
theorem seedsTail30OK : ∀ i ∈ seedsTail30, Root (↑i) := eachCons seeds30 seedsTail31OK
def seedsTail29 : Cards := [3, 4, 4, 5, 8, 9, 9] :: seedsTail30
theorem seedsTail29OK : ∀ i ∈ seedsTail29, Root (↑i) := eachCons seeds29 seedsTail30OK
def seedsTail28 : Cards := [3, 4, 7, 7, 7, 7, 7] :: seedsTail29
theorem seedsTail28OK : ∀ i ∈ seedsTail28, Root (↑i) := eachCons seeds28 seedsTail29OK
def seedsTail27 : Cards := [3, 3, 4, 8, 9, 9] :: seedsTail28
theorem seedsTail27OK : ∀ i ∈ seedsTail27, Root (↑i) := eachCons seeds27 seedsTail28OK
def seedsTail26 : Cards := [3, 4, 5, 8, 8, 8] :: seedsTail27
theorem seedsTail26OK : ∀ i ∈ seedsTail26, Root (↑i) := eachCons seeds26 seedsTail27OK
def seedsTail25 : Cards := [3, 5, 5, 5, 9, 9] :: seedsTail26
theorem seedsTail25OK : ∀ i ∈ seedsTail25, Root (↑i) := eachCons seeds25 seedsTail26OK
def seedsTail24 : Cards := [4, 4, 5, 7, 7, 9] :: seedsTail25
theorem seedsTail24OK : ∀ i ∈ seedsTail24, Root (↑i) := eachCons seeds24 seedsTail25OK
def seedsTail23 : Cards := [3, 3, 5, 7, 9, 9] :: seedsTail24
theorem seedsTail23OK : ∀ i ∈ seedsTail23, Root (↑i) := eachCons seeds23 seedsTail24OK
def seedsTail22 : Cards := [3, 4, 5, 7, 8, 9] :: seedsTail23
theorem seedsTail22OK : ∀ i ∈ seedsTail22, Root (↑i) := eachCons seeds22 seedsTail23OK
def seedsTail21 : Cards := [4, 5, 5, 5, 8, 9] :: seedsTail22
theorem seedsTail21OK : ∀ i ∈ seedsTail21, Root (↑i) := eachCons seeds21 seedsTail22OK
def seedsTail20 : Cards := [3, 4, 4, 7, 9, 9] :: seedsTail21
theorem seedsTail20OK : ∀ i ∈ seedsTail20, Root (↑i) := eachCons seeds20 seedsTail21OK
def seedsTail19 : Cards := [3, 4, 4, 8, 8, 9] :: seedsTail20
theorem seedsTail19OK : ∀ i ∈ seedsTail19, Root (↑i) := eachCons seeds19 seedsTail20OK
def seedsTail18 : Cards := [4, 4, 5, 5, 9, 9] :: seedsTail19
theorem seedsTail18OK : ∀ i ∈ seedsTail18, Root (↑i) := eachCons seeds18 seedsTail19OK
def seedsTail17 : Cards := [3, 4, 7, 7, 7, 8] :: seedsTail18
theorem seedsTail17OK : ∀ i ∈ seedsTail17, Root (↑i) := eachCons seeds17 seedsTail18OK
def seedsTail16 : Cards := [3, 5, 5, 7, 8, 8] :: seedsTail17
theorem seedsTail16OK : ∀ i ∈ seedsTail16, Root (↑i) := eachCons seeds16 seedsTail17OK
def seedsTail15 : Cards := [3, 5, 5, 7, 7, 9] :: seedsTail16
theorem seedsTail15OK : ∀ i ∈ seedsTail15, Root (↑i) := eachCons seeds15 seedsTail16OK
def seedsTail14 : Cards := [4, 4, 5, 7, 8, 8] :: seedsTail15
theorem seedsTail14OK : ∀ i ∈ seedsTail14, Root (↑i) := eachCons seeds14 seedsTail15OK
def seedsTail13 : Cards := [4, 5, 5, 7, 7, 8] :: seedsTail14
theorem seedsTail13OK : ∀ i ∈ seedsTail13, Root (↑i) := eachCons seeds13 seedsTail14OK
def seedsTail12 : Cards := [3, 3, 5, 8, 8, 9] :: seedsTail13
theorem seedsTail12OK : ∀ i ∈ seedsTail12, Root (↑i) := eachCons seeds12 seedsTail13OK
def seedsTail11 : Cards := [3, 4, 5, 9, 9] :: seedsTail12
theorem seedsTail11OK : ∀ i ∈ seedsTail11, Root (↑i) := eachCons seeds11 seedsTail12OK
def seedsTail10 : Cards := [4, 4, 5, 8, 9] :: seedsTail11
theorem seedsTail10OK : ∀ i ∈ seedsTail10, Root (↑i) := eachCons seeds10 seedsTail11OK
def seedsTail9 : Cards := [3, 4, 7, 7, 9] :: seedsTail10
theorem seedsTail9OK : ∀ i ∈ seedsTail9, Root (↑i) := eachCons seeds9 seedsTail10OK
def seedsTail8 : Cards := [3, 5, 7, 7, 8] :: seedsTail9
theorem seedsTail8OK : ∀ i ∈ seedsTail8, Root (↑i) := eachCons seeds8 seedsTail9OK
def seedsTail7 : Cards := [4, 5, 7, 7, 7] :: seedsTail8
theorem seedsTail7OK : ∀ i ∈ seedsTail7, Root (↑i) := eachCons seeds7 seedsTail8OK
def seedsTail6 : Cards := [4, 5, 5, 8, 8] :: seedsTail7
theorem seedsTail6OK : ∀ i ∈ seedsTail6, Root (↑i) := eachCons seeds6 seedsTail7OK
def seedsTail5 : Cards := [4, 5, 5, 7, 9] :: seedsTail6
theorem seedsTail5OK : ∀ i ∈ seedsTail5, Root (↑i) := eachCons seeds5 seedsTail6OK
def seedsTail4 : Cards := [3, 5, 5, 8, 9] :: seedsTail5
theorem seedsTail4OK : ∀ i ∈ seedsTail4, Root (↑i) := eachCons seeds4 seedsTail5OK
def seedsTail3 : Cards := [4, 5, 7, 8] :: seedsTail4
theorem seedsTail3OK : ∀ i ∈ seedsTail3, Root (↑i) := eachCons seeds3 seedsTail4OK
def seedsTail2 : Cards := [3, 5, 8, 8] :: seedsTail3
theorem seedsTail2OK : ∀ i ∈ seedsTail2, Root (↑i) := eachCons seeds2 seedsTail3OK
def seedsTail1 : Cards := [3, 5, 7, 9] :: seedsTail2
theorem seedsTail1OK : ∀ i ∈ seedsTail1, Root (↑i) := eachCons seeds1 seedsTail2OK
theorem seedsOK : ∀ i ∈ seeds, Root (↑i) := eachCons seeds0 seedsTail1OK
def loops : Cards := [[4, 7, 7], [5, 5, 8], [3, 5, 8, 8], [4, 4, 8, 8], [4, 5, 7, 8], [5, 5, 7, 7], [3, 5, 7, 9], [3, 3, 9, 9], [3, 4, 8, 9], [3, 5, 5, 8, 9], [3, 4, 7, 7, 9], [4, 5, 5, 8, 8], [4, 4, 5, 8, 9], [3, 5, 7, 7, 8], [3, 4, 5, 9, 9], [4, 5, 5, 7, 9], [4, 4, 4, 9, 9], [4, 4, 7, 7, 8], [3, 3, 8, 8, 8], [4, 4, 5, 5, 9, 9], [5, 5, 5, 5, 7, 9], [4, 4, 4, 7, 8, 9], [3, 3, 5, 8, 8, 9], [3, 4, 4, 7, 9, 9], [4, 4, 5, 7, 7, 9], [3, 5, 5, 7, 8, 8], [3, 4, 5, 8, 8, 8], [3, 3, 7, 7, 8, 8], [4, 5, 5, 5, 8, 9], [3, 4, 5, 7, 8, 9], [3, 3, 7, 7, 7, 9], [3, 4, 7, 7, 7, 8], [3, 5, 5, 7, 7, 7, 8], [3, 3, 5, 7, 8, 8, 8], [3, 3, 4, 8, 8, 8, 8], [5, 5, 5, 5, 5, 8, 9], [3, 3, 3, 8, 8, 8, 9], [4, 5, 5, 5, 5, 9, 9], [4, 4, 4, 7, 7, 7, 9], [3, 3, 7, 7, 7, 7, 8], [4, 4, 5, 5, 7, 8, 9], [4, 4, 4, 4, 8, 9, 9], [3, 4, 4, 4, 9, 9, 9], [4, 4, 4, 5, 7, 9, 9], [4, 5, 5, 5, 7, 7, 9], [4, 4, 4, 4, 5, 9, 9, 9], [3, 4, 4, 4, 7, 8, 9, 9], [4, 4, 5, 5, 5, 7, 9, 9], [3, 3, 5, 7, 7, 7, 8, 8], [3, 3, 7, 7, 7, 7, 7, 7], [3, 3, 3, 7, 8, 8, 8, 8], [5, 5, 5, 5, 5, 5, 9, 9], [4, 4, 4, 4, 4, 7, 9, 9, 9], [3, 3, 4, 4, 7, 8, 8, 8, 9], [3, 3, 3, 7, 7, 7, 8, 8, 8], [4, 4, 4, 5, 5, 5, 9, 9, 9], [6]]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops0 : Ring (↑([4, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 4, 7]) (J:=[3, 3, 3, 3, 3, 3]) (replacement [35, 37, 37, 40, 32, 35] [111, 112, 120, 121, 105, 106])
    [3297, 5, 3076, 3202, 3074, 3296, 2, 0, 3072] 2 [4, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops1 : Ring (↑([5, 5, 8] : List ℕ)) := by
  exact chain (I:=[8, 5, 5]) (J:=[3, 3, 3, 3, 3, 3]) (replacement [37, 40, 32, 35, 35, 37] [120, 121, 105, 106, 111, 112])
    [3329, 5, 3076, 3234, 3074, 3232, 2, 0, 3072] 0 [5, 5, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops2 : Ring (↑([3, 5, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 8, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 43, 35, 37, 37, 42] [129, 130, 111, 112, 126, 127])
    [3233, 5, 3076, 3330, 3074, 3328, 2, 0, 0, 3072, 3168, 3074] 0 [3, 5, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops3 : Ring (↑([4, 4, 8, 8] : List ℕ)) := by
  exact chain (I:=[8, 4, 4, 8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 39, 39, 43, 32, 37] [117, 118, 129, 130, 111, 112])
    [3329, 5, 3076, 3202, 3074, 3206, 3074, 3328, 2, 0, 0, 3072] 2 [4, 4, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops4 : Ring (↑([4, 5, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 8, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 41, 35, 42, 42, 43] [123, 124, 126, 127, 129, 130])
    [3233, 5, 3076, 3330, 3074, 3296, 2, 0, 0, 3072, 3202, 3074] 4 [4, 5, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops5 : Ring (↑([5, 5, 7, 7] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 42, 42, 43, 35, 37] [126, 127, 129, 130, 111, 112])
    [3233, 5, 3076, 3298, 3074, 3296, 2, 0, 0, 3072, 3232, 3074] 2 [5, 5, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops6 : Ring (↑([3, 5, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 7, 9, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 43, 37, 41, 35, 42] [129, 130, 123, 124, 126, 127])
    [3233, 5, 3076, 3298, 3074, 3360, 2, 0, 0, 3072, 3170, 3074] 0 [3, 5, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops7 : Ring (↑([3, 3, 9, 9] : List ℕ)) := by
  exact chain (I:=[9, 3, 9, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 43, 37, 39, 32, 42] [129, 130, 117, 118, 126, 127])
    [3361, 5, 3076, 3170, 3074, 289, 0, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops8 : Ring (↑([3, 4, 8, 9] : List ℕ)) := by
  exact chain (I:=[8, 3, 9, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [32, 41, 37, 42, 42, 43] [123, 124, 126, 127, 129, 130])
    [3329, 5, 3076, 3170, 3074, 289, 0, 3072, 3, 3074, 3202, 3074] 4 [3, 4, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops9 : Ring (↑([3, 5, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 8, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 41, 35, 46, 44, 44] [123, 124, 138, 139, 133, 134])
    [3233, 5, 3076, 3362, 3074, 3328, 2, 0, 0, 3072, 3170, 3074, 3233, 5, 3076] 2 [3, 5, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops10 : Ring (↑([3, 4, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 46, 42, 44, 40, 45] [138, 139, 132, 133, 135, 136])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 4, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops11 : Ring (↑([4, 5, 5, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 45, 45, 46, 43, 44] [135, 136, 138, 139, 132, 133])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3328, 2, 3072, 3232, 3074, 3234, 3074] 2 [4, 5, 5, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops12 : Ring (↑([4, 4, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 9, 4, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [43, 45, 45, 46, 40, 43] [135, 136, 138, 139, 129, 130])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3360, 2, 3072, 3200, 3074, 3232, 3074] 2 [4, 4, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops13 : Ring (↑([3, 5, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[7, 5, 7, 3, 8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [32, 37, 37, 46, 41, 44] [111, 112, 138, 139, 132, 133])
    [3297, 5, 3076, 3234, 3074, 3302, 3074, 3168, 3074, 257, 0, 0, 3072, 5, 3076] 2 [3, 5, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops14 : Ring (↑([3, 4, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 9, 3, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 44, 35, 37, 37, 46] [133, 134, 111, 112, 138, 139])
    [3233, 5, 3076, 3362, 3074, 3360, 2, 0, 0, 3072, 3168, 3074, 3201, 5, 3076] 4 [3, 4, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops15 : Ring (↑([4, 5, 5, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 45, 45, 46, 40, 42] [135, 136, 138, 139, 126, 127])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3296, 3074, 3232, 2, 3072, 3232, 3074] 2 [4, 5, 5, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops16 : Ring (↑([4, 4, 4, 9, 9] : List ℕ)) := by
  exact chain (I:=[9, 4, 4, 4, 9]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [39, 41, 41, 46, 32, 39] [123, 124, 138, 139, 117, 118])
    [3361, 5, 3076, 3202, 3074, 3206, 3074, 3208, 3074, 3360, 2, 0, 0, 0, 3072] 2 [4, 4, 4, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops17 : Ring (↑([4, 4, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[7, 4, 7, 4, 8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [39, 40, 37, 41, 41, 46] [120, 121, 123, 124, 138, 139])
    [3297, 5, 3076, 3202, 3074, 3302, 3074, 3208, 3074, 3330, 2, 0, 0, 0, 3072] 4 [4, 4, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops18 : Ring (↑([3, 3, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[8, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 40, 32, 35, 35, 46] [120, 121, 105, 106, 138, 139])
    [3329, 5, 3076, 3330, 3074, 3328, 2, 0, 3072, 3172, 3074, 3169, 7, 6, 3072] 4 [3, 3, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops19 : Ring (↑([4, 4, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 48, 48, 49, 46, 47] [144, 145, 147, 148, 141, 142])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 4, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops20 : Ring (↑([5, 5, 5, 5, 7, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 7, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 48, 48, 49, 46, 47] [144, 145, 147, 148, 141, 142])
    [3233, 5, 3076, 3234, 3074, 3296, 2, 0, 0, 3072, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [5, 5, 5, 5, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops21 : Ring (↑([4, 4, 4, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 8, 4, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 47, 45, 48, 48, 49] [141, 142, 144, 145, 147, 148])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3328, 3074, 3200, 2, 3072, 3297, 3, 3074, 3202, 3074] 4 [4, 4, 4, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops22 : Ring (↑([3, 3, 5, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 9, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [35, 49, 42, 43, 37, 41] [147, 148, 129, 130, 123, 124])
    [3233, 5, 3076, 3362, 3074, 3328, 2, 0, 0, 3072, 3330, 3074, 3172, 3074, 3169, 7, 6, 3072] 0 [3, 3, 5, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops23 : Ring (↑([3, 4, 4, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 4, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 45, 40, 48] [147, 148, 136, 137, 144, 145])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3360, 3074, 3200, 2, 3072, 3297, 3, 3074, 3168, 3074] 0 [3, 4, 4, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops24 : Ring (↑([4, 4, 5, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 7, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [42, 45, 45, 48, 48, 49] [135, 136, 144, 145, 147, 148])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3232, 3074, 3296, 2, 3072, 3296, 2, 3072, 3200, 3074] 4 [4, 4, 5, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops25 : Ring (↑([3, 5, 5, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 5, 8, 8, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 47, 42, 48] [147, 148, 141, 142, 144, 145])
    [3233, 5, 3076, 3234, 3074, 3328, 2, 0, 0, 3072, 3328, 2, 3072, 3296, 2, 3072, 3170, 3074] 0 [3, 5, 5, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops26 : Ring (↑([3, 4, 5, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[8, 4, 8, 3, 5, 8]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [41, 41, 37, 49, 44, 44] [124, 125, 147, 148, 133, 134])
    [3329, 5, 3076, 3202, 3074, 3334, 3074, 3176, 3074, 3233, 11, 3082, 3329, 11, 9, 7, 5, 3076] 2 [3, 4, 5, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops27 : Ring (↑([3, 3, 7, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[7, 3, 8, 8, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 45, 42, 48] [147, 148, 136, 137, 144, 145])
    [3297, 5, 3076, 3170, 3074, 257, 0, 3072, 3, 3074, 3329, 3, 3074, 3297, 3, 3074, 3168, 3074] 0 [3, 3, 7, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops28 : Ring (↑([4, 5, 5, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 8, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 48, 48, 49, 42, 45] [144, 145, 147, 148, 135, 136])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3232, 3074, 3328, 2, 3072, 3232, 2, 3072, 3232, 3074] 2 [4, 5, 5, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops29 : Ring (↑([3, 4, 5, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 9, 7, 3, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [40, 43, 43, 49, 47, 47] [129, 130, 147, 148, 142, 143])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3360, 2, 3072, 3296, 3074, 3168, 3074, 3233, 5, 3076] 2 [3, 4, 5, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops30 : Ring (↑([3, 3, 7, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[7, 7, 9, 3, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [32, 37, 37, 45, 45, 49] [111, 112, 135, 136, 147, 148])
    [3297, 5, 3076, 3298, 3074, 3366, 3074, 3168, 3074, 3169, 11, 10, 3072, 3296, 2, 0, 0, 3072] 4 [3, 3, 7, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops31 : Ring (↑([3, 4, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [48, 49, 45, 47, 43, 48] [147, 148, 141, 142, 144, 145])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 4, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops32 : Ring (↑([3, 5, 5, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[5, 5, 7, 8, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 48, 50, 46, 51] [156, 157, 150, 151, 153, 154])
    [3233, 5, 3076, 3234, 3074, 3296, 2, 0, 0, 3072, 3328, 2, 0, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 5, 5, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops33 : Ring (↑([3, 3, 5, 7, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 7, 8, 3, 8, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 47, 47, 44, 51] [156, 157, 142, 143, 153, 154])
    [3233, 5, 3076, 3298, 3074, 3328, 2, 0, 0, 3072, 3168, 3074, 3329, 5, 3076, 3329, 5, 3, 3074, 3168, 3074] 0 [3, 3, 5, 7, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops34 : Ring (↑([3, 3, 4, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[4, 8, 8, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 47, 48, 43, 51] [156, 157, 144, 145, 153, 154])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3328, 2, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 4, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops35 : Ring (↑([5, 5, 5, 5, 5, 8, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 8, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 51, 51, 52, 49, 50] [153, 154, 156, 157, 150, 151])
    [3233, 5, 3076, 3234, 3074, 3328, 2, 0, 0, 3072, 3232, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [5, 5, 5, 5, 5, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops36 : Ring (↑([3, 3, 3, 8, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[8, 3, 8, 8, 9, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 44, 44, 52, 42, 43] [132, 133, 156, 157, 129, 130])
    [3329, 5, 3076, 3170, 3074, 257, 0, 3072, 3, 3074, 3328, 3074, 3362, 2, 3072, 3168, 3074, 3169, 7, 6, 3072] 2 [3, 3, 3, 8, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops37 : Ring (↑([4, 5, 5, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 5, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 51, 51, 52, 49, 50] [153, 154, 156, 157, 150, 151])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3232, 3074, 3232, 2, 3072, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 5, 5, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops38 : Ring (↑([4, 4, 4, 7, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 4, 7, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 50, 48, 51, 51, 52] [150, 151, 153, 154, 156, 157])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3296, 3074, 3200, 2, 3072, 3297, 3, 3074, 3297, 3, 3074, 3202, 3074] 4 [4, 4, 4, 7, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops39 : Ring (↑([3, 3, 7, 7, 7, 7, 8] : List ℕ)) := by
  exact chain (I:=[7, 3, 7, 8, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 52, 48, 50, 46, 51] [156, 157, 150, 151, 153, 154])
    [3297, 5, 3076, 3170, 3074, 225, 0, 3072, 3, 3074, 3329, 3, 1, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 7, 7, 7, 7, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops40 : Ring (↑([4, 4, 5, 5, 7, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 51, 51, 52, 49, 50] [153, 154, 156, 157, 150, 151])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3296, 2, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3234, 3074] 2 [4, 4, 5, 5, 7, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops41 : Ring (↑([4, 4, 4, 4, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[8, 9, 9, 4, 4, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [37, 40, 32, 35, 35, 52] [120, 121, 105, 106, 156, 157])
    [3329, 5, 3076, 3362, 3074, 3360, 2, 0, 3072, 3204, 3074, 3206, 3074, 3208, 3074, 3200, 2, 0, 9, 5, 3076] 4 [4, 4, 4, 4, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops42 : Ring (↑([3, 4, 4, 4, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 9, 3, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 52, 42, 44, 40, 50] [156, 157, 132, 133, 150, 151])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3360, 3074, 3360, 2, 3072, 3170, 3074, 3201, 5, 3076, 3200, 2, 3072] 0 [3, 4, 4, 4, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops43 : Ring (↑([4, 4, 4, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 7, 9, 4, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [49, 51, 51, 52, 46, 49] [153, 154, 156, 157, 147, 148])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3200, 3074, 3296, 2, 0, 3072, 3360, 2, 3072, 3200, 3074, 3232, 3074] 2 [4, 4, 4, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops44 : Ring (↑([4, 5, 5, 5, 7, 7, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 7, 5, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [47, 49, 45, 50, 50, 52] [147, 148, 150, 151, 156, 157])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3296, 3074, 3232, 2, 3072, 3296, 3074, 3234, 2, 3072, 3234, 2, 3072] 4 [4, 5, 5, 5, 7, 7, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops45 : Ring (↑([4, 4, 4, 4, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 9, 4, 4, 9, 5, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 53, 48, 54, 54, 55] [159, 160, 162, 163, 165, 166])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3360, 3074, 3200, 2, 3072, 3201, 3, 3074, 3360, 2, 3072, 3232, 2, 3072, 3202, 3074] 4 [4, 4, 4, 4, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops46 : Ring (↑([3, 4, 4, 4, 7, 8, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 9, 9, 3, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [53, 55, 45, 47, 43, 53] [165, 166, 141, 142, 159, 160])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3296, 2, 3072, 3360, 3074, 3360, 2, 3072, 3170, 3074, 3201, 5, 3076, 3200, 2, 3072] 0 [3, 4, 4, 4, 7, 8, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops47 : Ring (↑([4, 4, 5, 5, 5, 7, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 5, 7, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [50, 52, 48, 53, 53, 55] [156, 157, 159, 160, 165, 166])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3200, 3074, 3360, 2, 0, 3072, 3232, 3074, 3298, 3074, 3234, 2, 3072, 3234, 2, 3072] 4 [4, 4, 5, 5, 5, 7, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops48 : Ring (↑([3, 3, 5, 7, 7, 7, 8, 8] : List ℕ)) := by
  exact chain (I:=[5, 7, 7, 7, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [44, 46, 42, 47, 47, 55] [138, 139, 141, 142, 165, 166])
    [3233, 5, 3076, 3298, 3074, 3296, 2, 0, 0, 3072, 3296, 3074, 3330, 2, 3072, 3330, 2, 3072, 3168, 3074, 3169, 7, 6, 3072] 4 [3, 3, 5, 7, 7, 7, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops49 : Ring (↑([3, 3, 7, 7, 7, 7, 7, 7] : List ℕ)) := by
  exact chain (I:=[7, 3, 7, 7, 7, 7, 7, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 55, 51, 53, 49, 54] [165, 166, 159, 160, 162, 163])
    [3297, 5, 3076, 3170, 3074, 225, 0, 3072, 3, 3074, 3297, 3, 1, 3072, 3296, 2, 3072, 3296, 3074, 3296, 2, 3072, 3170, 3074] 0 [3, 3, 7, 7, 7, 7, 7, 7] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops50 : Ring (↑([3, 3, 3, 7, 8, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[7, 3, 8, 8, 8, 8, 3, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [45, 55, 48, 49, 42, 47] [165, 166, 147, 148, 141, 142])
    [3297, 5, 3076, 3170, 3074, 257, 0, 3072, 3, 3074, 3329, 3, 3074, 3329, 3, 3074, 3330, 3074, 3172, 3074, 3169, 7, 6, 3072] 0 [3, 3, 3, 7, 8, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops51 : Ring (↑([5, 5, 5, 5, 5, 5, 9, 9] : List ℕ)) := by
  exact chain (I:=[5, 5, 9, 5, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [51, 54, 54, 55, 47, 51] [162, 163, 165, 166, 153, 154])
    [3233, 5, 3076, 3234, 3074, 3360, 2, 0, 0, 3072, 3232, 2, 3072, 3232, 3074, 3360, 2, 0, 3072, 3232, 2, 3072, 3232, 3074] 2 [5, 5, 5, 5, 5, 5, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops52 : Ring (↑([4, 4, 4, 4, 4, 7, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 9, 4, 7, 4, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [56, 56, 46, 50, 50, 58] [169, 170, 150, 151, 174, 175])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3200, 3074, 3360, 2, 0, 3072, 3360, 3074, 3202, 3074, 3298, 2, 3072, 3200, 2, 3072, 3201, 5, 3076] 4 [4, 4, 4, 4, 4, 7, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops53 : Ring (↑([3, 3, 4, 4, 7, 8, 8, 8, 9] : List ℕ)) := by
  exact chain (I:=[4, 8, 7, 4, 9, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 58, 53, 54, 49, 57] [174, 175, 162, 163, 171, 172])
    [3201, 5, 3076, 257, 3072, 3, 1, 3072, 3296, 2, 3072, 3200, 3074, 3360, 2, 0, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 4, 4, 7, 8, 8, 8, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops54 : Ring (↑([3, 3, 3, 7, 7, 7, 8, 8, 8] : List ℕ)) := by
  exact chain (I:=[7, 3, 7, 7, 8, 8, 3, 8, 3]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [57, 58, 53, 54, 49, 57] [174, 175, 162, 163, 171, 172])
    [3297, 5, 3076, 3170, 3074, 225, 0, 3072, 3, 3074, 3297, 3, 1, 3072, 3328, 2, 3072, 3328, 3074, 3168, 3074, 257, 3072, 3, 3074, 3168, 3074] 0 [3, 3, 3, 7, 7, 7, 8, 8, 8] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops55 : Ring (↑([4, 4, 4, 5, 5, 5, 9, 9, 9] : List ℕ)) := by
  exact chain (I:=[4, 9, 4, 9, 4, 5, 9, 5, 5]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (replacement [54, 57, 57, 58, 50, 54] [171, 172, 174, 175, 162, 163])
    [3201, 5, 3076, 289, 3072, 3, 1, 3072, 3200, 3074, 3360, 2, 0, 3072, 3200, 3074, 3232, 3074, 3360, 2, 0, 3072, 3232, 2, 3072, 3232, 3074] 2 [4, 4, 4, 5, 5, 5, 9, 9, 9] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem loops56 : Ring (↑([6] : List ℕ)) := by
  exact chain (I:=[6]) (J:=[3, 3]) (replacement [4, 34, 32, 32, 2, 3] [102, 103, 97, 98, 2, 3])
    [3265, 5, 3076] 0 [6] (by decide)
def loopsTail57 : Cards := []
theorem loopsTail57OK : ∀ i ∈ loopsTail57, Ring (↑i) := eachNil
def loopsTail56 : Cards := [6] :: loopsTail57
theorem loopsTail56OK : ∀ i ∈ loopsTail56, Ring (↑i) := eachCons loops56 loopsTail57OK
def loopsTail55 : Cards := [4, 4, 4, 5, 5, 5, 9, 9, 9] :: loopsTail56
theorem loopsTail55OK : ∀ i ∈ loopsTail55, Ring (↑i) := eachCons loops55 loopsTail56OK
def loopsTail54 : Cards := [3, 3, 3, 7, 7, 7, 8, 8, 8] :: loopsTail55
theorem loopsTail54OK : ∀ i ∈ loopsTail54, Ring (↑i) := eachCons loops54 loopsTail55OK
def loopsTail53 : Cards := [3, 3, 4, 4, 7, 8, 8, 8, 9] :: loopsTail54
theorem loopsTail53OK : ∀ i ∈ loopsTail53, Ring (↑i) := eachCons loops53 loopsTail54OK
def loopsTail52 : Cards := [4, 4, 4, 4, 4, 7, 9, 9, 9] :: loopsTail53
theorem loopsTail52OK : ∀ i ∈ loopsTail52, Ring (↑i) := eachCons loops52 loopsTail53OK
def loopsTail51 : Cards := [5, 5, 5, 5, 5, 5, 9, 9] :: loopsTail52
theorem loopsTail51OK : ∀ i ∈ loopsTail51, Ring (↑i) := eachCons loops51 loopsTail52OK
def loopsTail50 : Cards := [3, 3, 3, 7, 8, 8, 8, 8] :: loopsTail51
theorem loopsTail50OK : ∀ i ∈ loopsTail50, Ring (↑i) := eachCons loops50 loopsTail51OK
def loopsTail49 : Cards := [3, 3, 7, 7, 7, 7, 7, 7] :: loopsTail50
theorem loopsTail49OK : ∀ i ∈ loopsTail49, Ring (↑i) := eachCons loops49 loopsTail50OK
def loopsTail48 : Cards := [3, 3, 5, 7, 7, 7, 8, 8] :: loopsTail49
theorem loopsTail48OK : ∀ i ∈ loopsTail48, Ring (↑i) := eachCons loops48 loopsTail49OK
def loopsTail47 : Cards := [4, 4, 5, 5, 5, 7, 9, 9] :: loopsTail48
theorem loopsTail47OK : ∀ i ∈ loopsTail47, Ring (↑i) := eachCons loops47 loopsTail48OK
def loopsTail46 : Cards := [3, 4, 4, 4, 7, 8, 9, 9] :: loopsTail47
theorem loopsTail46OK : ∀ i ∈ loopsTail46, Ring (↑i) := eachCons loops46 loopsTail47OK
def loopsTail45 : Cards := [4, 4, 4, 4, 5, 9, 9, 9] :: loopsTail46
theorem loopsTail45OK : ∀ i ∈ loopsTail45, Ring (↑i) := eachCons loops45 loopsTail46OK
def loopsTail44 : Cards := [4, 5, 5, 5, 7, 7, 9] :: loopsTail45
theorem loopsTail44OK : ∀ i ∈ loopsTail44, Ring (↑i) := eachCons loops44 loopsTail45OK
def loopsTail43 : Cards := [4, 4, 4, 5, 7, 9, 9] :: loopsTail44
theorem loopsTail43OK : ∀ i ∈ loopsTail43, Ring (↑i) := eachCons loops43 loopsTail44OK
def loopsTail42 : Cards := [3, 4, 4, 4, 9, 9, 9] :: loopsTail43
theorem loopsTail42OK : ∀ i ∈ loopsTail42, Ring (↑i) := eachCons loops42 loopsTail43OK
def loopsTail41 : Cards := [4, 4, 4, 4, 8, 9, 9] :: loopsTail42
theorem loopsTail41OK : ∀ i ∈ loopsTail41, Ring (↑i) := eachCons loops41 loopsTail42OK
def loopsTail40 : Cards := [4, 4, 5, 5, 7, 8, 9] :: loopsTail41
theorem loopsTail40OK : ∀ i ∈ loopsTail40, Ring (↑i) := eachCons loops40 loopsTail41OK
def loopsTail39 : Cards := [3, 3, 7, 7, 7, 7, 8] :: loopsTail40
theorem loopsTail39OK : ∀ i ∈ loopsTail39, Ring (↑i) := eachCons loops39 loopsTail40OK
def loopsTail38 : Cards := [4, 4, 4, 7, 7, 7, 9] :: loopsTail39
theorem loopsTail38OK : ∀ i ∈ loopsTail38, Ring (↑i) := eachCons loops38 loopsTail39OK
def loopsTail37 : Cards := [4, 5, 5, 5, 5, 9, 9] :: loopsTail38
theorem loopsTail37OK : ∀ i ∈ loopsTail37, Ring (↑i) := eachCons loops37 loopsTail38OK
def loopsTail36 : Cards := [3, 3, 3, 8, 8, 8, 9] :: loopsTail37
theorem loopsTail36OK : ∀ i ∈ loopsTail36, Ring (↑i) := eachCons loops36 loopsTail37OK
def loopsTail35 : Cards := [5, 5, 5, 5, 5, 8, 9] :: loopsTail36
theorem loopsTail35OK : ∀ i ∈ loopsTail35, Ring (↑i) := eachCons loops35 loopsTail36OK
def loopsTail34 : Cards := [3, 3, 4, 8, 8, 8, 8] :: loopsTail35
theorem loopsTail34OK : ∀ i ∈ loopsTail34, Ring (↑i) := eachCons loops34 loopsTail35OK
def loopsTail33 : Cards := [3, 3, 5, 7, 8, 8, 8] :: loopsTail34
theorem loopsTail33OK : ∀ i ∈ loopsTail33, Ring (↑i) := eachCons loops33 loopsTail34OK
def loopsTail32 : Cards := [3, 5, 5, 7, 7, 7, 8] :: loopsTail33
theorem loopsTail32OK : ∀ i ∈ loopsTail32, Ring (↑i) := eachCons loops32 loopsTail33OK
def loopsTail31 : Cards := [3, 4, 7, 7, 7, 8] :: loopsTail32
theorem loopsTail31OK : ∀ i ∈ loopsTail31, Ring (↑i) := eachCons loops31 loopsTail32OK
def loopsTail30 : Cards := [3, 3, 7, 7, 7, 9] :: loopsTail31
theorem loopsTail30OK : ∀ i ∈ loopsTail30, Ring (↑i) := eachCons loops30 loopsTail31OK
def loopsTail29 : Cards := [3, 4, 5, 7, 8, 9] :: loopsTail30
theorem loopsTail29OK : ∀ i ∈ loopsTail29, Ring (↑i) := eachCons loops29 loopsTail30OK
def loopsTail28 : Cards := [4, 5, 5, 5, 8, 9] :: loopsTail29
theorem loopsTail28OK : ∀ i ∈ loopsTail28, Ring (↑i) := eachCons loops28 loopsTail29OK
def loopsTail27 : Cards := [3, 3, 7, 7, 8, 8] :: loopsTail28
theorem loopsTail27OK : ∀ i ∈ loopsTail27, Ring (↑i) := eachCons loops27 loopsTail28OK
def loopsTail26 : Cards := [3, 4, 5, 8, 8, 8] :: loopsTail27
theorem loopsTail26OK : ∀ i ∈ loopsTail26, Ring (↑i) := eachCons loops26 loopsTail27OK
def loopsTail25 : Cards := [3, 5, 5, 7, 8, 8] :: loopsTail26
theorem loopsTail25OK : ∀ i ∈ loopsTail25, Ring (↑i) := eachCons loops25 loopsTail26OK
def loopsTail24 : Cards := [4, 4, 5, 7, 7, 9] :: loopsTail25
theorem loopsTail24OK : ∀ i ∈ loopsTail24, Ring (↑i) := eachCons loops24 loopsTail25OK
def loopsTail23 : Cards := [3, 4, 4, 7, 9, 9] :: loopsTail24
theorem loopsTail23OK : ∀ i ∈ loopsTail23, Ring (↑i) := eachCons loops23 loopsTail24OK
def loopsTail22 : Cards := [3, 3, 5, 8, 8, 9] :: loopsTail23
theorem loopsTail22OK : ∀ i ∈ loopsTail22, Ring (↑i) := eachCons loops22 loopsTail23OK
def loopsTail21 : Cards := [4, 4, 4, 7, 8, 9] :: loopsTail22
theorem loopsTail21OK : ∀ i ∈ loopsTail21, Ring (↑i) := eachCons loops21 loopsTail22OK
def loopsTail20 : Cards := [5, 5, 5, 5, 7, 9] :: loopsTail21
theorem loopsTail20OK : ∀ i ∈ loopsTail20, Ring (↑i) := eachCons loops20 loopsTail21OK
def loopsTail19 : Cards := [4, 4, 5, 5, 9, 9] :: loopsTail20
theorem loopsTail19OK : ∀ i ∈ loopsTail19, Ring (↑i) := eachCons loops19 loopsTail20OK
def loopsTail18 : Cards := [3, 3, 8, 8, 8] :: loopsTail19
theorem loopsTail18OK : ∀ i ∈ loopsTail18, Ring (↑i) := eachCons loops18 loopsTail19OK
def loopsTail17 : Cards := [4, 4, 7, 7, 8] :: loopsTail18
theorem loopsTail17OK : ∀ i ∈ loopsTail17, Ring (↑i) := eachCons loops17 loopsTail18OK
def loopsTail16 : Cards := [4, 4, 4, 9, 9] :: loopsTail17
theorem loopsTail16OK : ∀ i ∈ loopsTail16, Ring (↑i) := eachCons loops16 loopsTail17OK
def loopsTail15 : Cards := [4, 5, 5, 7, 9] :: loopsTail16
theorem loopsTail15OK : ∀ i ∈ loopsTail15, Ring (↑i) := eachCons loops15 loopsTail16OK
def loopsTail14 : Cards := [3, 4, 5, 9, 9] :: loopsTail15
theorem loopsTail14OK : ∀ i ∈ loopsTail14, Ring (↑i) := eachCons loops14 loopsTail15OK
def loopsTail13 : Cards := [3, 5, 7, 7, 8] :: loopsTail14
theorem loopsTail13OK : ∀ i ∈ loopsTail13, Ring (↑i) := eachCons loops13 loopsTail14OK
def loopsTail12 : Cards := [4, 4, 5, 8, 9] :: loopsTail13
theorem loopsTail12OK : ∀ i ∈ loopsTail12, Ring (↑i) := eachCons loops12 loopsTail13OK
def loopsTail11 : Cards := [4, 5, 5, 8, 8] :: loopsTail12
theorem loopsTail11OK : ∀ i ∈ loopsTail11, Ring (↑i) := eachCons loops11 loopsTail12OK
def loopsTail10 : Cards := [3, 4, 7, 7, 9] :: loopsTail11
theorem loopsTail10OK : ∀ i ∈ loopsTail10, Ring (↑i) := eachCons loops10 loopsTail11OK
def loopsTail9 : Cards := [3, 5, 5, 8, 9] :: loopsTail10
theorem loopsTail9OK : ∀ i ∈ loopsTail9, Ring (↑i) := eachCons loops9 loopsTail10OK
def loopsTail8 : Cards := [3, 4, 8, 9] :: loopsTail9
theorem loopsTail8OK : ∀ i ∈ loopsTail8, Ring (↑i) := eachCons loops8 loopsTail9OK
def loopsTail7 : Cards := [3, 3, 9, 9] :: loopsTail8
theorem loopsTail7OK : ∀ i ∈ loopsTail7, Ring (↑i) := eachCons loops7 loopsTail8OK
def loopsTail6 : Cards := [3, 5, 7, 9] :: loopsTail7
theorem loopsTail6OK : ∀ i ∈ loopsTail6, Ring (↑i) := eachCons loops6 loopsTail7OK
def loopsTail5 : Cards := [5, 5, 7, 7] :: loopsTail6
theorem loopsTail5OK : ∀ i ∈ loopsTail5, Ring (↑i) := eachCons loops5 loopsTail6OK
def loopsTail4 : Cards := [4, 5, 7, 8] :: loopsTail5
theorem loopsTail4OK : ∀ i ∈ loopsTail4, Ring (↑i) := eachCons loops4 loopsTail5OK
def loopsTail3 : Cards := [4, 4, 8, 8] :: loopsTail4
theorem loopsTail3OK : ∀ i ∈ loopsTail3, Ring (↑i) := eachCons loops3 loopsTail4OK
def loopsTail2 : Cards := [3, 5, 8, 8] :: loopsTail3
theorem loopsTail2OK : ∀ i ∈ loopsTail2, Ring (↑i) := eachCons loops2 loopsTail3OK
def loopsTail1 : Cards := [5, 5, 8] :: loopsTail2
theorem loopsTail1OK : ∀ i ∈ loopsTail1, Ring (↑i) := eachCons loops1 loopsTail2OK
theorem loopsOK : ∀ i ∈ loops, Ring (↑i) := eachCons loops0 loopsTail1OK
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem extra : Root (↑([4, 5, 9, 6] : List ℕ)) := by
  exact chain (I:=[5, 9, 6, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) (replacement [38, 41, 35, 42, 42, 43] [123, 124, 126, 127, 129, 130])
    [3233, 5, 3076, 3362, 2, 3072, 3264, 2, 0, 3072, 3202, 3074] 4 [4, 5, 9, 6] (by decide)
def atoms : Cards := [[5, 7], [4, 8], [5, 5, 8], [3, 9], [4, 5, 9], [5, 5, 5, 9], [4, 7, 7], [3, 7, 8], [4, 4, 7, 9], [3, 5, 8, 8], [4, 4, 4, 9, 9], [3, 7, 7, 7], [3, 3, 8, 8, 8]]
def exceptions : Cards := [[4, 5, 9], [3, 5, 7, 7, 7, 7], [3, 4, 7, 8, 8]]
def Generated (I : Bag) := ∃ c ∈ seeds, ∃ J : Bag, Ring J ∧ I = ↑c + J
def Exception (I : Bag) := ∃ c ∈ exceptions, I = ↑c
def Good (I : Bag) := Generated I ∨ Exception I
def Mixed (I : Bag) := ∃ a ∈ I, ∃ b ∈ I, a < b ∧ b < 6

theorem noRing : Ring 0 := by
  unfold Ring Open3
  simp only [Multiset.card_zero,Nat.mul_zero,Multiset.replicate_zero]
  exact Path.empty _ _
theorem Generated.root (h : Generated I) : Root I := by
  obtain ⟨c,hc,K,r,rfl⟩ := h
  exact Root.add (seedsOK _ hc) r
theorem Generated.more (h : Generated I) (k : Ring J) : Generated (I+J) := by
  obtain ⟨c,hc,K,r,rfl⟩ := h
  exact ⟨c,hc,_,r.add k,add_assoc _ _ _⟩

def pick (L : Cards) (a : List ℕ) (i : ℕ) : List ℕ :=
  if h : i < L.length then L[i] else a
theorem pick_mem {L : Cards} {a : List ℕ} (ha : a ∈ L) (i : ℕ) : pick L a i ∈ L := by
  unfold pick
  split
  · exact List.getElem_mem _
  exact ha
def chainOf : List ℕ → List ℕ
  | [] => []
  | i::w => pick loops [6] i ++ chainOf w
def bundle (w : List ℕ) := pick seeds [3,4,8,9] (w.headD 0) ++ chainOf w.tail
theorem chainOfOK (w : List ℕ) : Ring (↑(chainOf w)) := by
  induction w with
  | nil => exact noRing
  | cons i w ih =>
    rw [chainOf,← Multiset.coe_add]
    exact (loopsOK _ (pick_mem (by decide) i)).add ih
theorem bundleOK (w : List ℕ) : Generated (↑(bundle w)) := by
  unfold bundle
  rw [← Multiset.coe_add]
  exact ⟨_,pick_mem (by decide) _,_,chainOfOK _,rfl⟩

def allRows (p : List ℕ → List ℕ → Bool) : Cards → Cards → Bool
  | [], _ => true
  | x::xs, y::ys => p x y && allRows p xs ys
  | _, _ => false
theorem allRowsOK {p : List ℕ → List ℕ → Bool} {xs ys : Cards}
    (h : allRows p xs ys = true) : ∀ x ∈ xs, ∃ y, p x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [allRows,Bool.and_eq_true] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨y,h.1⟩
      exact ih h.2 z hz

def grows (p x w : List ℕ) : Bool := decide ((↑p + ↑x : Bag) = ↑(bundle w))
def startable (x w : List ℕ) : Bool :=
  decide (∀ i ∈ x, ∀ j ∈ x, i < j → 6 ≤ j) ||
    (exceptions.any fun q => decide ((↑x : Bag) = ↑q)) ||
    decide ((↑x : Bag) = ↑(bundle w))
theorem startOK {x w : List ℕ} (h : startable x w = true) (u : Mixed ↑x) : Good ↑x := by
  simp only [startable,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with (hi|he)|h
  · obtain ⟨i,hi',j,hj,v,l⟩ := u
    exact False.elim ((Nat.not_le_of_gt l) (hi i hi' j hj v))
  · exact Or.inr he
  · rw [h]
    exact Or.inl (bundleOK _)

def Line (p : List ℕ) :=
  (∀ b ∈ seeds ++ exceptions, Generated ((↑p : Bag)+↑b)) ∧
  (Mixed (↑p) → Good (↑p)) ∧
  (∀ q ∈ atoms, Mixed ((↑p : Bag)+↑q) → Good ((↑p : Bag)+↑q))
theorem lineOK (p : List ℕ) (D : Cards) (u : List ℕ) (B : Cards)
    (test : allRows (grows p) (seeds ++ exceptions) D = true ∧ startable p u = true ∧
      allRows (fun q w => startable (p++q) w) atoms B = true) :
    Line p := by
  obtain ⟨d,h,b⟩ := test
  refine ⟨?_,startOK h,?_⟩
  · intro c hc
    obtain ⟨w,hw⟩ := allRowsOK d c hc
    rw [show (↑p + ↑c : Bag) = ↑(bundle w) from of_decide_eq_true hw]
    exact bundleOK _
  · intro q hq
    obtain ⟨w,hw⟩ := allRowsOK b q hq
    rw [Multiset.coe_add]
    exact startOK hw
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row0 : Line [5, 7] :=
  lineOK _ [[22], [15], [16], [13], [1, 1], [31], [3, 1], [40], [35], [1, 0], [38], [32], [1, 2], [7, 1], [6, 0], [1, 5], [8, 1], [8, 0], [51], [1, 3], [11, 0], [5, 1], [4, 0], [1, 6], [5, 0], [49], [3, 2], [0, 6], [64], [20, 1], [1, 16], [5, 5], [25, 0], [8, 6], [11, 6], [8, 5], [18, 0], [5, 3], [21, 0], [26, 0], [7, 5], [12, 0], [8, 2], [23, 1], [14, 1], [68], [23, 0], [3, 18], [5, 16], [25, 5], [29, 0], [45, 0], [18, 6], [42, 0], [77], [25, 6], [76], [36, 1], [33, 0], [8, 13], [2, 0, 0], [34, 0], [54, 0], [82], [56, 0], [0, 0, 2], [45, 6], [2, 0, 3], [45, 5], [18, 15], [2, 0, 7], [59, 0], [39, 2], [30, 6], [25, 20], [45, 15], [56, 5], [54, 5], [84], [63, 0], [2, 0, 18], [45, 20], [78, 1], [78, 0], [78, 5], [74, 6], [56, 49], [5], [56], [2, 0]]
    [] [[], [3], [], [1], [5], [], [7], [8], [24], [16], [36], [], [42]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row1 : Line [4, 8] :=
  lineOK _ [[19], [22], [26], [14], [0, 1], [38], [44], [3, 0], [2, 0], [0, 0], [37], [29], [0, 2], [6, 0], [3, 3], [4, 0], [3, 2], [60], [57], [0, 3], [50], [10, 1], [1, 3], [0, 6], [10, 0], [11, 1], [2, 3], [0, 8], [17, 0], [11, 3], [0, 16], [21, 0], [20, 1], [12, 0], [10, 7], [16, 0], [3, 16], [10, 3], [5, 3], [67], [13, 0], [65], [3, 18], [27, 1], [6, 3], [18, 1], [27, 0], [72], [10, 16], [32, 1], [20, 3], [36, 1], [30, 1], [47, 0], [33, 0], [34, 1], [35, 0], [18, 3], [41, 0], [42, 0], [39, 0], [20, 8], [58, 0], [59, 0], [8, 0, 0], [41, 3], [52, 1], [39, 3], [51, 1], [48, 1], [39, 7], [53, 0], [47, 3], [30, 8], [66, 1], [69, 1], [8, 0, 5], [8, 0, 6], [63, 0], [71, 0], [39, 18], [75, 1], [8, 0, 13], [79, 0], [82, 0], [45, 1, 7], [8, 0, 49], [10], [8, 0], [39]]
    [] [[3], [], [6], [0], [10], [21], [], [], [], [26], [], [17], [47]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row2 : Line [5, 5, 8] :=
  lineOK _ [[0, 1], [1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [6, 1], [7, 1], [8, 1], [4, 0], [10, 1], [11, 1], [12, 1], [13, 1], [14, 1], [15, 1], [16, 1], [16, 0], [18, 1], [19, 1], [20, 1], [21, 1], [22, 1], [23, 1], [21, 0], [25, 1], [26, 1], [27, 1], [35, 0], [29, 1], [30, 1], [31, 1], [32, 1], [33, 1], [34, 1], [35, 1], [36, 1], [37, 1], [38, 1], [39, 1], [40, 1], [41, 1], [42, 1], [43, 1], [44, 1], [45, 1], [43, 0], [47, 1], [48, 1], [49, 1], [50, 1], [51, 1], [52, 1], [2, 0, 2], [54, 1], [55, 1], [56, 1], [57, 1], [1, 0, 2], [59, 1], [3, 0, 2], [61, 1], [8, 0, 6], [63, 1], [8, 0, 5], [65, 1], [66, 1], [67, 1], [68, 1], [69, 1], [70, 1], [8, 0, 2], [72, 1], [73, 1], [74, 1], [75, 1], [76, 1], [77, 1], [78, 1], [8, 0, 13], [80, 1], [81, 1], [82, 1], [82, 0], [84, 1], [85, 1], [86, 1], [21], [8, 5], [3, 2]]
    [] [[], [6], [], [4], [21], [], [13], [16], [38], [2, 1], [57], [35], [2, 2]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row3 : Line [3, 9] :=
  lineOK _ [[27], [23], [12], [22], [43], [32], [0, 1], [1, 0], [33], [46], [29], [34], [2, 7], [4, 0], [1, 3], [1, 6], [1, 2], [58], [52], [0, 8], [61], [11, 1], [0, 6], [1, 7], [11, 0], [55], [0, 2], [0, 7], [62], [10, 7], [73], [25, 0], [11, 6], [8, 7], [11, 7], [8, 6], [1, 16], [11, 3], [20, 1], [65], [15, 0], [70], [1, 18], [4, 7], [19, 1], [66], [9, 7], [0, 18], [11, 16], [25, 6], [20, 8], [18, 6], [18, 7], [9, 18], [1, 30], [25, 7], [77], [30, 1], [17, 7], [1, 27], [41, 0], [20, 7], [28, 7], [8, 30], [54, 0], [39, 7], [45, 7], [41, 3], [45, 6], [18, 14], [41, 7], [9, 27], [47, 8], [30, 7], [85], [45, 14], [54, 5], [54, 6], [1, 49], [17, 30], [41, 18], [25, 37], [63, 6], [28, 30], [78, 6], [74, 7], [78, 30], [11], [54], [41]]
    [] [[1], [0], [4], [], [11], [25], [9], [], [20], [12], [30], [], []]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row4 : Line [4, 5, 9] :=
  lineOK _ [[29], [32], [0, 1], [38], [11, 1], [51], [10, 1], [5, 0], [4, 0], [11, 0], [57], [52], [27, 1], [21, 0], [5, 3], [25, 0], [22, 1], [22, 0], [69], [11, 3], [1, 16], [18, 1], [20, 1], [11, 6], [18, 0], [66], [19, 1], [10, 7], [1, 0, 0], [30, 1], [11, 16], [45, 0], [18, 6], [43, 0], [18, 7], [1, 0, 1], [5, 16], [18, 3], [36, 1], [22, 3], [31, 0], [20, 2], [41, 1], [34, 1], [37, 1], [75], [34, 0], [19, 2], [18, 16], [45, 6], [30, 4], [18, 15], [18, 14], [0, 0, 2], [1, 0, 6], [45, 7], [1, 0, 5], [48, 1], [0, 0, 6], [1, 0, 2], [1, 0, 3], [30, 6], [23, 0, 0], [8, 0, 6], [15, 0, 0], [50, 2], [45, 14], [1, 3, 3], [45, 15], [45, 16], [61, 2], [12, 0, 0], [0, 2, 3], [48, 7], [25, 37], [45, 19], [15, 0, 5], [23, 0, 5], [77, 0], [33, 0, 0], [65, 2], [45, 37], [54, 0, 1], [54, 0, 0], [54, 0, 5], [81, 7], [78, 0, 6], [18], [15, 0], [1, 3]]
    [] [[5], [10], [21], [11], [18], [45], [24], [22], [36], [0, 1], [48], [1, 0], [0, 2]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row5 : Line [5, 5, 5, 9] :=
  lineOK _ [[11, 1], [49], [4, 1], [5, 1], [25, 1], [68], [21, 1], [5, 5], [15, 1], [25, 0], [18, 1], [66], [43, 1], [31, 1], [38, 1], [25, 5], [1, 1, 1], [1, 0, 1], [75], [29, 1], [18, 6], [45, 1], [32, 1], [25, 6], [45, 0], [74], [0, 1, 1], [34, 1], [1, 0, 5], [52, 1], [18, 14], [45, 5], [45, 6], [1, 1, 6], [45, 7], [1, 1, 5], [18, 15], [57, 1], [51, 1], [1, 1, 3], [31, 5], [0, 1, 6], [1, 1, 2], [55, 1], [10, 1, 1], [81], [55, 0], [0, 1, 2], [45, 16], [25, 20], [1, 1, 16], [45, 15], [45, 14], [12, 0, 1], [1, 5, 6], [85], [1, 5, 5], [69, 1], [23, 0, 1], [8, 1, 6], [22, 0, 1], [52, 6], [23, 0, 5], [77, 1], [15, 0, 5], [20, 1, 2], [25, 37], [22, 1, 3], [45, 20], [45, 19], [27, 1, 6], [33, 0, 1], [19, 1, 2], [69, 7], [25, 51], [45, 37], [15, 5, 5], [23, 5, 5], [77, 5], [54, 0, 1], [41, 1, 2], [45, 51], [54, 1, 5], [54, 0, 5], [54, 5, 5], [55, 51], [78, 5, 6], [45], [15, 5], [22, 1]]
    [] [[], [21], [], [25], [45], [], [31], [1, 1], [51], [4, 1], [69], [1, 5], [12, 1]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row6 : Line [4, 7, 7] :=
  lineOK _ [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0], [6, 0], [7, 0], [8, 0], [9, 0], [10, 0], [11, 0], [12, 0], [13, 0], [14, 0], [15, 0], [16, 0], [17, 0], [18, 0], [19, 0], [20, 0], [21, 0], [22, 0], [23, 0], [24, 0], [25, 0], [26, 0], [27, 0], [28, 0], [29, 0], [30, 0], [31, 0], [32, 0], [33, 0], [34, 0], [35, 0], [36, 0], [37, 0], [38, 0], [39, 0], [40, 0], [41, 0], [42, 0], [43, 0], [44, 0], [45, 0], [46, 0], [47, 0], [48, 0], [49, 0], [50, 0], [51, 0], [52, 0], [53, 0], [54, 0], [55, 0], [56, 0], [57, 0], [58, 0], [59, 0], [60, 0], [61, 0], [62, 0], [63, 0], [64, 0], [65, 0], [66, 0], [67, 0], [68, 0], [69, 0], [70, 0], [71, 0], [72, 0], [73, 0], [74, 0], [75, 0], [76, 0], [77, 0], [78, 0], [79, 0], [80, 0], [81, 0], [82, 0], [83, 0], [84, 0], [85, 0], [86, 0], [24], [64], [60]]
    [] [[7], [], [13], [9], [24], [31], [], [17], [], [2, 0], [], [28], [53]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row7 : Line [3, 7, 8] :=
  lineOK _ [[41], [33], [42], [2, 0], [1, 2], [4, 0], [3, 2], [8, 0], [59], [58], [1, 3], [0, 6], [1, 18], [16, 0], [26, 0], [8, 6], [8, 2], [71], [20, 1], [65], [27, 0], [22, 1], [12, 0], [8, 7], [22, 0], [23, 1], [3, 18], [70], [79], [20, 2], [20, 8], [1, 0, 1], [43, 0], [1, 27], [27, 6], [8, 13], [29, 0], [22, 3], [0, 0, 1], [47, 0], [35, 0], [9, 18], [8, 18], [23, 2], [39, 1], [32, 1], [17, 7], [80], [30, 4], [1, 1, 6], [0, 0, 8], [11, 0, 1], [61, 1], [17, 18], [8, 30], [1, 1, 7], [82], [50, 1], [9, 27], [8, 27], [53, 0], [0, 0, 7], [17, 30], [8, 39], [63, 0], [0, 0, 18], [11, 1, 6], [72, 0], [25, 0, 1], [1, 1, 16], [53, 7], [28, 18], [39, 18], [50, 7], [25, 1, 6], [18, 1, 6], [78, 1], [63, 6], [8, 49], [28, 27], [53, 18], [45, 1, 6], [78, 2], [28, 39], [78, 13], [55, 1, 6], [78, 39], [22], [63], [53]]
    [] [[8], [], [16], [], [22], [1, 1], [17], [], [0, 0], [42], [50], [], []]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row8 : Line [4, 4, 7, 9] :=
  lineOK _ [[50], [11, 0], [1, 3], [10, 0], [20, 1], [18, 0], [5, 3], [24, 0], [22, 0], [20, 0], [3, 16], [1, 16], [20, 2], [38, 0], [37, 0], [32, 0], [0, 0, 1], [0, 0, 0], [5, 16], [20, 3], [30, 0], [36, 1], [29, 0], [34, 0], [36, 0], [18, 6], [22, 3], [20, 8], [9, 0, 0], [30, 4], [20, 16], [51, 0], [52, 0], [0, 0, 6], [30, 6], [4, 0, 0], [48, 0], [36, 3], [57, 0], [0, 0, 3], [5, 0, 0], [0, 0, 8], [0, 0, 2], [61, 1], [38, 3], [18, 15], [61, 0], [41, 3], [36, 16], [66, 0], [0, 0, 16], [69, 0], [48, 6], [65, 0], [23, 0, 0], [52, 6], [15, 0, 0], [48, 4], [27, 0, 0], [12, 0, 0], [19, 0, 0], [73, 0], [46, 0, 0], [33, 0, 0], [1, 0, 0, 0], [27, 0, 3], [69, 6], [19, 0, 3], [75, 0], [48, 15], [19, 0, 7], [41, 0, 0], [65, 3], [61, 16], [75, 6], [69, 15], [1, 0, 0, 5], [1, 0, 0, 6], [54, 0, 0], [58, 0, 0], [47, 0, 8], [75, 15], [8, 0, 0, 6], [62, 0, 0], [77, 0, 0], [45, 6, 14], [1, 0, 0, 49], [36], [1, 0, 0], [19, 0]]
    [] [[24], [], [38], [20], [36], [51], [], [0, 0], [], [1, 3], [], [9, 0], [65]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row9 : Line [3, 5, 8, 8] :=
  lineOK _ [[0, 2], [1, 2], [2, 2], [3, 2], [12, 1], [22, 1], [26, 1], [16, 0], [8, 2], [12, 0], [19, 1], [27, 1], [12, 2], [2, 0, 1], [39, 1], [33, 1], [42, 1], [42, 0], [29, 1], [19, 2], [20, 2], [0, 1, 1], [41, 1], [23, 2], [0, 0, 1], [43, 1], [47, 1], [27, 2], [59, 0], [0, 1, 8], [30, 2], [4, 0, 1], [0, 1, 6], [33, 2], [0, 1, 7], [59, 1], [50, 1], [0, 1, 3], [1, 1, 3], [39, 2], [8, 0, 1], [41, 2], [42, 2], [2, 1, 7], [2, 1, 3], [11, 1, 1], [2, 0, 7], [47, 2], [0, 1, 16], [23, 1, 1], [50, 2], [20, 1, 1], [10, 1, 7], [2, 0, 18], [54, 2], [4, 1, 7], [63, 1], [11, 1, 3], [1, 0, 18], [59, 2], [3, 0, 18], [61, 2], [1, 0, 27], [63, 2], [8, 0, 13], [65, 2], [34, 1, 1], [67, 2], [32, 1, 1], [30, 1, 1], [70, 2], [8, 0, 18], [72, 2], [73, 2], [55, 1, 1], [52, 1, 1], [82, 1], [8, 1, 30], [78, 2], [8, 0, 27], [80, 2], [66, 1, 1], [8, 1, 39], [8, 0, 39], [8, 1, 49], [25, 1, 1, 7], [86, 2], [0, 1], [8, 13], [3, 18]]
    [2] [[16], [26], [2, 1], [12], [0, 1], [4, 1], [2, 0], [42], [1, 3], [2, 2], [11, 3], [59], [2, 18]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row10 : Line [4, 4, 4, 9, 9] :=
  lineOK _ [[0, 16], [1, 16], [11, 3], [3, 16], [30, 1], [5, 16], [18, 3], [36, 0], [29, 0], [30, 0], [10, 16], [11, 16], [30, 2], [57, 0], [36, 3], [52, 0], [50, 1], [50, 0], [18, 16], [30, 3], [20, 16], [48, 1], [30, 4], [30, 6], [48, 0], [18, 14], [29, 3], [30, 8], [20, 0, 0], [48, 8], [30, 16], [69, 0], [48, 6], [10, 0, 7], [48, 7], [20, 0, 1], [36, 16], [48, 3], [48, 4], [50, 3], [18, 0, 0], [61, 3], [50, 2], [73, 1], [57, 3], [45, 16], [73, 0], [0, 3, 8], [48, 16], [69, 6], [50, 16], [48, 15], [48, 14], [27, 0, 3], [34, 0, 0], [69, 7], [32, 0, 0], [48, 12], [20, 0, 8], [20, 0, 2], [20, 0, 3], [61, 16], [61, 0, 0], [0, 0, 0, 6], [11, 0, 0, 0], [20, 3, 8], [69, 14], [20, 3, 3], [69, 15], [69, 16], [20, 3, 7], [0, 0, 0, 8], [27, 3, 3], [73, 16], [75, 14], [75, 16], [25, 0, 0, 0], [11, 0, 0, 6], [23, 0, 0, 0], [27, 0, 0, 0], [39, 3, 7], [81, 16], [43, 0, 0, 0], [46, 0, 0, 0], [1, 0, 0, 0, 6], [45, 7, 19], [1, 0, 0, 0, 30], [48], [11, 0, 0], [20, 3]]
    [] [[36], [], [57], [30], [48], [69], [], [50], [], [11, 3], [], [20, 0], [27, 3]]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row11 : Line [3, 7, 7, 7] :=
  lineOK _ [[58], [54], [59], [8, 0], [8, 6], [15, 0], [16, 0], [64], [63], [62], [22, 0], [23, 0], [1, 27], [35, 0], [2, 0, 0], [77], [8, 13], [79], [32, 0], [41, 0], [46, 0], [1, 0, 1], [33, 0], [1, 30], [1, 0, 0], [23, 5], [42, 0], [17, 7], [83], [0, 0, 6], [61, 0], [1, 0, 5], [1, 0, 6], [8, 30], [1, 0, 7], [82], [11, 0, 0], [1, 0, 3], [4, 0, 0], [53, 0], [56, 0], [9, 27], [8, 27], [33, 6], [3, 0, 2], [49, 0], [28, 7], [17, 18], [1, 0, 16], [1, 5, 6], [27, 0, 0], [25, 0, 0], [11, 0, 6], [28, 18], [1, 49], [1, 5, 7], [84], [20, 0, 1], [17, 30], [8, 39], [71, 0], [9, 0, 7], [28, 30], [8, 49], [78, 0], [9, 0, 18], [25, 0, 6], [47, 0, 0], [25, 0, 5], [18, 0, 6], [71, 7], [28, 27], [80, 0], [20, 0, 7], [25, 5, 6], [45, 0, 6], [78, 5], [78, 6], [86], [28, 39], [71, 18], [25, 0, 20], [78, 13], [28, 49], [56, 49], [55, 5, 6], [78, 49], [1, 0], [78], [71]]
    [] [[], [17], [35], [], [1, 0], [1, 5], [28], [], [9, 0], [59], [20, 0], [], []]
    (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem row12 : Line [3, 3, 8, 8, 8] :=
  lineOK _ [[0, 18], [1, 18], [2, 18], [3, 18], [12, 2], [41, 1], [47, 1], [42, 0], [8, 18], [9, 18], [19, 2], [27, 2], [12, 18], [2, 0, 2], [39, 2], [33, 2], [42, 2], [17, 18], [0, 1, 8], [47, 8], [39, 7], [0, 1, 2], [41, 2], [42, 7], [0, 0, 2], [2, 1, 7], [47, 2], [47, 7], [28, 18], [0, 2, 8], [0, 3, 7], [12, 0, 1], [70, 1], [33, 18], [0, 2, 7], [59, 2], [50, 2], [0, 2, 3], [65, 1], [39, 18], [8, 0, 2], [41, 18], [42, 18], [2, 2, 7], [72, 1], [27, 1, 1], [53, 7], [47, 18], [0, 2, 16], [23, 1, 2], [70, 3], [20, 1, 2], [19, 1, 7], [53, 18], [54, 18], [12, 1, 7], [63, 2], [27, 1, 3], [58, 18], [59, 18], [80, 0], [65, 7], [62, 18], [63, 18], [8, 0, 27], [80, 8], [0, 1, 1, 7], [80, 3], [0, 1, 1, 6], [30, 1, 2], [80, 7], [71, 18], [72, 18], [27, 3, 7], [4, 1, 1, 7], [10, 1, 1, 7], [8, 1, 39], [8, 2, 30], [78, 18], [79, 18], [80, 18], [34, 1, 1, 1], [8, 2, 39], [83, 18], [8, 2, 49], [43, 1, 1, 7], [86, 18], [0, 2], [8, 27], [80]]
    [] [[42], [47], [2, 2], [], [0, 2], [12, 1], [53], [], [65], [2, 18], [27, 3], [], []]
    (by decide)

theorem linesOK : ∀ p ∈ atoms, Line p := by
  intro p hp
  simp only [atoms,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
inductive Built : Bag → Prop
  | nil : Built 0
  | add {I : Bag} (p : List ℕ) (hp : p ∈ atoms) (h : Built I) : Built (↑p+I)

theorem Built.find (h : Built I) {a : ℕ} (ha : a ∈ I) :
    ∃ p ∈ atoms, ∃ J : Bag, a ∈ p ∧ Built J ∧ I = ↑p+J := by
  induction h with
  | nil => simp at ha
  | @add K p hp h ih =>
    rcases Multiset.mem_add.mp ha with u|u
    · exact ⟨p,hp,K,u,h,rfl⟩
    obtain ⟨q,v,L,g,b,e⟩ := ih u
    exact ⟨q,v,_,g,b.add p hp,by rw [e,add_left_comm]⟩

theorem Good.step (h : Good I) {p : List ℕ} (hp : p ∈ atoms) : Generated (↑p+I) := by
  have k := (linesOK _ hp).1
  rcases h with ⟨c,hc,J,r,rfl⟩|⟨c,hc,rfl⟩
  · rw [← add_assoc]
    exact (k _ (List.mem_append_left _ hc)).more r
  exact k _ (List.mem_append_right _ hc)

theorem Built.promote (h : Built I) (g : Good J) : Good (I+J) := by
  induction h with
  | nil => rwa [zero_add]
  | add p hp _ ih =>
    rw [add_assoc]
    exact Or.inl (ih.step hp)

theorem Built.good (h : Built I) (m : Mixed I) : Good I := by
  obtain ⟨a,ha,b,hb,u,v⟩ := m
  obtain ⟨p,hp,K,w,k,rfl⟩ := h.find ha
  rcases Multiset.mem_add.mp hb with r|r
  · rw [add_comm]
    exact k.promote ((linesOK _ hp).2.1 ⟨a,w,b,r,u,v⟩)
  obtain ⟨q,hq,L,s,l,rfl⟩ := k.find r
  rw [← add_assoc,add_comm]
  exact l.promote ((linesOK _ hp).2.2 q hq
    ⟨a,Multiset.mem_add.mpr (.inl w),b,Multiset.mem_add.mpr (.inr s),u,v⟩)

def Small (I : Bag) := ∀ i ∈ I, 3 ≤ i ∧ i ≤ 9 ∧ i ≠ 6
theorem account9 (h : Small I) :
    I.sum + 3*I.count 3 + 2*I.count 4 + I.count 5 =
    6*I.card + I.count 7 + 2*I.count 8 + 3*I.count 9 ∧
    I.card = I.count 3+I.count 4+I.count 5+I.count 7+I.count 8+I.count 9 := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons x I ih =>
    obtain ⟨e,f⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have t := h x (Multiset.mem_cons_self _ _)
    have c : x=3 ∨ x=4 ∨ x=5 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp <;> omega

theorem balancedAtoms (p : List ℕ) (hp : p ∈ atoms) :
    (↑p : Bag).sum = 6 * (↑p : Bag).card ∧ 0 < (↑p : Bag).card := by
  revert p
  decide

set_option maxHeartbeats 3500000 in
theorem hasAtom (h : Small I) (e : I.sum=6*I.card) (pos : 0<I.card) :
    ∃ p ∈ atoms, (↑p : Bag) ≤ I := by
  obtain ⟨a,b⟩ := account9 h
  by_cases u0 : 1 ≤ I.count 5 ∧ 1 ≤ I.count 7
  · refine ⟨[5, 7],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t5 : z=5
    · subst z
      simpa using u0.1
    by_cases t7 : z=7
    · subst z
      simpa using u0.2
    simp [t5,t7]
  by_cases u1 : 1 ≤ I.count 4 ∧ 1 ≤ I.count 8
  · refine ⟨[4, 8],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t4 : z=4
    · subst z
      simpa using u1.1
    by_cases t8 : z=8
    · subst z
      simpa using u1.2
    simp [t4,t8]
  by_cases u2 : 2 ≤ I.count 5 ∧ 1 ≤ I.count 8
  · refine ⟨[5, 5, 8],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t5 : z=5
    · subst z
      simpa using u2.1
    by_cases t8 : z=8
    · subst z
      simpa using u2.2
    simp [t5,t8]
  by_cases u3 : 1 ≤ I.count 3 ∧ 1 ≤ I.count 9
  · refine ⟨[3, 9],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t3 : z=3
    · subst z
      simpa using u3.1
    by_cases t9 : z=9
    · subst z
      simpa using u3.2
    simp [t3,t9]
  by_cases u4 : 1 ≤ I.count 4 ∧ 1 ≤ I.count 5 ∧ 1 ≤ I.count 9
  · refine ⟨[4, 5, 9],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t4 : z=4
    · subst z
      simpa using u4.1
    by_cases t5 : z=5
    · subst z
      simpa using u4.2.1
    by_cases t9 : z=9
    · subst z
      simpa using u4.2.2
    simp [t4,t5,t9]
  by_cases u5 : 3 ≤ I.count 5 ∧ 1 ≤ I.count 9
  · refine ⟨[5, 5, 5, 9],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t5 : z=5
    · subst z
      simpa using u5.1
    by_cases t9 : z=9
    · subst z
      simpa using u5.2
    simp [t5,t9]
  by_cases u6 : 1 ≤ I.count 4 ∧ 2 ≤ I.count 7
  · refine ⟨[4, 7, 7],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t4 : z=4
    · subst z
      simpa using u6.1
    by_cases t7 : z=7
    · subst z
      simpa using u6.2
    simp [t4,t7]
  by_cases u7 : 1 ≤ I.count 3 ∧ 1 ≤ I.count 7 ∧ 1 ≤ I.count 8
  · refine ⟨[3, 7, 8],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t3 : z=3
    · subst z
      simpa using u7.1
    by_cases t7 : z=7
    · subst z
      simpa using u7.2.1
    by_cases t8 : z=8
    · subst z
      simpa using u7.2.2
    simp [t3,t7,t8]
  by_cases u8 : 2 ≤ I.count 4 ∧ 1 ≤ I.count 7 ∧ 1 ≤ I.count 9
  · refine ⟨[4, 4, 7, 9],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t4 : z=4
    · subst z
      simpa using u8.1
    by_cases t7 : z=7
    · subst z
      simpa using u8.2.1
    by_cases t9 : z=9
    · subst z
      simpa using u8.2.2
    simp [t4,t7,t9]
  by_cases u9 : 1 ≤ I.count 3 ∧ 1 ≤ I.count 5 ∧ 2 ≤ I.count 8
  · refine ⟨[3, 5, 8, 8],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t3 : z=3
    · subst z
      simpa using u9.1
    by_cases t5 : z=5
    · subst z
      simpa using u9.2.1
    by_cases t8 : z=8
    · subst z
      simpa using u9.2.2
    simp [t3,t5,t8]
  by_cases u10 : 3 ≤ I.count 4 ∧ 2 ≤ I.count 9
  · refine ⟨[4, 4, 4, 9, 9],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t4 : z=4
    · subst z
      simpa using u10.1
    by_cases t9 : z=9
    · subst z
      simpa using u10.2
    simp [t4,t9]
  by_cases u11 : 1 ≤ I.count 3 ∧ 3 ≤ I.count 7
  · refine ⟨[3, 7, 7, 7],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t3 : z=3
    · subst z
      simpa using u11.1
    by_cases t7 : z=7
    · subst z
      simpa using u11.2
    simp [t3,t7]
  by_cases u12 : 2 ≤ I.count 3 ∧ 3 ≤ I.count 8
  · refine ⟨[3, 3, 8, 8, 8],by decide,Multiset.le_iff_count.mpr ?_⟩
    intro z
    by_cases t3 : z=3
    · subst z
      simpa using u12.1
    by_cases t8 : z=8
    · subst z
      simpa using u12.2
    simp [t3,t8]

  have t : 3*I.count 3 + 2*I.count 4 + I.count 5 = I.count 7 + 2*I.count 8 + 3*I.count 9 :=
    by clear u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12; omega
  have l : 0 < I.count 3+I.count 4+I.count 5+I.count 7+I.count 8+I.count 9 := by rwa [← b]
  clear a b e pos h
  by_cases p : 1 ≤ I.count 8
  · have p4 : I.count 4 < 1 := Nat.lt_of_not_ge (fun g => u1 ⟨g,p⟩)
    have p5 : I.count 5 < 2 := Nat.lt_of_not_ge (fun g => u2 ⟨g,p⟩)
    clear u0 u1 u2 u4 u5 u6 u8 u10 u11
    have p3 : 1 ≤ I.count 3 := by clear u3 u7 u9 u12; omega
    have p7 : I.count 7 < 1 := Nat.lt_of_not_ge (fun g => u7 ⟨p3,g,p⟩)
    have p9 : I.count 9 < 1 := Nat.lt_of_not_ge (fun g => u3 ⟨p3,g⟩)
    clear u3 u7
    by_cases r : 2 ≤ I.count 3
    · have : I.count 8 < 3 := Nat.lt_of_not_ge (fun g => u12 ⟨r,g⟩)
      clear u12 u9
      omega
    clear u12
    have g : 2 ≤ I.count 8 := by clear u9; omega
    have : I.count 5 < 1 := Nat.lt_of_not_ge (fun q => u9 ⟨p3,q,g⟩)
    clear u9
    omega
  clear u1 u2 u7 u9 u12
  by_cases r : 1 ≤ I.count 7
  · have p5 : I.count 5 < 1 := Nat.lt_of_not_ge (fun g => u0 ⟨g,r⟩)
    clear u0 u4 u5 u10
    by_cases q : 1 ≤ I.count 3
    · have p9 : I.count 9 < 1 := Nat.lt_of_not_ge (fun g => u3 ⟨q,g⟩)
      have p7 : I.count 7 < 3 := Nat.lt_of_not_ge (fun g => u11 ⟨q,g⟩)
      clear u3 u6 u8 u11
      omega
    clear u3 u11
    have p4 : 1 ≤ I.count 4 := by clear u6 u8; omega
    have p7 : I.count 7 < 2 := Nat.lt_of_not_ge (fun g => u6 ⟨p4,g⟩)
    have p9 : 1 ≤ I.count 9 := by clear u6 u8; omega
    have : I.count 4 < 2 := Nat.lt_of_not_ge (fun g => u8 ⟨g,r,p9⟩)
    clear u6 u8
    omega
  clear u0 u6 u8 u11
  have p9 : 1 ≤ I.count 9 := by clear u3 u4 u5 u10; omega
  have p3 : I.count 3 < 1 := Nat.lt_of_not_ge (fun g => u3 ⟨g,p9⟩)
  clear u3
  by_cases f : 1 ≤ I.count 5
  · have p4 : I.count 4 < 1 := Nat.lt_of_not_ge (fun g => u4 ⟨g,f,p9⟩)
    have p5 : I.count 5 < 3 := Nat.lt_of_not_ge (fun g => u5 ⟨g,p9⟩)
    clear u4 u5 u10
    omega
  clear u4 u5
  by_cases q : 2 ≤ I.count 9
  · have : I.count 4 < 3 := Nat.lt_of_not_ge (fun g => u10 ⟨g,q⟩)
    clear u10
    omega
  clear u10
  omega

theorem makeBuilt {I : Bag} (h : Small I) (e : I.sum=6*I.card) : Built I := by
  by_cases pos : 0<I.card
  · obtain ⟨p,hp,k⟩ := hasAtom h e pos
    obtain ⟨K,hk⟩ := exists_add_of_le k
    obtain ⟨he,pc⟩ := balancedAtoms p hp
    rw [hk,Multiset.sum_add,Multiset.card_add] at e
    have lt : K.card < I.card := by rw [hk,Multiset.card_add]; omega
    rw [hk]
    exact Built.add p hp (makeBuilt (I:=K) (fun j hj => h j (hk.symm ▸ Multiset.mem_add.mpr (.inr hj))) (by omega))
  rw [Multiset.card_eq_zero.mp (by omega : I.card=0)]
  exact Built.nil
termination_by I.card

theorem apart (g : ∀ i ∈ I, 3≤ i ∧ i≤9) :
    ∃ K n, I = K + Multiset.replicate n 6 ∧ Small K := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp [Small]⟩
  | cons i I ih =>
    obtain ⟨K,n,e,h⟩ := ih (fun j hj => g j (Multiset.mem_cons_of_mem hj))
    by_cases s : i=6
    · exact ⟨K,n+1,by rw [e,s,Multiset.replicate_succ,Multiset.add_cons],h⟩
    refine ⟨i ::ₘ K,n,by rw [e,Multiset.cons_add],?_⟩
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|u
    · exact ⟨(g _ (Multiset.mem_cons_self _ _)).1,(g _ (Multiset.mem_cons_self _ _)).2,s⟩
    exact h j u

theorem splitSix (g : ∀ i ∈ I, 3≤ i ∧ i≤9) (m : Mixed I) (e : I.sum=6*I.card) :
    ∃ K n, I = K + Multiset.replicate n 6 ∧ Good K := by
  obtain ⟨K,n,rfl,h⟩ := apart g
  simp at e
  refine ⟨K,n,rfl,(makeBuilt h (by omega)).good ?_⟩
  obtain ⟨a,u,b,v,t,s⟩ := m
  have a6 : a ≠ 6 := by omega
  have b6 : b ≠ 6 := by omega
  exact ⟨a,(Multiset.mem_add.mp u).resolve_right (fun w => a6 (Multiset.eq_of_mem_replicate w)),b,(Multiset.mem_add.mp v).resolve_right (fun w => b6 (Multiset.eq_of_mem_replicate w)),t,s⟩
theorem efj : Real (↑([4,5,9] : List ℕ)) := by
  intro x A J e _ f _
  have m : x ∈ ([4,5,9] : List ℕ) := Multiset.mem_coe.mp (e.symm ▸ Multiset.mem_cons_self _ _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · have ha : A = ↑([9, 5] : List ℕ) := (Multiset.cons_inj_right _).mp (e.symm.trans (by decide))
    have hb : J = ↑([3, 3, 3, 3, 3] : List ℕ) := (Multiset.cons_inj_right _).mp (f.symm.trans (by decide))
    rw [ha,hb]
    exact FirstLayer.direct0
  · have ha : A = ↑([9, 4] : List ℕ) := (Multiset.cons_inj_right _).mp (e.symm.trans (by decide))
    have hb : J = ↑([3, 3, 3, 3, 3] : List ℕ) := (Multiset.cons_inj_right _).mp (f.symm.trans (by decide))
    rw [ha,hb]
    exact FirstLayer.direct1
  · have ha : A = ↑([5, 4] : List ℕ) := (Multiset.cons_inj_right _).mp (e.symm.trans (by decide))
    have hb : J = ↑([3, 3, 3, 3, 3] : List ℕ) := (Multiset.cons_inj_right _).mp (f.symm.trans (by decide))
    rw [ha,hb]
    exact FirstLayer.direct2

theorem withG (h : Root I) (n : ℕ) : Real (I+Multiset.replicate n 6) := by
  apply Root.real
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add,add_comm ({6} : Bag),← add_assoc]
    exact ih.add (loopsOK [6] (by decide))
def AtB (I : Bag) := Launch B I (Multiset.replicate (2*I.card) 3)
theorem byGate (k : ℕ) (hk : k=1 ∨ k=2) (L M : List ℕ)
    (h : Path (gate k) B all8 all8 (↑L) (↑M) ∅)
    (e : I = {k+6} + ↑L) (f : Multiset.replicate (2*I.card) 3 = {3}+{3}+↑M) :
    AtB I := by
  unfold AtB
  rw [f,e]
  exact (startCC k hk).more h
theorem endDFHHHH : Path (ring2 3 2) (ring4 3 2 1 2) all8 all8 ([5, 7, 7, 3, 7] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[5, 7, 7, 3, 7]) (J:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 2
  have h := @frozen_sound (ring2 3 2) ((ring4 3 2 1 2).rotate 2) all8 all8 [5, 7, 7, 3, 7] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [41, 43, 35, 45] [129, 130, 135, 136]) [3232, 3296, 3074, 3296, 3074, 2, 3170, 3074, 3, 3296, 2, 3072, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem startDFHHHH : AtB (↑([3, 5, 7, 7, 7, 7] : List ℕ)) := by
  exact byGate 1 (by decide) [5, 7, 7, 3, 7] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] endDFHHHH (by decide) (by decide)
theorem endDEHII : Path (ring2 4 2) (ring4 3 2 1 2) all8 all8 ([3, 8, 7, 4] : List ℕ) ([3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 8, 7, 4]) (J:=[3, 3, 3, 3, 3, 3, 3, 3]) 0
  have h := @frozen_sound (ring2 4 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [3, 8, 7, 4] [3, 3, 3, 3, 3, 3, 3, 3] []
    (replacement [38, 42, 39, 40] [126, 127, 120, 121]) [3168, 3328, 3074, 1, 2, 3072, 3296, 3200, 3074, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem startDEHII : AtB (↑([3, 4, 7, 8, 8] : List ℕ)) := by
  exact byGate 2 (by decide) [3, 8, 7, 4] [3, 3, 3, 3, 3, 3, 3, 3] endDEHII (by decide) (by decide)
theorem backB : Path (ring4 3 2 1 2) (ring4 3 2 1 2) all8 all8 ([6] : List ℕ) ([3, 3] : List ℕ) ∅ := by
  apply Path.rotated (I:=[6]) (J:=[3, 3]) 0
  have h := @frozen_sound (ring4 3 2 1 2) ((ring4 3 2 1 2).rotate 0) all8 all8 [6] [3, 3] []
    (replacement [32, 34, 0, 32] [102, 103, 96, 97]) [3264, 2, 3072] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h

theorem AtB.six (h : AtB I) : AtB (I+{6}) := by
  unfold AtB
  rw [Multiset.card_add,Nat.mul_add,Multiset.replicate_add]
  exact h.more backB
theorem AtB.real (h : AtB I) (n : ℕ) : Real (I+Multiset.replicate n 6) := by
  have t : AtB (I+Multiset.replicate n 6) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Multiset.replicate_succ,← Multiset.singleton_add,add_comm ({6} : Bag),← add_assoc]
      exact ih.six
  intro x A J e hx f g
  unfold AtB at t
  rw [f,e] at t
  exact t.close stopDB hx g
theorem realise (h : Good I) (n : ℕ) : Real (I+Multiset.replicate n 6) := by
  rcases h with g|⟨p,hp,rfl⟩
  · exact withG g.root n
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · cases n with
    | zero => simpa using efj
    | succ n =>
      rw [Multiset.replicate_succ,← Multiset.singleton_add,← add_assoc]
      exact withG extra n
  · exact startDFHHHH.real n
  · exact startDEHII.real n

theorem nine {x : ℕ} (good : ∀ i ∈ x ::ₘ I, 3≤ i ∧ i≤9)
    (three : ∀ j ∈ J, j=3) (hx : x+I.sum=2*(I.card+J.card+2)) (hy : 3+J.sum=x+I.sum)
    (mix : Mixed (x ::ₘ I)) : P x 3 I J := by
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem three]
    simp
  have e : 2*(x ::ₘ I).card = J.card+1 := by rw [Multiset.card_cons]; omega
  have f := good x (Multiset.mem_cons_self _ _)
  obtain ⟨L,n,d,g⟩ := splitSix good mix (by rw [Multiset.sum_cons,Multiset.card_cons]; omega)
  have h : Real (x ::ₘ I) := d.symm ▸ realise g n
  apply h x I J rfl (by omega) _ three
  rw [e,Multiset.replicate_succ,← Multiset.eq_replicate_of_mem three]
end Triangle
end Tape
end Flux

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro x I J lo hj sx sy _ hi mix
  exact Flux.Tape.Triangle.nine (fun i h => ⟨lo i h,hi i h⟩) hj sx sy mix
