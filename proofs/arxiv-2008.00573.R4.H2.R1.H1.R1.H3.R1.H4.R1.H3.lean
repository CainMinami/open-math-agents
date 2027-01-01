import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A marked profile with a two against faces of degree at least six

Write A for the degrees above two, m for the face count and W for the
sum over A of degree minus three. At face degrees all six there are W
twos and 2m vertices. The word construction below has a path and a loop
on the face side. A deque keeps the remaining vertex degrees. Each
finished script supplies a single closed route, with a parallel pair
on each axis. The two-state construction handles a marked loop with
unbounded degrees. For small W the scripts also admit arbitrary marked
positions. At W zero a temporary seven and five allow meeting a two
at a six. In each case we pay along path edges to return to the
requested face degrees. For large W when the marked face is too small,
we use a cycle or theta graph in the smaller-profile induction.

The route coding follows gp1's word argument. The path, scripts and
insertion cases build on gp1 and gp4. The gluing proof follows xa1,
gp4 and gp11, generalized to variable finite sets of new vertices.
-/
namespace Shuttle
open Finset
/- Adapted from gp1 (reduction #404879), with the incidence set retained. -/
/-- End flags go to the next start, start flags to the previous end.
The indexing can be transported to the list in any order. -/
theorem walkPair {T X Y : Type} (p : Equiv.Perm T) (r : T × Bool ≃ X)
    (g : X → Y) (h : ∀ x, g (r (x,true)) = g (r (p x,false)))
    (P : (X → Bool) → Prop)
    (step : ∀ s, P s → ∀ x, s (r (x,true)) ≠ s (r (x,false)))
    (twist : ∀ s, P s → (∀ x, s (r (x,false)) = s (r (p x,false))) → False) :
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s, P s ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let w : T × Bool → T × Bool := fun x =>
    if x.2 then (p x.1,false) else (p.symm x.1,true)
  let b := fun a => r (w (r.symm a))
  have br (a) : b (r a) = r (w a) := by simp [b]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨x,c⟩, rfl⟩ := r.surjective a
    simp only [br]
    cases c <;> simp [w]
  · intro a
    obtain ⟨⟨x,c⟩, rfl⟩ := r.surjective a
    rw [br]
    cases c
    · simpa [w] using h (p.symm x)
    · exact (h x).symm
  · rintro ⟨s,hs,hb⟩
    apply twist s hs
    intro x
    have hn := hb (r (x,true)) (by rw [br]; simp [w])
    rw [br] at hn
    change s (r (p x,false)) ≠ s (r (x,true)) at hn
    exact (by decide : ∀ a b c : Bool, b ≠ a → c ≠ b → a = c) _ _ _ (step s hs x) hn

/-- The two lanes of an edge are the two occurrences of that edge. -/
theorem chart {E I : Type} (k : E ≃ I) (f : E → Bool × Bool ≃ Bool × Bool) :
    ∃ r : (E × Bool) × Bool ≃ I × Bool × Bool,
      ∀ e i j, r ((e,i),j) = (k e, f e (i,j)) := by
  refine ⟨⟨fun a => (k a.1.1, f a.1.1 (a.1.2,a.2)),
    fun a => ((k.symm a.1, ((f (k.symm a.1)).symm a.2).1),
      ((f (k.symm a.1)).symm a.2).2), ?_, ?_⟩, fun _ _ _ => rfl⟩
  · rintro ⟨⟨e,i⟩,j⟩
    simp
  · rintro ⟨i,a⟩
    simp

theorem walkParity {T X Y : Type} [Fintype T] [Fintype X] [DecidableEq Y]
    (p : Equiv.Perm T) (r : T × Bool ≃ X) (g : X → Y)
    (h : ∀ x, g (r (x,true)) = g (r (p x,false))) (y : Y) :
    Even (∑ x, if g x = y then 1 else 0 : ℕ) := by
  rw [← r.sum_comp (fun x => if g x = y then (1 : ℕ) else 0), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h, sum_add_distrib]
  rw [Equiv.sum_comp p (fun x => if g (r (x,false)) = y then (1 : ℕ) else 0)]
  exact ⟨_,rfl⟩

theorem cellCount {V F : Type} [DecidableEq V] [DecidableEq F]
    (a : Bool → V) (b : Bool → F) (i : V) (j : F) :
    (∑ x : Bool × Bool, if (a x.1,b x.2) = (i,j) then 1 else 0 : ℕ) =
    ((if a false = i then 1 else 0) + (if a true = i then 1 else 0)) *
    ((if b false = j then 1 else 0) + (if b true = j then 1 else 0)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Prod.mk.injEq]
  by_cases h : a false = i <;> by_cases g : a true = i <;>
    by_cases l : b false = j <;> by_cases r : b true = j <;> simp [h,g,l,r]


theorem walkList {E V F : Type} [Fintype E] [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ) (a : E → Bool → V) (b : E → Bool → F)
    (p : Equiv.Perm (E × Bool)) (f : E → Bool × Bool ≃ Bool × Bool)
    (src : E × Bool → V × F)
    (hs : ∀ e l, (a e (f e (l,false)).1,b e (f e (l,false)).2) = src (e,l))
    (he : ∀ e l, (a e (f e (l,true)).1,b e (f e (l,true)).2) = src (p (e,l)))
    (hd : ∀ i, (∑ e, ((if a e false = i then 1 else 0) + (if a e true = i then 1 else 0))) = d i)
    (ht : ∀ j, (∑ e, ((if b e false = j then 1 else 0) + (if b e true = j then 1 else 0))) = t j)
    (hv : ∀ z : V → F → Bool, (∀ e l, z (a e l) (b e false) = z (a e l) (b e true)) →
      ∃ w : V → Bool, ∀ x, z (src x).1 (src x).2 = w (src x).1)
    (hf : ∀ z : V → F → Bool, (∀ e l, z (a e false) (b e l) = z (a e true) (b e l)) →
      ∃ w : F → Bool, ∀ x, z (src x).1 (src x).2 = w (src x).2)
    (hg : ∀ z : V → F → Bool, (∀ e i j, z (a e i) (b e j) = z (a e false) (b e false)) →
      ∀ x y, z (src x).1 (src x).2 = z (src y).1 (src y).2)
    (hstep : ∀ (s : E → Bool × Bool → Bool),
      (∀ e i j, s e (i,!j) ≠ s e (i,j)) → (∀ e i j, s e (!i,j) ≠ s e (i,j)) →
      ∀ e l, s e (f e (l,true)) ≠ s e (f e (l,false)))
    (htwist : ∀ (s : E → Bool × Bool → Bool),
      (∀ e i j, s e (i,!j) ≠ s e (i,j)) → (∀ e i j, s e (!i,j) ≠ s e (i,j)) →
      let u := fun x : E × Bool => s x.1 (f x.1 (x.2,false))
      (∀ x, u x = u (p x)) → False) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ x, C (src x).1 (src x).2) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  intro A B
  let k := (Fintype.equivFin E).symm
  let q := fun i => (a (k i),b (k i))
  let L := List.ofFn q
  let C := fun i j => ∃ x, src x = (i,j)
  have mem (e) : (a e,b e) ∈ L := by
    apply List.mem_ofFn.mpr
    exact ⟨k.symm e,by simp [q]⟩
  have tally (u : (Bool → V) × (Bool → F) → ℕ) :
      (L.map u).sum = ∑ e, u (a e,b e) := by
    unfold L
    rw [List.map_ofFn,List.sum_ofFn]
    exact Equiv.sum_comp k (fun e => u (a e,b e))
  let X := Fin L.length × Bool × Bool
  let g := fun x : X => ((L.get x.1).1 x.2.1, (L.get x.1).2 x.2.2)
  let idx := k.symm.trans (finCongr (show Fintype.card E = L.length by simp [L]))
  have gi (e) (y : Bool × Bool) : g (idx e,y) = (a e y.1,b e y.2) := by
    simp [g,L,q,idx]
  obtain ⟨r,hr⟩ := chart idx f
  have start : ∀ x, g (r (x,false)) = src x := by
    rintro ⟨e,l⟩
    rw [hr,gi,hs]
  have adj : ∀ x, g (r (x,true)) = g (r (p x,false)) := by
    rintro ⟨e,l⟩
    rw [start,hr,gi,he]
  refine ⟨L,C,fun x => ⟨x,rfl⟩,fun i => (tally _).trans (hd i),fun j => (tally _).trans (ht j),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have h := walkParity p r g adj (i,j)
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp idx] at h
    simp only [gi,cellCount] at h
    rw [tally]
    exact h
  · intro R h i j
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp h
    obtain ⟨⟨l,c⟩,h⟩ := (f (k u)).surjective (i,j)
    change ∃ x, src x = (a (k u) i,b (k u) j)
    cases c
    · exact ⟨(k u,l),by rw [← hs,h]⟩
    · exact ⟨p (k u,l),by rw [← he,h]⟩
  · intro z h i j l hij hil
    obtain ⟨w,hw⟩ := hv z (fun e => h _ (mem e))
    have hw' : ∀ i j, C i j → z i j = w i := by
      rintro i j ⟨x,hx⟩
      simpa only [hx] using hw x
    exact (hw' i j hij).trans (hw' i l hil).symm
  · intro z h j i l hij hlj
    obtain ⟨w,hw⟩ := hf z (fun e => h _ (mem e))
    have hw' : ∀ i j, C i j → z i j = w j := by
      rintro i j ⟨x,hx⟩
      simpa only [hx] using hw x
    exact (hw' i j hij).trans (hw' l j hlj).symm
  · rintro z h i j u v ⟨x,hx⟩ ⟨y,hy⟩
    simpa only [hx,hy] using hg z (fun e => h _ (mem e)) x y
  · let P := fun s : X → Bool => (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          ∀ i j k, s (i,!j,k) ≠ s (i,j,k)
    obtain ⟨w,hw,hg',hn⟩ := walkPair p r g adj P (by
      rintro s ⟨h₁,h₂⟩ ⟨e,l⟩
      rw [hr,hr]
      exact hstep (fun i y => s (idx i,y)) (fun i => h₁ (idx i)) (fun i => h₂ (idx i)) e l)
      (by
        rintro s ⟨h₁,h₂⟩ h
        apply htwist (fun i y => s (idx i,y)) (fun i => h₁ (idx i)) (fun i => h₂ (idx i))
        intro x
        have ht' : ∀ x : E × Bool, r (x,false) = (idx x.1, f x.1 (x.2,false)) := by
          rintro ⟨e,l⟩; exact hr _ _ _
        simpa only [ht'] using h x)
    refine ⟨w,hw,hg',?_⟩
    rintro ⟨s,h₁,h₂,h₃⟩
    exact hn ⟨s,⟨h₁,h₂⟩,h₃⟩

/-- A cyclic Boolean word has zero signed change. Even if two steps are
uncontrolled, equality of their ordered transitions forces zero change there. -/
theorem twoJumps {X : Type} [Fintype X] (p : Equiv.Perm X) (a b : X) (hne : a ≠ b)
    (w : X → Bool) (h : ∀ x, x ≠ a → x ≠ b → w x = w (p x))
    (s : w a = w b) (f : w (p a) = w (p b)) :
    ∀ x, w x = w (p x) := by
  classical
  let u : X → ℤ := fun x => if w x then 1 else 0
  have tot : (∑ x ∈ ({a,b} : Finset X), (u x - u (p x))) = 0 := by
    rw [sum_subset (subset_univ _) (by
      intro x _ hx
      simp only [mem_insert,mem_singleton,not_or] at hx
      simp [u,h x hx.1 hx.2]),sum_sub_distrib,Equiv.sum_comp p u,sub_self]
  rw [sum_pair hne] at tot
  have k : w b = w (p b) := by
    simp only [u,s,f] at tot
    cases hb : w b <;> cases hp : w (p b) <;> simp [hb,hp] at tot ⊢
  intro x
  by_cases h₁ : x = a
  · rw [h₁,s,f,k]
  by_cases h₂ : x = b
  · rw [h₂,k]
  exact h x h₁ h₂

/-- One anchor bit and the changes at all but one of the symbols uniquely
determine a valid test. There are exactly as many records as label tests. -/
theorem coding {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (p : Equiv.Perm X) (cyc : ∀ w : X → Bool, (∀ x, w x = w (p x)) → ∀ x y, w x = w y)
    (q : I → Bool → X) (i : I) (neq : q i false ≠ q i true)
    (a : X → I) (ha : Function.Surjective a) (v : X → Bool)
    (par : a (q i false) = a (q i true) ∧ a (p (q i false)) = a (p (q i true)) ∧
      v (q i false) = v (q i true) ∧ v (p (q i false)) = v (p (q i true)))
    (pairs : ∀ x, (a x = a (p x) ∧ v x = v (p x)) ∨
      ∃ j l, x = q j l ∧ (a x = a (q j false) ∧ a (p x) = a (p (q j false)) ∧
        v x = v (q j false) ∧ v (p x) = v (p (q j false)) ∨
        a x = a (p (q j false)) ∧ a (p x) = a (q j false) ∧
        v x = v (p (q j false)) ∧ v (p x) = v (q j false))) :
    ∃ w : I → Bool, ∀ x, v x = w (a x) := by
  let enc := fun (s : X → Bool) (j : I) =>
    if j = i then s (q i false) else s (q j false) ^^ s (p (q j false))
  have unique : ∀ r t : X → Bool, enc r = enc t →
      (∀ x y, a x = a y → v x = v y → r x = r y) →
      (∀ x y, a x = a y → v x = v y → t x = t y) → r = t := by
    intro r t he hr ht
    let w := fun x => r x ^^ t x
    have hw : ∀ x y, a x = a y → v x = v y → w x = w y := by
      intro x y h k; simp only [w,hr x y h k,ht x y h k]
    have small : ∀ x, x ≠ q i false → x ≠ q i true → w x = w (p x) := by
      intro x h k
      rcases pairs x with ⟨l,m⟩|⟨j,l,e,g⟩
      · exact hw _ _ l m
      have hj : j ≠ i := by
        rintro rfl
        cases l <;> contradiction
      have he' := congrFun he j
      simp only [enc,if_neg hj] at he'
      have hu : w (q j false) = w (p (q j false)) :=
        (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d)) _ _ _ _ he'
      rcases g with ⟨g,h,k,m⟩|⟨g,h,k,m⟩
      · exact (hw _ _ g k).trans (hu.trans (hw _ _ h m).symm)
      · exact (hw _ _ g k).trans (hu.symm.trans (hw _ _ h m).symm)
    have constant := cyc w (twoJumps p _ _ neq w small (hw _ _ par.1 par.2.2.1)
      (hw _ _ par.2.1 par.2.2.2))
    have first : r (q i false) = t (q i false) := by simpa [enc] using congrFun he i
    funext x
    have zero := constant x (q i false)
    simpa [w,first] using zero
  let code := fun s : I → Bool => enc (s ∘ a)
  have hinj : Function.Injective code := by
    intro r t e
    have he : r ∘ a = t ∘ a := unique _ _ e
      (fun _ _ h _ => congrArg r h) (fun _ _ h _ => congrArg t h)
    exact ha.injective_comp_right he
  obtain ⟨s,hs⟩ := (Finite.surjective_of_injective hinj) (enc v)
  have hh : s ∘ a = v := unique _ _ hs (fun _ _ h _ => congrArg s h) (fun _ _ _ h => h)
  exact ⟨s,fun x => (congrFun hh x).symm⟩

theorem word {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ)
    (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
    (r : V → Bool) (s : F → Bool) (p : Equiv.Perm ((V ⊕ F) × Bool))
    (src : (V ⊕ F) × Bool → V × F)
    (hs : ∀ i l, src (.inl i,l) = (a i (r i && l), B i l))
    (ks : ∀ j l, src (.inr j,l) = (A j l, b j (s j && l)))
    (he : ∀ i l, (a i (!(r i && l)),B i l) = src (p (.inl i,l)))
    (ke : ∀ j l, (A j l,b j (!(s j && l))) = src (p (.inr j,l)))
    (hd : ∀ i, (∑ e, ((if Sum.elim a A e false = i then 1 else 0) +
      (if Sum.elim a A e true = i then 1 else 0))) = d i)
    (ht : ∀ j, (∑ e, ((if Sum.elim B b e false = j then 1 else 0) +
      (if Sum.elim B b e true = j then 1 else 0))) = t j)
    (sv : Function.Surjective (fun x => (src x).1))
    (sf : Function.Surjective (fun x => (src x).2))
    (cyc : ∀ w : (V ⊕ F) × Bool → Bool, (∀ x, w x = w (p x)) → ∀ x y, w x = w y)
    (i₀ : V) (j₀ : F) (ri : r i₀ = false) (sj : s j₀ = false) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ x, C (src x).1 (src x).2) ∧
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let H (i : V) : Bool × Bool ≃ Bool × Bool :=
    ⟨fun x => ((r i && x.1) ^^ x.2,x.1),fun x => (x.2,(r i && x.2) ^^ x.1),
     by rintro ⟨l,c⟩; simp, by rintro ⟨l,c⟩; simp⟩
  let K (j : F) : Bool × Bool ≃ Bool × Bool :=
    ⟨fun x => (x.1,(s j && x.1) ^^ x.2),fun x => (x.1,(s j && x.1) ^^ x.2),
     by rintro ⟨l,c⟩; simp, by rintro ⟨l,c⟩; simp⟩
  refine walkList d t (Sum.elim a A) (Sum.elim B b) p (Sum.elim H K) src
    ?_ ?_ hd ht ?_ ?_ ?_ ?_ ?_
  · rintro (i|j) l
    · simp [H,hs]
    · simp [K,ks]
  · rintro (i|j) l
    · simp [H,← he]
    · simp [K,← ke]
  · intro z hz
    let q := fun (i : V) (l : Bool) => ((Sum.inl i : V ⊕ F),l)
    have hi : ∀ i k, z (a i k) (B i true) = z (a i k) (B i false) :=
      fun i k => (hz (.inl i) k).symm
    apply coding p cyc q i₀ (by simp [q]) _ sv (fun x => z (src x).1 (src x).2)
    · simp [q,hs,← he,ri,hi]
    · rintro ⟨i|j,l⟩
      · right
        refine ⟨i,l,rfl,?_⟩
        cases l <;> cases hr : r i <;> simp [q,hs,← he,hr,hi]
      · left
        rw [ks,← ke]
        have hl : z (A j l) (b j false) = z (A j l) (b j true) := hz (.inr j) l
        cases hm : (s j && l) <;> simp [hl]
  · intro z hz
    let q := fun (j : F) (l : Bool) => ((Sum.inr j : V ⊕ F),l)
    have hj : ∀ j k, z (A j true) (b j k) = z (A j false) (b j k) :=
      fun j k => (hz (.inr j) k).symm
    apply coding p cyc q j₀ (by simp [q]) _ sf (fun x => z (src x).1 (src x).2)
    · simp [q,ks,← ke,sj,hj]
    · rintro ⟨i|j,l⟩
      · left
        rw [hs,← he]
        have hl : z (a i false) (B i l) = z (a i true) (B i l) := hz (.inl i) l
        cases hm : (r i && l) <;> simp [hl]
      · right
        refine ⟨j,l,rfl,?_⟩
        cases l <;> cases hk : s j <;> simp [q,ks,← ke,hk,hj]
  · intro z hz
    apply cyc (fun x => z (src x).1 (src x).2)
    rintro ⟨i|j,l⟩
    · rw [hs,← he]
      exact (hz (.inl i) _ l).trans (hz (.inl i) _ l).symm
    · rw [ks,← ke]
      exact (hz (.inr j) l _).trans (hz (.inr j) l _).symm
  · intro w hf hv
    rintro (i|j) l
    · simpa [H] using hv (.inl i) (r i && l) l
    · simpa [K] using hf (.inr j) l (s j && l)
  · intro w hf _ g h
    have eq := cyc g h (.inl i₀,true) (.inl i₀,false)
    apply hf (.inl i₀) false false
    simpa [g,H,ri] using eq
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
theorem asSum {α β : Type} [Fintype α] (f : α → β) :
    univ.val.map f = ∑ a, ({f a} : Multiset β) := by
  change _ = (univ.val.map _).sum
  generalize (@univ α _).val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m h => simp [h]

inductive Route {A : Type} : A → A → Multiset (A × A) → Prop
| nil (a) : Route a a 0
| cons {a b c M} : Route b c M → Route a c ((a,b) ::ₘ M)

namespace Route
variable {A E : Type} {a b c : A} {M N : Multiset (A × A)}

theorem more (h : Route a b M) (k : Route b c N) : Route a c (M+N) := by
  induction h with
  | nil => simpa
  | cons _ ih => rw [Multiset.cons_add]; exact .cons (ih k)

theorem pick {L : Multiset E} {s : E → A × A} (h : (a,b) ::ₘ M=L.map s) :
    ∃ i K, s i=(a,b) ∧ L=i ::ₘ K ∧ M=K.map s := by
  have p : (a,b) ∈ L.map s := h ▸ Multiset.mem_cons_self _ _
  obtain ⟨i,g,e⟩ := Multiset.mem_map.mp p
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem g
  rw [Multiset.map_cons,e] at h
  exact ⟨i,K,e,rfl,(Multiset.cons_inj_right _).mp h⟩

theorem thread [DecidableEq E] (s : E → A × A) (u : E) (h : Route a b M)
    (L : Multiset E) (nd : (u ::ₘ L).Nodup) (eq : M=L.map s) :
    ∃ p : Equiv.Perm E,
    (∀ i, i≠u → i ∉ L → p i=i) ∧
    (if p u = u then b else (s (p u)).1) = a ∧
    (∀ i ∈ L, (if p i = u then b else (s (p i)).1) = (s i).2) ∧
    (∀ w : E → Bool, (∀ i ∈ L, w i=w (p i)) → ∀ i ∈ L, w i=w u) := by
  induction h generalizing L with
  | nil a =>
    have e : L=0 := by simpa using eq.symm
    subst L
    exact ⟨Equiv.refl _,by simp⟩
  | @cons a b c M _ ih =>
    obtain ⟨i,K,si,rfl,em⟩ := pick eq
    simp only [Multiset.nodup_cons,Multiset.mem_cons,not_or] at nd
    obtain ⟨⟨ne,nu⟩,ni,nk⟩ := nd
    obtain ⟨p,fixp,sp,endp,cy⟩ := ih K (Multiset.nodup_cons.mpr ⟨nu,nk⟩) em
    let q := (Equiv.swap u i).trans p
    have qu : q u=i := by simp [q,fixp i (Ne.symm ne) ni]
    have qi : q i=p u := by simp [q]
    have qk (j : E) (hj : j ∈ K) : q j=p j :=
      congrArg p (Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; contradiction))
    refine ⟨q,?_,by rw [qu,if_neg (Ne.symm ne),si],?_,?_⟩
    · intro j hj hk
      simp only [Multiset.mem_cons,not_or] at hk
      exact (congrArg p (Equiv.swap_apply_of_ne_of_ne hj hk.1)).trans (fixp j hj hk.2)
    · intro j hj
      rcases Multiset.mem_cons.mp hj with rfl|hj
      · rw [qi,si]; exact sp
      rw [qk _ hj]
      exact endp _ hj
    · intro w hw
      have g := cy w (fun j hj => by rw [← qk _ hj]; exact hw _ (Multiset.mem_cons_of_mem hj))
      have pu : p u ∈ u ::ₘ K := by
        by_contra he
        simp only [Multiset.mem_cons,not_or] at he
        exact he.1 (p.injective (fixp _ he.1 he.2))
      intro j hj
      rcases Multiset.mem_cons.mp hj with rfl|hj
      · rw [hw _ (Multiset.mem_cons_self _ _),qi]
        exact (Multiset.mem_cons.mp pu).elim (congrArg w) (g _)
      exact g _ hj

theorem cycle [Fintype E] [Nonempty E] (s : E → A × A)
    (h : Route a a (univ.val.map s)) :
    ∃ p : Equiv.Perm E, (∀ i, (s i).2=(s (p i)).1) ∧
      ∀ w : E → Bool, (∀ i, w i=w (p i)) → ∀ i j, w i=w j := by
  classical
  generalize e : univ.val.map s=M at h
  cases h with
  | nil =>
    have g := congrArg Multiset.card e
    simp at g
  | @cons _ b _ M g =>
    obtain ⟨u,K,su,ek,em⟩ := pick e.symm
    have m (i) : i=u ∨ i ∈ K := by
      apply Multiset.mem_cons.mp
      rw [← ek]
      exact mem_univ _
    obtain ⟨p,_,sp,endp,cy⟩ := thread s u g K (ek ▸ univ.nodup) em
    have f (j : E) : (if p j=u then a else (s (p j)).1)=(s (p j)).1 := by
      split
      · rename_i q; rw [q,su]
      rfl
    refine ⟨p,?_,?_⟩
    · intro j
      rw [← f]
      rcases m j with rfl|hj
      · rw [su]; exact sp.symm
      exact (endp _ hj).symm
    intro w hw
    have z (i) : w i=w u := (m i).elim (congrArg w) (cy w (fun j _ => hw j) i)
    exact fun i j => (z i).trans (z j).symm
end Route
structure Beam (A B : Type) where
  a : A
  b : A
  c : B
  d : B
  rev : Bool

variable {A B C : Type}
def total (M : Multiset A) (g : A → Multiset B) : Multiset B := (M.map g).sum
@[simp] theorem total_zero (g : A → Multiset B) : total 0 g=0 := by simp [total]
@[simp] theorem total_add (M N : Multiset A) (g : A → Multiset B) :
    total (M+N) g=total M g+total N g := by simp [total]
@[simp] theorem total_singleton (a : A) (g : A → Multiset B) : total {a} g=g a := by simp [total]
def couple (a b : A) : Multiset A := {a}+{b}
def two (a b : A) (r : Bool) := if r then b else a
abbrev Cell (A B : Type) := A × B
abbrev Steps (A B : Type) := Multiset (Cell A B × Cell A B)
def hori (x y : A) (z : B) : Steps A B := {((x,z),(y,z))}
def vert (x : A) (y z : B) : Steps A B := {((x,y),(x,z))}

namespace Beam
variable (h : Beam A B)
def U := two h.a h.b
def V := two h.c h.d
def ends := couple h.a h.b
def fees := couple h.c h.d
def arc := hori h.a h.b h.c + hori (h.U h.rev) (h.U (!h.rev)) h.d
def bar := vert h.c h.a h.b + vert h.d (h.U h.rev) (h.U (!h.rev))
end Beam
open Beam

structure Trail (H : Multiset (Beam A B)) (V : Multiset (Beam B A)) : Prop where
  tour : ∃ a, Route a a (total H arc+total V bar)
  h : ∃ q ∈ H, q.rev=false
  v : ∃ q ∈ V, q.rev=false

theorem indexed [Fintype A] (M : Multiset B) (h : M.card=Fintype.card A) :
    ∃ f : A → B, univ.val.map f=M := by
  let e := Fintype.equivFinOfCardEq (α:=A) (n:=M.toList.length) (by simpa using h.symm)
  refine ⟨M.toList.get ∘ e,?_⟩
  rw [← Multiset.map_map,← Equiv.coe_toEmbedding e,← Finset.map_val,Finset.map_univ_equiv]
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  have u : List.map M.toList.get (List.finRange M.toList.length)=M.toList := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  exact (congrArg (fun a : List B => (a : Multiset B)) u).trans (Multiset.coe_toList _)

def lane (h : A → Beam A B) (v : B → Beam B A)
    (i : (A ⊕ B) × Bool) : Cell A B × Cell A B :=
  match i with
  | (.inl a,l) => (((h a).U ((h a).rev && l),(h a).V l),
      ((h a).U (!((h a).rev && l)),(h a).V l))
  | (.inr b,l) => (((v b).V l,(v b).U ((v b).rev && l)),
      ((v b).V l,(v b).U (!((v b).rev && l))))

theorem sumTotal [Fintype A] (f : A → B) (g : B → Multiset C) :
    total (univ.val.map f) g = ∑ a, g (f a) := by
  rw [total,Multiset.map_map]
  rfl

theorem lane_total [Fintype A] [Fintype B] (h : A → Beam A B) (v : B → Beam B A) :
    univ.val.map (lane h v) = total (univ.val.map h) arc + total (univ.val.map v) bar := by
  rw [sumTotal,sumTotal,asSum,Fintype.sum_prod_type,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,add_comm]
    simp [lane,arc,hori,U,V,two]
  · apply sum_congr rfl
    intro j _
    rw [Fintype.sum_bool,add_comm]
    simp [lane,bar,vert,U,V,two]

def debit [Fintype A] (d : A → ℕ) := ∑ a, Multiset.replicate (d a) a

theorem count_debit [Fintype A] [DecidableEq A] (d : A → ℕ) (a : A) :
    (debit d).count a=d a := by
  simp [debit,Multiset.count_sum',Multiset.count_replicate]

theorem count_total [Fintype A] [DecidableEq C] (f : A → B) (g : B → Multiset C) (c : C) :
    (total (univ.val.map f) g).count c=∑ a, (g (f a)).count c := by
  rw [sumTotal,Multiset.count_sum']
theorem count_pair [DecidableEq A] (u v i : A) :
    (couple u v).count i=(if u=i then 1 else 0)+(if v=i then 1 else 0) := by
  simp only [couple,Multiset.count_add,Multiset.count_singleton,eq_comm]

theorem charge [Fintype A] [Fintype B] [DecidableEq A]
    (h : A → Beam A B) (v : B → Beam B A)
    (d : A → ℕ) (e : total (univ.val.map h) ends + total (univ.val.map v) fees=debit d)
    (i : A) :
    (∑ k : A ⊕ B, wt (Sum.elim (fun a => (h a).U) (fun b => (v b).V) k) i)=d i := by
  rw [← count_debit d,← e,Multiset.count_add,count_total,count_total,Fintype.sum_sum_type]
  simp [ends,fees,count_pair,wt,U,V,two]

def Seen (x : A) (y : B) (M : Steps A B) := ∃ z, ((x,y),z) ∈ M

theorem touches [Fintype A] [Fintype B] {h : A → Beam A B} {v : B → Beam B A}
    (x : A) (y : B) (r : Seen x y (univ.val.map (lane h v))) :
    ∃ q, (lane h v q).1=(x,y) := by
  obtain ⟨z,hz⟩ := r
  obtain ⟨q,_,e⟩ := Multiset.mem_map.mp hz
  exact ⟨q,congrArg Prod.fst e⟩

theorem full [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (d : A → ℕ) (t : B → ℕ) (hd : ∀ i, 0<d i) (ht : ∀ j, 0<t j)
    (h : A → Beam A B) (v : B → Beam B A)
    (ex : total (univ.val.map h) ends+total (univ.val.map v) fees=debit d)
    (ey : total (univ.val.map v) ends+total (univ.val.map h) fees=debit t)
    (p : Equiv.Perm ((A ⊕ B) × Bool)) (adj : ∀ i, (lane h v i).2=(lane h v (p i)).1) :
    Function.Surjective (fun i => (lane h v i).1.1) ∧
    Function.Surjective (fun i => (lane h v i).1.2) := by
  constructor
  · intro x
    by_contra e
    have n (i) : (lane h v i).1.1 ≠ x := fun g => e ⟨i,g⟩
    have m (i) : (lane h v i).2.1 ≠ x := by rw [adj]; exact n _
    have a := charge h v d ex x
    have z : d x=0 := by
      rw [← a]
      apply sum_eq_zero
      rintro (i|j) _
      · have u : (h i).a≠x := by simpa [lane,U,two] using n (.inl i,false)
        have w : (h i).b≠x := by simpa [lane,U,two] using m (.inl i,false)
        simp [wt,U,two,u,w]
      · have u : (v j).c≠x := n (.inr j,false)
        have w : (v j).d≠x := n (.inr j,true)
        simp [wt,V,two,u,w]
    exact (hd _).ne' z
  · intro y
    by_contra e
    have n (i) : (lane h v i).1.2 ≠ y := fun g => e ⟨i,g⟩
    have m (i) : (lane h v i).2.2 ≠ y := by rw [adj]; exact n _
    have a := charge v h t ey y
    have z : t y=0 := by
      rw [← a]
      apply sum_eq_zero
      rintro (j|i) _
      · have u : (v j).a≠y := by simpa [lane,U,two] using n (.inr j,false)
        have w : (v j).b≠y := by simpa [lane,U,two] using m (.inr j,false)
        simp [wt,U,two,u,w]
      · have u : (h i).c≠y := n (.inl i,false)
        have w : (h i).d≠y := n (.inl i,true)
        simp [wt,V,two,u,w]
    exact (ht _).ne' z
abbrev Bag := Multiset ℕ

theorem Trail.real [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {H : Multiset (Beam A B)} {V : Multiset (Beam B A)}
    (r : Trail H V) (hc : H.card=Fintype.card A) (vc : V.card=Fintype.card B)
    (d : A → ℕ) (t : B → ℕ)
    (ex : total H ends+total V fees=debit d)
    (ey : total V ends+total H fees=debit t)
    (hd : ∀ i, 0<d i) (ht : ∀ j, 0<t j)
    {x y : ℕ} {I J : Bag} (ed : univ.val.map d=x ::ₘ I) (et : univ.val.map t=y ::ₘ J)
    {i : A} {j : B} (dx : d i=x) (ty : t j=y) (m : Seen i j (total H arc+total V bar)) :
    P x y I J := by
  obtain ⟨h,rfl⟩ := indexed H hc
  obtain ⟨v,rfl⟩ := indexed V vc
  obtain ⟨⟨a,r⟩,⟨u,hu,g⟩,⟨w,hw,k⟩⟩ := r
  obtain ⟨i₀,_,rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨j₀,_,rfl⟩ := Multiset.mem_map.mp hw
  rw [← lane_total] at r m
  let _ : Nonempty A := ⟨i⟩
  obtain ⟨p,e,c⟩ := Route.cycle _ r
  obtain ⟨sv,sf⟩ := full d t hd ht h v ex ey p e
  have z : ∀ j, (∑ a : A ⊕ B, wt (Sum.elim (fun i => (h i).V) (fun l => (v l).U) a) j)=t j := by
    intro l
    have q := charge v h t ey l
    rw [Fintype.sum_sum_type,add_comm] at q
    rw [Fintype.sum_sum_type]
    exact q
  obtain ⟨L,C,seen,D,T,a₁,a₂,a₃,a₄,a₅,o⟩ := word d t (fun i => (h i).U)
    (fun j => (v j).U) (fun j => (v j).V) (fun i => (h i).V)
    (fun i => (h i).rev) (fun j => (v j).rev) p (fun i => (lane h v i).1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i l => e (.inl i,l)) (fun j l => e (.inr j,l))
    (charge h v d ex) z sv sf c i₀ j₀ g k
  obtain ⟨q,hq⟩ := touches i j m
  have sl : C i j := by
    have q' : C (lane h v q).1.1 (lane h v q).1.2 := seen q
    rwa [hq] at q'
  refine ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,L,C,i,j,?_⟩
  dsimp only
  rw [show (fun u => (L.map fun r => wt r.1 u).sum)=d from funext D,
    show (fun u => (L.map fun r => wt r.2 u).sum)=t from funext T]
  exact ⟨ed,et,(D i).trans dx,(T j).trans ty,sl,⟨a₁,a₂,a₃,a₄,a₅⟩,o⟩
namespace Route
def back (M : Multiset (A × A)) := M.map Prod.swap

theorem rev {a b : A} {M : Multiset (A × A)} (h : Route a b M) :
    Route b a (back M) := by
  induction h with
  | nil => exact Route.nil _
  | @cons a b c M h ih =>
    have p : Route b a {(b,a)} := Route.cons (.nil _)
    rw [back,Multiset.map_cons,Prod.swap_prod_mk,← Multiset.singleton_add,add_comm]
    exact ih.more p

@[simp] theorem back_add (M N : Multiset (A × A)) : back (M+N)=back M+back N :=
  Multiset.map_add _ _ _
@[simp] theorem back_hori (x y : A) (z : B) : back (hori x y z)=hori y x z := by
  simp [back,hori]
@[simp] theorem back_vert (x : A) (y z : B) : back (vert x y z)=vert x z y := by
  simp [back,vert]
@[simp] theorem back_zero : back (0 : Multiset (A × A))=0 := Multiset.map_zero _
end Route
open Route

def Both (x : A) (y : B) (M : Steps A B) := Seen x y M ∨ Seen x y (back M)
theorem Both.right {x : A} {y : B} {M : Steps A B} (h : Both x y M) (N : Steps A B) :
    Both x y (M+N) := by
  rw [Both,back_add]
  rcases h with ⟨z,h⟩|⟨z,h⟩
  · exact .inl ⟨z,Multiset.mem_add.mpr (.inl h)⟩
  exact .inr ⟨z,Multiset.mem_add.mpr (.inl h)⟩

theorem Both.rev {x : A} {y : B} {M : Steps A B} (h : Both x y M) : Both x y (back M) := by
  rw [Both,show back (back M)=M by simp [back,Multiset.map_map]]
  exact Or.symm h

def turn (q : Beam A B) : Beam A B := ⟨q.b,q.a,q.c,q.d,q.rev⟩
@[simp] theorem turn_arc (q : Beam A B) : arc (turn q)=back (arc q) := by
  obtain ⟨a,b,c,d,r⟩ := q
  cases r <;> simp [arc,turn,U,two]
@[simp] theorem turn_bar (q : Beam A B) : bar (turn q)=back (bar q) := by
  obtain ⟨a,b,c,d,r⟩ := q
  cases r <;> simp [bar,turn,U,two]

@[simp] theorem turn_ends (q : Beam A B) : ends (turn q)=ends q := add_comm _ _
@[simp] theorem turn_fees (q : Beam A B) : fees (turn q)=fees q := rfl
theorem total_map (M : Multiset A) (f : A → B) (g : B → Multiset C) :
    total (M.map f) g=total M (fun a => g (f a)) := by rw [total,total,Multiset.map_map]; rfl

theorem rev_total (M : Multiset A) (f : A → Multiset (B × B)) :
    total M (fun a => back (f a))=back (total M f) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [← Multiset.singleton_add]; simp only [total_add,total_singleton,back_add,ih]
structure Pin (A B : Type) where
  x : A
  u : A
  y : B

namespace Pin
variable (r : Pin A B)
def edge := hori r.x r.u r.y
def face : Multiset B := {r.y}
def ends := couple r.x r.u
def swap : Pin A B := ⟨r.u,r.x,r.y⟩
@[simp] theorem swap_arc : r.swap.edge=back r.edge := by simp [edge,swap]
@[simp] theorem swap_ends : r.swap.ends=r.ends := add_comm _ _
@[simp] theorem swap_face : r.swap.face=r.face := rfl
end Pin

inductive Rope {A B : Type} : A → A → List A → Multiset (Pin A B) → Prop
| one (x) : Rope x x [x] 0
| push {x y z u L M} : Rope (B:=B) y z L M → Rope x z (x::L) ({⟨x,y,u⟩}+M)

namespace Rope
variable {x y z : A} {L : List A} {M : Multiset (Pin A B)}
theorem start (r : Rope x z L M) : ∃ l, L=x::l := by cases r <;> exact ⟨_,rfl⟩

theorem link (r : Rope x y L M) (z : A) (u : B) :
    Rope x z (L++[z]) (M+{⟨y,z,u⟩}) := by
  induction r with
  | @one x => rw [zero_add,← add_zero ({⟨x,z,u⟩}:Multiset (Pin A B))]; exact Rope.push (M:=0) (.one _)
  | push _ ih => rw [add_assoc]; exact .push ih

theorem flip (r : Rope x y L M) : Rope y x L.reverse (M.map Pin.swap) := by
  induction r with
  | one => exact .one _
  | @push x y z u L M _ ih =>
    rw [List.reverse_cons,Multiset.map_add,Multiset.map_singleton,add_comm]
    exact ih.link x u

theorem stop (r : Rope x y L M) : ∃ l, L=l++[y] := by
  obtain ⟨l,e⟩ := r.flip.start
  exact ⟨l.reverse,by simpa using congrArg List.reverse e⟩

theorem walk (r : Rope x y L M) (v : B) :
    Route (x,v) (y,v) (total M (fun p => hori p.x p.u v)) := by
  induction r with
  | one => simp only [total_zero]; exact .nil _
  | push _ ih =>
    rw [total_add,total_singleton,hori,Multiset.singleton_add]
    exact .cons ih

theorem count (r : Rope x y L M) : M.card+1=L.length := by
  induction r with
  | one => simp
  | push _ ih => simp; omega

theorem faces (r : Rope x y L M) (v : B) :
    total M (fun _ => ({v}:Multiset B))=Multiset.replicate M.card v := by
  induction r with
  | one => simp
  | push _ ih =>
    rw [total_add,total_singleton,ih,Multiset.card_add,Multiset.card_singleton,add_comm 1,
      Multiset.replicate_succ,Multiset.singleton_add]
end Rope

def credits (l : List (A × ℕ)) := total (l : Multiset (A × ℕ)) fun p => Multiset.replicate p.2 p.1
@[simp] theorem credits_nil : credits ([] : List (A × ℕ))=0 := by simp [credits]
@[simp] theorem credits_cons (x : A) (n : ℕ) (l : List (A × ℕ)) :
    credits ((x,n)::l)=Multiset.replicate n x+credits l := by
  rw [credits,credits,← Multiset.cons_coe,← Multiset.singleton_add,total_add,total_singleton]
@[simp] theorem credits_reverse (l : List (A × ℕ)) : credits l.reverse=credits l := by
  rw [credits,credits,Multiset.coe_reverse]
@[simp] theorem credits_append (l m : List (A × ℕ)) : credits (l++m)=credits l+credits m := by
  rw [credits,credits,credits,← Multiset.coe_add,total_add]
abbrev Contacts (A B : Type) := Set (A × B)
def Keeps (W : Contacts A B) (M : Steps A B) := ∀ p ∈ W, Both p.1 p.2 M

def Owes (L : Multiset (Multiset B)) (v : Multiset (Beam B A)) :=
  ∀ p ∈ L, ∃ q ∈ v, ends q=p

def Labelled (n k : ℕ) (X : Multiset A) (Y : Multiset B) (W : Contacts A B)
    (L : Multiset (Multiset B)) :=
  ∃ (h : Multiset (Beam A B)) (v : Multiset (Beam B A)), Trail h v ∧
    h.card=n ∧ v.card=k ∧ total h ends+total v fees=X ∧ total v ends+total h fees=Y ∧
    Keeps W (total h arc+total v bar) ∧ Owes L v

def Deck (n k : ℕ) (X : Multiset A) (Y : Multiset B) (W : Contacts A B)
    (L : Multiset (Multiset B)) (l : List (A × ℕ)) (y : B) (t : ℕ) :=
  ∃ (a b : A) (p : Multiset (Pin A B)) (h : Multiset (Beam A B)) (v : Multiset (Beam B A)),
    Rope a b (l.map Prod.fst) p ∧
    Route (a,y) (b,y) (total h arc+total v bar+total p Pin.edge) ∧
    h.card+p.card+1=n ∧ v.card=k ∧
    total h ends+total v fees+total p Pin.ends+credits l=X ∧
    total v ends+total h fees+total p Pin.face+Multiset.replicate (t+1) y=Y ∧
    Keeps W (total h arc+total v bar+total p Pin.edge) ∧ Owes L v ∧
    ∃ q ∈ v, q.rev=false

namespace Deck
variable {n k t : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)} {l : List (A × ℕ)} {y : B}

theorem rev (r : Deck n k X Y W L l y t) : Deck n k X Y W L l.reverse y t := by
  obtain ⟨a,b,p,h,v,r,g,f,e,u,j,w,o,q,hq,bq⟩ := r
  refine ⟨b,a,p.map Pin.swap,h.map turn,v.map turn,by rw [List.map_reverse]; exact r.flip,
    ?_,by simpa,by simpa,?_,?_,?_,?_,turn q,Multiset.mem_map_of_mem _ hq,bq⟩
  · simp only [total_map,turn_arc,turn_bar,Pin.swap_arc,rev_total,← back_add]
    exact g.rev
  · simpa only [total_map,turn_ends,turn_fees,Pin.swap_ends,credits_reverse]
  · simpa only [total_map,turn_ends,turn_fees,Pin.swap_face]
  · intro i hi
    simp only [total_map,turn_arc,turn_bar,Pin.swap_arc,rev_total,← back_add]
    exact (w i hi).rev
  intro i hi
  obtain ⟨z,hz,pz⟩ := o i hi
  exact ⟨turn z,Multiset.mem_map_of_mem _ hz,(turn_ends _).trans pz⟩

theorem push {x : A} {d : ℕ}
    (r : Deck n k X Y W L ((x,d+1)::l) y (t+1)) (z : A) (m : ℕ) :
    Deck (n+1) k (Multiset.replicate (m+1) z+X) Y W L ((z,m)::(x,d)::l) y t := by
  obtain ⟨a,b,p,h,v,r,g,f,e,u,j,w,o,q⟩ := r
  obtain ⟨l',eq⟩ := r.start
  simp only [List.map_cons,List.cons.injEq] at eq
  obtain ⟨rfl,_⟩ := eq
  let z' : Pin A B := ⟨z,x,y⟩
  refine ⟨z,b,{z'}+p,h,v,.push r,?_,?_,e,?_,?_,?_,o,q⟩
  · rw [total_add,total_singleton,← add_assoc,add_comm _ (Pin.edge _),add_assoc]
    rw [show z'.edge=hori z x y from rfl,hori,Multiset.singleton_add]
    exact .cons g
  · simp; omega
  · rw [total_add,total_singleton,show z'.ends={z}+{x} from rfl,credits_cons,credits_cons,
      ← u,credits_cons,Multiset.replicate_succ,Multiset.replicate_succ,
      ← Multiset.singleton_add,← Multiset.singleton_add]
    ac_rfl
  · rw [total_add,total_singleton,show z'.face={y} from rfl,← j,
      Multiset.replicate_succ (n:=t+1),← Multiset.singleton_add]
    ac_rfl
  · intro i hi
    rw [total_add,total_singleton,add_comm (Pin.edge _),← add_assoc]
    exact (w i hi).right _
theorem pop {x u : A} {d : ℕ}
    (r : Deck n k X Y W L ((x,0)::(u,d)::l) y (t+1)) :
    Deck n k X Y W L ((u,d)::l) y t := by
  obtain ⟨a,b,p,h,v,r,g,f,e,w,j,c,o,q⟩ := r
  have cut : a=x ∧ ∃ i p', p={⟨x,u,i⟩}+p' ∧ Rope u b (u::l.map Prod.fst) p' := by
    simp only [List.map_cons] at r
    cases r with
    | @push _ z _ i _ p' rr =>
      obtain ⟨_,ez⟩ := rr.start
      have eq := (List.cons.inj ez).1
      subst z
      exact ⟨rfl,i,p',rfl,rr⟩
  obtain ⟨rfl,i,p',rfl,s⟩ := cut
  let z : Pin A B := ⟨a,u,i⟩
  let e' : Beam A B := ⟨a,u,i,y,true⟩
  have step : total ({e'}+h) arc+total v bar+total p' Pin.edge =
      hori u a y+(total h arc+total v bar+total ({z}+p') Pin.edge) := by
    rw [total_add,total_singleton,total_add,total_singleton,
      show e'.arc=z.edge+hori u a y from rfl]
    ac_rfl
  refine ⟨u,b,p',{e'}+h,v,s,?_,?_,e,?_,?_,?_,o,q⟩
  · rw [step,hori,Multiset.singleton_add]
    exact .cons g
  · simp only [Multiset.card_add,Multiset.card_singleton] at f ⊢
    omega
  · rw [total_add,total_singleton,show e'.ends=z.ends from rfl]
    rw [total_add,total_singleton,credits_cons,Multiset.replicate_zero,zero_add] at w
    rw [← w]
    unfold z
    ac_rfl
  · rw [total_add,total_singleton,show e'.fees=z.face+{y} from rfl]
    rw [total_add,total_singleton,Multiset.replicate_succ y (t+1),← Multiset.singleton_add] at j
    rw [← j]
    unfold z
    ac_rfl
  · intro j hj
    rw [step,add_comm]
    exact (c j hj).right _

theorem advance (t : ℕ) {x u : A} {m d : ℕ}
    (r : Deck n k X Y W L ((x,m+1)::(l++[(u,d+1)])) y 0) (i : B) :
    Deck n (k+1) X (Multiset.replicate (t+2) i+Y) W ({couple y i}+L)
      ((x,m)::(l++[(u,d)])) i t := by
  obtain ⟨a,b,p,h,v,r,g,f,e,w,j,c,o,q⟩ := r
  obtain ⟨_,ea⟩ := r.start
  obtain ⟨_,eb⟩ := r.stop
  simp only [List.map_cons,List.cons.injEq] at ea
  obtain ⟨rfl,_⟩ := ea
  have eb' : u=b := by
    have h := congrArg List.getLast? eb
    rw [List.map_cons,List.map_append,← List.cons_append] at h
    rw [List.map_singleton,List.getLast?_concat,List.getLast?_concat] at h
    exact Option.some.inj h
  subst b
  let v' : Beam B A := ⟨y,i,u,x,true⟩
  let v₁ := {v'}+v
  have step : total h arc+total v₁ bar+total p Pin.edge =
      (total h arc+total v bar+total p Pin.edge)+vert u y i+vert x i y := by
    rw [show v₁={v'}+v from rfl,total_add,total_singleton,show v'.bar=vert u y i+vert x i y from rfl]
    ac_rfl
  refine ⟨x,u,p,h,v₁,by simpa using r,?_,f,by simp [v₁,e,add_comm],?_,?_,?_,?_,?_⟩
  · rw [step,add_comm _ (vert x i y),vert,Multiset.singleton_add]
    have e : Route (u,y) (u,i) (vert u y i) := .cons (.nil _)
    exact .cons (g.more e)
  · rw [← w]
    simp only [v₁,total_add,total_singleton,credits_cons,credits_append,credits_nil,
      show v'.fees={u}+{x} from rfl,Multiset.replicate_succ,← Multiset.singleton_add]
    ac_rfl
  · rw [← j,show v₁={v'}+v from rfl,total_add,total_singleton,show v'.ends={y}+{i} from rfl,
      show Multiset.replicate (t+2) i={i}+Multiset.replicate (t+1) i from rfl,
      show Multiset.replicate (0+1) y=({y}:Multiset B) from rfl]
    ac_rfl
  · intro a ha
    rw [step]
    exact ((c a ha).right _).right _
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha|ha
    · exact ⟨v',Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)),
        (Multiset.mem_singleton.mp ha).symm⟩
    obtain ⟨b,hb,p⟩ := o _ ha
    exact ⟨b,Multiset.mem_add.mpr (.inr hb),p⟩
  · obtain ⟨z,hz,q⟩ := q
    exact ⟨z,Multiset.mem_add.mpr (.inr hz),q⟩
end Deck
def pairOff (y : B) (q : Pin A B) : Beam A B := ⟨q.x,q.u,q.y,y,false⟩

theorem split_total (m : Multiset A) (f g : A → Multiset B) :
    total m (fun x => f x+g x) = total m f+total m g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [← Multiset.singleton_add,total_add,total_add,total_add,total_singleton,
      total_singleton,total_singleton,ih]
    ac_rfl

namespace Deck
variable {n k t : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)} {l : List (A × ℕ)} {y : B}

theorem tie (r : Deck n k X Y W L l y t) (e : t=l.length)
    (ok : ∀ a b l₁ l₂, l.map Prod.fst=a::l₁ → l.map Prod.fst=l₂++[b] →
      credits l=couple b a) : Labelled n k X Y W L := by
  obtain ⟨a,b,p,h,v,r,g,f,z,u,j,w,o,q⟩ := r
  obtain ⟨_,ha⟩ := r.start
  obtain ⟨_,hb⟩ := r.stop
  rw [ok _ _ _ _ ha hb] at u
  let c : Beam A B := ⟨b,a,y,y,false⟩
  let h₁ := h+p.map (pairOff y)+{c}
  have e' : t=p.card+1 := by simpa [e] using r.count.symm
  have run : total h₁ arc+total v bar =
      (total h arc+total v bar+total p Pin.edge)+hori b a y+
       total p (fun z => hori z.x z.u y)+hori b a y := by
    unfold h₁
    rw [total_add,total_add,total_singleton,total_map,show c.arc=hori b a y+hori b a y from rfl]
    change total h arc+total p (fun z => z.edge+hori z.x z.u y)+_+_=_
    rw [split_total p Pin.edge (fun z => hori z.x z.u y)]
    ac_rfl
  have last : Route (b,y) (a,y) (hori b a y) := .cons (.nil _)
  refine ⟨h₁,v,⟨⟨(a,y),?_⟩,⟨c,Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)),rfl⟩,q⟩,
    by simpa [h₁],z,?_,?_,?_,o⟩
  · rw [run]
    exact ((g.more last).more (r.walk y)).more last
  · unfold h₁
    rw [total_add,total_add,total_singleton,total_map,← u]
    change total h ends+total p Pin.ends+couple b a+_=_
    ac_rfl
  · unfold h₁
    rw [total_add,total_add,total_singleton,total_map,← j,e']
    change total v ends+(total h fees+total p (fun z => z.face+{y})+({y}+{y}))=_
    rw [split_total p Pin.face (fun _ => {y}),r.faces y,
      Multiset.replicate_succ,Multiset.replicate_succ,← Multiset.singleton_add,
      ← Multiset.singleton_add]
    ac_rfl
  · intro i hi
    rw [run]
    exact (((w i hi).right _).right _).right _
end Deck
theorem spine (y : B) (x : A) (l : List A) :
    ∃ (b : A) (p : Multiset (Pin A B)), Rope x b (x::l) p ∧
      Route (x,y) (b,y) (total p Pin.edge) ∧
      total p Pin.ends+couple x b = total ((x::l : List A) : Multiset A) (fun a => couple a a) ∧
      total p Pin.face=Multiset.replicate l.length y ∧
      ∀ z ∈ l, Both z y (total p Pin.edge) := by
  induction l generalizing x with
  | nil =>
    refine ⟨x,0,.one x,?_,by simp,by simp,by simp⟩
    rw [total_zero]
    exact .nil _
  | cons u l ih =>
    obtain ⟨b,p,r,g,e,f,m⟩ := ih u
    let q : Pin A B := ⟨x,u,y⟩
    refine ⟨b,{q}+p,.push r,?_,?_,?_,?_⟩
    · rw [total_add,total_singleton,show q.edge=hori x u y from rfl,hori,Multiset.singleton_add]
      exact .cons g
    · rw [← Multiset.cons_coe,← Multiset.singleton_add,total_add,total_singleton,
        total_add,total_singleton,← e,show q.ends=couple x u from rfl]
      unfold couple
      ac_rfl
    · rw [total_add,total_singleton,f,List.length_cons,Multiset.replicate_succ,← Multiset.singleton_add]
      rfl
    · intro z hz
      rw [total_add,total_singleton]
      rcases List.mem_cons.mp hz with rfl|hz
      · right
        rw [back_add,show q.edge=hori x z y from rfl,back_hori]
        exact ⟨(x,y),Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))⟩
      rw [add_comm]
      exact (m z hz).right _

def alloc (l : List (A × ℕ)) : Multiset A :=
  total (l : Multiset (A × ℕ)) fun p => Multiset.replicate (p.2+2) p.1

theorem alloc_eq (l : List (A × ℕ)) :
    alloc l = total ((l.map Prod.fst) : Multiset A) (fun a => couple a a)+credits l := by
  rw [credits,← Multiset.map_coe,total_map,← split_total]
  have e (p : A × ℕ) : Multiset.replicate (p.2+2) p.1=
      couple p.1 p.1 + Multiset.replicate p.2 p.1 := by
    rw [add_comm _ 2,Multiset.replicate_add]
    rfl
  exact congrArg (total (l : Multiset (A × ℕ))) (funext e)

theorem Deck.beginAt (budget : ℕ) (y : B) (l : List (A × ℕ)) (hl : l≠[]) (t : ℕ)
    (e : l.length+t=budget) (W : Contacts A B)
    (u : ∀ q ∈ W, q.1 ∈ l.map Prod.fst ∧ q.2=y) :
    Deck l.length 1 (alloc l) (Multiset.replicate (budget+2) y) W {couple y y} l y t := by
  obtain ⟨x,L,h⟩ := List.exists_cons_of_ne_nil (show l.map Prod.fst≠[] by simpa)
  obtain ⟨b,p,r,g,f,s,w⟩ := spine y x L
  have eq := congrArg List.length h
  simp only [List.length_map,List.length_cons] at eq
  let q : Beam B A := ⟨y,y,x,b,false⟩
  have loop (x : A) : Route (x,y) (x,y) (vert x y y) := .cons (.nil _)
  refine ⟨x,b,p,0,{q},h.symm ▸ r,?_,?_,by simp,?_,?_,?_,?_,q,Multiset.mem_singleton_self _,rfl⟩
  · rw [total_zero,zero_add,total_singleton,show q.bar=vert x y y+vert b y y from rfl,
      add_right_comm]
    exact ((loop x).more g).more (loop b)
  · simp [r.count,eq]
  · rw [alloc_eq,h,← f,total_zero,zero_add,total_singleton,add_comm q.fees]
    rfl
  · rw [total_zero,add_zero,total_singleton,s,show q.ends=Multiset.replicate 2 y from rfl,
      ← Multiset.replicate_add,← Multiset.replicate_add,show 2+L.length+(t+1)=budget+2 by omega]
  · intro z hz
    obtain ⟨m,hz'⟩ := u _ hz
    rw [total_zero,zero_add,total_singleton,hz']
    rw [h] at m
    rcases List.mem_cons.mp m with m|m
    · rw [m]
      left
      exact ⟨(x,y),Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inl (Multiset.mem_singleton_self _))))⟩
    rw [add_comm]
    exact (w _ m).right _
  · intro a ha
    exact ⟨q,Multiset.mem_singleton_self _,(Multiset.mem_singleton.mp ha).symm⟩
theorem Route.refineEdge {a b u v : A} {M N : Multiset (A × A)}
    (r : Route a b ((u,v) ::ₘ M)) (s : Route u v N) : Route a b (N+M) := by
  generalize e : (u,v) ::ₘ M=P at r
  induction r generalizing M with
  | nil => simp at e
  | @cons a z b Q q ih =>
    rcases Multiset.cons_eq_cons.mp e with ⟨t,rfl⟩|⟨_,K,rfl,h⟩
    · cases t
      exact s.more q
    · rw [Multiset.add_cons]
      exact .cons (ih h.symm)

def arrive (z : A) (p : Beam B A) : Beam B A := {p with c:=z}
def extra (z : A) (p : Beam B A) : Beam A B := ⟨p.c,z,p.a,p.b,true⟩
def rest (p : Beam B A) := vert p.d (p.U p.rev) (p.U (!p.rev))

theorem detour (z : A) (p : Beam B A) :
    Route (p.c,p.a) (p.c,p.b) ((extra z p).arc+vert z p.a p.b) := by
  change Route _ _ (hori p.c z p.a + hori z p.c p.b+vert z p.a p.b)
  rw [add_right_comm]
  have h : Route (p.c,p.a) (z,p.a) (hori p.c z p.a) := Route.cons (.nil _)
  have g : Route (z,p.a) (z,p.b) (vert z p.a p.b) := Route.cons (.nil _)
  have k : Route (z,p.b) (p.c,p.b) (hori z p.c p.b) := Route.cons (.nil _)
  exact (h.more g).more k

theorem Both.add {x : A} {y : B} {M N : Steps A B} :
    Both x y (M+N) ↔ Both x y M ∨ Both x y N := by
  simp only [Both,Seen,back_add,Multiset.mem_add,exists_or]
  tauto

theorem contact (z : A) (p : Beam B A) {x : A} {y : B} :
    Both x y (bar p) → Both x y (arc (extra z p)) ∨ Both x y (bar (arrive z p)) := by
  rw [show p.bar=vert p.c p.a p.b+rest p from rfl,
      show (arrive z p).bar=vert z p.a p.b+rest p from rfl,Both.add,Both.add]
  rintro (h|h)
  · left
    change Both x y (hori p.c z p.a+hori z p.c p.b)
    simp only [Both,Seen,back_vert,back_add,back_hori] at *
    simp only [hori,vert,Multiset.mem_add,
      Multiset.mem_singleton,Prod.mk.injEq,exists_or] at *
    grind
  · exact .inr (.inr h)

namespace Labelled
variable {n k : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)}

theorem detourMark (h : Labelled n k X Y W L) (z : A) {c : Multiset B} (hc : c ∈ L) :
    Labelled (n+1) k (couple z z+X) (c+Y) (W ∪ {i | i.1=z ∧ i.2 ∈ c}) L := by
  obtain ⟨H,V,⟨⟨a,r⟩,⟨g,hg,gp⟩,⟨q,hq,qp⟩⟩,u,v,x,y,w,o⟩ := h
  obtain ⟨p,hp,rfl⟩ := o c hc
  obtain ⟨D,e⟩ := Multiset.exists_cons_of_mem hp
  rw [← Multiset.singleton_add] at e
  subst V
  let H' := {extra z p}+H
  let V' := {arrive z p}+D
  have ov (s : Beam B A) (hs : s ∈ {p}+D) :
      ∃ t ∈ V', t.rev=s.rev ∧ t.ends=s.ends := by
    rcases Multiset.mem_add.mp hs with h|h
    · have eq := Multiset.mem_singleton.mp h
      subst s
      exact ⟨arrive z p,Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)),rfl,rfl⟩
    exact ⟨s,Multiset.mem_add.mpr (.inr h),rfl,rfl⟩
  obtain ⟨b,hb,f,_⟩ := ov _ hq
  refine ⟨H',V',⟨⟨a,?_⟩,⟨g,Multiset.mem_add.mpr (.inr hg),gp⟩,⟨b,hb,f.trans qp⟩⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · let M := total H arc+total D bar+rest p
    have r' : Route a a (((p.c,p.a),(p.c,p.b)) ::ₘ M) := by
      rw [← Multiset.singleton_add]
      rw [total_add,total_singleton,show p.bar=vert p.c p.a p.b+rest p from rfl] at r
      convert r using 1
      unfold vert M
      ac_rfl
    convert r'.refineEdge (detour z p) using 1
    unfold H' V' M
    rw [total_add,total_add,total_singleton,total_singleton,
      show (arrive z p).bar=vert z p.a p.b+rest p from rfl]
    ac_rfl
  · simp [H',u,add_comm]
  · simpa [V'] using v
  · unfold H' V'
    rw [← x,total_add,total_add,total_add,total_singleton,total_singleton,total_singleton,
      show (extra z p).ends=couple p.c z from rfl,
      show (arrive z p).fees=couple z p.d from rfl,show p.fees=couple p.c p.d from rfl]
    unfold couple
    ac_rfl
  · unfold H' V'
    rw [← y,total_add,total_add,total_add,total_singleton,total_singleton,total_singleton,
      show (extra z p).fees=p.ends from rfl,show (arrive z p).ends=p.ends from rfl]
    ac_rfl
  · intro i hi
    rcases hi with hi|⟨eq,m⟩
    · have a := w i hi
      simp only [H',V',total_add,total_singleton,Both.add] at a ⊢
      have p' := contact z p (x:=i.1) (y:=i.2)
      tauto
    simp only [H',V',total_add,total_singleton,Both.add,eq]
    right
    left
    have u : (arrive z p).bar=vert z p.a p.b+rest p := rfl
    rw [u,Both.add]
    left
    rcases Multiset.mem_add.mp m with e|e
    · rw [Multiset.mem_singleton.mp e]
      exact .inl ⟨_,Multiset.mem_singleton_self _⟩
    rw [Multiset.mem_singleton.mp e]
    exact .inr ⟨_,by rw [back_vert]; exact Multiset.mem_singleton_self _⟩
  intro i hi
  obtain ⟨s,hs,es⟩ := o _ hi
  obtain ⟨t,ht,_,et⟩ := ov _ hs
  exact ⟨t,ht,et.trans es⟩
theorem shrink {U : Contacts A B} (h : Labelled n k X Y W L) (f : U ⊆ W) :
    Labelled n k X Y U L := by
  obtain ⟨H,V,a,b,c,e,g,m,o⟩ := h
  exact ⟨H,V,a,b,c,e,g,fun i hi => m _ (f hi),o⟩
theorem raise (h : Labelled n k X Y W L) (z : A) {c : Multiset B} (hc : c ∈ L) :
    Labelled (n+1) k (couple z z+X) (c+Y) W L :=
  (h.detourMark z hc).shrink (fun _ a => .inl a)
end Labelled
theorem Route.bothFirst {a b : Cell A B} {M : Steps A B} (r : Route a b M)
    (h : M≠0) : Both a.1 a.2 M := by
  cases r with
  | nil => contradiction
  | @cons u v z s _ => exact .inl ⟨v,Multiset.mem_cons_self _ _⟩

theorem Route.bothLast {a b : Cell A B} {M : Steps A B} (r : Route a b M)
    (h : M≠0) : Both b.1 b.2 M := by
  have t := r.rev.bothFirst (by simpa [back] using h)
  simpa only [show back (back M)=M by simp [back,Multiset.map_map]] using t.rev

theorem Route.hit {a : Cell A B} {M : Steps A B} {x : A} {y : B}
    (r : Route a a M) (m : Both x y M) : Seen x y M := by
  rcases m with m|⟨z,hz⟩
  · exact m
  have trans {u v : Cell A B} {N : Steps A B}
      (g : Route u v N) (h : (z,(x,y)) ∈ N) : (x,y)=v ∨ Seen x y N := by
    induction g with
    | nil => simp at h
    | @cons u v w N g ih =>
      rcases Multiset.mem_cons.mp h with e|e
      · obtain rfl : (x,y)=v := congrArg Prod.snd e
        cases g with
        | nil => exact .inl rfl
        | cons => exact .inr ⟨_,Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
      exact (ih e).imp_right fun ⟨p,hp⟩ => ⟨p,Multiset.mem_cons_of_mem hp⟩
  have h : (z,(x,y)) ∈ M := by
    obtain ⟨⟨a,b⟩,ha,e⟩ := Multiset.mem_map.mp hz
    have q : (b,a)=((x,y),z) := e
    cases q
    exact ha
  rcases trans r h with rfl|m
  · cases r with
    | nil => simp at h
    | cons => exact ⟨_,Multiset.mem_cons_self _ _⟩
  exact m

theorem Deck.touch {n k t : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)} {l : List (A × ℕ)} {x : A} {d : ℕ} {y : B}
    (r : Deck n k X Y W L ((x,d)::l) y t) :
    Deck n k X Y (insert (x,y) W) L ((x,d)::l) y t := by
  obtain ⟨a,b,p,h,v,r,g,f,e,u,j,w,o,q,hq,s⟩ := r
  obtain ⟨_,ha⟩ := r.start
  have eq : x=a := (List.cons.inj ha).1
  subst a
  refine ⟨x,b,p,h,v,r,g,f,e,u,j,?_,o,q,hq,s⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · apply g.bothFirst
    obtain ⟨m,em⟩ := Multiset.exists_cons_of_mem hq
    rw [em,← Multiset.singleton_add,total_add,total_singleton]
    simp [bar,vert]
  exact w _ hz

theorem Labelled.done [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (d : A → ℕ) (t : B → ℕ) (hd : ∀ i, 0<d i) (ht : ∀ j, 0<t j)
    {x y : ℕ} {I J : Bag} (ed : univ.val.map d=x ::ₘ I) (et : univ.val.map t=y ::ₘ J)
    {i : A} {j : B} (dx : d i=x) (ty : t j=y)
    {W : Contacts A B} {L : Multiset (Multiset B)} (m : (i,j) ∈ W)
    (g : Labelled (Fintype.card A) (Fintype.card B) (debit d) (debit t) W L) :
    P x y I J := by
  obtain ⟨h,v,r,hc,vc,ex,ey,w,_⟩ := g
  obtain ⟨a,run⟩ := r.tour
  exact r.real hc vc d t ex ey hd ht ed et dx ty (run.hit (w _ m))
theorem credits_card (l : List (A × ℕ)) : (credits l).card=(l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih => cases p; simp [ih]

theorem Deck.endgame {n k : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)} {y : B} (t : ℕ) {l : List (A × ℕ)}
    (r : Deck n k X Y W L l y t) (e : t=l.length) (s : (credits l).card=2) :
    Labelled n k X Y W L := by
  induction t generalizing l with
  | zero =>
    have h := List.length_eq_zero_iff.mp e.symm
    simp [h] at s
  | succ t ih =>
    have left : ∀ {l : List (A × ℕ)} {x : A}, Deck n k X Y W L ((x,0)::l) y (t+1) →
        t=l.length → (credits l).card=2 → Labelled n k X Y W L := by
      intro l x h el sl
      rcases l with _|⟨⟨u,d⟩,l⟩
      · simp at sl
      exact ih h.pop el sl
    cases l with
    | nil => simp at e
    | cons p l =>
      obtain ⟨x,d⟩ := p
      cases d with
      | zero => exact left r (by simpa using e) (by simpa using s)
      | succ d =>
        rcases List.eq_nil_or_concat l with rfl|⟨m,⟨b,z⟩,e'⟩
        · simp at s
          refine r.tie e ?_
          intro a b l₁ l₂ ha hb
          have p : x=a := (List.cons.inj ha).1
          have q : x=b := by simpa using congrArg List.getLast? hb
          subst a b
          rw [show d+1=2 by omega,credits_cons,credits_nil,add_zero]
          rfl
        rw [e',List.concat_eq_append,← List.cons_append] at r e s
        cases z with
        | zero =>
          have u := r.rev
          rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at u
          exact left u (by simp at e; simpa using e) (by simpa [add_comm] using s)
        | succ z =>
          have ec : d+1+(credits m).card+(z+1)=2 := by simp only [credits_append,credits_cons,credits_nil,add_zero,Multiset.card_add,Multiset.card_replicate] at s; exact s
          have em : credits m=0 := Multiset.card_eq_zero.mp (by omega)
          refine r.tie e ?_
          intro a c l₁ l₂ ha hb
          have p : x=a := by simpa using (congrArg List.head? ha)
          have q : b=c := by simpa only [List.map_append,List.map_singleton,List.getLast?_concat,Option.some.injEq] using (congrArg List.getLast? hb)
          subst a c
          rw [show d+1=1 by omega,show z+1=1 by omega]
          simp only [credits_append,credits_cons,credits_nil,em,add_zero]
          exact add_comm _ _
def labels (M : Multiset A) (d : A → ℕ) :=
  total M (fun x => Multiset.replicate (d x) x)
@[simp] theorem labels_zero (d : A → ℕ) : labels 0 d=0 := by simp [labels]
@[simp] theorem labels_add (M N : Multiset A) (d : A → ℕ) :
    labels (M+N) d=labels M d+labels N d := total_add _ _ _
@[simp] theorem labels_one (x : A) (d : A → ℕ) : labels {x} d=Multiset.replicate (d x) x :=
  total_singleton _ _
theorem labels_all [Fintype A] (d : A → ℕ) : labels univ.val d=debit d := rfl

def sixes (ys : List B) := labels (ys : Multiset B) (fun _ => 6)
@[simp] theorem sixes_cons (b : B) (l : List B) :
    sixes (b::l)=Multiset.replicate 6 b+sixes l := by
  rw [sixes,← Multiset.cons_coe,← Multiset.singleton_add,labels_add,labels_one]; rfl

def track : List B → Multiset (Multiset B)
| [] => 0
| [y] => {couple y y}
| z::y::t => {couple y z}+track (y::t)

def Hit (d : A → ℕ) (W : Contacts A B) (r : Set (ℕ × B)) :=
  ∀ z ∈ r, ∃ a, d a=z.1 ∧ (a,z.2) ∈ W
theorem Hit.touch {d : A → ℕ} {W : Contacts A B} {r : Set (ℕ × B)}
    {x : A} {y : B} (h : Hit d W r) :
    Hit d (insert (x,y) W) (insert (d x,y) r) := by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact ⟨x,rfl,Set.mem_insert _ _⟩
  obtain ⟨a,e,g⟩ := h _ hz
  exact ⟨a,e,Set.mem_insert_of_mem _ g⟩

abbrev Shapes := List (ℕ × ℕ)
def depict (d : A → ℕ) (l : List (A × ℕ)) (s : Shapes) :=
  List.Forall₂ (fun a p => a.2=p.1 ∧ (p.2=0 ∨ d a.1=p.2)) l s

def Held (d : A → ℕ) (M : Multiset A) (ys : List B) (r : Set (ℕ × B))
    (s : Shapes) (t : ℕ) :=
  ∃ y l W u, ys=y::u ∧ Hit d W r ∧ depict d l s ∧
    Deck M.card ys.length (labels M d) (sixes ys) W (track ys) l y t

def Closed (d : A → ℕ) (M : Multiset A) (ys : List B) (r : Set (ℕ × B)) :=
  ∃ W, Hit d W r ∧ Labelled M.card ys.length (labels M d) (sixes ys) W (track ys)

namespace Held
variable {d : A → ℕ} {M : Multiset A} {ys : List B} {r : Set (ℕ × B)}
    {s : Shapes} {t n m p v : ℕ} {y : B}

theorem rev (h : Held d M ys r s t) : Held d M ys r s.reverse t := by
  obtain ⟨y,l,W,u,e,g,k,a⟩ := h
  exact ⟨y,l.reverse,W,u,e,g,List.forall₂_reverse_iff.mpr k,a.rev⟩

theorem pop (h : Held d M ys r ((0,p)::(m,v)::s) (t+1)) :
    Held d M ys r ((m,v)::s) t := by
  obtain ⟨y,l,W,u,e,g,k,a⟩ := h
  cases k with
  | @cons x _ _ _ hx k =>
    obtain ⟨x,d⟩ := x
    have hd : d=0 := hx.1
    subst d
    cases k with
    | @cons z _ _ _ hz k =>
      obtain ⟨z,b⟩ := z
      exact ⟨y,_,W,u,e,g,List.Forall₂.cons hz k,a.pop⟩

theorem push (h : Held d M ys r ((n+1,p)::s) (t+1)) (z : A) (e : d z=m+1) :
    Held d ({z}+M) ys r ((m,m+1)::(n,p)::s) t := by
  obtain ⟨y,l,W,u,eq,g,k,a⟩ := h
  cases k with
  | @cons x _ _ _ hx k =>
    obtain ⟨x,b⟩ := x
    have hb : b=n+1 := hx.1
    subst b
    refine ⟨y,(z,m)::(x,n)::_,W,u,eq,g,.cons ⟨rfl,.inr e⟩ (.cons ⟨rfl,hx.2⟩ k),?_⟩
    rw [Multiset.card_add,Multiset.card_singleton,add_comm 1,labels_add,labels_one,e]
    exact a.push z m

theorem touch {u : List B} (h : Held d M (y::u) r ((n,p)::s) t) (hp : p≠0) :
    Held d M (y::u) (insert (p,y) r) ((n,p)::s) t := by
  obtain ⟨y',l,W,u',eq,g,k,a⟩ := h
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  cases k with
  | @cons x _ _ _ hx k =>
    obtain ⟨x,b⟩ := x
    have hb : d x=p := hx.2.resolve_left hp
    refine ⟨_,_,_,_,rfl,?_,.cons hx k,a.touch⟩
    rw [← hb]
    exact g.touch
end Held
namespace depict
variable {d : A → ℕ} {l : List (A × ℕ)} {s : Shapes}
theorem shape (p : depict d l s) : l.map Prod.snd=s.map Prod.fst := by
  induction p with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,h.1,ih]

theorem hide (p : depict d l s) :
    depict d l (s.map (fun z => (z.1,0))) := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1,.inl rfl⟩ ih

theorem tail {m v : ℕ} (p : depict d l (s++[(m,v)])) :
    ∃ a k, l=k++[(a,m)] ∧ depict d k s ∧ (v=0 ∨ d a=v) := by
  have q := List.forall₂_reverse_iff.mpr p
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at q
  obtain ⟨⟨a,u⟩,k,hu,q,hk⟩ := List.forall₂_cons_right_iff.mp q
  have hm : u=m := hu.1
  subst u
  exact ⟨a,k.reverse,by simpa using congrArg List.reverse hk,
    (by have t := List.forall₂_reverse_iff.mpr q; simpa [depict] using t),hu.2⟩

theorem snoc (p : depict d l s) {v : ℕ} {a : A} (m : ℕ) (h : v=0 ∨ d a=v) :
    depict d (l++[(a,m)]) (s++[(m,v)]) := by
  induction p with
  | nil => exact .cons ⟨rfl,h⟩ .nil
  | cons h _ ih => exact .cons h ih
end depict

namespace Held
variable {d : A → ℕ} {M : Multiset A} {ys : List B} {r : Set (ℕ × B)}
    {s : Shapes} {t n m p v : ℕ} {y : B}

theorem hide (h : Held d M ys r s t) :
    Held d M ys r (s.map fun z => (z.1,0)) t := by
  obtain ⟨y,l,W,u,e,g,k,a⟩ := h
  exact ⟨y,l,W,u,e,g,k.hide,a⟩

theorem adv (h : Held d M ys r ((n+1,p)::(s++[(m+1,v)])) 0) (z : B) :
    Held d M (z::ys) r ((n,p)::(s++[(m,v)])) 4 := by
  obtain ⟨y,l,W,u,rfl,g,k,a⟩ := h
  obtain ⟨⟨x,b⟩,l',hx,hk,rfl⟩ := List.forall₂_cons_right_iff.mp k
  have he : b=n+1 := hx.1
  subst b
  obtain ⟨i,l,rfl,q,hi⟩ := depict.tail hk
  refine ⟨z,(x,n)::(l++[(i,m)]),W,y::u,rfl,g,.cons ⟨rfl,hx.2⟩ (q.snoc _ hi),?_⟩
  rw [sixes_cons]
  exact a.advance 4 z

theorem close (h : Held d M ys r s t) (hs : t=s.length) (he : (s.map Prod.fst).sum=2) :
    Closed d M ys r := by
  obtain ⟨y,l,W,u,_,g,k,a⟩ := h
  exact ⟨W,g,Deck.endgame _ a (hs.trans (List.Forall₂.length_eq k).symm)
    (by rw [credits_card,k.shape,he])⟩
end Held
theorem pull {d : A → ℕ} {M : Multiset A} {x : ℕ} {I : Bag} (h : M.map d=x ::ₘ I) :
    ∃ a N, M=a ::ₘ N ∧ d a=x ∧ N.map d=I := by
  have m : x∈M.map d := h.symm ▸ Multiset.mem_cons_self _ _
  obtain ⟨a,ha,e⟩ := Multiset.mem_map.mp m
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons,e] at h
  exact ⟨a,N,rfl,e,(Multiset.cons_inj_right _).mp h⟩
theorem divide {d : A → ℕ} {M : Multiset A} {I J : Bag} (h : M.map d=I+J) :
    ∃ U V, M=U+V ∧ U.map d=I ∧ V.map d=J := by
  induction I using Multiset.induction_on generalizing M with
  | empty => exact ⟨0,M,by simp_all⟩
  | cons x I ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨a,N,e,u,m⟩ := pull h
    obtain ⟨U,V,rfl,p,q⟩ := ih m
    exact ⟨a ::ₘ U,V,by rw [e,Multiset.cons_add],by rw [Multiset.map_cons,p,u],q⟩

def Move (s : Shapes) (t : ℕ) (u : Shapes) (w : ℕ) (n : ℕ) (I : Bag) :=
  ∀ ⦃A B : Type⦄ ⦃d : A → ℕ⦄ ⦃M : Multiset A⦄ ⦃ys : List B⦄ ⦃r : Set (ℕ × B)⦄,
  Held d M ys r s t → ∀ (N : Multiset A) (l : List B), N.map d=I → l.length=n →
    Held d (N+M) (l.reverse++ys) r u w

namespace Move
variable {s u v : Shapes} {t w z n m : ℕ} {I J : Bag}

theorem simple (f : ∀ {A B : Type} {d : A → ℕ} {M : Multiset A} {ys : List B}
    {r : Set (ℕ × B)}, Held d M ys r s t → Held d M ys r u w) :
    Move s t u w 0 0 := by
  intro A B d M ys r h N l e el
  have p : N=0 := by simpa using e
  rw [p,zero_add,List.length_eq_zero_iff.mp el,List.reverse_nil,List.nil_append]
  exact f h

theorem refl (s : Shapes) (t : ℕ) : Move s t s t 0 0 := simple fun h => h
theorem mirror (s : Shapes) (t : ℕ) : Move s t s.reverse t 0 0 := simple Held.rev
theorem erase (s : Shapes) (t : ℕ) :
    Move s t (s.map fun x => (x.1,0)) t 0 0 := simple Held.hide
theorem pop (p a b : ℕ) (s : Shapes) (t : ℕ) :
    Move ((0,p)::(a,b)::s) (t+1) ((a,b)::s) t 0 0 := simple Held.pop
theorem push (a b : ℕ) (s : Shapes) (t m : ℕ) :
    Move ((a+1,b)::s) (t+1) ((m,m+1)::(a,b)::s) t 0 {m+1} := by
  intro A B d M ys r h N l e el
  obtain ⟨x,K,r,xm,ek⟩ := pull e
  have u : K=0 := by simpa using ek
  rw [r,u,Multiset.cons_zero,List.length_eq_zero_iff.mp el,List.reverse_nil,List.nil_append]
  exact h.push x xm

theorem advance (a b c e : ℕ) (s : Shapes) :
    Move ((a+1,b)::(s++[(c+1,e)])) 0 ((a,b)::(s++[(c,e)])) 4 1 0 := by
  intro A B d M ys r h N l p el
  have u : N=0 := by simpa using p
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp el
  rw [u,zero_add,List.reverse_singleton,List.singleton_append]
  exact h.adv y

theorem seq (h : Move s t u w n I) (k : Move u w v z m J) :
    Move s t v z (n+m) (I+J) := by
  intro A B d M ys r g N l e el
  obtain ⟨U,V,rfl,p,q⟩ := divide e
  have a := h g U (l.take n) p (by rw [List.length_take]; omega)
  have b := k a V (l.drop n) q (by rw [List.length_drop]; omega)
  rw [add_left_comm,← List.append_assoc,← List.reverse_append,List.take_append_drop] at b
  rwa [add_assoc]

theorem change (h : Move s t u w n I) (e : I=J) (f : n=m) : Move s t u w m J :=
  e ▸ f ▸ h
end Move
def base (p : List ℕ) := p.map (fun x => (x,x+2))
def fresh (p : List ℕ) := p.map (fun x => x+2)

theorem order {M : Multiset A} {d : A → ℕ} {p : List ℕ} (h : M.map d=fresh p) :
    ∃ l : List (A × ℕ), l.length=p.length ∧ depict d l (base p) ∧
      alloc l=labels M d ∧ ∀ x ∈ fresh p, ∃ a ∈ l.map Prod.fst, d a=x := by
  induction p generalizing M with
  | nil =>
    have e : M=0 := by simpa [fresh] using h
    exact ⟨[],by simp [base,alloc,depict,e,fresh]⟩
  | cons n p ih =>
    obtain ⟨a,K,rfl,e,g⟩ := pull (x:=n+2) (I:=fresh p) h
    obtain ⟨l,r,b,z,k⟩ := ih g
    refine ⟨(a,n)::l,by simp [r],.cons ⟨rfl,.inr e⟩ b,?_,?_⟩
    · rw [alloc,← Multiset.cons_coe,← Multiset.singleton_add,total_add,total_singleton,
        ← Multiset.singleton_add,labels_add,labels_one,e,← z]
      rfl
    intro x hx
    change x ∈ (n+2) :: fresh p at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨a,List.mem_cons_self,e⟩
    obtain ⟨u,m,q⟩ := k _ hx
    exact ⟨u,List.mem_cons_of_mem _ m,q⟩

def Saved (x j : ℕ) (ys : List B) (r : Set (ℕ × B)) :=
  x=0 ∨ ∃ y, ys[j]?=some y ∧ (x,y)∈r
theorem Saved.more {x j : ℕ} {ys : List B} {r : Set (ℕ × B)}
    (h : Saved x j ys r) (l : List B) : Saved x j (ys++l) r := by
  rcases h with h|⟨y,g,p⟩
  · exact .inl h
  have e : j<ys.length := (List.getElem?_eq_some_iff.mp g).choose
  exact .inr ⟨y,by rwa [List.getElem?_append_left e],p⟩

def Opening (x j : ℕ) (s : Shapes) (t n : ℕ) (I : Bag) :=
  ∀ ⦃A B : Type⦄ ⦃d : A → ℕ⦄ (M : Multiset A) (ys : List B),
    M.map d=I → ys.length=n → ∃ r, Saved x j ys r ∧ Held d M ys.reverse r s t

def Game (x j n : ℕ) (I : Bag) :=
  ∀ ⦃A B : Type⦄ ⦃d : A → ℕ⦄ (M : Multiset A) (ys : List B),
    M.map d=I → ys.length=n → ∃ r, Saved x j ys r ∧ Closed d M ys.reverse r

namespace Opening
variable {x j t n m w : ℕ} {I J : Bag} {s u : Shapes}
theorem first (p : List ℕ) (g : p≠[]) (e : p.length+t=4) (m : x=0 ∨ x∈fresh p) :
    Opening x 0 (base p) t 1 (fresh p) := by
  intro A B d M ys h el
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp el
  obtain ⟨l,hl,b,a,f⟩ := order (p:=p) h
  let W : Contacts A B := {z | z.1 ∈ l.map Prod.fst ∧ z.2=y}
  let r : Set (ℕ × B) := {z | z.1 ∈ fresh p ∧ z.2=y}
  have hr : Hit d W r := by
    intro q hq
    obtain ⟨v,hv,z⟩ := f _ hq.1
    exact ⟨v,z,hv,hq.2⟩
  have z : M.card=l.length := by
    rw [hl,← Multiset.card_map d,h,Multiset.coe_card]
    simp [fresh]
  refine ⟨r,m.imp_right (fun m => ⟨y,rfl,m,rfl⟩),y,l,W,[],rfl,hr,b,?_⟩
  rw [z,← a]
  exact Deck.beginAt 4 y l (by intro el; simp [el] at hl; exact g (List.length_eq_zero_iff.mp hl.symm)) t
    (by omega) W (fun _ h => h)

theorem seq (h : Opening x j s t n I) (g : Move s t u w m J) :
    Opening x j u w (n+m) (I+J) := by
  intro A B d M ys e el
  obtain ⟨U,V,rfl,p,q⟩ := divide e
  obtain ⟨r,a,b⟩ := h U (ys.take n) p (by rw [List.length_take]; omega)
  have k := g b V (ys.drop n) q (by rw [List.length_drop]; omega)
  rw [← List.reverse_append,List.take_append_drop,add_comm V] at k
  have c := a.more (ys.drop n)
  rw [List.take_append_drop] at c
  exact ⟨r,c,k⟩

theorem tag {p a : ℕ} (h : Opening 0 0 ((a,p)::s) t (n+1) I) (hp : p≠0) :
    Opening p n ((a,p)::s) t (n+1) I := by
  intro A B d M ys e el
  obtain ⟨r,_,q⟩ := h M ys e el
  rcases List.eq_nil_or_concat ys with rfl|⟨l,y,rfl⟩
  · simp at el
  rw [List.concat_eq_append] at q el ⊢
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at q
  have eq : n=l.length := by simpa using el.symm
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  refine ⟨insert (p,y) r,.inr ⟨y,?_,Set.mem_insert _ _⟩,q.touch hp⟩
  rw [eq]
  simp

theorem close (h : Opening x j s t n I) (e : t=s.length) (g : (s.map Prod.fst).sum=2) :
    Game x j n I := by
  intro A B d M ys p q
  obtain ⟨r,a,b⟩ := h M ys p q
  exact ⟨r,a,b.close e g⟩
end Opening
namespace Move
variable {s u : Shapes} {I : Bag} {t z n a b c e : ℕ}

theorem flip (h : Move s t u z n I) : Move s t u.reverse z n I :=
  by simpa only [add_zero] using h.seq (mirror _ _)

theorem clear (h : Move s t u z n I) :
    Move s t (u.map fun x => (x.1,0)) z n I :=
  by simpa only [add_zero] using h.seq (erase _ _)

theorem drop (h : Move s t ((0,b)::(a,e)::u) (z+1) n I) :
    Move s t ((a,e)::u) z n I :=
  by simpa only [add_zero] using h.seq (pop _ _ _ _ _)

theorem take (h : Move s t ((a+1,b)::u) (z+1) n I) (m : ℕ) :
    Move s t ((m,m+1)::(a,b)::u) z n (I+{m+1}) :=
  by simpa only [add_zero] using h.seq (push _ _ _ _ m)

theorem two (h : Move s t [(a+1,b),(c+1,e)] 0 n I) :
    Move s t [(a,b),(c,e)] 4 (n+1) I :=
  by simpa only [add_zero,List.nil_append] using h.seq (advance a b c e [])

theorem four {i j : ℕ × ℕ} (h : Move s t [(a+1,b),i,j,(c+1,e)] 0 n I) :
    Move s t [(a,b),i,j,(c,e)] 4 (n+1) I :=
  by simpa only [add_zero,List.cons_append,List.nil_append] using h.seq (advance a b c e [i,j])

theorem six {i j l m : ℕ × ℕ} (h : Move s t [(a+1,b),i,j,l,m,(c+1,e)] 0 n I) :
    Move s t [(a,b),i,j,l,m,(c,e)] 4 (n+1) I :=
  by simpa only [add_zero,List.cons_append,List.nil_append] using h.seq (advance a b c e [i,j,l,m])

def pivot (a b : ℕ) : ℕ → Shapes
| 0 => [(a,b),(0,0)]
| 1 => [(a,b),(0,0),(0,0),(0,0)]
| _ => [(0,0),(a,b),(0,0),(0,0)]

theorem single (j x : ℕ) :
    Move (pivot (x+4) 0 j) 4 (pivot x 0 j) 4 2 (Multiset.replicate 4 2) := by
  match j with
  | 0 =>
    exact ((refl [(x+4,0),(0,0)] 4).flip.drop.flip.take 1 |>.flip.take 1 |>.flip.take 1
      |>.four.flip.drop.flip.drop.flip.take 1 |>.flip.drop.two.clear)
  | 1 =>
    exact ((refl [(x+4,0),(0,0),(0,0),(0,0)] 4).flip.drop.drop.drop.flip.take 1 |>.two.flip.take 1
      |>.take 1 |>.take 1 |>.flip.drop.four.clear)
  | _+2 =>
    exact ((refl [(0,0),(x+4,0),(0,0),(0,0)] 4).flip.drop.flip.drop.flip.drop.flip.take 1
      |>.two.flip.take 1 |>.flip.drop.flip.take 1 |>.flip.take 1 |>.four.clear)

theorem power (j x k : ℕ) :
    Move (pivot (4*k+x) 0 j) 4 (pivot x 0 j) 4 (2*k) (Multiset.replicate (4*k) 2) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,zero_add,Multiset.replicate_zero]
    exact refl _ _
  | succ k ih =>
    rw [show 4*(k+1)+x=4*k+x+4 by omega,show 2*(k+1)=2+2*k by omega,
        show 4*(k+1)=4+4*k by omega,Multiset.replicate_add]
    exact (single j (4*k+x)).seq ih
end Move
def unit (x : ℕ) : Bag := {x}+Multiset.replicate (x-3) 2

def num (b : Bool) : ℕ := if b then 1 else 0
def state (b : Bool) : Shapes :=
  if b then [(0,0),(1,0)] else [(0,0),(0,0),(0,0),(2,0)]

def Link (i j : Bool) (I : Bag) :=
  ∃ n, I.card+num j=2*n+num i ∧ Move (state i) 4 (state j) 4 n I
def EndAt (i : Bool) (I : Bag) :=
  ∃ n s t, I.card=2*n+num i ∧ Move (state i) 4 s t n I ∧ t=s.length ∧ (s.map Prod.fst).sum=2
def First (x : ℕ) (j : Bool) (I : Bag) :=
  ∃ n, I.card+num j=2*n ∧ Opening x 0 (state j) 4 n I
def Won (x : ℕ) (I : Bag) :=
  ∃ n, I.card=2*n ∧ Game x 0 n I

theorem count_unit (a : ℕ) (h : 3≤a) : (unit a).card=a-2 := by
  simp [unit]; omega

namespace Packet
variable {x n t : ℕ} {s : Shapes} {I J : Bag} {i j : Bool}
theorem via (h : Move (state i) 4 (state j) 4 n I)
    (e : I=J) (k : J.card+num j=2*n+num i) : Link i j J := by
  subst J; exact ⟨n,k,h⟩

theorem out (h : Move (state i) 4 s t n I) (e : I=J) (k : J.card=2*n+num i)
    (u : t=s.length) (v : (s.map Prod.fst).sum=2) : EndAt i J := by
  subst J; exact ⟨n,s,t,k,h,u,v⟩

theorem into (h : Opening x 0 (state j) 4 n I)
    (e : I=J) (k : J.card+num j=2*n) : First x j J := by
  subst J; exact ⟨n,k,h⟩

theorem win (h : Opening x 0 s t n I) (e : I=J)
    (k : J.card=2*n) (u : t=s.length) (v : (s.map Prod.fst).sum=2) : Won x J := by
  subst J; exact ⟨n,k,h.close u v⟩
theorem unitPlus (a b : ℕ) (h : 3≤b) :
    unit (4*a+b)={4*a+b}+Multiset.replicate (b-3) 2+Multiset.replicate (4*a) 2 := by
  rw [unit,show 4*a+b-3=b-3+4*a by omega,Multiset.replicate_add,add_assoc]

theorem popRep (n : ℕ) (x : ℕ) :
    Multiset.replicate (n+1) x={x}+Multiset.replicate n x :=
  by rw [Multiset.replicate_succ,Multiset.singleton_add]

theorem reset {x j n t : ℕ} {s : Shapes} {I : Bag} (_ : Opening x j s t n I) :
    Move s t s t 0 0 := Move.refl _ _

set_option maxHeartbeats 1000000 in
theorem RRE : Link true true (unit 4) := by
  -- lAlElCmA.
  have h := Move.refl (state true) 4 |>.drop |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem RRi (k : ℕ) : Link true true (unit (4*k+8)) := by
  -- lAlilCmA.*lClClCmA.lCmAlAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+7) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 5 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 8 (by decide)]
    change (({(4*k+8)}+{2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RRgg (k l : ℕ) : Link true true (unit (4*k+6)+unit (4*l+6)) := by
  -- lAlglCmA.*lglClCmA.lClCmAlA.*lCmAlAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+5) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 3 k)
  have h := h |>.take (4*l+5) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.clear.seq (Move.power 1 3 l) |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 6 (by decide)]
    rw [unitPlus l 6 (by decide)]
    change (({(4*k+6)}+{2}+Multiset.replicate (4*k) 2+{(4*l+6)}+{2}+{2}+{2}+{2}+Multiset.replicate (4*l) 2+{2}) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+6)}+({2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RRDD : Link true true (unit 3+unit 3) := by
  -- lAlDlDmA.
  have h := Move.refl (state true) 4 |>.drop |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem RRDh (l : ℕ) : Link true true (unit 3+unit (4*l+7)) := by
  -- lAlhlCmA.*lClClCmA.lDmAlAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+6) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 2 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.clear
  refine via h ?_ ?_
  · rw [unitPlus l 7 (by decide)]
    change (({(4*l+7)}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{3}) : Bag) =
      ({3})+({(4*l+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RRhh (k l : ℕ) : Link true true (unit (4*k+7)+unit (4*l+7)) := by
  -- lAlhlCmA.*lhlClCmA.lClCmAlA.lClCmAlA.*lAlCmAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+6) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 k)
  have h := h |>.take (4*l+6) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.clear.seq (Move.power 2 3 l)
  have h := h |>.drop |>.take 1 |>.flip |>.drop |>.drop |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 7 (by decide)]
    rw [unitPlus l 7 (by decide)]
    change (({(4*k+7)}+{2}+Multiset.replicate (4*k) 2+{(4*l+7)}+{2}+{2}+{2}+{2}+{2}+{2}+Multiset.replicate (4*l) 2+{2}) : Bag) =
      ({(4*k+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RRFF : Link true true (unit 5+unit 5) := by
  -- lAlFlFmA.lClClClC.lAlAlAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take 4 |>.take 4 |>.flip |>.drop |>.two |>.take 1 |>.take 1
  have h := h |>.take 1 |>.take 1 |>.six |>.drop |>.drop |>.drop |>.drop |>.two |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem RRFj (l : ℕ) : Link true true (unit 5+unit (4*l+9)) := by
  -- lAljlCmA.*lClClCmA.lFmAlAlA.lClClClC.lAlAlAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+8) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 6 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 4 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.take 1 |>.take 1 |>.take 1 |>.take 1 |>.six |>.drop |>.drop |>.drop
  have h := h |>.drop |>.two |>.clear
  refine via h ?_ ?_
  · rw [unitPlus l 9 (by decide)]
    change (({(4*l+9)}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{5}+{2}+{2}+{2}+{2}) : Bag) =
      ({5}+({2}+{2}))+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RRjj (k l : ℕ) : Link true true (unit (4*k+9)+unit (4*l+9)) := by
  -- lAljlCmA.*ljlClCmA.lClCmAlA.lClCmAlA.lClCmAlA.lClCmAlA.*lAlCmAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+8) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 6 k)
  have h := h |>.take (4*l+8) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.take 1
  have h := h |>.take 1 |>.flip |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.four |>.clear.seq (Move.power 2 3 l) |>.drop |>.take 1 |>.flip |>.drop |>.drop |>.two
  have h := h |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 9 (by decide)]
    rw [unitPlus l 9 (by decide)]
    change (({(4*k+9)}+{2}+Multiset.replicate (4*k) 2+{(4*l+9)}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+Multiset.replicate (4*l) 2+{2}) : Bag) =
      ({(4*k+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXD : EndAt true (unit 3) := by
  -- lAlD
  have h := Move.refl (state true) 4 |>.drop |>.take 2 |>.clear
  refine out h ?_ ?_ rfl rfl
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem RXF : EndAt true (unit 5) := by
  -- lAlFlCmA.lC
  have h := Move.refl (state true) 4 |>.drop |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.take 1 |>.clear
  refine out h ?_ ?_ rfl rfl
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem RXh (k : ℕ) : EndAt true (unit (4*k+7)) := by
  -- lAlhlCmA.*lClClCmA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+6) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus k 7 (by decide)]
    change (({(4*k+7)}+{2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}) : Bag) =
      ({(4*k+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXj (k : ℕ) : EndAt true (unit (4*k+9)) := by
  -- lAljlCmA.*lClClCmA.lCmAlAlA.lC
  have h := Move.refl (state true) 4 |>.drop |>.take (4*k+8) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 6 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.take 1 |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus k 9 (by decide)]
    change (({(4*k+9)}+{2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXDg (l : ℕ) : EndAt true (unit 3+unit (4*l+6)) := by
  -- lAlglCmA.*lDlClCmA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+5) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 3 l)
  have h := h |>.take 2 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus l 6 (by decide)]
    change (({(4*l+6)}+{2}+Multiset.replicate (4*l) 2+{3}+{2}+{2}) : Bag) =
      ({3})+({(4*l+6)}+({2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXFg (l : ℕ) : EndAt true (unit 5+unit (4*l+6)) := by
  -- lAlglCmA.*lFlClCmA.lClCmAlA.
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+5) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 3 l)
  have h := h |>.take 4 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop
  have h := h |>.drop |>.four |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus l 6 (by decide)]
    change (({(4*l+6)}+{2}+Multiset.replicate (4*l) 2+{5}+{2}+{2}+{2}+{2}) : Bag) =
      ({5}+({2}+{2}))+({(4*l+6)}+({2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXgh (k l : ℕ) : EndAt true (unit (4*k+6)+unit (4*l+7)) := by
  -- lAlhlCmA.*lglClCmA.lClCmAlA.lClCmAlA.*
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+6) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 l)
  have h := h |>.take (4*k+5) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.clear.seq (Move.power 2 2 k)
  have h := h |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus k 6 (by decide)]
    rw [unitPlus l 7 (by decide)]
    change (({(4*l+7)}+{2}+Multiset.replicate (4*l) 2+{(4*k+6)}+{2}+{2}+{2}+{2}+{2}+{2}+Multiset.replicate (4*k) 2) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem RXgj (k l : ℕ) : EndAt true (unit (4*k+6)+unit (4*l+9)) := by
  -- lAljlCmA.*lClClCmA.lgmAlAlA.lClClClC.lAlAlAlA.*lAlC
  have h := Move.refl (state true) 4 |>.drop |>.take (4*l+8) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 6 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take (4*k+5) |>.flip |>.drop
  have h := h |>.drop |>.drop |>.two |>.take 1 |>.take 1 |>.take 1 |>.take 1 |>.six |>.drop |>.drop
  have h := h |>.drop |>.drop |>.two |>.flip |>.clear.seq (Move.power 0 2 k) |>.flip |>.drop |>.take 1
  have h := h |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus k 6 (by decide)]
    rw [unitPlus l 9 (by decide)]
    change (({(4*l+9)}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{(4*k+6)}+{2}+{2}+{2}+{2}+Multiset.replicate (4*k) 2+{2}) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZRD : Link false true (unit 3) := by
  -- lAlAlAlD.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take 2 |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem ZRh (k : ℕ) : Link false true (unit (4*k+7)) := by
  -- lAlAlAlh.*lClClCmA.lCmAlAlA.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*k+6) |>.two |>.clear.seq (Move.power 0 5 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 7 (by decide)]
    change (({(4*k+7)}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZZg (k : ℕ) : Link false false (unit (4*k+6)) := by
  -- lAlAlAlg.*lClClCmA.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*k+5) |>.two |>.clear.seq (Move.power 0 4 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 6 (by decide)]
    change (({(4*k+6)}+Multiset.replicate (4*k) 2+{2}+{2}+{2}) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZZFF : Link false false (unit 5+unit 5) := by
  -- lAlAlAlF.lFlClCmA.lClCmAlA.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take 4 |>.two |>.take 4 |>.take 1
  have h := h |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four
  have h := h |>.flip |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem ZZFj (l : ℕ) : Link false false (unit 5+unit (4*l+9)) := by
  -- lAlAlAlj.*lFlClCmA.lClCmAlA.lClCmAlA.mAlAlClC.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*l+8) |>.two |>.clear.seq (Move.power 0 7 l)
  have h := h |>.take 4 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop
  have h := h |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.flip |>.drop |>.drop
  have h := h |>.take 1 |>.take 1 |>.four |>.clear
  refine via h ?_ ?_
  · rw [unitPlus l 9 (by decide)]
    change (({(4*l+9)}+Multiset.replicate (4*l) 2+{5}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}) : Bag) =
      ({5}+({2}+{2}))+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZZjj (k l : ℕ) : Link false false (unit (4*k+9)+unit (4*l+9)) := by
  -- lAlAlAlj.*ljlClCmA.lClCmAlA.lClCmAlA.lClCmAlA.lClCmAlA.lClCmAlA.*
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*k+8) |>.two |>.clear.seq (Move.power 0 7 k)
  have h := h |>.take (4*l+8) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.take 1
  have h := h |>.take 1 |>.flip |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.clear.seq (Move.power 1 2 l)
  have h := h |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 9 (by decide)]
    rw [unitPlus l 9 (by decide)]
    change (({(4*k+9)}+Multiset.replicate (4*k) 2+{(4*l+9)}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+Multiset.replicate (4*l) 2) : Bag) =
      ({(4*k+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZZEE : Link false false (unit 4+unit 4) := by
  -- lAlAlAlE.lEmAlClC.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take 3 |>.two |>.take 3 |>.flip |>.drop
  have h := h |>.take 1 |>.take 1 |>.four |>.clear
  refine via h ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem ZZEi (l : ℕ) : Link false false (unit 4+unit (4*l+8)) := by
  -- lAlAlAli.*lElClCmA.lClCmAlA.lClCmAlA.
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*l+7) |>.two |>.clear.seq (Move.power 0 6 l)
  have h := h |>.take 3 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop
  have h := h |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus l 8 (by decide)]
    change (({(4*l+8)}+Multiset.replicate (4*l) 2+{4}+{2}+{2}+{2}+{2}+{2}+{2}) : Bag) =
      ({4}+({2}))+({(4*l+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZZii (k l : ℕ) : Link false false (unit (4*k+8)+unit (4*l+8)) := by
  -- lAlAlAli.*lilClCmA.lClCmAlA.lClCmAlA.lClCmAlA.mAlAlClC.*
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*k+7) |>.two |>.clear.seq (Move.power 0 6 k)
  have h := h |>.take (4*l+7) |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.take 1 |>.flip
  have h := h |>.drop |>.drop |>.four |>.take 1 |>.take 1 |>.flip |>.drop |>.drop |>.four |>.take 1
  have h := h |>.take 1 |>.flip |>.drop |>.drop |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1
  have h := h |>.four |>.flip |>.clear.seq (Move.power 1 2 l) |>.flip |>.clear
  refine via h ?_ ?_
  · rw [unitPlus k 8 (by decide)]
    rw [unitPlus l 8 (by decide)]
    change (({(4*k+8)}+Multiset.replicate (4*k) 2+{(4*l+8)}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+{2}+Multiset.replicate (4*l) 2) : Bag) =
      ({(4*k+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)+({(4*l+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem ZXE : EndAt false (unit 4) := by
  -- lAlAlAlE.lC
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take 3 |>.two |>.take 1 |>.clear
  refine out h ?_ ?_ rfl rfl
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem ZXi (k : ℕ) : EndAt false (unit (4*k+8)) := by
  -- lAlAlAli.*lClClCmA.lCmAlAlA.lC
  have h := Move.refl (state false) 4 |>.drop |>.drop |>.drop |>.take (4*k+7) |>.two |>.clear.seq (Move.power 0 6 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.take 1 |>.clear
  refine out h ?_ ?_ rfl rfl
  · rw [unitPlus k 8 (by decide)]
    change (({(4*k+8)}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZg_C (k : ℕ) : First 2 false (unit (4*k+6)) := by
  -- g!lClClC.*
  have o := Opening.first (x:=0) (t:=3) [(4*k+4)] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [(4*k+4)]) 3 |>.take 1
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 1 2 k) |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 6 (by decide)]
    change (({(4*k+6)})+({2})+({2}+{2}+Multiset.replicate (4*k) 2) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZg_g (k : ℕ) : First (4*k+6) false (unit (4*k+6)) := by
  -- g!lClClC.*
  have o := Opening.first (x:=(4*k+6)) (t:=3) [(4*k+4)] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+4)]) 3 |>.take 1 |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 1 2 k)
  have h := h |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 6 (by decide)]
    change (({(4*k+6)})+({2}+{2}+{2}+Multiset.replicate (4*k) 2) : Bag) =
      ({(4*k+6)}+({2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZi_C (k : ℕ) : First 2 false (unit (4*k+8)) := by
  -- iC!lCmA.*lClClCmA.
  have o := Opening.first (x:=2) (t:=2) [(4*k+6), 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+6), 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 8 (by decide)]
    change (({(4*k+8)}+{2})+({2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}) : Bag) =
      ({(4*k+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZi_i (k : ℕ) : First (4*k+8) false (unit (4*k+8)) := by
  -- iC!lCmA.*lClClCmA.
  have o := Opening.first (x:=(4*k+8)) (t:=2) [(4*k+6), 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+6), 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 8 (by decide)]
    change (({(4*k+8)}+{2})+({2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}) : Bag) =
      ({(4*k+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XRF_C : First 2 true (unit 5) := by
  -- FC!lCmA.
  have o := Opening.first (x:=2) (t:=2) [3, 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [3, 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRF_F : First 5 true (unit 5) := by
  -- FC!lCmA.
  have o := Opening.first (x:=5) (t:=2) [3, 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [3, 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRh_C (k : ℕ) : First 2 true (unit (4*k+7)) := by
  -- h!lClClC.*lAlAlAlC.
  have o := Opening.first (x:=0) (t:=3) [(4*k+5)] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [(4*k+5)]) 3 |>.take 1
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 1 3 k) |>.flip |>.drop
  have h := h |>.drop |>.drop |>.take 1 |>.two |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 7 (by decide)]
    change (({(4*k+7)})+({2})+({2}+{2}+Multiset.replicate (4*k) 2+{2}) : Bag) =
      ({(4*k+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XRh_h (k : ℕ) : First (4*k+7) true (unit (4*k+7)) := by
  -- h!lClClC.*lAlAlAlC.
  have o := Opening.first (x:=(4*k+7)) (t:=3) [(4*k+5)] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+5)]) 3 |>.take 1 |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 1 3 k)
  have h := h |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 7 (by decide)]
    change (({(4*k+7)})+({2}+{2}+{2}+Multiset.replicate (4*k) 2+{2}) : Bag) =
      ({(4*k+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XRj_C (k : ℕ) : First 2 true (unit (4*k+9)) := by
  -- jC!lCmA.*lClClCmA.lCmAlAlA.
  have o := Opening.first (x:=2) (t:=2) [(4*k+7), 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+7), 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 5 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 9 (by decide)]
    change (({(4*k+9)}+{2})+({2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XRj_j (k : ℕ) : First (4*k+9) true (unit (4*k+9)) := by
  -- jC!lCmA.*lClClCmA.lCmAlAlA.
  have o := Opening.first (x:=(4*k+9)) (t:=2) [(4*k+7), 0] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*k+7), 0]) 2 |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 5 k)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus k 9 (by decide)]
    change (({(4*k+9)}+{2})+({2}+Multiset.replicate (4*k) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({(4*k+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*k) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XXE_C : Won 2 (unit 4) := by
  -- E!lC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [2]) 3 |>.take 1
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.clear
  have r := o.seq h
  refine win r ?_ ?_ rfl rfl
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XXE_E : Won 4 (unit 4) := by
  -- E!lC
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [2]) 3 |>.take 1 |>.clear
  have r := o.seq h
  refine win r ?_ ?_ rfl rfl
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRDE_C : First 2 true (unit 3+unit 4) := by
  -- D!lElCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [1]) 3 |>.take 3 |>.take 1
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRDE_D : First 3 true (unit 3+unit 4) := by
  -- D!lElCmA.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [1]) 3 |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRDE_E : First 4 true (unit 3+unit 4) := by
  -- D!lElCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [1]) 3 |>.take 3
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XRDg_D (l : ℕ) : First 3 true (unit 3+unit (4*l+6)) := by
  -- gD!lClC.*lAlAlCmA.
  have o := Opening.first (x:=3) (t:=2) [(4*l+4), 1] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [(4*l+4), 1]) 2 |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 2 3 l)
  have h := h |>.flip |>.drop |>.drop |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 6 (by decide)]
    change (({(4*l+6)}+{3})+({2}+{2}+Multiset.replicate (4*l) 2+{2}) : Bag) =
      ({3})+({(4*l+6)}+({2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XRDi_D (l : ℕ) : First 3 true (unit 3+unit (4*l+8)) := by
  -- D!lilCmA.*lClClCmA.lCmAlAlA.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [1]) 3 |>.take (4*l+7) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 5 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 8 (by decide)]
    change (({3})+({(4*l+8)}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({3})+({(4*l+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZDF_D : First 3 false (unit 3+unit 5) := by
  -- DF!lClC.
  have o := Opening.first (x:=3) (t:=2) [1, 3] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [1, 3]) 2 |>.take 1 |>.take 1 |>.four |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XZDh_D (l : ℕ) : First 3 false (unit 3+unit (4*l+7)) := by
  -- D!lhlCmA.*lClClCmA.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [1]) 3 |>.take (4*l+6) |>.take 1 |>.flip |>.drop |>.two |>.clear.seq (Move.power 0 4 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 7 (by decide)]
    change (({3})+({(4*l+7)}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}) : Bag) =
      ({3})+({(4*l+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZDj_D (l : ℕ) : First 3 false (unit 3+unit (4*l+9)) := by
  -- Dj!lClC.*lAlAlAlC.lAlClClC.
  have o := Opening.first (x:=3) (t:=2) [1, (4*l+7)] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [1, (4*l+7)]) 2 |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 1 6 l)
  have h := h |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 1
  have h := h |>.four |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 9 (by decide)]
    change (({3}+{(4*l+9)})+({2}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({3})+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XREF_E : First 4 true (unit 4+unit 5) := by
  -- E!lFlClC.lAlAlCmA.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [2]) 3 |>.take 4 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.take 1
  have h := h |>.flip |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XREh_E (l : ℕ) : First 4 true (unit 4+unit (4*l+7)) := by
  -- CE!lAlh.*lClClCmA.lCmAlAlA.
  have o := Opening.first (x:=4) (t:=2) [0, 2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [0, 2]) 2 |>.drop |>.take (4*l+6) |>.two |>.clear.seq (Move.power 0 5 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop
  have h := h |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 7 (by decide)]
    change (({2}+{4})+({(4*l+7)}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({4}+({2}))+({(4*l+7)}+({2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XREj_E (l : ℕ) : First 4 true (unit 4+unit (4*l+9)) := by
  -- E!ljlClC.*lAlAlCmA.lClClCmA.lCmAlAlA.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [2]) 3 |>.take (4*l+8) |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 2 7 l)
  have h := h |>.flip |>.drop |>.drop |>.take 1 |>.flip |>.drop |>.two |>.take 1 |>.take 1 |>.take 1
  have h := h |>.flip |>.drop |>.four |>.take 1 |>.flip |>.drop |>.drop |>.drop |>.two |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 9 (by decide)]
    change (({4})+({(4*l+9)}+{2}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{2}+{2}) : Bag) =
      ({4}+({2}))+({(4*l+9)}+({2}+{2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZEE_C : First 2 false (unit 4+unit 4) := by
  -- E!lEmClC.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := Move.refl (base [2]) 3 |>.take 3 |>.flip |>.take 1
  have o := Opening.tag (n:=0) (o.seq h) (by omega)
  have h := reset o |>.take 1 |>.four |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XZEE_E : First 4 false (unit 4+unit 4) := by
  -- E!lEmClC.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [2]) 3 |>.take 3 |>.flip |>.take 1 |>.take 1 |>.four |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · decide
  · decide
set_option maxHeartbeats 1000000 in
theorem XZEg_E (l : ℕ) : First 4 false (unit 4+unit (4*l+6)) := by
  -- CE!lAlg.*lClClCmA.
  have o := Opening.first (x:=4) (t:=2) [0, 2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [0, 2]) 2 |>.drop |>.take (4*l+5) |>.two |>.clear.seq (Move.power 0 4 l)
  have h := h |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 6 (by decide)]
    change (({2}+{4})+({(4*l+6)}+Multiset.replicate (4*l) 2+{2}+{2}+{2}) : Bag) =
      ({4}+({2}))+({(4*l+6)}+({2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
set_option maxHeartbeats 1000000 in
theorem XZEi_E (l : ℕ) : First 4 false (unit 4+unit (4*l+8)) := by
  -- E!lilClC.*lAlAlCmA.lClClCmA.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := Move.refl (base [2]) 3 |>.take (4*l+7) |>.take 1 |>.take 1 |>.four |>.flip |>.clear.seq (Move.power 2 6 l)
  have h := h |>.flip |>.drop |>.drop |>.take 1 |>.flip |>.drop |>.two |>.take 1 |>.take 1 |>.take 1
  have h := h |>.flip |>.drop |>.four |>.flip |>.clear
  have r := o.seq h
  refine into r ?_ ?_
  · rw [unitPlus l 8 (by decide)]
    change (({4})+({(4*l+8)}+{2}+{2}+Multiset.replicate (4*l) 2+{2}+{2}+{2}+{2}) : Bag) =
      ({4}+({2}))+({(4*l+8)}+({2}+{2}+{2}+{2}+{2})+Multiset.replicate (4*l) 2)
    ac_rfl
  · simp [num,unit]
    omega
end Packet
open Packet

namespace Link
variable {i j k : Bool} {x : ℕ} {I J : Bag}

theorem empty (i : Bool) : Link i i 0 :=
  ⟨0,by simp,Move.refl _ _⟩

theorem seq (h : Link i j I) (g : Link j k J) : Link i k (I+J) := by
  obtain ⟨n,a,b⟩ := h
  obtain ⟨m,c,d⟩ := g
  exact ⟨n+m,by rw [Multiset.card_add]; omega,b.seq d⟩

theorem last (h : Link i j I) (g : EndAt j J) : EndAt i (I+J) := by
  obtain ⟨n,a,b⟩ := h
  obtain ⟨m,s,t,c,d,e,f⟩ := g
  exact ⟨n+m,s,t,by rw [Multiset.card_add]; omega,b.seq d,e,f⟩

theorem halt (h : Link i false I) : EndAt i I := by
  obtain ⟨n,e,p⟩ := h
  exact ⟨n,state false,4,by simpa [num] using e,p,rfl,rfl⟩
end Link

theorem First.last {x : ℕ} {b : Bool} {I J : Bag} (h : First x b I) (g : EndAt b J) :
    Won x (I+J) := by
  obtain ⟨n,a,b⟩ := h
  obtain ⟨m,s,t,c,d,e,f⟩ := g
  exact ⟨n+m,by rw [Multiset.card_add]; omega,(b.seq d).close e f⟩

def A1 (n : ℕ) := n=3 ∨ ∃ k, n=4*k+7
def A3 (n : ℕ) := n=5 ∨ ∃ k, n=4*k+9
def A2 (n : ℕ) := n=4 ∨ ∃ k, n=4*k+8
def A0 (n : ℕ) := ∃ k, n=4*k+6

theorem classify (n : ℕ) (h : 3≤n) : A1 n ∨ A3 n ∨ A2 n ∨ A0 n := by
  unfold A1 A3 A2 A0
  let k := (n-6)/4
  have e : n=3 ∨ n=5 ∨ n=4 ∨ n=4*k+7 ∨ n=4*k+9 ∨ n=4*k+8 ∨ n=4*k+6 := by
    unfold k; omega
  rcases e with e|e|e|e|e|e|e
  · exact .inl (.inl e)
  · exact .inr (.inl (.inl e))
  · exact .inr (.inr (.inl (.inl e)))
  · exact .inl (.inr ⟨k,e⟩)
  · exact .inr (.inl (.inr ⟨k,e⟩))
  · exact .inr (.inr (.inl (.inr ⟨k,e⟩)))
  exact .inr (.inr (.inr ⟨k,e⟩))

def Pairable (i : Bool) (p : ℕ → Prop) :=
  ∀ a b, p a → p b → Link i i (unit a+unit b)
def Lone (p : ℕ → Prop) (I : Bag) := I=0 ∨ ∃ a, p a ∧ I=unit a

theorem Pairable.grow {i : Bool} {p : ℕ → Prop} (k : Pairable i p)
    {I : Bag} (h : Lone p I) {a : ℕ} (ha : p a) :
    ∃ M N : Bag, unit a+I=M+N ∧ Link i i M ∧ Lone p N := by
  rcases h with rfl|⟨b,hb,rfl⟩
  · exact ⟨0,unit a,by simp,Link.empty _,.inr ⟨a,ha,rfl⟩⟩
  exact ⟨_,0,(add_zero _).symm,k a b ha hb,.inl rfl⟩

theorem pairOne : Pairable true A1 := by
  rintro _ _ (rfl|⟨k,rfl⟩) (rfl|⟨l,rfl⟩)
  · exact RRDD
  · exact RRDh _
  · rw [add_comm]; exact RRDh _
  exact RRhh _ _

theorem pairThree (i : Bool) : Pairable i A3 := by
  rintro _ _ (rfl|⟨k,rfl⟩) (rfl|⟨l,rfl⟩)
  · cases i
    · exact ZZFF
    exact RRFF
  · cases i
    · exact ZZFj _
    exact RRFj _
  · rw [add_comm]
    cases i
    · exact ZZFj _
    exact RRFj _
  cases i
  · exact ZZjj _ _
  exact RRjj _ _

theorem pairTwo : Pairable false A2 := by
  rintro _ _ (rfl|⟨k,rfl⟩) (rfl|⟨l,rfl⟩)
  · exact ZZEE
  · exact ZZEi _
  · rw [add_comm]; exact ZZEi _
  exact ZZii _ _

theorem pairZero : Pairable true A0 := by
  rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
  exact RRgg _ _
def Highs (A : Bag) := ∀ x ∈ A, 3≤x
def pieces (A : Bag) := total A unit
theorem pieces_cons (x : ℕ) (A : Bag) : pieces (x ::ₘ A)=unit x+pieces A := by
  rw [pieces,← Multiset.singleton_add,total_add,total_singleton]; rfl

theorem sortR (A : Bag) (h : Highs A) :
    ∃ l I J K, pieces A=l+I+J+K ∧ Link true true l ∧ Lone A1 I ∧ Lone A3 J ∧ Lone A0 K := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [pieces],Link.empty _,.inl rfl,.inl rfl,.inl rfl⟩
  | @cons x A ih =>
    obtain ⟨l,I,J,K,e,g,i,j,k⟩ := ih (fun a ha => h _ (Multiset.mem_cons_of_mem ha))
    rw [pieces_cons,e]
    rcases classify x (h _ (Multiset.mem_cons_self _ _)) with a|a|a|a
    · obtain ⟨M,N,em,r,u⟩ := pairOne.grow i a
      refine ⟨l+M,N,J,K,?_,g.seq r,u,j,k⟩
      rw [add_assoc l M,← em]; ac_rfl
    · obtain ⟨M,N,em,r,u⟩ := (pairThree true).grow j a
      refine ⟨l+M,I,N,K,?_,g.seq r,i,u,k⟩
      rw [add_right_comm l M I,add_assoc (l+I) M,← em]; ac_rfl
    · have r : Link true true (unit x) := by
        rcases a with rfl|⟨n,rfl⟩
        · exact RRE
        exact RRi _
      exact ⟨unit x+l,I,J,K,by ac_rfl,r.seq g,i,j,k⟩
    · obtain ⟨M,N,em,r,u⟩ := pairZero.grow k a
      refine ⟨l+M,I,J,N,?_,g.seq r,i,j,u⟩
      rw [add_right_comm l M I,add_right_comm (l+I) M J,add_assoc (l+I+J) M,← em]; ac_rfl

theorem Link.parity {i : Bool} {I : Bag} (l : Link i i I) : I.card%2=0 := by
  obtain ⟨n,e,_⟩ := l; omega

theorem endR (A : Bag) (h : Highs A) (p : (pieces A).card%2=1) :
    EndAt true (pieces A) := by
  obtain ⟨l,I,J,K,e,g,i,j,k⟩ := sortR A h
  have even := g.parity
  rw [e] at p ⊢
  rw [add_assoc l,add_assoc l]
  apply g.last
  have ke : K.card%2=0 := by
    rcases k with rfl|⟨_,⟨n,rfl⟩,rfl⟩
    · simp
    rw [count_unit _ (by omega)]; omega
  simp only [Multiset.card_add] at p
  have finish (x : ℕ) (hx : A1 x ∨ A3 x) : EndAt true (unit x+K) := by
    rcases k with rfl|⟨_,⟨n,rfl⟩,rfl⟩
    · rw [add_zero]
      rcases hx with (rfl|⟨a,rfl⟩)|(rfl|⟨a,rfl⟩)
      · exact RXD
      · exact RXh _
      · exact RXF
      exact RXj _
    rcases hx with (rfl|⟨a,rfl⟩)|(rfl|⟨a,rfl⟩)
    · exact RXDg _
    · rw [add_comm]; exact RXgh _ _
    · exact RXFg _
    rw [add_comm]; exact RXgj _ _
  rcases i with rfl|⟨a,ha,rfl⟩ <;> rcases j with rfl|⟨b,hb,rfl⟩
  · rw [Multiset.card_zero] at p; omega
  · rw [zero_add]; exact finish _ (.inr hb)
  · rw [add_zero]; exact finish _ (.inl ha)
  rcases ha with rfl|⟨s,rfl⟩ <;> rcases hb with rfl|⟨t,rfl⟩ <;>
    simp only [unit,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate] at p <;> omega

theorem sortZ (A : Bag) (h : Highs A) (u : ∀ x ∈ A, ¬ A1 x) :
    ∃ l I J, pieces A=l+I+J ∧ Link false false l ∧ Lone A3 I ∧ Lone A2 J := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp [pieces],Link.empty _,.inl rfl,.inl rfl⟩
  | @cons x A ih =>
    obtain ⟨l,I,J,e,g,i,j⟩ := ih (fun a ha => h _ (Multiset.mem_cons_of_mem ha))
      (fun a ha => u _ (Multiset.mem_cons_of_mem ha))
    rw [pieces_cons,e]
    rcases classify x (h _ (Multiset.mem_cons_self _ _)) with a|a|a|⟨n,rfl⟩
    · exact (u x (Multiset.mem_cons_self _ _) a).elim
    · obtain ⟨M,N,em,r,v⟩ := (pairThree false).grow i a
      refine ⟨l+M,N,J,?_,g.seq r,v,j⟩
      rw [add_assoc l M,← em]; ac_rfl
    · obtain ⟨M,N,em,r,v⟩ := pairTwo.grow j a
      refine ⟨l+M,I,N,?_,g.seq r,i,v⟩
      rw [add_right_comm l M I,add_assoc (l+I) M,← em]; ac_rfl
    exact ⟨unit (4*n+6)+l,I,J,by ac_rfl,(ZZg n).seq g,i,j⟩

theorem endZ (A : Bag) (h : Highs A) (p : (pieces A).card%2=0) :
    EndAt false (pieces A) := by
  by_cases f : ∀ x ∈ A, ¬ A1 x
  · obtain ⟨l,I,J,e,g,i,j⟩ := sortZ A h f
    have even := g.parity
    rw [e] at p ⊢
    simp only [Multiset.card_add] at p
    have je : J.card%2=0 := by
      rcases j with rfl|⟨_,rfl|⟨a,rfl⟩,rfl⟩
      · simp
      · decide
      rw [count_unit _ (by omega)]; omega
    rcases i with rfl|⟨_,rfl|⟨a,rfl⟩,rfl⟩
    · rw [add_zero]
      rcases j with rfl|⟨_,rfl|⟨a,rfl⟩,rfl⟩
      · rw [add_zero]; exact g.halt
      · exact g.last ZXE
      exact g.last (ZXi _)
    · rw [count_unit _ (by decide)] at p; omega
    rw [count_unit _ (by omega)] at p; omega
  obtain ⟨x,hx⟩ := not_forall.mp f
  obtain ⟨m,a⟩ := Classical.not_imp.mp hx
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem m
  have r : Link false true (unit x) := by
    rcases not_not.mp a with rfl|⟨n,rfl⟩
    · exact ZRD
    exact ZRh _
  rw [pieces_cons] at p ⊢
  rw [Multiset.card_add] at p
  refine r.last (endR _ (fun i hi => h _ (Multiset.mem_cons_of_mem hi)) ?_)
  obtain ⟨n,e,_⟩ := r
  simp [num] at e
  omega
theorem completeFrom {A : Bag} {I : Bag} {x : ℕ} {b : Bool} (g : First x b I) (h : Highs A)
    (p : (I+pieces A).card%2=0) : Won x (I+pieces A) := by
  apply g.last
  obtain ⟨n,k,_⟩ := g
  rw [Multiset.card_add] at p
  cases b
  · exact endZ _ h (by simp [num] at k; omega)
  exact endR _ h (by simp [num] at k; omega)

theorem fourways (v : ℕ) (hv : 4≤v) :
    v=4 ∨ v=5 ∨ (∃ k, v=4*k+6) ∨ (∃ k, v=4*k+7) ∨
      (∃ k, v=4*k+8) ∨ (∃ k, v=4*k+9) := by
  rcases classify v (by omega) with (rfl|h)|(rfl|h)|(rfl|h)|h
  · omega
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr (.inr h))))
  · exact .inl rfl
  · exact .inr (.inr (.inr (.inr (.inl h))))
  exact .inr (.inr (.inl h))

theorem Highs.tail {A : Bag} {x : ℕ} (h : Highs (x ::ₘ A)) : Highs A :=
  fun _ hi => h _ (Multiset.mem_cons_of_mem hi)

theorem startThree {A : Bag} (h : Highs A) (v : ∃ a ∈ A, 4≤a)
    (p : (unit 3+pieces A).card%2=0) : Won 3 (unit 3+pieces A) := by
  obtain ⟨a,m,f⟩ := v
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [pieces_cons,← add_assoc] at p ⊢
  rcases fourways a f with rfl|rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact completeFrom XRDE_D h.tail p
  · exact completeFrom XZDF_D h.tail p
  · exact completeFrom (XRDg_D _) h.tail p
  · exact completeFrom (XZDh_D _) h.tail p
  · exact completeFrom (XRDi_D _) h.tail p
  exact completeFrom (XZDj_D _) h.tail p

theorem startFour {A : Bag} (h : Highs A) (p : (unit 4+pieces A).card%2=0) :
    Won 4 (unit 4+pieces A) := by
  cases A using Multiset.induction_on with
  | empty => simpa [pieces] using XXE_E
  | cons a A _ =>
    rw [pieces_cons,← add_assoc] at p ⊢
    have k := h.tail
    by_cases d : a=3
    · subst a
      rw [add_comm (unit 4)] at p ⊢
      exact completeFrom XRDE_E k p
    have f := h _ (Multiset.mem_cons_self _ _)
    rcases fourways a (by omega) with rfl|rfl|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
    · exact completeFrom XZEE_E k p
    · exact completeFrom XREF_E k p
    · exact completeFrom (XZEg_E _) k p
    · exact completeFrom (XREh_E _) k p
    · exact completeFrom (XZEi_E _) k p
    exact completeFrom (XREj_E _) k p

theorem startTwo {A : Bag} (h : Highs A) (v : ∃ a ∈ A, 4≤a)
    (p : (pieces A).card%2=0) : Won 2 (pieces A) := by
  by_cases f : ∃ a ∈ A, 5≤a
  · obtain ⟨a,m,g⟩ := f
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem m
    rw [pieces_cons] at p ⊢
    rcases fourways a (by omega) with rfl|rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · omega
    · exact completeFrom XRF_C h.tail p
    · exact completeFrom (XZg_C _) h.tail p
    · exact completeFrom (XRh_C _) h.tail p
    · exact completeFrom (XZi_C _) h.tail p
    exact completeFrom (XRj_C _) h.tail p
  obtain ⟨a,m,g⟩ := v
  have eq : a=4 := by have le : ¬5≤a := fun e => f ⟨_,m,e⟩; omega
  subst a
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [pieces_cons] at p ⊢
  cases K using Multiset.induction_on with
  | empty => simpa [pieces] using XXE_C
  | cons b K _ =>
    have m : b∈ 4 ::ₘ b ::ₘ K := Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hb := h _ m
    have lb : ¬5≤b := fun e => f ⟨_,m,e⟩
    rw [pieces_cons,← add_assoc] at p ⊢
    rcases (by omega : b=3 ∨ b=4) with rfl|rfl
    · rw [add_comm (unit 4)] at p ⊢
      exact completeFrom XRDE_C h.tail.tail p
    exact completeFrom XZEE_C h.tail.tail p

theorem loopMark (A : Bag) (x : ℕ) (h : Highs A) (v : ∃ a ∈ A, 4≤a)
    (e : x=2 ∨ x∈A) (p : (pieces A).card%2=0) : Won x (pieces A) := by
  rcases e with rfl|e
  · exact startTwo h v p
  have m := h _ e
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem e
  rw [pieces_cons] at p ⊢
  by_cases u : x=3
  · subst x
    obtain ⟨a,m,f⟩ := v
    exact startThree h.tail ⟨a,(Multiset.mem_cons.mp m).resolve_left (by omega),f⟩ p
  rcases fourways x (by omega) with rfl|rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact startFour h.tail p
  · exact completeFrom XRF_F h.tail p
  · exact completeFrom (XZg_g _) h.tail p
  · exact completeFrom (XRh_h _) h.tail p
  · exact completeFrom (XZi_i _) h.tail p
  exact completeFrom (XRj_j _) h.tail p
theorem Labelled.inflate {n k : ℕ} {X : Multiset A} {Y : Multiset B} {W : Contacts A B}
    {L : Multiset (Multiset B)} (h : Labelled n k X Y W L)
    (T : Multiset (Multiset B)) (Z : Multiset A) (sub : T ⊆ L) (c : T.card=Z.card) :
    Labelled (n+Z.card) k (labels Z (fun _ => 2)+X) (T.sum+Y) W L := by
  induction T using Multiset.induction_on generalizing Z with
  | empty =>
    have e : Z=0 := Multiset.card_eq_zero.mp (by simpa using c.symm)
    simpa [e] using h
  | @cons i M ih =>
    cases Z using Multiset.induction_on with
    | empty => simp at c
    | cons a Z _ =>
      rw [Multiset.card_cons,Multiset.card_cons] at c
      have z := ih Z (fun _ f => sub (Multiset.mem_cons_of_mem f)) (Nat.succ.inj c)
      rw [Multiset.sum_cons,add_assoc,Multiset.card_cons,← Nat.add_assoc,
        ← Multiset.singleton_add,labels_add,labels_one,add_assoc (Multiset.replicate _ a)]
      exact z.raise a (sub (Multiset.mem_cons_self _ _))

theorem couple_sum (n : ℕ) (a b : B) :
    (Multiset.replicate n (couple a b)).sum =
      Multiset.replicate n a + Multiset.replicate n b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,Multiset.sum_cons,ih,Multiset.replicate_succ,
      Multiset.replicate_succ,← Multiset.singleton_add,← Multiset.singleton_add]
    unfold couple
    ac_rfl

theorem maxLab {M : Multiset B} (t : B → ℕ) (e : M ≠ 0) :
    ∃ x N, M=x ::ₘ N ∧ ∀ y∈N, t y≤t x := by
  induction M using Multiset.induction_on with
  | empty => contradiction
  | @cons x M ih =>
    by_cases m : M=0
    · subst M; exact ⟨x,0,rfl,by simp⟩
    obtain ⟨y,N,eq,h⟩ := ih m
    rw [eq]
    rcases le_total (t x) (t y) with l|l
    · refine ⟨y,x ::ₘ N,Multiset.cons_swap _ _ _,?_⟩
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · exact l
      exact h _ hi
    refine ⟨x,y ::ₘ N,rfl,?_⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|hi
    · exact l
    exact (h _ hi).trans l

def edges : List B → Multiset (Multiset B)
| [] => 0
| [_] => 0
| x::y::t => {couple y x}+edges (y::t)

def rails (l : List B) (y : B) := edges (l++[y])

theorem rails_more (l : List B) (x y : B) :
    rails (l++[x]) y=rails l x+{couple y x} := by
  unfold rails
  rw [List.append_assoc]
  induction l with
  | nil => simp [edges]
  | cons a l ih =>
    cases l with
    | nil => simp [edges]
    | cons b l =>
      change {couple b a}+edges ((b::l)++([x]++[y]))=
        ({couple b a}+edges ((b::l)++[x]))+{couple y x}
      rw [add_assoc,ih]

theorem tracks (l : List B) (y : B) : track (l++[y])=rails l y+{couple y y} := by
  unfold rails
  induction l with
  | nil => simp [edges,track]
  | cons a l ih =>
    cases l with
    | nil => simp [edges,track]
    | cons b l => rw [List.cons_append,List.cons_append,track,edges,add_assoc]
                  exact congrArg (_ + ·) ih

def send (M : Multiset B) (t : B → ℕ) (y : B) (bound : ℕ) :=
  ∃ (l : List B) (D : Multiset (Multiset B)) (c : ℕ),
    (l:Multiset B)=M ∧ 6+c≤bound ∧ D ⊆ rails l y ∧
      D.sum+sixes l=labels M t+Multiset.replicate c y

theorem alternate (t : B → ℕ) (lo : ∀ b, 6≤t b)
    (M : Multiset B) (y : B) (b : ℕ) (lb : 6≤b) (h : ∀ a ∈ M, t a≤b) :
    send M t y b := by
  induction M using Multiset.strongInductionOn generalizing b y with
  | _ M ih =>
    by_cases z : M=0
    · subst M; exact ⟨[],0,0,by simpa [sixes]⟩
    obtain ⟨x,N,eq,f⟩ := maxLab t z
    have ne : N<M := by rw [eq]; exact Multiset.lt_cons_self _ _
    obtain ⟨l,D,c,em,hc,s,e⟩ := ih N ne x (t x) (lo _) f
    have hx := h x (by rw [eq]; exact Multiset.mem_cons_self _ _)
    let d := t x-(6+c)
    refine ⟨l++[x],D+Multiset.replicate d (couple y x),d,?_,by unfold d; omega,?_,?_⟩
    · rw [← Multiset.coe_add,em,eq,← Multiset.singleton_add,add_comm]; rfl
    · rw [rails_more]
      intro i hi
      rcases Multiset.mem_add.mp hi with g|g
      · exact Multiset.mem_add.mpr (.inl (s g))
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr (Multiset.mem_replicate.mp g).2))
    · have t' : sixes (l++[x])=sixes l+Multiset.replicate 6 x := by
        rw [sixes,← Multiset.coe_add,labels_add]; rfl
      rw [Multiset.sum_add,couple_sum,t',add_add_add_comm,e,eq,← Multiset.singleton_add,
        labels_add,labels_one]
      have he : Multiset.replicate (t x) x = Multiset.replicate 6 x + Multiset.replicate c x +
          Multiset.replicate d x := by
        rw [← Multiset.replicate_add,← Multiset.replicate_add,show 6+c+d=t x by unfold d; omega]
      rw [he]
      ac_rfl
theorem count_labels (N : Multiset A) (t : A → ℕ) :
    (labels N t).card=(N.map t).sum := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons x N ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,← Multiset.singleton_add,
      labels_add,labels_one,Multiset.card_add,Multiset.card_replicate,ih]

theorem cardSix (l : List B) : (sixes l).card=6*l.length := by
  induction l with
  | nil => simp [sixes]
  | cons x l ih =>
    rw [sixes_cons,Multiset.card_add,Multiset.card_replicate,ih,List.length_cons]; omega

theorem tracksTwo (l : List B) : ∀ i ∈ track l, i.card=2 := by
  induction l with
  | nil => simp [track]
  | cons a l ih =>
    cases l with
    | nil => simp [track,couple]
    | cons b l =>
      rw [track]
      intro i hi
      rcases Multiset.mem_add.mp hi with e|e
      · rw [Multiset.mem_singleton.mp e,couple,Multiset.card_add,Multiset.card_singleton,
          Multiset.card_singleton]
      exact ih i e

theorem detours {l : List B} {D : Multiset (Multiset B)} (s : D ⊆ track l) :
    D.sum.card=2*D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons i D ih =>
    have g := ih (fun _ q => s (Multiset.mem_cons_of_mem q))
    have c := tracksTwo l i (s (Multiset.mem_cons_self _ _))
    rw [Multiset.sum_cons,Multiset.card_add,c,g,Multiset.card_cons]
    omega

def Fit (N : Multiset B) (t : B → ℕ) (l : List B) (k : ℕ) :=
  (l:Multiset B)=N ∧ ∃ D : Multiset (Multiset B), D ⊆ track l ∧ D.card=k ∧
    D.sum+sixes l=labels N t

theorem chosen (t : B → ℕ) (lo : ∀ b, 6≤t b)
    (M : Multiset B) (y : B) (k : ℕ) (h : ∀ a ∈ M, t a≤t y+1)
    (e : t y+(M.map t).sum=6*(M.card+1)+2*k) :
    ∃ l, Fit (y ::ₘ M) t (l++[y]) k := by
  obtain ⟨l,D,c,em,hc,s,f⟩ := alternate t lo M y (t y+1) (by have := lo y; omega) h
  have ds : D ⊆ track (l++[y]) := by
    rw [tracks]
    exact fun _ g => Multiset.mem_add.mpr (.inl (s g))
  have eq := congrArg Multiset.card f
  rw [Multiset.card_add,Multiset.card_add,detours ds,cardSix,count_labels,
    Multiset.card_replicate] at eq
  have len : l.length=M.card := by rw [← em,Multiset.coe_card]
  let m := k-D.card
  have ty : t y=c+6+(m+m) := by unfold m; omega
  have lt : D.card+m=k := by unfold m; omega
  refine ⟨l,?_,D+Multiset.replicate m (couple y y),?_,?_,?_⟩
  · rw [← Multiset.coe_add,em,← Multiset.singleton_add,add_comm]; rfl
  · intro i hi
    rcases Multiset.mem_add.mp hi with a|a
    · exact ds a
    rw [tracks]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr (Multiset.mem_replicate.mp a).2))
  · rw [Multiset.card_add,Multiset.card_replicate,lt]
  · have t' : sixes (l++[y])=sixes l+Multiset.replicate 6 y := by
      rw [sixes,← Multiset.coe_add,labels_add]; rfl
    rw [Multiset.sum_add,couple_sum,t',add_add_add_comm,f,← Multiset.singleton_add,labels_add,
      labels_one,ty,Multiset.replicate_add,Multiset.replicate_add,Multiset.replicate_add]
    ac_rfl
theorem labels_two {M : Multiset A} {d : A → ℕ} {k : ℕ}
    (h : M.map d=Multiset.replicate k 2) :
    labels M d=labels M (fun _ => 2) := by
  unfold labels total
  rw [show M.map (fun x => Multiset.replicate (d x) x) =
      M.map (fun x => Multiset.replicate 2 x) by
    apply Multiset.map_congr rfl
    intro x hx
    have g : d x ∈ Multiset.replicate k 2 := h ▸ Multiset.mem_map_of_mem d hx
    rw [(Multiset.mem_replicate.mp g).2]]

theorem Game.real [Fintype B] [DecidableEq B] {x y j n c : ℕ} {I J Q : Bag}
    {t : B → ℕ} {b : B} {ys : List B} (g : Game x j n Q)
    (hx : 0<x) (hi : ∀ i ∈ I, 0< i) (lo : ∀ b, 0<t b)
    (et : univ.val.map t=y ::ₘ J) (e : x ::ₘ I=Multiset.replicate c 2+Q)
    (ty : t b=y) (len : ys.length=n) (ysj : ys[j]?=some b)
    (fit : Fit univ.val t ys.reverse c) : P x y I J := by
  obtain ⟨d,ed⟩ := indexed (A:=Fin (x ::ₘ I).card) (x ::ₘ I) (by simp)
  obtain ⟨M,N,mn,u,v⟩ := divide (ed.trans e)
  obtain ⟨r,h,W,k,f⟩ := g N ys v len
  obtain ⟨b',q,p⟩ := h.resolve_left hx.ne'
  rw [ysj] at q
  obtain rfl := Option.some.inj q
  obtain ⟨a,hx',ma⟩ := k _ p
  obtain ⟨eq,D,s,l,w⟩ := fit
  have cm : M.card=c := by rw [← Multiset.card_map d,u,Multiset.card_replicate]
  have h' := f.inflate D M s (l.trans cm.symm)
  have za : N.card+M.card=Fintype.card (Fin (x ::ₘ I).card) := by
    rw [add_comm,← Multiset.card_add,← mn]; rfl
  have zb : ys.reverse.length=Fintype.card B := by rw [← Multiset.coe_card,eq]; rfl
  rw [w,labels_all,← labels_two u,← labels_add,← mn,labels_all,za,zb] at h'
  refine h'.done d t ?_ lo ed et hx' ty ma
  intro i
  have q : d i∈x ::ₘ I := ed ▸ Multiset.mem_map_of_mem d (show i∈univ.val from mem_univ i)
  exact (Multiset.mem_cons.mp q).elim (fun e => e.symm ▸ hx) (hi _)

theorem Won.real {x y c : ℕ} {I J Q : Bag} (g : Won x Q)
    (hx : 0<x) (hi : ∀ i ∈ I, 0< i) (hy : 6≤y) (lo : ∀ j ∈ J, 6≤j)
    (e : x ::ₘ I=Multiset.replicate c 2+Q) (m : Q.card=2*(J.card+1))
    (ey : y+J.sum=6*(J.card+1)+2*c) (b : ∀ j ∈ J, j≤y+1) : P x y I J := by
  obtain ⟨n,u,p⟩ := g
  obtain ⟨t,et⟩ := indexed (A:=Fin (y ::ₘ J).card) (y ::ₘ J) (by simp)
  obtain ⟨i,M,h,ei,em⟩ := pull et
  have card : M.card=J.card := by rw [← Multiset.card_map t,em]
  have ft : ∀ i, 6≤t i := by
    intro j
    have q : t j ∈ y ::ₘ J := et ▸ Multiset.mem_map_of_mem t (show j∈univ.val from mem_univ j)
    exact (Multiset.mem_cons.mp q).elim (fun e => e.symm ▸ hy) (lo _)
  obtain ⟨l,f⟩ := chosen t ft M i c
    (fun j hj => by rw [ei]; exact b _ (em ▸ Multiset.mem_map_of_mem t hj))
    (by rw [card,em,ei]; exact ey)
  have hl : l.length=J.card := by
    have z := congrArg Multiset.card f.1
    rw [Multiset.coe_card,List.length_append,Multiset.card_cons i M,card] at z
    simpa using z
  refine p.real (ys:=(l++[i]).reverse) hx hi (fun j => by have := ft j; omega)
    et e ei (by simp [hl]; omega) (by simp) ?_
  rw [List.reverse_reverse,h]
  exact f
def excess (A : Bag) := (A.map fun a => a-3).sum

theorem expand (A : Bag) :
    pieces A=A + Multiset.replicate (excess A) 2 := by
  induction A using Multiset.induction_on with
  | empty => simp [pieces,excess]
  | cons a A ih =>
    rw [pieces_cons,ih,unit,excess,excess,Multiset.map_cons,Multiset.sum_cons,Multiset.replicate_add,
      ← Multiset.singleton_add]
    ac_rfl

theorem amount (A : Bag) (h : Highs A) : A.sum=3*A.card+excess A := by
  induction A using Multiset.induction_on with
  | empty => simp [excess]
  | @cons x A ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,ih h.tail,Multiset.card_cons,excess,excess,Multiset.map_cons,
      Multiset.sum_cons]
    omega

theorem separate (X : Bag) (lo : ∀ a ∈ X, 2≤a) :
    ∃ A n, Highs A ∧ X=Multiset.replicate n 2+A := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [Highs]⟩
  | @cons x X ih =>
    obtain ⟨A,n,h,e⟩ := ih (fun a ha => lo _ (Multiset.mem_cons_of_mem ha))
    have hx := lo x (Multiset.mem_cons_self _ _)
    by_cases p : x=2
    · exact ⟨A,n+1,h,by rw [Multiset.replicate_succ,Multiset.cons_add,p,e]⟩
    refine ⟨x ::ₘ A,n,?_,by rw [e,Multiset.add_cons]⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|hi
    · omega
    exact h _ hi

theorem leastSum (J : Bag) (h : ∀ j∈J, 6≤j) : 6*J.card≤J.sum := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons y J ih =>
    have lo := h _ (Multiset.mem_cons_self _ _)
    have e := ih (fun a ha => h _ (Multiset.mem_cons_of_mem ha))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

structure Profile (X Y : Bag) (A : Bag) (k : ℕ) : Prop where
  high : Highs A
  eq : X=Multiset.replicate k 2+pieces A
  count : (pieces A).card=2*Y.card
  cost : Y.sum=6*Y.card+2*k

theorem profile {X Y : Bag} (lo : ∀ i ∈ X, 2≤ i) (hi : ∀ j ∈ Y, 6≤j)
    (sx : X.sum=2*(X.card+Y.card)) (sy : Y.sum=X.sum) : ∃ A k, Profile X Y A k := by
  obtain ⟨A,n,h,rfl⟩ := separate X lo
  have e := amount A h
  have l := leastSum Y hi
  simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.card_add,
    Multiset.card_replicate] at sx sy
  let k := n-excess A
  refine ⟨A,k,h,?_,?_,by unfold k; omega⟩
  · rw [expand,show n=k+excess A by unfold k; omega,Multiset.replicate_add]
    ac_rfl
  rw [expand,Multiset.card_add,Multiset.card_replicate]
  omega

theorem Profile.vertex {x k : ℕ} {I Y A : Bag} (g : Profile (x ::ₘ I) Y A k) :
    x=2 ∨ x∈A := by
  have m : x ∈ Multiset.replicate k 2+pieces A := g.eq ▸ Multiset.mem_cons_self _ _
  rw [expand] at m
  simp only [Multiset.mem_add,Multiset.mem_replicate] at m
  tauto

theorem largest {x y k : ℕ} {I J A : Bag} (g : Profile (x ::ₘ I) (y ::ₘ J) A k)
    (hx : 2≤x) (hi : ∀ i∈I, 2≤ i) (hy : 6≤y) (hj : ∀ j∈J, 6≤j)
    (h : ∃ i∈A, 4≤ i) (b : ∀ j∈J, j≤y+1) : P x y I J := by
  have c := g.count
  have e := g.cost
  rw [Multiset.card_cons] at c
  rw [Multiset.sum_cons,Multiset.card_cons] at e
  have p := loopMark A x g.high h g.vertex (by omega)
  exact p.real (by omega) (fun i f => by have := hi _ f; omega) hy hj g.eq c e b
def threes (M : Multiset A) := labels M (fun _ => 3)

def Trip (n : ℕ) (y : B) (ys : List B) (Y : Multiset B) (s : List ℕ) (t : ℕ) :=
  ∀ ⦃A : Type⦄ (M : Multiset A), M.card=n → ∃ l : List (A × ℕ), l.map Prod.snd=s ∧
    Deck n (ys.length+1) (threes M) Y ∅ (track (y::ys)) l y t

def Cubic (ys : List B) (Y : Multiset B) :=
  ∀ ⦃A : Type⦄ (M : Multiset A), M.card=2*ys.length →
    Labelled M.card ys.length (threes M) Y ∅ (track ys)

namespace Trip
variable {y : B} {ys : List B} {Y : Multiset B} {s : List ℕ} {t n a b : ℕ}

theorem start (y : B) (t : ℕ) :
    Trip 1 y [] (Multiset.replicate (t+3) y) [1] t := by
  intro A M e
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp e
  refine ⟨[(a,1)],rfl,?_⟩
  have p := Deck.beginAt (t+1) y [(a,1)] (by simp) t (by simp [add_comm]) ∅
    (fun _ g => False.elim g)
  rw [threes,labels_one]
  simpa [alloc, total, track] using p

theorem flip (h : Trip n y ys Y s t) : Trip n y ys Y s.reverse t := by
  intro A M e
  obtain ⟨l,p,q⟩ := h M e
  exact ⟨_,by rw [List.map_reverse,p],q.rev⟩

theorem take (h : Trip n y ys Y ((a+1)::s) (t+1)) :
    Trip (n+1) y ys Y (2::a::s) t := by
  intro A M e
  cases M using Multiset.induction_on with
  | empty => simp at e
  | cons z M _ =>
    rw [Multiset.card_cons] at e
    obtain ⟨l,p,q⟩ := h M (Nat.succ.inj e)
    rcases l with _|⟨⟨i,u⟩,l⟩
    · simp at p
    change u::l.map Prod.snd=_ at p
    obtain ⟨rfl,rfl⟩ := List.cons.inj p
    rw [threes,← Multiset.singleton_add,labels_add,labels_one]
    exact ⟨_,rfl,q.push z 2⟩

theorem pop (h : Trip n y ys Y (0::a::s) (t+1)) :
    Trip n y ys Y (a::s) t := by
  intro A M e
  obtain ⟨l,p,q⟩ := h M e
  rcases l with _|⟨⟨i,u⟩,_|⟨⟨j,v⟩,l⟩⟩
  · simp at p
  · simp at p
  change u::v::l.map Prod.snd=0::a::s at p
  obtain ⟨rfl,pe⟩ := List.cons.inj p
  exact ⟨(j,v)::l,pe,q.pop⟩

theorem next (h : Trip n y ys Y ((a+1)::(s++[b+1])) 0) (z : B) (t : ℕ) :
    Trip n z (y::ys) (Multiset.replicate (t+2) z+Y) (a::(s++[b])) t := by
  intro A M e
  obtain ⟨l,p,q⟩ := h M e
  rcases l with _|⟨⟨i,u⟩,l⟩
  · simp at p
  change u::l.map Prod.snd=_ at p
  obtain ⟨rfl,pe⟩ := List.cons.inj p
  rcases List.eq_nil_or_concat l with rfl|⟨l,⟨j,v⟩,rfl⟩
  · simp at p
  rw [List.concat_eq_append,List.map_append,List.map_singleton] at pe
  have g : v=b+1 := by simpa using congrArg List.getLast? pe
  subst v
  have f := List.append_cancel_right pe
  rw [List.concat_eq_append] at q
  exact ⟨_,by rw [List.map_cons,List.map_append,f]; rfl,q.advance t z⟩

theorem close (h : Trip n y ys Y s t) (e : t=s.length) (g : s.sum=2)
    (c : n=2*(y::ys).length) : Cubic (y::ys) Y := by
  intro A M m
  have r := m.trans c.symm
  obtain ⟨l,p,q⟩ := h M r
  rw [r]
  exact Deck.endgame t q (by simpa [← p] using e) (by rw [credits_card,p,g])
end Trip
theorem Trip.front (y : B) (ys : List B) (t : ℕ) :
    Trip (2*ys.length+1) y ys (Multiset.replicate (t+3) y+sixes ys) [1] t := by
  induction ys generalizing y t with
  | nil => simpa [sixes] using start y t
  | cons z ys ih =>
    have h := (ih z 3).take.take.flip.pop
    have k := (next (s:=[]) (a:=0) (b:=1) h y (t+1)).pop
    rw [sixes_cons,List.length_cons,show 2*(ys.length+1)+1=2*ys.length+1+1+1 by omega]
    exact k

theorem regularCube (y : B) (ys : List B) : Cubic (y::ys) (sixes (y::ys)) := by
  rw [sixes_cons]
  exact (Trip.front y ys 3).take.close rfl rfl (by simp; omega)

theorem Trip.finish (u : List B) (y : B) (ys : List B) (Y : Multiset B)
    (h : Trip (2*(y::ys).length) y ys Y [0,1,1] 3) :
    Cubic (u++y::ys) (sixes u+Y) := by
  induction u using List.reverseRecOn with
  | nil => simpa [sixes] using h.close rfl rfl rfl
  | append_singleton u z _ =>
    have j := (next (s:=[1,0]) (a:=1) (b:=0) h.pop.take.take z 4).flip
    have general (v : List B) (b : B) (l : List B) (Z : Multiset B)
        (f : Trip (2*(b::l).length) b l Z [0,0,1,1] 4) :
        Cubic (v++b::l) (sixes v+Z) := by
      induction v using List.reverseRecOn generalizing b l Z with
      | nil => simpa [sixes] using f.close rfl rfl rfl
      | append_singleton v c ih =>
        have k := (next (s:=[1,0]) (a:=1) (b:=0) f.pop.pop.take.take c 4).flip
        rw [show 2*(b::l).length+1+1=2*(c::b::l).length by simp; omega] at k
        have g := ih c (b::l) _ k
        rw [List.append_assoc,List.singleton_append,show sixes (v++[c])=
          sixes v+Multiset.replicate 6 c by rw [sixes,← Multiset.coe_add,labels_add]; rfl,add_assoc]
        exact g
    rw [show 2*(y::ys).length+1+1=2*(z::y::ys).length by simp; omega] at j
    rw [List.append_assoc,List.singleton_append,show sixes (u++[z])=
      sixes u+Multiset.replicate 6 z by rw [sixes,← Multiset.coe_add,labels_add]; rfl,add_assoc]
    exact general _ _ _ _ j

def shifted (u : List B) (i j : B) (v : List B) :=
  sixes u + (Multiset.replicate 5 i + (Multiset.replicate 7 j+sixes v))

theorem shiftedCube (u : List B) (i j : B) (v : List B) :
    Cubic (u++i::j::v) (shifted u i j v) := by
  have g := (Trip.front j v 4).take.take.take.flip.pop
  have k := Trip.next (s:=[1]) (a:=0) (b:=1) g i 3
  rw [show 2*v.length+1+1+1+1=2*(i::j::v).length by simp; omega] at k
  exact Trip.finish u _ _ _ k
def Supply (x : ℕ) (t : B → ℕ) (M : Multiset B) (y : B) (k : ℕ) :=
  ∃ (l : List B) (Y : Multiset B) (D : Multiset (Multiset B)), (l : Multiset B)=M ∧ Cubic l Y ∧ D ⊆ track l ∧
    D.card=k ∧ (x=2 → y ∈ D.sum) ∧ D.sum+Y=labels M t

theorem minLab {M : Multiset B} (t : B → ℕ) (e : M ≠ 0) :
    ∃ x N, M=x ::ₘ N ∧ ∀ y∈N, t x≤t y := by
  induction M using Multiset.induction_on with
  | empty => contradiction
  | @cons x M ih =>
    by_cases m : M=0
    · subst M; exact ⟨x,0,rfl,by simp⟩
    obtain ⟨y,N,eq,h⟩ := ih m
    rw [eq]
    rcases le_total (t y) (t x) with l|l
    · refine ⟨y,x ::ₘ N,Multiset.cons_swap _ _ _,?_⟩
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · exact l
      exact h _ hi
    refine ⟨x,y ::ₘ N,rfl,?_⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|hi
    · exact l
    exact l.trans (h _ hi)

theorem Wires {l : List B} {z : B} {D : Multiset (Multiset B)}
    (h : l.getLast?=some z) (s : D ⊆ edges l) (x : B) (c : ℕ) :
    D+Multiset.replicate c (couple x z) ⊆ edges (l++[x]) := by
  rcases List.eq_nil_or_concat l with rfl|⟨l,j,rfl⟩
  · simp at h
  rw [List.concat_eq_append] at *
  obtain rfl : j=z := by simpa using h
  change _ ⊆ rails (l++[j]) x
  rw [rails_more]
  intro i hi
  rcases Multiset.mem_add.mp hi with g|g
  · exact Multiset.mem_add.mpr (.inl (s g))
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr (Multiset.mem_replicate.mp g).2))

theorem evenEnd {l : List B} {z : B} {D : Multiset (Multiset B)}
    (h : l.getLast?=some z) (s : D ⊆ edges l) :
    D ⊆ track l ∧ couple z z ∈ track l := by
  rcases List.eq_nil_or_concat l with rfl|⟨l,j,rfl⟩
  · simp at h
  rw [List.concat_eq_append] at *
  obtain rfl : j=z := by simpa using h
  rw [tracks]
  exact ⟨fun _ g => Multiset.mem_add.mpr (.inl (s g)),
    Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))⟩

theorem shiftPay {t : B → ℕ} {M : Multiset B} {i : B} {k : ℕ}
    (cost : (M.map t).sum=6*M.card+2*k)
    (u : List B) (j : B) (v : List B) (N : Multiset B) (D : Multiset (Multiset B))
    (z : B) (c : ℕ) (h : (u++i::j::v).getLast?=some z)
    (s : D ⊆ edges (u++i::j::v)) (p : i∈D.sum)
    (r : ((u++i::j::v : List B):Multiset B)+N=M)
    (g : D.sum+shifted u i j v+Multiset.replicate c z+labels N t=labels M t)
    (lo : ∀ x∈N, 6+c≤t x) : Supply 2 t M i k := by
  induction N using Multiset.strongInductionOn generalizing v z c D with
  | _ N ih =>
    by_cases a : N=0
    · subst N
      rw [add_zero] at r
      rw [labels_zero,add_zero] at g
      obtain ⟨s,w⟩ := evenEnd h s
      have b := congrArg Multiset.card g
      have e := congrArg Multiset.card r
      simp only [Multiset.coe_card,List.length_append,List.length_cons] at e
      rw [Multiset.card_add,Multiset.card_add,detours s,Multiset.card_replicate,
        count_labels,cost] at b
      simp only [shifted,Multiset.card_add,Multiset.card_replicate,cardSix] at b
      let m := k-D.card
      have q : c=m+m := by unfold m; omega
      refine ⟨_,_,D+Multiset.replicate m (couple z z),r,shiftedCube _ _ _ _,?_,
        by rw [Multiset.card_add,Multiset.card_replicate]; omega,?_,?_⟩
      · intro a ha
        rcases Multiset.mem_add.mp ha with f|f
        · exact s f
        exact (Multiset.mem_replicate.mp f).2.symm ▸ w
      · rw [Multiset.sum_add]
        exact fun _ => Multiset.mem_add.mpr (.inl p)
      rw [Multiset.sum_add,couple_sum,← Multiset.replicate_add,← q,add_right_comm,g]
    obtain ⟨x,R,rfl,hx⟩ := minLab t a
    have lb := lo _ (Multiset.mem_cons_self _ _)
    let d := t x-(6+c)
    refine ih R (Multiset.lt_cons_self _ _) (v++[x])
      (D+Multiset.replicate c (couple x z)) x d ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← List.cons_append,← List.cons_append,← List.append_assoc,List.getLast?_concat]
    · rw [← List.cons_append,← List.cons_append,← List.append_assoc]
      exact Wires h s x c
    · rw [Multiset.sum_add]
      exact Multiset.mem_add.mpr (.inl p)
    · rw [← List.cons_append,← List.cons_append,← List.append_assoc,← Multiset.coe_add,← r,
        ← Multiset.singleton_add,add_assoc]
      rfl
    · have e : shifted u i j (v++[x])=shifted u i j v+Multiset.replicate 6 x := by
        rw [shifted,shifted,show sixes (v++[x])=sixes v+Multiset.replicate 6 x by
          rw [sixes,← Multiset.coe_add,labels_add]; rfl]
        ac_rfl
      rw [← Multiset.singleton_add,labels_add,labels_one,
        show t x=6+c+d by unfold d; omega,Multiset.replicate_add,Multiset.replicate_add] at g
      rw [Multiset.sum_add,couple_sum,e,← g]
      ac_rfl
    intro a ha
    have := hx _ ha
    unfold d
    omega
theorem collectSix (t : B → ℕ) (lb : ∀ a, 6≤t a) (Q : Multiset B) :
    ∃ (u : List B) (R : Multiset B), Q=(u:Multiset B)+R ∧ labels u t=sixes u ∧
      ∀ a∈R, 7≤t a := by
  induction Q using Multiset.induction_on with
  | empty => exact ⟨[],0,by simp [sixes]⟩
  | cons x Q ih =>
    obtain ⟨u,R,e,g,p⟩ := ih
    by_cases q : t x=6
    · refine ⟨x::u,R,by rw [e,← Multiset.cons_coe,Multiset.cons_add],?_,p⟩
      rw [← Multiset.cons_coe,← Multiset.singleton_add,labels_add,labels_one,q,g,sixes_cons]
    refine ⟨u,x ::ₘ R,by rw [e,Multiset.add_cons],g,?_⟩
    intro i m
    rcases Multiset.mem_cons.mp m with rfl|m
    · have := lb i; omega
    exact p _ m

theorem shiftStart {t : B → ℕ} {Q : Multiset B} {i : B} {k : ℕ}
    (lb : ∀ a, 6≤t a) (ty : t i=6) (pos : 0<k)
    (cost : ((i ::ₘ Q).map t).sum=6*(i ::ₘ Q).card+2*k) :
    Supply 2 t (i ::ₘ Q) i k := by
  obtain ⟨u,R,rfl,p,g⟩ := collectSix t lb Q
  have c := cost
  rw [← count_labels,← Multiset.singleton_add,labels_add,labels_add,p,labels_one,ty,
    Multiset.card_add,Multiset.card_add,Multiset.card_replicate,cardSix,Multiset.card_add,
    Multiset.card_add,Multiset.card_singleton,Multiset.coe_card] at c
  have ne : R≠0 := by intro e; simp [e] at c; omega
  obtain ⟨x,N,rfl,l⟩ := minLab t ne
  have lx := g _ (Multiset.mem_cons_self _ _)
  by_cases hx : t x=7
  · have ne : N≠0 := by intro e; simp [e,labels_one,hx] at c; omega
    obtain ⟨j,K,rfl,b⟩ := minLab t ne
    have hj := l _ (Multiset.mem_cons_self _ _)
    refine shiftPay cost (u++[x]) j [] K {couple i x} j (t j-7) ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · rw [List.append_assoc]
      have a : ({couple i x} : Multiset (Multiset B)) ⊆ edges ((u++[x])++[i]) := by
        change _ ⊆ rails (u++[x]) i
        rw [rails_more]
        exact fun _ f => Multiset.mem_add.mpr (.inr f)
      have z := Wires (l:=((u++[x])++[i])) (z:=i) (by simp) a j 0
      simpa using z
    · simp [couple]
    · rw [← Multiset.coe_add,← Multiset.coe_add]
      simp only [← Multiset.cons_coe,Multiset.coe_nil,
        ← Multiset.singleton_add,add_zero]
      ac_rfl
    · have z : sixes (u++[x])=sixes u+Multiset.replicate 6 x := by
        rw [sixes,← Multiset.coe_add,labels_add]; rfl
      have e : Multiset.replicate (t j) j=Multiset.replicate 7 j+
          Multiset.replicate (t j-7) j := by rw [← Multiset.replicate_add,show 7+(t j-7)=t j by omega]
      simp only [← Multiset.singleton_add,labels_add,labels_one,p,hx,ty,
        Multiset.sum_singleton,shifted,z,e,show sixes ([]:List B)=0 by simp [sixes],
        add_zero,show Multiset.replicate 7 x={x}+Multiset.replicate 6 x from rfl,
        show Multiset.replicate 6 i={i}+Multiset.replicate 5 i from rfl,couple]
      ac_rfl
    intro a ha
    have := b _ ha
    omega
  refine shiftPay cost u x [] N {couple x i} x (t x-8) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · rw [show u++[i,x]=(u++[i])++[x] by simp]
    change _ ⊆ rails (u++[i]) x
    rw [rails_more]
    exact fun _ f => Multiset.mem_add.mpr (.inr f)
  · simp [couple]
  · rw [← Multiset.coe_add]
    simp only [← Multiset.cons_coe,Multiset.coe_nil,
      ← Multiset.singleton_add,add_zero]
    ac_rfl
  · have e : Multiset.replicate (t x) x={x}+Multiset.replicate 7 x+
        Multiset.replicate (t x-8) x := by
      rw [show {x}+Multiset.replicate 7 x=Multiset.replicate 8 x from rfl,
        ← Multiset.replicate_add,show 8+(t x-8)=t x by omega]
    simp only [← Multiset.singleton_add,labels_add,labels_one,p,ty,Multiset.sum_singleton,
      shifted,e,show sixes ([]:List B)=0 by simp [sixes],add_zero,
      show Multiset.replicate 6 i={i}+Multiset.replicate 5 i from rfl,couple]
    ac_rfl
  intro a ha
  have := l _ ha
  omega
theorem inTotal {M : Multiset A} {f : A → Multiset B} {y : B} :
    y∈total M f ↔ ∃ a∈M, y∈f a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [← Multiset.singleton_add,total_add,total_singleton,Multiset.mem_add,ih]
    simp only [Multiset.mem_add,Multiset.mem_singleton]
    grind

theorem inTrack {y : B} {l : List B} (h : y∈l) : ∃ p∈track l, y∈p := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => exact ⟨couple a a,by simp [track],by simpa [couple] using h⟩
    | cons b l =>
      rw [track]
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)),by simp [couple]⟩
      obtain ⟨p,m,q⟩ := ih h
      exact ⟨p,Multiset.mem_add.mpr (.inr m),q⟩

theorem Labelled.anyThree {n k : ℕ} {M : Multiset A} {Y : Multiset B} {y : B}
    {l : List B} (r : Labelled n k (threes M) Y ∅ (track l)) (h : y∈l) :
    ∃ a∈M, Labelled n k (threes M) Y {(a,y)} (track l) := by
  obtain ⟨H,V,t,f,e,b,c,_,o⟩ := r
  obtain ⟨p,m,q⟩ := inTrack h
  obtain ⟨a,ha,rfl⟩ := o p m
  have u : a.c∈threes M := by
    rw [← b]
    exact Multiset.mem_add.mpr (.inr (inTotal.mpr ⟨a,ha,by simp [fees,couple]⟩))
  obtain ⟨x,hx,v⟩ := inTotal.mp (show a.c∈total M (fun x => Multiset.replicate 3 x) from u)
  have g : a.c=x := (Multiset.mem_replicate.mp v).2
  refine ⟨a.c,g.symm ▸ hx,H,V,t,f,e,b,c,?_,o⟩
  intro i hi
  obtain rfl : i=(a.c,y) := Set.mem_singleton_iff.mp hi
  rw [Both.add]
  right
  obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem ha
  rw [eq,← Multiset.singleton_add,total_add,total_singleton,Both.add]
  left
  rw [bar,Both.add]
  left
  rcases Multiset.mem_add.mp q with q|q
  · rw [Multiset.mem_singleton.mp q]
    exact .inl ⟨_,Multiset.mem_singleton_self _⟩
  rw [Multiset.mem_singleton.mp q]
  exact .inr ⟨_,by rw [back_vert]; exact Multiset.mem_singleton_self _⟩

theorem Labelled.payTwo {n k : ℕ} {X : Multiset A} {Y : Multiset B} {y : B}
    {L : Multiset (Multiset B)} (h : Labelled n k X Y ∅ L)
    (D : Multiset (Multiset B)) (Z : Multiset A) (sub : D ⊆ L) (c : D.card=Z.card)
    (p : y∈D.sum) :
    ∃ a∈Z, Labelled (n+Z.card) k (labels Z (fun _ => 2)+X) (D.sum+Y) {(a,y)} L := by
  have m : y∈total D id := by simpa [total] using p
  obtain ⟨i,hi,hy⟩ := inTotal.mp m
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hi
  cases Z using Multiset.induction_on with
  | empty => simp at c
  | cons a Z _ =>
    rw [Multiset.card_cons,Multiset.card_cons] at c
    have z := h.inflate M Z (fun _ f => sub (Multiset.mem_cons_of_mem f)) (Nat.succ.inj c)
    refine ⟨a,Multiset.mem_cons_self _ _,?_⟩
    rw [Multiset.sum_cons,add_assoc,Multiset.card_cons,← Nat.add_assoc,
      ← Multiset.singleton_add,labels_add,labels_one,add_assoc (Multiset.replicate _ a)]
    apply (z.detourMark a (sub (Multiset.mem_cons_self _ _))).shrink
    intro w hw
    obtain rfl : w=(a,y) := Set.mem_singleton_iff.mp hw
    exact .inr ⟨rfl,hy⟩
theorem sorted {t : B → ℕ} {M : Multiset B} {k : ℕ}
    (lb : ∀ a, 6≤t a) (e : M≠0) (cost : (M.map t).sum=6*M.card+2*k) :
    ∃ l, Fit M t l k := by
  obtain ⟨y,N,rfl,hi⟩ := maxLab t e
  rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at cost
  obtain ⟨l,g⟩ := chosen t lb N y k (fun i h => Nat.le_succ_of_le (hi _ h)) cost
  exact ⟨_,g⟩

theorem findSupply [Fintype B] [DecidableEq B] {t : B → ℕ} {k x : ℕ} {i : B}
    (lb : ∀ a, 6≤t a) (pos : 0<k) (cost : (univ.val.map t).sum=6*(univ : Finset B).val.card+2*k) :
    Supply x t univ.val i k := by
  have mi : i∈univ.val := mem_univ i
  by_cases h : x=2 ∧ t i=6
  · obtain ⟨rfl,e⟩ := h
    obtain ⟨Q,f⟩ := Multiset.exists_cons_of_mem mi
    rw [f] at cost ⊢
    exact shiftStart lb e pos cost
  obtain ⟨l,m,D,s,c,g⟩ := sorted lb (by intro r; simp [r] at mi) cost
  cases l with
  | nil => rw [← m] at mi; simp at mi
  | cons y l =>
    refine ⟨_,_,D,m,regularCube _ _,s,c,?_,g⟩
    intro e
    have r := congrArg (Multiset.count i) g
    rw [sixes,m,labels_all,labels_all,Multiset.count_add,count_debit,count_debit] at r
    have := lb i
    apply Multiset.count_pos.mp
    omega

theorem constantLabel {M : Multiset A} {d : A → ℕ} {k x : ℕ}
    (h : M.map d=Multiset.replicate k x) :
    labels M d=labels M (fun _ => x) ∧ ∀ i∈M, d i=x := by
  have g : ∀ i∈M, d i=x := fun i hi =>
    (Multiset.mem_replicate.mp (show d i∈Multiset.replicate k x from
      h ▸ Multiset.mem_map_of_mem d hi)).2
  refine ⟨?_,g⟩
  unfold labels total
  congr 1
  exact Multiset.map_congr rfl (fun a ha => by rw [g a ha])

theorem solveCube {x y k : ℕ} {I J : Bag}
    (h : x=2 ∨ x=3) (hy : 6≤y) (hj : ∀ j ∈ J, 6≤j)
    (pos : 0<k) (cost : (y ::ₘ J).sum=6*(y ::ₘ J).card+2*k)
    (ex : x ::ₘ I=Multiset.replicate k 2+Multiset.replicate (2*(y ::ₘ J).card) 3) :
    P x y I J := by
  obtain ⟨d,ed⟩ := indexed (A:=Fin (x ::ₘ I).card) (x ::ₘ I) (by simp)
  obtain ⟨t,et⟩ := indexed (A:=Fin (y ::ₘ J).card) (y ::ₘ J) (by simp)
  obtain ⟨i,_,_,ei,_⟩ := pull et
  have ft : ∀ i, 6≤t i := by
    intro j
    have q : t j ∈ y ::ₘ J := et ▸ Multiset.mem_map_of_mem t (show j∈univ.val from mem_univ j)
    exact (Multiset.mem_cons.mp q).elim (fun e => e.symm ▸ hy) (hj _)
  obtain ⟨l,Y,D,m,f,s,c,p,g⟩ := findSupply (i:=i) (x:=x) (k:=k) ft pos
    (by rw [et]; simpa using cost)
  obtain ⟨M,N,e,a,b⟩ := divide (ed.trans ex)
  obtain ⟨am,dm⟩ := constantLabel a
  obtain ⟨bn,dn⟩ := constantLabel b
  have u : M.card=k := by rw [← Multiset.card_map d,a,Multiset.card_replicate]
  have v : l.length=(y ::ₘ J).card := by rw [← Multiset.coe_card,m]; exact Fintype.card_fin _
  have q := f N (by rw [← Multiset.card_map d,b,Multiset.card_replicate,v])
  have mi : i∈l := Multiset.mem_coe.mp (m ▸ (show i∈univ.val from mem_univ i))
  have r : ∃ z, d z=x ∧ Labelled (N.card+M.card) l.length
      (labels M (fun _ => 2)+threes N) (D.sum+Y) {(z,i)} (track l) := by
    rcases h with rfl|rfl
    · obtain ⟨z,hz,t⟩ := q.payTwo D M s (c.trans u.symm) (p rfl)
      exact ⟨z,dm _ hz,t⟩
    obtain ⟨z,hz,t⟩ := q.anyThree mi
    exact ⟨z,dn _ hz,t.inflate D M s (c.trans u.symm)⟩
  obtain ⟨z,dx,zp⟩ := r
  have za : N.card+M.card=Fintype.card (Fin (x ::ₘ I).card) := by
    rw [add_comm,← Multiset.card_add,← e]; rfl
  have zb : l.length=Fintype.card (Fin (y ::ₘ J).card) := by rw [← Multiset.coe_card,m]; rfl
  rw [g,labels_all,threes,← am,← bn,← labels_add,← e,labels_all,za,zb] at zp
  refine zp.done d t ?_ (fun j => by have := ft j; omega) ed et dx ei (Set.mem_singleton _)
  intro w
  have r : w∈M+N := by rw [← e]; exact mem_univ w
  rcases Multiset.mem_add.mp r with r|r
  · rw [dm _ r]; decide
  rw [dn _ r]; decide
open Packet
namespace Slot
def key (b : Bool) : Shapes :=
  if b then [(0,0),(1,0)] else [(0,0),(0,0),(1,0),(1,0)]

theorem laps (b : Bool) (k : ℕ) :
    Move (key b) 4 (key b) 4 k (Multiset.replicate (2*k) 3) := by
  induction k with
  | zero => exact Move.refl _ _
  | succ k ih =>
    have e : Move (key b) 4 (key b) 4 1 (Multiset.replicate 2 3) := by
      cases b
      · exact ((Move.refl (key false) 4).drop.drop.take 2 |>.take 2 |>.four.flip.clear)
      exact ((Move.refl (key true) 4).drop.take 2 |>.take 2 |>.flip.drop.two.clear)
    rw [show 2*(k+1)=2*k+2 by omega,Multiset.replicate_add]
    exact ih.seq e

theorem tag {p a t m : ℕ} {s : Shapes} {I : Bag}
    (h : Opening 0 0 ((a,p)::s) t m I) (g : 0< m) (hp : p≠0) :
    Opening p (m-1) ((a,p)::s) t m I := by
  cases m with
  | zero => omega
  | succ n => exact h.tag hp

theorem stamp {x i j t m n : ℕ} {s : Shapes} {I J : Bag}
    (h : Opening x i s t n I) (a : i=j) (b : n=m) (e : I=J)
    (u : t=s.length) (v : (s.map Prod.fst).sum=2) : Game x j m J := by
  subst j m J
  exact h.close u v

def Any (x : ℕ) (U : Bag) :=
  ∀ d j m, (x=3 → 0<d) → U.card+d=2*m → j< m → Game x j m (U+Multiset.replicate d 3)

theorem widen {x j m d : ℕ} {U : Bag} (r z p : ℕ)
    (bd : z≤d) (sz : U.card+z=2*r) (ep : p< r) (em : U.card+d=2*m) (lt : j< m)
    (f : ∀ (i a b : ℕ), i< r → (i<p → a=0) → (p< i → b=0) →
      Game x (i+a) (r+a+b) (U+Multiset.replicate (z+2*a+2*b) 3)) :
    Game x j m (U+Multiset.replicate d 3) := by
  let k := (d-z)/2
  have g : d=z+2*k := by unfold k; omega
  by_cases q : j<p
  · convert f j 0 k (by omega) (by simp) (by omega) using 1 <;> try omega
    rw [g]; simp
  by_cases w : p+k<j
  · convert f (j-k) k 0 (by omega) (by omega) (by simp) using 1 <;> try omega
    rw [g]; simp
  convert f p (j-p) (k-(j-p)) ep (by omega) (by omega) using 1 <;> try omega
  rw [show d=z+2*(j-p)+2*(k-(j-p)) by omega]
theorem BCE_C0 :
    Game 2 (0) (1) ((unit 4)+Multiset.replicate (0) 3) := by
  -- E!lC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDE_C0 :
    Game 2 (0) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDE_C1 :
    Game 2 (1) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDDDE_C0 (b : ℕ) :
    Game 2 (0) (3 + b) ((unit 4)+Multiset.replicate (4+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2 |>.flip |>.drop |>.take 2
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({3})+({3})+({3})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_C1 (a b : ℕ) :
    Game 2 (1+a) (3 + a + b) ((unit 4)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({4})+({2}))+(Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_C2 (a : ℕ) :
    Game 2 (2+a) (3 + a) ((unit 4)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCDDE_D0 :
    Game 3 (0) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lDlEmA.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  refine stamp (o.seq (reset o |>.take 2 |>.take 3 |>.flip |>.drop |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDE_D1 :
    Game 3 (1) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDDDE_D0 (b : ℕ) :
    Game 3 (0) (3 + b) ((unit 4)+Multiset.replicate (4+2*b) 3) := by
  -- D!lDlDmA.lAlDmAlE.mAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  refine stamp (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_D1 (a b : ℕ) :
    Game 3 (1+a) (3 + a + b) ((unit 4)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lElCmA.mAlDmAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  refine stamp (o.seq (h |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_D2 (a : ℕ) :
    Game 3 (2+a) (3 + a) ((unit 4)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCE_E0 :
    Game 4 (0) (1) ((unit 4)+Multiset.replicate (0) 3) := by
  -- E!lC
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  refine stamp (o.seq (reset o |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDE_E0 :
    Game 4 (0) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDE_E1 :
    Game 4 (1) (2) ((unit 4)+Multiset.replicate (2) 3) := by
  -- D!lDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCDDDDE_E0 (b : ℕ) :
    Game 4 (0) (3 + b) ((unit 4)+Multiset.replicate (4+2*b) 3) := by
  -- D!lDmAlE.mAlClDlD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 2 |>.take 2 |>.four |>.flip
  refine stamp (o.seq (h |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({4}))+(({2})+({3})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_E1 (a b : ℕ) :
    Game 4 (1+a) (3 + a + b) ((unit 4)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCDDDDE_E2 (a : ℕ) :
    Game 4 (2+a) (3 + a) ((unit 4)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCEE_C0 :
    Game 2 (0) (2) ((unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lCmClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCEE_C1 :
    Game 2 (1) (2) ((unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lCmClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 1 |>.take 3 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDEE_C0 (b : ℕ) :
    Game 2 (0) (3 + b) ((unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2 |>.flip |>.drop |>.take 3
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_C1 (a b : ℕ) :
    Game 2 (1+a) (3 + a + b) ((unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_C2 (a : ℕ) :
    Game 2 (2+a) (3 + a) ((unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDDEE_D0 (b : ℕ) :
    Game 3 (0) (3 + b) ((unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lElCmA.mAlDmAlE.mAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true b)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip
  refine stamp (o.seq (h |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_D1 (a b : ℕ) :
    Game 3 (1+a) (3 + a + b) ((unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- EE!lClC.lAlAlDlD.
  have o := Opening.first (x:=0) (t:=2) [2, 2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.take 2 |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({4}+{4})+(({2})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_D2 (a : ℕ) :
    Game 3 (2+a) (3 + a) ((unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCEE_E0 :
    Game 4 (0) (2) ((unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lClClE.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  refine stamp (o.seq (reset o |>.take 1 |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCEE_E1 :
    Game 4 (1) (2) ((unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lClClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDEE_E0 (b : ℕ) :
    Game 4 (0) (3 + b) ((unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2
  refine stamp (o.seq (h |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4}))+(({2})+Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_E1 (a b : ℕ) :
    Game 4 (1+a) (3 + a + b) ((unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDEE_E2 (a : ℕ) :
    Game 4 (2+a) (3 + a) ((unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDF_C0 :
    Game 2 (0) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDF_C1 :
    Game 2 (1) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFmAlC.mC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_C0 :
    Game 2 (0) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lFmAlC.lAlClDmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1 |>.take 2 |>.flip |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_C1 :
    Game 2 (1) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 4
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_C2 :
    Game 2 (2) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlFmAlC.mC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 4
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDDDF_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 5)+Multiset.replicate (5+2*b) 3) := by
  -- D!lFmAlC.lAlClDlD.mAlAlDmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 2 |>.take 2 |>.four |>.flip |>.clear.seq (laps false b)
  refine stamp (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 2 |>.flip |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({5})+({2}))+(({2})+({3})+({3})+Multiset.replicate (2*b) 3+({3})+({3})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDDDF_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 5)+Multiset.replicate (5+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlFmAlC.lAlClDlD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 2 |>.take 2 |>.four |>.flip |>.clear.seq (laps false b)
  refine stamp (o.seq (h |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({5})+({2}))+(({2})+({3})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDDDF_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 5)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({5})+({2}))+(({2})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDDDDDF_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 5)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlFmAlC.mC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({5})+({2}))+(({2})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDF_D0 :
    Game 3 (0) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFlCmA.mAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  refine stamp (o.seq (reset o |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDF_D1 :
    Game 3 (1) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- F!lClClD.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_D0 (b : ℕ) :
    Game 3 (0) (3 + b) ((unit 5)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDlDmA.lAlFmAlC.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  refine stamp (o.seq (h |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDF_D1 (a b : ℕ) :
    Game 3 (1+a) (3 + a + b) ((unit 5)+Multiset.replicate (3+2*a+2*b) 3) := by
  -- F!lClCmD.mAlAlDlD.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.take 2 |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDF_D2 (a : ℕ) :
    Game 3 (2+a) (3 + a) ((unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- F!lClCmD.mAlAlDmD.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 2 |>.flip |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({3})+({3})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDF_F0 :
    Game 5 (0) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDF_F1 :
    Game 5 (1) (2) ((unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_F0 :
    Game 5 (0) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lDmAlF.mAlClClD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_F1 :
    Game 5 (1) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDF_F2 :
    Game 5 (2) (3) ((unit 5)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 4
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCDDDDDF_F0 (b : ℕ) :
    Game 5 (0) (4 + b) ((unit 5)+Multiset.replicate (5+2*b) 3) := by
  -- D!lDmAlF.mAlClCmD.mAlAlDmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four
  have h := h |>.flip |>.clear.seq (laps false b) |>.flip |>.flip |>.drop |>.drop |>.take 2
  refine stamp (o.seq (h |>.flip |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({5}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3+({3})+({3})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDDDF_F1 (a b : ℕ) :
    Game 5 (1+a) (4 + a + b) ((unit 5)+Multiset.replicate (5+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlDmAlF.mAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four
  refine stamp (o.seq (h |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({5}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCDDDDDF_F2 (a : ℕ) :
    Game 5 (2+a) (4 + a) ((unit 5)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({5}))+(({2})+({2})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCDDDDDF_F3 (a : ℕ) :
    Game 5 (3+a) (4 + a) ((unit 5)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({5})+({2}))+(({2})) : Bag) =
    ({5}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCEEE_C0 :
    Game 2 (0) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lCmClE.mAlAlAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop |>.take 3
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCEEE_C1 :
    Game 2 (1) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lCmClE.lEmAlAlA.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 1 |>.take 3 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 3 |>.flip |>.drop |>.drop |>.drop |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCEEE_C2 :
    Game 2 (2) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lCmClE.lEmAlAlA.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 1 |>.take 3 |>.four |>.take 3 |>.flip |>.drop
  have o := tag (o.seq (h |>.drop |>.drop |>.two |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDEEE_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlClClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2 |>.flip |>.drop |>.take 3
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({3})+({4})+({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2 |>.flip |>.drop |>.take 3
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlCmClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4})+({2}))+(({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDEEE_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlCmClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.flip |>.take 1 |>.take 3 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4})+({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDEEE_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDlEmA.lAlClElE.mAlAlClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 3 |>.flip |>.drop |>.two |>.drop |>.take 1 |>.take 3
  refine stamp (o.seq (h |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({4})+({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_D1 (a b : ℕ) :
    Game 3 (1+a) (4 + a + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- EE!lClC.lAlAlDlD.mAlAlClE.
  have o := Opening.first (x:=0) (t:=2) [2, 2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 2)) (by omega) (by omega)
  have h := reset o |>.take 2 |>.four |>.flip |>.clear.seq (laps false b) |>.flip |>.flip
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({4}+{4})+(({2})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_D2 (a : ℕ) :
    Game 3 (2+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlDmAlE.lClClEmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 3 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDEEE_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlEmAlC.lAlDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCEEE_E0 :
    Game 4 (0) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lClClE.mAlAlAlE.mAlC
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 1 |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop
  refine stamp (o.seq (h |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCEEE_E1 :
    Game 4 (1) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lClClE.mAlAlAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.drop |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCEEE_E2 :
    Game 4 (2) (3) ((unit 4+unit 4+unit 4)+Multiset.replicate (0) 3) := by
  -- E!lClClE.mAlAlAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 3 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDEEE_E0 (b : ℕ) :
    Game 4 (0) (4 + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDmAlE.mAlClElE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 3)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 3 |>.take 3 |>.four |>.flip
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({4}))+(({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_E1 (a b : ℕ) :
    Game 4 (1+a) (4 + a + b) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2
  refine stamp (o.seq (h |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({3})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDEEE_E2 (a : ℕ) :
    Game 4 (2+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlClClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDEEE_E3 (a : ℕ) :
    Game 4 (3+a) (4 + a) ((unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlE.mAlClClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4})+({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDEF_C0 (b : ℕ) :
    Game 2 (0) (3 + b) ((unit 4+unit 5)+Multiset.replicate (1+2*b) 3) := by
  -- D!lEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 4 |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDEF_C1 (a b : ℕ) :
    Game 2 (1+a) (3 + a + b) ((unit 4+unit 5)+Multiset.replicate (1+2*a+2*b) 3) := by
  -- CF!mCmA.mAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=2) [0, 3] (by simp) rfl (.inl rfl)
  have h := reset o |>.flip |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({2}+{5})+(({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDEF_C2 (a : ℕ) :
    Game 2 (2+a) (3 + a) ((unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlFmAlC.mC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({5})+({2}))+(({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDEF_D0 :
    Game 3 (0) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- D!lElCmA.mAlFmAlC.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 4
  refine stamp (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDEF_D1 :
    Game 3 (1) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- E!lClClF.mAlAlAlD.mC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 4 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDEF_D2 :
    Game 3 (2) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- E!lClClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 4 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 1 |>.two |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDDEF_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 4+unit 5)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDlDmA.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  have h := h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip
  refine stamp (o.seq (h |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDEF_D1 (a b : ℕ) :
    Game 3 (1+a) (4 + a + b) ((unit 4+unit 5)+Multiset.replicate (3+2*a+2*b) 3) := by
  -- D!lElCmA.mAlDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  refine stamp (o.seq (h |>.flip |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDEF_D2 (a : ℕ) :
    Game 3 (2+a) (4 + a) ((unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lElCmA.mAlDmAlD.mAlFlCmA.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({3}))+(({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDDEF_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlE.lClClFmA.lAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.take 1 |>.take 1 |>.take 4
  have h := h |>.flip |>.drop |>.four |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({4})+({2})+({2})+({5})+({2})+Multiset.replicate (2*a) 3+({3})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDEF_E0 (b : ℕ) :
    Game 4 (0) (3 + b) ((unit 4+unit 5)+Multiset.replicate (1+2*b) 3) := by
  -- D!lEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 4
  refine stamp (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4}))+(({2})+Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDEF_E1 (a b : ℕ) :
    Game 4 (1+a) (3 + a + b) ((unit 4+unit 5)+Multiset.replicate (1+2*a+2*b) 3) := by
  -- CF!lAlC.lAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=2) [0, 3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.drop |>.take 1 |>.two |>.clear.seq (laps true a) |>.drop |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({2}+{5})+(({2})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDEF_E2 (a : ℕ) :
    Game 4 (2+a) (3 + a) ((unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- F!lClCmD.mAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 1 |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDEF_F0 :
    Game 5 (0) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- D!lFmAlC.lAlClClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 3
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDEF_F1 :
    Game 5 (1) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- D!lEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDEF_F2 :
    Game 5 (2) (3) ((unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- D!lEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDDEF_F0 (b : ℕ) :
    Game 5 (0) (4 + b) ((unit 4+unit 5)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDmAlF.mAlClCmD.mAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four
  have h := h |>.flip |>.clear.seq (laps false b) |>.flip |>.flip |>.drop |>.drop |>.take 1
  refine stamp (o.seq (h |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({5}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDEF_F1 (a b : ℕ) :
    Game 5 (1+a) (4 + a + b) ((unit 4+unit 5)+Multiset.replicate (3+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlF.mAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 4)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four
  refine stamp (o.seq (h |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({5}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDEF_F2 (a : ℕ) :
    Game 5 (2+a) (4 + a) ((unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlD.mAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({4})+({2})+({5}))+(({2})+({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDDEF_F3 (a : ℕ) :
    Game 5 (3+a) (4 + a) ((unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlD.mAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({4})+({2})+({5})+({2}))+(({2})) : Bag) =
    ({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCG_C0 :
    Game 2 (0) (2) ((unit 6)+Multiset.replicate (0) 3) := by
  -- G!lCmClC.
  have o := Opening.first (x:=0) (t:=3) [4] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCG_C1 :
    Game 2 (1) (2) ((unit 6)+Multiset.replicate (0) 3) := by
  -- G!lCmClC.
  have o := Opening.first (x:=0) (t:=3) [4] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_C0 :
    Game 2 (0) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lGmAlC.lAlClClD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 5 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_C1 :
    Game 2 (1) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_C2 :
    Game 2 (2) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDDDG_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 6)+Multiset.replicate (4+2*b) 3) := by
  -- D!lGmAlC.lAlClCmD.mAlAlDmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 5 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip
  have h := h |>.clear.seq (laps false b) |>.flip |>.flip |>.drop |>.drop |>.take 2 |>.flip
  refine stamp (o.seq (h |>.take 2 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({6})+({2}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3+({3})+({3})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 6)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 5 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip
  refine stamp (o.seq (h |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({6})+({2}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 6)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({6})+({2}))+(({2})+({2})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDDDG_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 6)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDG_D0 :
    Game 3 (0) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDlGmA.lAlClClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 5 |>.flip |>.drop |>.two |>.drop |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_D1 :
    Game 3 (1) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.lClClCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_D2 :
    Game 3 (2) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lGlCmA.mAlClClD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 5 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDDDG_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 6)+Multiset.replicate (4+2*b) 3) := by
  -- D!lDlDmA.lAlDmAlG.mAlClClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  have h := h |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_D1 (b : ℕ) :
    Game 3 (1) (4 + b) ((unit 6)+Multiset.replicate (4+2*b) 3) := by
  -- D!lDmAlD.mAlGlCmA.mAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 5 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop
  have h := h |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false b)
  refine stamp (o.seq (h |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3}))+(({6})+({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_D2 (a b : ℕ) :
    Game 3 (2+a) (4 + a + b) ((unit 6)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 5 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.flip |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({6})+({2})+({2})+({2})+({3}))+(Multiset.replicate (2*b) 3) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 6)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlGmAlC.lAlClClD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 5 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({6})+({2})+({2})+({2})+({3})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCG_G0 :
    Game 6 (0) (2) ((unit 6)+Multiset.replicate (0) 3) := by
  -- G!lClClC.
  have o := Opening.first (x:=6) (t:=3) [4] (by simp) rfl (.inr (by simp [fresh]))
  refine stamp (o.seq (reset o |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCG_G1 :
    Game 6 (1) (2) ((unit 6)+Multiset.replicate (0) 3) := by
  -- G!lClClC.
  have o := Opening.first (x:=0) (t:=3) [4] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_G0 :
    Game 6 (0) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_G1 :
    Game 6 (1) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDG_G2 :
    Game 6 (2) (3) ((unit 6)+Multiset.replicate (2) 3) := by
  -- D!lDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCDDDDG_G0 (b : ℕ) :
    Game 6 (0) (4 + b) ((unit 6)+Multiset.replicate (4+2*b) 3) := by
  -- D!lDmAlG.mAlClClC.lAlAlAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop
  have h := h |>.drop |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  refine stamp (o.seq (h |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({6}))+(({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_G1 (a b : ℕ) :
    Game 6 (1+a) (4 + a + b) ((unit 6)+Multiset.replicate (4+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 5)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.flip
  refine stamp (o.seq (h |>.take 2 |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({6}))+(({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCDDDDG_G2 (a : ℕ) :
    Game 6 (2+a) (4 + a) ((unit 6)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({6}))+(({2})+({2})+({2})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCDDDDG_G3 (a : ℕ) :
    Game 6 (3+a) (4 + a) ((unit 6)+Multiset.replicate (4+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({6}+{2}+{2}+{2})+(({3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEEEE_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*b) 3) := by
  -- E!lCmElE.mAlAlClC.lAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 3 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1
  have h := h |>.take 1 |>.four |>.clear.seq (laps false b) |>.drop |>.drop |>.take 1 |>.take 3
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({4})+(({2}))+(({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCEEEE_C1 (b : ℕ) :
    Game 2 (1) (4 + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*b) 3) := by
  -- E!lCmElE.lCmAlAmC.lAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 3 |>.take 3 |>.four |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.flip |>.drop |>.drop |>.flip |>.take 1 |>.four |>.clear.seq (laps false b)
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({4})+(({2})+({4})+({4}))+(({2})+({2})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCEEEE_C2 (a b : ℕ) :
    Game 2 (2+a) (4 + a + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*a+2*b) 3) := by
  -- EE!lClC.lAlAlElE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=2) [2, 2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 3 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({4}+{4})+(({2})+({2})+Multiset.replicate (2*a) 3+({4})+({4})+({2}))+(({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCEEEE_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*a) 3) := by
  -- E!lCmElE.lCmAlAmC.lAlAlCmE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 3 |>.take 3 |>.four |>.take 1 |>.flip |>.drop
  have h := h |>.drop |>.flip |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 1 |>.flip |>.take 3 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({4})+(({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*a) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEEEE_D0 (b : ℕ) :
    Game 3 (0) (5 + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDlEmA.lAlClElE.mAlAlClC.lAlAlClE.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 3 |>.flip |>.drop |>.two |>.drop |>.take 1 |>.take 3
  have h := h |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b)
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.take 3 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({4})+({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEEEE_D1 (a b : ℕ) :
    Game 3 (1+a) (5 + a + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lElCmA.mAlDmAlE.mAlClElE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1 |>.take 3
  refine stamp (o.seq (h |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3}))+(({4})+({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEEEE_D2 (a : ℕ) :
    Game 3 (2+a) (5 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlDmAlE.lClClEmA.lAlAlAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.take 1 |>.take 3 |>.flip |>.drop |>.four |>.drop
  refine stamp (o.seq (h |>.drop |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})+({2})+({4})+({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEEEE_D3 (a : ℕ) :
    Game 3 (3+a) (5 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlEmAlC.lAlDmAlE.lClClEmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 3 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({3})+({4}))+(({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEEEE_D4 (a : ℕ) :
    Game 3 (4+a) (5 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlEmAlC.lAlEmAlC.lAlDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have h := h |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 2 |>.flip |>.drop
  have o := tag (o.seq (h |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({4})+({2})+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEEEE_E0 (b : ℕ) :
    Game 4 (0) (4 + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*b) 3) := by
  -- E!lClElE.mAlAlClC.lAlAlClE.
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 1 |>.take 3 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1
  have h := h |>.take 1 |>.four |>.clear.seq (laps false b) |>.drop |>.drop |>.take 1 |>.take 3
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({4})+(({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCEEEE_E1 (a b : ℕ) :
    Game 4 (1+a) (4 + a + b) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*a+2*b) 3) := by
  -- EE!lClC.lAlAlElE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=2) [2, 2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 3)) (by omega) (by omega)
  have h := reset o |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four
  refine stamp (o.seq (h |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({4}+{4})+(({2})+({2})+Multiset.replicate (2*a) 3+({4}))+(({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCEEEE_E2 (a : ℕ) :
    Game 4 (2+a) (4 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*a) 3) := by
  -- E!lClElE.mAlAlClC.lAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 3 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop |>.take 1 |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({4})+(({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*a) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEEEE_E3 (a : ℕ) :
    Game 4 (3+a) (4 + a) ((unit 4+unit 4+unit 4+unit 4)+Multiset.replicate (0+2*a) 3) := by
  -- E!lClElE.mAlAlClC.lAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 3 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1
  have h := h |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop |>.take 1 |>.take 3
  have o := tag (o.seq (h |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({4})+(({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*a) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({4}+{2})+({4}+{2})+(Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 3 |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 4 |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlEmAlC.mFlCmAlA.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 4 |>.take 1 |>.flip |>.drop |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlEmAlC.mFlCmAlA.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.flip |>.take 4 |>.take 1
  have o := tag (o.seq (h |>.flip |>.drop |>.drop |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({5})+({2}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_D0 :
    Game 3 (0) (4) ((unit 4+unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- D!lElCmA.mAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 3
  have h := h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDEEF_D1 :
    Game 3 (1) (4) ((unit 4+unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- E!lClClE.mAlAlAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 2)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDEEF_D2 :
    Game 3 (2) (4) ((unit 4+unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- E!lClClE.mAlAlAlD.mAlFlCmA.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 2 |>.two)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDEEF_D3 :
    Game 3 (3) (4) ((unit 4+unit 4+unit 5)+Multiset.replicate (1) 3) := by
  -- E!lClClE.mAlAlAlF.mAlClClD.
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 3 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 4 |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDEEF_D0 (b : ℕ) :
    Game 3 (0) (5 + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDlDmA.lAlEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  have h := h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 3 |>.flip
  have h := h |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two
  refine stamp (o.seq (h |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({4})+({2})+({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDEEF_D1 (a b : ℕ) :
    Game 3 (1+a) (5 + a + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (3+2*a+2*b) 3) := by
  -- D!lElCmA.mAlDmAlD.mAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  have h := h |>.flip |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4
  refine stamp (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDEEF_D2 (a : ℕ) :
    Game 3 (2+a) (5 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lElCmA.mAlDmAlD.mAlElCmA.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({3}))+(({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDEEF_D3 (a : ℕ) :
    Game 3 (3+a) (5 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlE.lClClFmA.lAlAlAlC.lAlDmAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.take 1 |>.take 1 |>.take 4
  have h := h |>.flip |>.drop |>.four |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 3 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({4})+({2})+({2})+({5})+({2})+Multiset.replicate (2*a) 3+({3}))+(({4})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDEEF_D4 (a : ℕ) :
    Game 3 (4+a) (5 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlE.lClClFmA.lAlAlAlC.lAlDmAlE.lC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.take 1 |>.take 1 |>.take 4
  have h := h |>.flip |>.drop |>.four |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 3 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({4})+({2})+({2})+({5})+({2})+Multiset.replicate (2*a) 3+({3})+({4}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_E0 (b : ℕ) :
    Game 4 (0) (4 + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 3
  have h := h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4}))+(({2})+Multiset.replicate (2*b) 3+({4})+({2})+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_E1 (a b : ℕ) :
    Game 4 (1+a) (4 + a + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 4
  refine stamp (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_E2 (a : ℕ) :
    Game 4 (2+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFlCmA.mAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2}))+(({5})+({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_E3 (a : ℕ) :
    Game 4 (3+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlFmAlC.lAlClClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1
  have o := tag (o.seq (h |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({5})+({2})+({2})+({2})+({4})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_F0 (b : ℕ) :
    Game 5 (0) (4 + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*b) 3) := by
  -- D!lFmAlC.lAlClElE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 3 |>.take 3
  refine stamp (o.seq (h |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({5}))+(({2})+({2})+({4})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_F1 (a b : ℕ) :
    Game 5 (1+a) (4 + a + b) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a+2*b) 3) := by
  -- EE!lClC.lAlAlClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=2) [2, 2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false a) |>.drop |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 4)) (by omega) (by omega)
  have h := reset o |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b)
  refine stamp (o.seq (h |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({4}+{4})+(({2})+({2})+Multiset.replicate (2*a) 3+({2})+({5}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDEEF_F2 (a : ℕ) :
    Game 5 (2+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({5}))+(({2})+({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDEEF_F3 (a : ℕ) :
    Game 5 (3+a) (4 + a) ((unit 4+unit 4+unit 5)+Multiset.replicate (1+2*a) 3) := by
  -- D!lEmAlC.lAlEmAlC.lAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 4 |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({4})+({2})+({5})+({2}))+(({2})) : Bag) =
    ({4}+{2})+({4}+{2})+({5}+{2}+{2})+(({3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCFF_C0 :
    Game 2 (0) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lCmFlC.mAmAmClC.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 4 |>.take 1 |>.four |>.flip |>.drop |>.flip |>.drop |>.flip
  refine stamp (o.seq (h |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCFF_C1 :
    Game 2 (1) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lCmFlC.mAlClCmA.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 4 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCFF_C2 :
    Game 2 (2) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lCmFlC.mAlCmAlC.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 4 |>.take 1 |>.four |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDFF_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 5+unit 5)+Multiset.replicate (2+2*b) 3) := by
  -- D!lFmAlC.lAlClClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 4 |>.four |>.flip |>.drop
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({5})+({2}))+(({2})+({2})+({5})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 5+unit 5)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- F!lCmDmC.lAlAlCmF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 2 |>.flip |>.take 1 |>.four |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.drop |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 4 |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two
  refine stamp (o.seq (h |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({3})+({2})+Multiset.replicate (2*a) 3+({2}))+(({5})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- F!lCmDmC.lAlAlCmF.lCmAlAlA.mAlD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 2 |>.flip |>.take 1 |>.four |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.drop |>.drop |>.take 1 |>.flip |>.take 4 |>.four |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.flip |>.drop |>.drop |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({3})+({2})+Multiset.replicate (2*a) 3+({2})+({5}))+(({2})+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDFF_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- F!lCmDmC.lAlAlCmF.lCmAlAlA.lD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 2 |>.flip |>.take 1 |>.four |>.clear.seq (laps false a)
  have h := h |>.drop |>.drop |>.take 1 |>.flip |>.take 4 |>.four |>.take 1 |>.flip |>.drop
  have o := tag (o.seq (h |>.drop |>.drop |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({3})+({2})+Multiset.replicate (2*a) 3+({2})+({5})+({2}))+(({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDFF_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 5+unit 5)+Multiset.replicate (2+2*b) 3) := by
  -- D!lFlCmA.mAlClClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 1
  have h := h |>.take 1 |>.take 4 |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two
  refine stamp (o.seq (h |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({5})+({2})+({2})+({2})+({5})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_D1 (a b : ℕ) :
    Game 3 (1+a) (4 + a + b) ((unit 5+unit 5)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- CF!lAlC.lAlDmAlD.mAlFmAlC.lAlC
  have o := Opening.first (x:=0) (t:=2) [0, 3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.drop |>.take 1 |>.two |>.clear.seq (laps true a) |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  refine stamp (o.seq (h |>.flip |>.drop |>.take 4 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({2}+{5})+(({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({5})+({2})+({2})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_D2 (a : ℕ) :
    Game 3 (2+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- F!lClCmD.mAlAlClF.mAlAlAlD.mC
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have h := h |>.flip |>.flip |>.drop |>.drop |>.take 1 |>.take 4 |>.four |>.flip |>.drop
  have o := tag (o.seq (h |>.drop |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({5})+({3}))+(({2})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDFF_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- D!lFlCmA.mAlClClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 4 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 1
  have h := h |>.take 1 |>.take 4 |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two
  have o := tag (o.seq (h |>.clear.seq (laps true a) |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({5})+({2})+({2})+({2})+({5})+({2})+Multiset.replicate (2*a) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCFF_F0 :
    Game 5 (0) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lClCmF.mAlAlClC.
  have o := Opening.first (x:=5) (t:=3) [3] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 4 |>.four |>.flip |>.drop |>.drop
  refine stamp (o.seq (h |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCFF_F1 :
    Game 5 (1) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lClCmF.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.flip |>.take 4 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCFF_F2 :
    Game 5 (2) (3) ((unit 5+unit 5)+Multiset.replicate (0) 3) := by
  -- F!lClCmF.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 4 |>.four |>.flip |>.drop |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDFF_F0 (b : ℕ) :
    Game 5 (0) (4 + b) ((unit 5+unit 5)+Multiset.replicate (2+2*b) 3) := by
  -- D!lFmAlC.lAlClClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 4)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 4
  have h := h |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b)
  refine stamp (o.seq (h |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({5}))+(({2})+({2})+({2})+({5})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_F1 (a b : ℕ) :
    Game 5 (1+a) (4 + a + b) ((unit 5+unit 5)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- F!lClCmD.mAlAlClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 1 |>.take 4)) (by omega) (by omega)
  have h := reset o |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b)
  refine stamp (o.seq (h |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({5}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDFF_F2 (a : ℕ) :
    Game 5 (2+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- F!lClCmD.mAlAlClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.drop |>.take 1 |>.take 4 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({5}))+(({2})+({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDFF_F3 (a : ℕ) :
    Game 5 (3+a) (4 + a) ((unit 5+unit 5)+Multiset.replicate (2+2*a) 3) := by
  -- F!lClCmD.mAlAlClF.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [3] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a)
  have h := h |>.flip |>.flip |>.drop |>.drop |>.take 1 |>.take 4 |>.four |>.flip |>.drop
  have o := tag (o.seq (h |>.drop |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({5})+(({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({5})+({2}))+(({3})) : Bag) =
    ({5}+{2}+{2})+({5}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEG_C0 :
    Game 2 (0) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lCmClG.mAlAlAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.take 5 |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1
  refine stamp (o.seq (h |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_C1 :
    Game 2 (1) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lCmClG.lCmAlAlA.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.flip |>.take 1 |>.take 5 |>.four |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.flip |>.drop |>.drop |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_C2 :
    Game 2 (2) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lCmClG.lCmAlAlA.lC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.flip |>.take 1 |>.take 5 |>.four |>.take 1 |>.flip |>.drop
  have o := tag (o.seq (h |>.drop |>.drop |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDEG_C0 (b : ℕ) :
    Game 2 (0) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.clear.seq (laps true b) |>.drop |>.take 2 |>.flip |>.drop |>.take 5
  refine stamp (o.seq (h |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4})+({2}))+(Multiset.replicate (2*b) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_C1 (a b : ℕ) :
    Game 2 (1+a) (4 + a + b) ((unit 4+unit 6)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 5 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.flip |>.take 2 |>.four |>.flip
  refine stamp (o.seq (h |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({6})+({2}))+(({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_C2 (a : ℕ) :
    Game 2 (2+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({6})+({2}))+(({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEG_C3 (a : ℕ) :
    Game 2 (3+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlCmClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.flip |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEG_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDlGmA.lAlClCmE.mAlAlClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 5 |>.flip |>.drop |>.two |>.drop |>.take 1 |>.take 1
  have h := h |>.flip |>.take 3 |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four
  refine stamp (o.seq (h |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({6})+({2})+({2})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_D1 (b : ℕ) :
    Game 3 (1) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDmAlG.lClCmAlE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.take 1 |>.flip |>.drop |>.take 3 |>.four |>.flip
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({6}))+(({2})+({2})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_D2 (a b : ℕ) :
    Game 3 (2+a) (4 + a + b) ((unit 4+unit 6)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lElCmA.mAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 5 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.flip |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({6})+({2})+({2})+({2})+({3}))+(Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lElCmA.mAlGmAlC.lAlClClD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 5 |>.flip |>.drop |>.take 1 |>.two |>.drop
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.take 2 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({6})+({2})+({2})+({2})+({3})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEG_E0 :
    Game 4 (0) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lClClG.mAlAlAlC.lAlC
  have o := Opening.first (x:=4) (t:=3) [2] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 1 |>.take 1 |>.take 5 |>.four |>.flip |>.drop |>.drop |>.drop
  refine stamp (o.seq (h |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_E1 :
    Game 4 (1) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lClClG.lCmAlAlA.mAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 5 |>.four |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.flip |>.drop |>.drop |>.drop |>.two |>.flip |>.drop
  refine stamp (o.seq (h |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_E2 :
    Game 4 (2) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- G!lClClC.lAlAlAlE.mAlC
  have o := Opening.first (x:=0) (t:=3) [4] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.drop |>.take 3
  have o := tag (o.seq (h |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDEG_E0 (b : ℕ) :
    Game 4 (0) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 3)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2
  have h := h |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({4}))+(({2})+Multiset.replicate (2*b) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_E1 (b : ℕ) :
    Game 4 (1) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDmAlG.mAlClCmE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.flip |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.four |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({6})+({2})+({2})+({4}))+(({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_E2 (a b : ℕ) :
    Game 4 (2+a) (4 + a + b) ((unit 4+unit 6)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- G!lClClC.lAlAlAlD.mAlEmAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [4] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.drop |>.take 2
  have o := tag (o.seq (h |>.two |>.flip |>.clear.seq (laps true a) |>.flip |>.flip |>.drop |>.take 3)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({6})+(({2})+({2})+({2})+({3})+Multiset.replicate (2*a) 3+({4}))+(({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_E3 (a : ℕ) :
    Game 4 (3+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lGmAlC.lAlClCmD.mAlAlClE.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 5 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1
  have h := h |>.flip |>.take 2 |>.four |>.flip |>.clear.seq (laps false a) |>.flip |>.flip
  have o := tag (o.seq (h |>.drop |>.drop |>.take 1 |>.take 3 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({6})+({2})+({2})+({2})+({3})+Multiset.replicate (2*a) 3+({2})+({4})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCEG_G0 :
    Game 6 (0) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lClClG.mAlAlAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 5)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_G1 :
    Game 6 (1) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lClClG.mAlAlAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 5 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCEG_G2 :
    Game 6 (2) (3) ((unit 4+unit 6)+Multiset.replicate (0) 3) := by
  -- E!lClClG.mAlAlAlC.lAlC
  have o := Opening.first (x:=0) (t:=3) [2] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 5 |>.four |>.flip |>.drop |>.drop |>.drop
  have o := tag (o.seq (h |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDEG_G0 (b : ℕ) :
    Game 6 (0) (4 + b) ((unit 4+unit 6)+Multiset.replicate (2+2*b) 3) := by
  -- D!lDmAlG.mAlClCmE.mAlAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 5)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.flip |>.take 3 |>.four
  refine stamp (o.seq (h |>.flip |>.drop |>.drop |>.take 1 |>.take 1 |>.four |>.clear.seq (laps false b))) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({6}))+(({2})+({2})+({4})+({2})+({2})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_G1 (a b : ℕ) :
    Game 6 (1+a) (4 + a + b) ((unit 4+unit 6)+Multiset.replicate (2+2*a+2*b) 3) := by
  -- D!lEmAlC.lAlGmAlC.lAlClCmD.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 5)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.flip
  refine stamp (o.seq (h |>.take 2 |>.four |>.flip |>.clear.seq (laps false b) |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({6}))+(({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDEG_G2 (a : ℕ) :
    Game 6 (2+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({6}))+(({2})+({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDEG_G3 (a : ℕ) :
    Game 6 (3+a) (4 + a) ((unit 4+unit 6)+Multiset.replicate (2+2*a) 3) := by
  -- D!lEmAlC.lAlDmAlG.mAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 3 |>.flip |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have h := h |>.drop |>.take 2 |>.flip |>.drop |>.take 5 |>.two |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({4})+({2})+Multiset.replicate (2*a) 3+({3})+({6})+({2})+({2})+({2})) : Bag) =
    ({4}+{2})+({6}+{2}+{2}+{2})+(({3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDH_C0 :
    Game 2 (0) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_C1 :
    Game 2 (1) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.mClClCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_C2 :
    Game 2 (2) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.mCmAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.flip |>.take 1 |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_C0 :
    Game 2 (0) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lHmAlC.lAlClClC.lAlAlAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop
  refine stamp (o.seq (h |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_C1 :
    Game 2 (1) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_C2 :
    Game 2 (2) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.mClClCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_C3 :
    Game 2 (3) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.mCmAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6
  have h := h |>.flip |>.drop |>.take 1 |>.two |>.flip |>.take 1 |>.flip |>.drop |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDDDH_C0 (b : ℕ) :
    Game 2 (0) (5 + b) ((unit 7)+Multiset.replicate (5+2*b) 3) := by
  -- D!lHmAlC.lAlClClC.lAlAlAlD.mAlDmAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop
  have h := h |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip |>.flip
  refine stamp (o.seq (h |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({7})+({2}))+(({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3+({3})+({3})+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDDDH_C1 (a b : ℕ) :
    Game 2 (1+a) (5 + a + b) ((unit 7)+Multiset.replicate (5+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlHmAlC.lAlClClC.lAlAlAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 6 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  have h := reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop
  have h := h |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip |>.flip
  refine stamp (o.seq (h |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({7})+({2}))+(({2})+({2})+({2})+({3})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDDDH_C2 (a : ℕ) :
    Game 2 (2+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 6 |>.flip |>.drop |>.take 1)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7})+({2}))+(({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDDDH_C3 (a : ℕ) :
    Game 2 (3+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.mClClCmA.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 6 |>.flip |>.drop |>.take 1 |>.two)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7})+({2}))+(({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDDDH_C4 (a : ℕ) :
    Game 2 (4+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.mCmAlClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have h := h |>.drop |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.flip |>.take 1 |>.flip
  have o := tag (o.seq (h |>.drop |>.take 1 |>.take 1 |>.four)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7})+({2})+({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDH_D0 :
    Game 3 (0) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHlCmA.mAlClClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 6 |>.take 1 |>.flip |>.drop |>.two |>.flip |>.drop |>.take 1
  refine stamp (o.seq (h |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_D1 :
    Game 3 (1) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- H!lClClC.lAlAlAlD.mC
  have o := Opening.first (x:=0) (t:=3) [5] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.two |>.flip |>.take 1)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_D2 :
    Game 3 (2) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- H!lClClC.lAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [5] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.drop |>.take 1
  have o := tag (o.seq (h |>.two |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_D0 (b : ℕ) :
    Game 3 (0) (4 + b) ((unit 7)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDlDmA.lAlHmAlC.lAlClClC.
  have o := Opening.first (x:=3) (t:=3) [1] (by simp) rfl (.inr (by simp [fresh]))
  have h := reset o |>.take 2 |>.take 2 |>.flip |>.drop |>.two |>.clear.seq (laps true b)
  have h := h |>.drop |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*b) 3+({7})+({2})+({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDH_D1 (b : ℕ) :
    Game 3 (1) (4 + b) ((unit 7)+Multiset.replicate (3+2*b) 3) := by
  -- D!lDmAlH.lClClCmA.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 6 |>.two |>.flip)) (by omega) (by omega)
  have h := reset o |>.flip |>.take 1 |>.take 1 |>.take 1 |>.flip |>.drop |>.four |>.flip
  have h := h |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop
  refine stamp (o.seq (h |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({7}))+(({2})+({2})+({2})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDH_D2 (a b : ℕ) :
    Game 3 (2+a) (4 + a + b) ((unit 7)+Multiset.replicate (3+2*a+2*b) 3) := by
  -- H!lClClC.lAlAlAlC.lAlDmAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [5] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop |>.drop |>.drop |>.take 1
  have o := tag (o.seq (h |>.two |>.clear.seq (laps true a) |>.drop |>.take 2)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true b) |>.flip
  refine stamp (o.seq (h |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({7})+(({2})+({2})+({2})+({2})+Multiset.replicate (2*a) 3+({3}))+(({3})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDH_D3 (a : ℕ) :
    Game 3 (3+a) (4 + a) ((unit 7)+Multiset.replicate (3+2*a) 3) := by
  -- D!lDmAlH.lClClCmA.mAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 6 |>.two |>.take 1 |>.take 1 |>.take 1
  have h := h |>.flip |>.drop |>.four |>.flip |>.drop |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.drop |>.take 2)) (by omega) (by omega)
  refine stamp (o.seq (reset o)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({7})+({2})+({2})+({2})+({2})+Multiset.replicate (2*a) 3+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDH_H0 :
    Game 7 (0) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_H1 :
    Game 7 (1) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDH_H2 :
    Game 7 (2) (3) ((unit 7)+Multiset.replicate (1) 3) := by
  -- D!lHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_H0 :
    Game 7 (0) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlH.mAlClClC.lAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 6)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.two |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_H1 :
    Game 7 (1) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_H2 :
    Game 7 (2) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6
  have o := tag (o.seq (h |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDH_H3 :
    Game 7 (3) (4) ((unit 7)+Multiset.replicate (3) 3) := by
  -- D!lDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 6
  have h := h |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four
  have o := tag (o.seq (h |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  decide
theorem BCCCCDDDDDH_H0 (b : ℕ) :
    Game 7 (0) (5 + b) ((unit 7)+Multiset.replicate (5+2*b) 3) := by
  -- D!lDmAlH.mAlClClC.lAlAlAlC.lAlDmAlD.mAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have o := tag (o.seq (reset o |>.take 2 |>.flip |>.drop |>.take 6)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop
  have h := h |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2
  refine stamp (o.seq (h |>.flip |>.drop |>.take 2 |>.two |>.flip |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  change (({3})+(({3})+({7}))+(({2})+({2})+({2})+({2})+Multiset.replicate (2*b) 3+({3})+({3})+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDDDH_H1 (a b : ℕ) :
    Game 7 (1+a) (5 + a + b) ((unit 7)+Multiset.replicate (5+2*a+2*b) 3) := by
  -- D!lDmAlD.mAlDmAlH.mAlClClC.lAlAlAlC.lAlD
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have o := tag (o.seq (h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 6)) (by omega) (by omega)
  have h := reset o |>.two |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four |>.drop
  refine stamp (o.seq (h |>.drop |>.drop |>.take 1 |>.two |>.clear.seq (laps true b) |>.drop |>.take 2)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*b) 3]
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({7}))+(({2})+({2})+({2})+({2})+Multiset.replicate (2*b) 3+({3})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3+Multiset.replicate (2*b) 3)
  ac_rfl
theorem BCCCCDDDDDH_H2 (a : ℕ) :
    Game 7 (2+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 6)) (by omega) (by omega)
  have h := reset o |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1 |>.take 1
  refine stamp (o.seq (h |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7}))+(({2})+({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDDDH_H3 (a : ℕ) :
    Game 7 (3+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have o := tag (o.seq (h |>.drop |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip |>.drop |>.take 1 |>.take 1 |>.take 1 |>.four)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7})+({2}))+(({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem BCCCCDDDDDH_H4 (a : ℕ) :
    Game 7 (4+a) (5 + a) ((unit 7)+Multiset.replicate (5+2*a) 3) := by
  -- D!lDmAlD.mAlDmAlD.mAlHmAlC.lAlClClC.
  have o := Opening.first (x:=0) (t:=3) [1] (by simp) rfl (.inl rfl)
  have h := reset o |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip |>.clear.seq (laps true a)
  have h := h |>.flip |>.flip |>.drop |>.take 2 |>.flip |>.drop |>.take 2 |>.two |>.flip
  have h := h |>.drop |>.take 6 |>.flip |>.drop |>.take 1 |>.two |>.drop |>.take 1 |>.take 1
  have o := tag (o.seq (h |>.take 1 |>.four |>.flip)) (by omega) (by omega)
  refine stamp (o.seq (reset o |>.flip)) (by omega) (by omega) ?_ rfl rfl
  rw [Multiset.replicate_add _ (2*a) 3]
  rw [add_zero]
  change (({3})+(({3})+({3})+Multiset.replicate (2*a) 3+({3})+({3})+({7})+({2})+({2})+({2})+({2})) : Bag) =
    ({7}+{2}+{2}+{2}+{2})+(({3}+{3}+{3}+{3}+{3})+Multiset.replicate (2*a) 3)
  ac_rfl
theorem allE_C : Any 2 (unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4).card=2 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=0 ∨ d=2 := by omega
    rcases q with rfl|rfl
    · have f : m=1 := by omega
      subst m
      interval_cases j
      · exact BCE_C0
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCDDE_C0
      · exact BCDDE_C1
  refine widen (U:=(unit 4)) (d:=d) 3 4 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCDDDDE_C0 b
  · exact BCDDDDE_C1 a b
  · rw [f (by decide)]
    exact BCDDDDE_C2 a
theorem allE_D : Any 3 (unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4).card=2 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=2 := by omega
    subst d
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCDDE_D0
      · exact BCDDE_D1
  refine widen (U:=(unit 4)) (d:=d) 3 4 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCDDDDE_D0 b
  · exact BCDDDDE_D1 a b
  · rw [f (by decide)]
    exact BCDDDDE_D2 a
theorem allE_E : Any 4 (unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4).card=2 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=0 ∨ d=2 := by omega
    rcases q with rfl|rfl
    · have f : m=1 := by omega
      subst m
      interval_cases j
      · exact BCE_E0
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCDDE_E0
      · exact BCDDE_E1
  refine widen (U:=(unit 4)) (d:=d) 3 4 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCDDDDE_E0 b
  · exact BCDDDDE_E1 a b
  · rw [f (by decide)]
    exact BCDDDDE_E2 a
theorem allEE_C : Any 2 (unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4).card=4 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCEE_C0
      · exact BCCEE_C1
  refine widen (U:=(unit 4+unit 4)) (d:=d) 3 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDEE_C0 b
  · exact BCCDDEE_C1 a b
  · rw [f (by decide)]
    exact BCCDDEE_C2 a
theorem allEE_D : Any 3 (unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4).card=4 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4)) (d:=d) 3 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDEE_D0 b
  · exact BCCDDEE_D1 a b
  · rw [f (by decide)]
    exact BCCDDEE_D2 a
theorem allEE_E : Any 4 (unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4).card=4 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCEE_E0
      · exact BCCEE_E1
  refine widen (U:=(unit 4+unit 4)) (d:=d) 3 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDEE_E0 b
  · exact BCCDDEE_E1 a b
  · rw [f (by decide)]
    exact BCCDDEE_E2 a
theorem allF_C : Any 2 (unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5).card=3 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<5
  · have q : d=1 ∨ d=3 := by omega
    rcases q with rfl|rfl
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCDF_C0
      · exact BCCDF_C1
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCDDDF_C0
      · exact BCCDDDF_C1
      · exact BCCDDDF_C2
  refine widen (U:=(unit 5)) (d:=d) 4 5 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDDDDF_C0 b
  · exact BCCDDDDDF_C1 a b
  · rw [f (by decide)]
    exact BCCDDDDDF_C2 a
  · rw [f (by decide)]
    exact BCCDDDDDF_C3 a
theorem allF_D : Any 3 (unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5).card=3 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<3
  · have q : d=1 := by omega
    subst d
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCDF_D0
      · exact BCCDF_D1
  refine widen (U:=(unit 5)) (d:=d) 3 3 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDDF_D0 b
  · exact BCCDDDF_D1 a b
  · rw [f (by decide)]
    exact BCCDDDF_D2 a
theorem allF_F : Any 5 (unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5).card=3 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<5
  · have q : d=1 ∨ d=3 := by omega
    rcases q with rfl|rfl
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCDF_F0
      · exact BCCDF_F1
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCDDDF_F0
      · exact BCCDDDF_F1
      · exact BCCDDDF_F2
  refine widen (U:=(unit 5)) (d:=d) 4 5 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCDDDDDF_F0 b
  · exact BCCDDDDDF_F1 a b
  · rw [f (by decide)]
    exact BCCDDDDDF_F2 a
  · rw [f (by decide)]
    exact BCCDDDDDF_F3 a
theorem allEEE_C : Any 2 (unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCEEE_C0
      · exact BCCCEEE_C1
      · exact BCCCEEE_C2
  refine widen (U:=(unit 4+unit 4+unit 4)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDEEE_C0 b
  · exact BCCCDDEEE_C1 a b
  · rw [f (by decide)]
    exact BCCCDDEEE_C2 a
  · rw [f (by decide)]
    exact BCCCDDEEE_C3 a
theorem allEEE_D : Any 3 (unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4).card=6 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 4)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDEEE_D0 b
  · exact BCCCDDEEE_D1 a b
  · rw [f (by decide)]
    exact BCCCDDEEE_D2 a
  · rw [f (by decide)]
    exact BCCCDDEEE_D3 a
theorem allEEE_E : Any 4 (unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCEEE_E0
      · exact BCCCEEE_E1
      · exact BCCCEEE_E2
  refine widen (U:=(unit 4+unit 4+unit 4)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDEEE_E0 b
  · exact BCCCDDEEE_E1 a b
  · rw [f (by decide)]
    exact BCCCDDEEE_E2 a
  · rw [f (by decide)]
    exact BCCCDDEEE_E3 a
theorem allEF_C : Any 2 (unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 5).card=5 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 5)) (d:=d) 3 1 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDEF_C0 b
  · exact BCCCDEF_C1 a b
  · rw [f (by decide)]
    exact BCCCDEF_C2 a
theorem allEF_D : Any 3 (unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 5).card=5 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<3
  · have q : d=1 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCDEF_D0
      · exact BCCCDEF_D1
      · exact BCCCDEF_D2
  refine widen (U:=(unit 4+unit 5)) (d:=d) 4 3 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDDEF_D0 b
  · exact BCCCDDDEF_D1 a b
  · rw [f (by decide)]
    exact BCCCDDDEF_D2 a
  · rw [f (by decide)]
    exact BCCCDDDEF_D3 a
theorem allEF_E : Any 4 (unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 5).card=5 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 5)) (d:=d) 3 1 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDEF_E0 b
  · exact BCCCDEF_E1 a b
  · rw [f (by decide)]
    exact BCCCDEF_E2 a
theorem allEF_F : Any 5 (unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 5).card=5 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<3
  · have q : d=1 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCDEF_F0
      · exact BCCCDEF_F1
      · exact BCCCDEF_F2
  refine widen (U:=(unit 4+unit 5)) (d:=d) 4 3 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDDEF_F0 b
  · exact BCCCDDDEF_F1 a b
  · rw [f (by decide)]
    exact BCCCDDDEF_F2 a
  · rw [f (by decide)]
    exact BCCCDDDEF_F3 a
theorem allG_C : Any 2 (unit 6) := by
  intro d j m hd eq lt
  have e : (unit 6).card=4 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=0 ∨ d=2 := by omega
    rcases q with rfl|rfl
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCCG_C0
      · exact BCCCG_C1
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCDDG_C0
      · exact BCCCDDG_C1
      · exact BCCCDDG_C2
  refine widen (U:=(unit 6)) (d:=d) 4 4 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDDDG_C0 b
  · exact BCCCDDDDG_C1 a b
  · rw [f (by decide)]
    exact BCCCDDDDG_C2 a
  · rw [f (by decide)]
    exact BCCCDDDDG_C3 a
theorem allG_D : Any 3 (unit 6) := by
  intro d j m hd eq lt
  have e : (unit 6).card=4 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=2 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCDDG_D0
      · exact BCCCDDG_D1
      · exact BCCCDDG_D2
  refine widen (U:=(unit 6)) (d:=d) 4 4 2 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDDDG_D0 b
  · rw [g (by decide)]
    exact BCCCDDDDG_D1 b
  · exact BCCCDDDDG_D2 a b
  · rw [f (by decide)]
    exact BCCCDDDDG_D3 a
theorem allG_G : Any 6 (unit 6) := by
  intro d j m hd eq lt
  have e : (unit 6).card=4 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<4
  · have q : d=0 ∨ d=2 := by omega
    rcases q with rfl|rfl
    · have f : m=2 := by omega
      subst m
      interval_cases j
      · exact BCCCG_G0
      · exact BCCCG_G1
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCDDG_G0
      · exact BCCCDDG_G1
      · exact BCCCDDG_G2
  refine widen (U:=(unit 6)) (d:=d) 4 4 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCDDDDG_G0 b
  · exact BCCCDDDDG_G1 a b
  · rw [f (by decide)]
    exact BCCCDDDDG_G2 a
  · rw [f (by decide)]
    exact BCCCDDDDG_G3 a
theorem allEEEE_C : Any 2 (unit 4+unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4+unit 4).card=8 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 4+unit 4)) (d:=d) 4 0 2 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCEEEE_C0 b
  · rw [g (by decide)]
    exact BCCCCEEEE_C1 b
  · exact BCCCCEEEE_C2 a b
  · rw [f (by decide)]
    exact BCCCCEEEE_C3 a
theorem allEEEE_D : Any 3 (unit 4+unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4+unit 4).card=8 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 4+unit 4)) (d:=d) 5 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDEEEE_D0 b
  · exact BCCCCDDEEEE_D1 a b
  · rw [f (by decide)]
    exact BCCCCDDEEEE_D2 a
  · rw [f (by decide)]
    exact BCCCCDDEEEE_D3 a
  · rw [f (by decide)]
    exact BCCCCDDEEEE_D4 a
theorem allEEEE_E : Any 4 (unit 4+unit 4+unit 4+unit 4) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 4+unit 4).card=8 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 4+unit 4)) (d:=d) 4 0 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCEEEE_E0 b
  · exact BCCCCEEEE_E1 a b
  · rw [f (by decide)]
    exact BCCCCEEEE_E2 a
  · rw [f (by decide)]
    exact BCCCCEEEE_E3 a
theorem allEEF_C : Any 2 (unit 4+unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 5).card=7 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 5)) (d:=d) 4 1 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDEEF_C0 b
  · exact BCCCCDEEF_C1 a b
  · rw [f (by decide)]
    exact BCCCCDEEF_C2 a
  · rw [f (by decide)]
    exact BCCCCDEEF_C3 a
theorem allEEF_D : Any 3 (unit 4+unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 5).card=7 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<3
  · have q : d=1 := by omega
    subst d
    · have f : m=4 := by omega
      subst m
      interval_cases j
      · exact BCCCCDEEF_D0
      · exact BCCCCDEEF_D1
      · exact BCCCCDEEF_D2
      · exact BCCCCDEEF_D3
  refine widen (U:=(unit 4+unit 4+unit 5)) (d:=d) 5 3 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDDEEF_D0 b
  · exact BCCCCDDDEEF_D1 a b
  · rw [f (by decide)]
    exact BCCCCDDDEEF_D2 a
  · rw [f (by decide)]
    exact BCCCCDDDEEF_D3 a
  · rw [f (by decide)]
    exact BCCCCDDDEEF_D4 a
theorem allEEF_E : Any 4 (unit 4+unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 5).card=7 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 5)) (d:=d) 4 1 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDEEF_E0 b
  · exact BCCCCDEEF_E1 a b
  · rw [f (by decide)]
    exact BCCCCDEEF_E2 a
  · rw [f (by decide)]
    exact BCCCCDEEF_E3 a
theorem allEEF_F : Any 5 (unit 4+unit 4+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 4+unit 5).card=7 := by decide
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 4+unit 5)) (d:=d) 4 1 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDEEF_F0 b
  · exact BCCCCDEEF_F1 a b
  · rw [f (by decide)]
    exact BCCCCDEEF_F2 a
  · rw [f (by decide)]
    exact BCCCCDEEF_F3 a
theorem allFF_C : Any 2 (unit 5+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5+unit 5).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCFF_C0
      · exact BCCCCFF_C1
      · exact BCCCCFF_C2
  refine widen (U:=(unit 5+unit 5)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDFF_C0 b
  · exact BCCCCDDFF_C1 a b
  · rw [f (by decide)]
    exact BCCCCDDFF_C2 a
  · rw [f (by decide)]
    exact BCCCCDDFF_C3 a
theorem allFF_D : Any 3 (unit 5+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5+unit 5).card=6 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 5+unit 5)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDFF_D0 b
  · exact BCCCCDDFF_D1 a b
  · rw [f (by decide)]
    exact BCCCCDDFF_D2 a
  · rw [f (by decide)]
    exact BCCCCDDFF_D3 a
theorem allFF_F : Any 5 (unit 5+unit 5) := by
  intro d j m hd eq lt
  have e : (unit 5+unit 5).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCFF_F0
      · exact BCCCCFF_F1
      · exact BCCCCFF_F2
  refine widen (U:=(unit 5+unit 5)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDFF_F0 b
  · exact BCCCCDDFF_F1 a b
  · rw [f (by decide)]
    exact BCCCCDDFF_F2 a
  · rw [f (by decide)]
    exact BCCCCDDFF_F3 a
theorem allEG_C : Any 2 (unit 4+unit 6) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 6).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCEG_C0
      · exact BCCCCEG_C1
      · exact BCCCCEG_C2
  refine widen (U:=(unit 4+unit 6)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDEG_C0 b
  · exact BCCCCDDEG_C1 a b
  · rw [f (by decide)]
    exact BCCCCDDEG_C2 a
  · rw [f (by decide)]
    exact BCCCCDDEG_C3 a
theorem allEG_D : Any 3 (unit 4+unit 6) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 6).card=6 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  refine widen (U:=(unit 4+unit 6)) (d:=d) 4 2 2 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDEG_D0 b
  · rw [g (by decide)]
    exact BCCCCDDEG_D1 b
  · exact BCCCCDDEG_D2 a b
  · rw [f (by decide)]
    exact BCCCCDDEG_D3 a
theorem allEG_E : Any 4 (unit 4+unit 6) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 6).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCEG_E0
      · exact BCCCCEG_E1
      · exact BCCCCEG_E2
  refine widen (U:=(unit 4+unit 6)) (d:=d) 4 2 2 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDEG_E0 b
  · rw [g (by decide)]
    exact BCCCCDDEG_E1 b
  · exact BCCCCDDEG_E2 a b
  · rw [f (by decide)]
    exact BCCCCDDEG_E3 a
theorem allEG_G : Any 6 (unit 4+unit 6) := by
  intro d j m hd eq lt
  have e : (unit 4+unit 6).card=6 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<2
  · have q : d=0 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCEG_G0
      · exact BCCCCEG_G1
      · exact BCCCCEG_G2
  refine widen (U:=(unit 4+unit 6)) (d:=d) 4 2 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDEG_G0 b
  · exact BCCCCDDEG_G1 a b
  · rw [f (by decide)]
    exact BCCCCDDEG_G2 a
  · rw [f (by decide)]
    exact BCCCCDDEG_G3 a
theorem allH_C : Any 2 (unit 7) := by
  intro d j m hd eq lt
  have e : (unit 7).card=5 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<5
  · have q : d=1 ∨ d=3 := by omega
    rcases q with rfl|rfl
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCDH_C0
      · exact BCCCCDH_C1
      · exact BCCCCDH_C2
    · have f : m=4 := by omega
      subst m
      interval_cases j
      · exact BCCCCDDDH_C0
      · exact BCCCCDDDH_C1
      · exact BCCCCDDDH_C2
      · exact BCCCCDDDH_C3
  refine widen (U:=(unit 7)) (d:=d) 5 5 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDDDDH_C0 b
  · exact BCCCCDDDDDH_C1 a b
  · rw [f (by decide)]
    exact BCCCCDDDDDH_C2 a
  · rw [f (by decide)]
    exact BCCCCDDDDDH_C3 a
  · rw [f (by decide)]
    exact BCCCCDDDDDH_C4 a
theorem allH_D : Any 3 (unit 7) := by
  intro d j m hd eq lt
  have e : (unit 7).card=5 := by decide
  have t := hd rfl
  have gm := eq
  rw [e] at gm
  by_cases h : d<3
  · have q : d=1 := by omega
    subst d
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCDH_D0
      · exact BCCCCDH_D1
      · exact BCCCCDH_D2
  refine widen (U:=(unit 7)) (d:=d) 4 3 2 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDDH_D0 b
  · rw [g (by decide)]
    exact BCCCCDDDH_D1 b
  · exact BCCCCDDDH_D2 a b
  · rw [f (by decide)]
    exact BCCCCDDDH_D3 a
theorem allH_H : Any 7 (unit 7) := by
  intro d j m hd eq lt
  have e : (unit 7).card=5 := by decide
  have gm := eq
  rw [e] at gm
  by_cases h : d<5
  · have q : d=1 ∨ d=3 := by omega
    rcases q with rfl|rfl
    · have f : m=3 := by omega
      subst m
      interval_cases j
      · exact BCCCCDH_H0
      · exact BCCCCDH_H1
      · exact BCCCCDH_H2
    · have f : m=4 := by omega
      subst m
      interval_cases j
      · exact BCCCCDDDH_H0
      · exact BCCCCDDDH_H1
      · exact BCCCCDDDH_H2
      · exact BCCCCDDDH_H3
  refine widen (U:=(unit 7)) (d:=d) 5 5 1 (by omega) (by decide) (by decide) eq lt ?_
  intro i a b li g f
  interval_cases i
  · rw [g (by decide)]
    exact BCCCCDDDDDH_H0 b
  · exact BCCCCDDDDDH_H1 a b
  · rw [f (by decide)]
    exact BCCCCDDDDDH_H2 a
  · rw [f (by decide)]
    exact BCCCCDDDDDH_H3 a
  · rw [f (by decide)]
    exact BCCCCDDDDDH_H4 a
end Slot
theorem excess_cons (x : ℕ) (A : Bag) : excess (x ::ₘ A)=x-3+excess A := by
  rw [excess,Multiset.map_cons,Multiset.sum_cons]; rfl

theorem separateD (A : Bag) (h : Highs A) :
    ∃ R d, (∀ x ∈ R, 4≤x) ∧ A=R+Multiset.replicate d 3 ∧ excess A=excess R ∧
      pieces A=pieces R+Multiset.replicate d 3 := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons x A ih =>
    obtain ⟨R,d,hR,e,g,p⟩ := ih h.tail
    have f := h _ (Multiset.mem_cons_self _ _)
    by_cases z : x=3
    · subst x
      exact ⟨R,d+1,hR,by rw [e,Multiset.replicate_succ,Multiset.add_cons],
        by simp [excess_cons,g],by rw [pieces_cons,p,Multiset.replicate_succ,Multiset.add_cons,
          show unit 3={3} from rfl,Multiset.singleton_add]⟩
    refine ⟨x ::ₘ R,d,?_,by rw [e,Multiset.cons_add],by rw [excess_cons,g,excess_cons],
      by rw [pieces_cons,p,pieces_cons,add_assoc]⟩
    intro j m
    rcases Multiset.mem_cons.mp m with rfl|m
    · omega
    exact hR _ m

theorem justThree {A : Bag} (h : Highs A) (g : excess A=0) :
    pieces A=Multiset.replicate (pieces A).card 3 := by
  obtain ⟨R,d,b,_,e,p⟩ := separateD _ h
  cases R using Multiset.induction_on with
  | empty => rw [p]; simp [pieces]
  | cons x R _ =>
    have := b _ (Multiset.mem_cons_self _ _)
    rw [excess_cons] at e
    omega

namespace Slot
def All (U X : Bag) := ∀ x, (x=2 ∨ x=3 ∨ x∈X) → Any x U

theorem levels {R : Bag} (b : ∀ x ∈ R, 4≤x) (p : excess R≤4) :
    R=0 ∨ R={4} ∨ R={5} ∨ R={6} ∨ R={7} ∨ R=4 ::ₘ {4} ∨ R=4 ::ₘ {5} ∨
      R=4 ::ₘ {6} ∨ R=5 ::ₘ {5} ∨ R=4 ::ₘ 4 ::ₘ {4} ∨ R=4 ::ₘ 4 ::ₘ {5} ∨
      R=4 ::ₘ 4 ::ₘ 4 ::ₘ {4} := by
  by_cases a : R=0
  · exact .inl a
  obtain ⟨x,U,rfl,hx⟩ := minLab id a
  have lx := b _ (Multiset.mem_cons_self _ _)
  rw [excess_cons] at p
  by_cases e : U=0
  · subst U; simp; omega
  obtain ⟨y,V,rfl,hy⟩ := minLab id e
  have ly : x≤y := hx _ (Multiset.mem_cons_self _ _)
  rw [excess_cons] at p
  by_cases e : V=0
  · subst V
    have t : (x=4 ∧ y=4) ∨ (x=4 ∧ y=5) ∨ (x=4 ∧ y=6) ∨ (x=5 ∧ y=5) := by omega
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨z,W,rfl,hz⟩ := minLab id e
  have lz : y≤z := hy _ (Multiset.mem_cons_self _ _)
  rw [excess_cons] at p
  by_cases e : W=0
  · subst W
    have t : x=4 ∧ y=4 ∧ (z=4 ∨ z=5) := by omega
    rcases t with ⟨rfl,rfl,rfl|rfl⟩ <;> decide
  obtain ⟨w,G,rfl,hw⟩ := minLab id e
  have lw : z≤w := hz _ (Multiset.mem_cons_self _ _)
  rw [excess_cons] at p
  have t : x=4 ∧ y=4 ∧ z=4 ∧ w=4 := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := t
  cases G using Multiset.induction_on with
  | empty => decide
  | cons i G _ =>
    have hi : 4≤ i := hw _ (Multiset.mem_cons_self _ _)
    rw [excess_cons] at p
    omega
theorem testE : All (pieces ({4})) ({4}) := by
  intro x h
  rw [show pieces ({4})=(unit 4) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allE_C
  · exact allE_D
  · exact allE_E
theorem testF : All (pieces ({5})) ({5}) := by
  intro x h
  rw [show pieces ({5})=(unit 5) by decide]
  have t : x=2 ∨ x=3 ∨ x=5 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allF_C
  · exact allF_D
  · exact allF_F
theorem testG : All (pieces ({6})) ({6}) := by
  intro x h
  rw [show pieces ({6})=(unit 6) by decide]
  have t : x=2 ∨ x=3 ∨ x=6 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allG_C
  · exact allG_D
  · exact allG_G
theorem testH : All (pieces ({7})) ({7}) := by
  intro x h
  rw [show pieces ({7})=(unit 7) by decide]
  have t : x=2 ∨ x=3 ∨ x=7 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allH_C
  · exact allH_D
  · exact allH_H
theorem testEE : All (pieces (4 ::ₘ {4})) (4 ::ₘ {4}) := by
  intro x h
  rw [show pieces (4 ::ₘ {4})=(unit 4+unit 4) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allEE_C
  · exact allEE_D
  · exact allEE_E
theorem testEF : All (pieces (4 ::ₘ {5})) (4 ::ₘ {5}) := by
  intro x h
  rw [show pieces (4 ::ₘ {5})=(unit 4+unit 5) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by simp at h; omega
  rcases t with rfl|rfl|rfl|rfl
  · exact allEF_C
  · exact allEF_D
  · exact allEF_E
  · exact allEF_F
theorem testEG : All (pieces (4 ::ₘ {6})) (4 ::ₘ {6}) := by
  intro x h
  rw [show pieces (4 ::ₘ {6})=(unit 4+unit 6) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 ∨ x=6 := by simp at h; omega
  rcases t with rfl|rfl|rfl|rfl
  · exact allEG_C
  · exact allEG_D
  · exact allEG_E
  · exact allEG_G
theorem testFF : All (pieces (5 ::ₘ {5})) (5 ::ₘ {5}) := by
  intro x h
  rw [show pieces (5 ::ₘ {5})=(unit 5+unit 5) by decide]
  have t : x=2 ∨ x=3 ∨ x=5 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allFF_C
  · exact allFF_D
  · exact allFF_F
theorem testEEE : All (pieces (4 ::ₘ 4 ::ₘ {4})) (4 ::ₘ 4 ::ₘ {4}) := by
  intro x h
  rw [show pieces (4 ::ₘ 4 ::ₘ {4})=(unit 4+unit 4+unit 4) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allEEE_C
  · exact allEEE_D
  · exact allEEE_E
theorem testEEF : All (pieces (4 ::ₘ 4 ::ₘ {5})) (4 ::ₘ 4 ::ₘ {5}) := by
  intro x h
  rw [show pieces (4 ::ₘ 4 ::ₘ {5})=(unit 4+unit 4+unit 5) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by simp at h; omega
  rcases t with rfl|rfl|rfl|rfl
  · exact allEEF_C
  · exact allEEF_D
  · exact allEEF_E
  · exact allEEF_F
theorem testEEEE : All (pieces (4 ::ₘ 4 ::ₘ 4 ::ₘ {4})) (4 ::ₘ 4 ::ₘ 4 ::ₘ {4}) := by
  intro x h
  rw [show pieces (4 ::ₘ 4 ::ₘ 4 ::ₘ {4})=(unit 4+unit 4+unit 4+unit 4) by decide]
  have t : x=2 ∨ x=3 ∨ x=4 := by simp at h; omega
  rcases t with rfl|rfl|rfl
  · exact allEEEE_C
  · exact allEEEE_D
  · exact allEEEE_E
theorem covered {R : Bag} (b : ∀ x ∈ R, 4≤x) (p : excess R≤4) (q : 0<excess R) :
    All (pieces R) R := by
  rcases levels b p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [excess] at q
  · exact testE
  · exact testF
  · exact testG
  · exact testH
  · exact testEE
  · exact testEF
  · exact testEG
  · exact testFF
  · exact testEEE
  · exact testEEF
  · exact testEEEE
end Slot
theorem smallSlot {x j m : ℕ} {A : Bag} (h : Highs A) (u : 0<excess A) (p : excess A≤4)
    (q : x=2 ∨ x∈A) (e : (pieces A).card=2*m) (r : j< m) : Game x j m (pieces A) := by
  obtain ⟨R,d,b,g,l,t⟩ := separateD _ h
  rw [l] at p u
  rw [g,Multiset.mem_add,Multiset.mem_replicate] at q
  rw [t,Multiset.card_add,Multiset.card_replicate] at e
  rw [t]
  refine Slot.covered b p u x (by tauto) d j m ?_ e r
  intro y
  have z : x∉R := fun v => by have := b _ v; omega
  rcases q with h|h|⟨n,_⟩
  · omega
  · contradiction
  exact Nat.pos_of_ne_zero n

theorem smallReal {x y k : ℕ} {I J A : Bag} (g : Profile (x ::ₘ I) (y ::ₘ J) A k)
    (hx : 2≤x) (hi : ∀ i∈I, 2≤ i) (hy : 6≤y) (hj : ∀ j∈J, 6≤j)
    (p : excess A≤4) (low : 2∈x ::ₘ I) : P x y I J := by
  by_cases z : excess A=0
  · have t := justThree g.high z
    rw [g.count] at t
    have e := g.eq
    rw [t] at e
    have pos : 0<k := by
      rw [e,Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_replicate] at low
      omega
    have m : x=2 ∨ x=3 := by
      have hx : x∈x ::ₘ I := Multiset.mem_cons_self _ _
      rw [e,Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_replicate] at hx
      omega
    exact solveCube m hy hj pos g.cost e
  obtain ⟨t,et⟩ := indexed (A:=Fin (y ::ₘ J).card) (y ::ₘ J) (by simp)
  obtain ⟨i,_,e,ei,_⟩ := pull et
  have ft : ∀ i, 6≤t i := by
    intro j
    have q : t j ∈ y ::ₘ J := et ▸ Multiset.mem_map_of_mem t (show j∈univ.val from mem_univ j)
    exact (Multiset.mem_cons.mp q).elim (fun e => e.symm ▸ hy) (hj _)
  obtain ⟨l,f⟩ := sorted (M:=univ.val) (k:=k) ft (by rw [e]; simp)
    (by rw [et]; simpa using g.cost)
  have m : i∈l.reverse := List.mem_reverse.mpr (Multiset.mem_coe.mp
    (f.1 ▸ (show i∈univ.val from mem_univ i)))
  obtain ⟨j,r,s⟩ := List.mem_iff_getElem.mp m
  have c : l.reverse.length=(y ::ₘ J).card := by
    rw [List.length_reverse,← Multiset.coe_card,f.1]; exact Fintype.card_fin _
  have a := smallSlot g.high (by omega) p g.vertex (by rw [c,g.count]) r
  refine a.real (ys:=l.reverse) (by omega) (fun a ha => by have := hi _ ha; omega)
    (fun i => by have := ft i; omega) et g.eq ei rfl (by rw [List.getElem?_eq_getElem r,s]) ?_
  rwa [List.reverse_reverse]
end Shuttle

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
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (m : ℕ) (L : List ((Bool → Option U) × (Bool → Option (Fin m))))
      (C : Option U → Option (Fin m) → Prop) (i : Option U) (j : Option (Fin m)),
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
  obtain ⟨U,fu,du,m,M,D,i',j',ha,hb,hA,hB,hx,hy,hd,hd',hm⟩ := (hT _ _ _ _ _ _).mp t
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,i,j,hi,hj,hu,hw',hc,hl,ho⟩ := (hP _ _ _ _).mp p
  change (M.map fun z => wt z.1 none).sum = a at ha
  change (M.map fun z => wt z.2 none).sum = b at hb
  let l : Option U → X ⊕ U := fun v => v.elim (Sum.inl i) Sum.inr
  let r : Option (Fin m) → Y ⊕ Fin m := fun v => v.elim (Sum.inl j) Sum.inr
  let L' := L.map (fun p => ((@Sum.inl X U) ∘ p.1,(@Sum.inl Y (Fin m)) ∘ p.2))
  let M' := M.map (fun p => (l ∘ p.1,r ∘ p.2))
  let C' : X ⊕ U → Y ⊕ Fin m → Prop := fun a b => ∃ v w, C v w ∧ a = Sum.inl v ∧ b = Sum.inl w
  let D' : X ⊕ U → Y ⊕ Fin m → Prop := fun a b => ∃ v w, D v w ∧ a = l v ∧ b = r w
  have hl' : W L' C' := sendWeb @wt @hw @W @hW L C hl _ _ Sum.inl_injective Sum.inl_injective
  have hm' : W M' D' := sendWeb @wt @hw @W @hW M D hm _ _ (put_inj i) (put_inj j)
  have hg := unionWeb @wt @W @hW L' M' C' D' (.inl i) (.inl j) hl' hm'
    ⟨i,j,hc,rfl,rfl⟩ ⟨none,none,hd,rfl,rfl⟩ (by
      rintro _ _ _ _ ⟨c,d,_,rfl,rfl⟩ ⟨e,f,_,rfl,rfl⟩
      exact ⟨fun h => congrArg Sum.inl (put_meet _ _ _ h),fun h => congrArg Sum.inl (put_meet _ _ _ h)⟩)
  let d := fun v => ((L' ++ M').map fun z => wt z.1 v).sum
  let f := fun v => ((L' ++ M').map fun z => wt z.2 v).sum
  have dx := sum_load @wt @hw L M i Prod.fst Prod.fst d (U := U) (by
    intro k; simp only [d,L',M',l,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  have dy := sum_load @wt @hw L M j Prod.snd Prod.snd f (U := Fin m) (by
    intro k; simp only [f,L',M',r,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  obtain ⟨h₁,h₂⟩ := combineDeg _ i (fun v => (M.map fun z => wt z.1 v).sum) i' d u I _ hu hi hA dx
  obtain ⟨h₃,h₄⟩ := combineDeg _ j (fun v => (M.map fun z => wt z.2 v).sum) j' f w J _ hw' hj hB dy
  apply (hP _ _ _ _).mpr
  refine ⟨X ⊕ U,Y ⊕ Fin m,inferInstance,inferInstance,inferInstance,inferInstance,L' ++ M',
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
end
end ExtendedGlue
namespace C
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


variable {V F : Type}
/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J

def T (a b x y : ℕ) (A B : Multiset ℕ) : Prop := ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (m : ℕ) (L : List ((Bool → Option U) × (Bool → Option (Fin m))))
      (C : Option U → Option (Fin m) → Prop) (i : Option U) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

def Fits (x : ℕ) (I : Multiset ℕ) (a s : ℕ) (A : Multiset ℕ) : Prop :=
  A ≤ I ∧ if s = 0 then a + 2 ≤ x else x = s ∧ ∃ k ∈ I - A, a + 2 ≤ k

theorem peel {x a s k : ℕ} {I A : Multiset ℕ}
    (h : Fits x I a s A) (hi : ∀ i ∈ I, k ≤ i) :
    ∃ u : ℕ, ∃ K : Multiset ℕ, 2 ≤ u ∧ (∀ i ∈ K, k ≤ i) ∧
      (if s = 0 then u + a else s) = x ∧
      (if s = 0 then A + K else A + ((u + a) ::ₘ K)) = I ∧
      I.card = A.card + K.card + (if s = 0 then 0 else 1) ∧
      x + I.sum = u + K.sum + a + s + A.sum := by
  obtain ⟨ha,h⟩ := h
  have e : A + (I - A) = I := add_tsub_cancel_of_le ha
  have hu : ∀ i ∈ I - A, k ≤ i := fun i h => hi i (Multiset.mem_of_le tsub_le_self h)
  split at h
  · rename_i hz
    subst s
    refine ⟨x-a,I-A,by omega,hu,by simp; omega,by simpa using e,?_,?_⟩
    · simpa using (congrArg Multiset.card e).symm
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add] at j
      omega
  · rename_i hs
    obtain ⟨rfl,z,hz,h⟩ := h
    obtain ⟨K,eq⟩ := Multiset.exists_cons_of_mem hz
    rw [eq] at hu e
    refine ⟨z-a,K,by omega,fun i h => hu i (Multiset.mem_cons_of_mem h),by simp [hs],?_,?_,?_⟩
    · rw [if_neg hs,show z-a+a=z by omega,e]
    · have j := congrArg Multiset.card e
      rw [Multiset.card_add, Multiset.card_cons] at j
      rw [if_neg hs]
      omega
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add, Multiset.sum_cons] at j
      omega

set_option maxHeartbeats 800000 in
theorem insertSphere {a b s t x y k : ℕ} {I J A B : Multiset ℕ}
    (ih : IH k (I.card + J.card))
    (hi : ∀ i ∈ I, k ≤ i) (hj : ∀ j ∈ J, k ≤ j)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (h : T a b s t A B) (u : Fits x I a s A) (v : Fits y J b t B)
    (bal : let m := A.card + B.card + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1)
           0 < m ∧ a + s + A.sum = 2*m ∧ b + t + B.sum = 2*m) : P x y I J := by
  obtain ⟨c,K,hc,hK,cx,cI,ca,cs⟩ := peel u hi
  obtain ⟨d,L,hd,hL,dy,dJ,da,ds⟩ := peel v hj
  dsimp only at bal
  have p := ih c d K L (by omega) hc hd hK hL (by omega) (by omega)
  have w := ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) h p
  rwa [cx,dy,cI,dJ] at w


def side (a b : V) : Bool → V := fun t => if t then b else a
def newContact (C : V → F → Prop) (z : V) (f : Bool → F) : V → F → Prop :=
  fun a b => C a b ∨ a=z ∧ (b=f false ∨ b=f true)
def degree [DecidableEq V] (L : List (Rect V F)) (x : V) :=
  (L.map fun r => wt r.1 x).sum

section
variable [DecidableEq V] [DecidableEq F] {L M : List (Rect V F)} {C : V → F → Prop}
    {a : Bool → V} {f : Bool → F}
theorem same (h : W L C) (e : L.Perm M) : W M C := by
  obtain ⟨v,p,b,c,t⟩ := h
  refine ⟨fun i j => ?_,fun r hr => p _ (e.mem_iff.mpr hr),fun z g =>
    b z (fun r hr => g _ (e.mem_iff.mp hr)),fun z g =>
    c z (fun r hr => g _ (e.mem_iff.mp hr)),fun z g =>
    t z (fun r hr => g _ (e.mem_iff.mp hr))⟩
  rw [← (e.map _).sum_eq]
  exact v i j

theorem splitWt (a : Bool → V) (z i : V) :
    wt (side (a false) z) i + wt (side z (a true)) i =
      wt a i + if z=i then 2 else 0 := by
  by_cases h : z=i <;> simp [wt,side,h]
  omega

def part (a : Bool → V) (f : Bool → F) (z : V) (L : List (Rect V F)) :=
  (side (a false) z,f) :: (side z (a true),f) :: L

omit [DecidableEq F] in
theorem partDeg (z : V) (i : V) :
    degree (part a f z L) i = degree ((a,f)::L) i + if z=i then 2 else 0 := by
  simp only [degree,part,List.map_cons,List.sum_cons]
  have := splitWt a z i
  omega

theorem splitEdge (h : W ((a,f)::L) C) (z : V) (fresh : ∀ j, ¬C z j) :
    W (part a f z L) (newContact C z f) := by
  obtain ⟨v,p,b,c,t⟩ := h
  have r₁ : (side (a false) z,f)∈part a f z L := List.mem_cons_self
  have r₂ : (side z (a true),f)∈part a f z L := List.mem_cons_of_mem _ List.mem_cons_self
  have r₃ : ∀ r∈L, r∈part a f z L := fun _ hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have u : ∀ i j, C (a i) (f j) := p _ List.mem_cons_self
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    specialize v i j
    simp only [part,List.map_cons,List.sum_cons] at v ⊢
    rw [← add_assoc,← add_mul,splitWt,add_mul,add_right_comm]
    by_cases q : z=i
    · rw [if_pos q,two_mul]
      exact v.add ⟨_,rfl⟩
    simpa [q] using v
  · intro r hr k d
    have j : f d=f false ∨ f d=f true := by cases d <;> simp
    rcases List.mem_cons.mp hr with rfl|hr
    · cases k
      · exact .inl (u _ _)
      exact .inr ⟨rfl,j⟩
    rcases List.mem_cons.mp hr with rfl|hr
    · cases k
      · exact .inr ⟨rfl,j⟩
      exact .inl (u _ _)
    exact .inl (p _ (List.mem_cons_of_mem _ hr) _ _)
  · intro w g i j k hj hk
    have q := b w (by
      intro r hr d
      rcases List.mem_cons.mp hr with rfl|hr
      · cases d
        · exact g _ r₁ false
        exact g _ r₂ true
      exact g _ (r₃ r hr) _)
    by_cases d : i=z
    · subst i
      have e : w z (f false)=w z (f true) := g _ r₁ true
      rcases (hj.resolve_left (fresh _)).2 with rfl|rfl <;>
        rcases (hk.resolve_left (fresh _)).2 with rfl|rfl <;> simp [e]
    exact q _ _ _ (hj.resolve_right (fun a => d a.1)) (hk.resolve_right (fun a => d a.1))
  · intro w g j i k hi hk
    have q := c w (by
      intro r hr d
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (g _ r₁ d).trans (g _ r₂ d)
      exact g _ (r₃ _ hr) _)
    have m : ∀ i, newContact C z f i j → ∃ a, C a j ∧ w a j=w i j := by
      rintro i (h|⟨rfl,rfl|rfl⟩)
      · exact ⟨i,h,rfl⟩
      · exact ⟨_,u false false,g _ r₁ false⟩
      exact ⟨_,u false true,g _ r₁ true⟩
    obtain ⟨a,pa,ha⟩ := m _ hi
    obtain ⟨d,pd,hd⟩ := m _ hk
    exact ha.symm.trans ((q _ _ _ pa pd).trans hd)
  intro w g i j k l hi hk
  have q := t w (by
    intro r hr d e
    rcases List.mem_cons.mp hr with rfl|hr
    · cases d
      · exact g _ r₁ false e
      exact (g _ r₂ true e).trans (g _ r₁ true false)
    exact g _ (r₃ _ hr) _ _)
  have m : ∀ i j, newContact C z f i j → w i j=w (a false) (f false) := by
    rintro i j (h|⟨rfl,rfl|rfl⟩)
    · exact q _ _ _ _ h (u _ _)
    · exact g _ r₁ true false
    exact g _ r₁ true true
  exact (m _ _ hi).trans (m _ _ hk).symm
end
def faces (L : List (Rect V F)) : Multiset (Bool → F) := L.map Prod.snd
def Geo [DecidableEq F] (a n : ℕ) (D : Multiset (Bool → F)) :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U)
    (L : List (Rect (Option U) F)) (C : Option U → F → Prop) (i : U),
    degree L none=a ∧ degree L (some i)=a ∧
    univ.val.map (degree L ∘ some)=a ::ₘ Multiset.replicate n 2 ∧ faces L=D ∧
    (∀ j, C none j) ∧ (∀ j, C (some i) j) ∧ W L C

theorem optionBag [Fintype V] (g : Option V → ℕ) :
    univ.val.map g=g none ::ₘ univ.val.map (g ∘ some) := by
  change (none ::ₘ univ.val.map (@some V)).map g=_
  rw [Multiset.map_cons,Multiset.map_map]

theorem frontload {V : Type} {L : List (Rect V F)} {f : Bool → F} (h : f ∈ faces L) :
    ∃ a M, L.Perm ((a,f)::M) := by
  obtain ⟨⟨a,g⟩,e,rfl⟩ := List.mem_map.mp (show f∈L.map Prod.snd from Multiset.mem_coe.mp h)
  obtain ⟨u,v,rfl⟩ := List.append_of_mem e
  exact ⟨a,u++v,List.perm_middle⟩

theorem Geo.step [DecidableEq F] {a n : ℕ} {D : Multiset (Bool → F)} {f : Bool → F}
    (g : Geo a n D) (h : f ∈ D) : Geo a (n+1) (f ::ₘ D) := by
  obtain ⟨U,fu,du,L,C,i,d,b,m,rfl,u,w,v⟩ := g
  obtain ⟨e,N,p⟩ := frontload h
  let l : Option U → Option (Option U) := Option.map some
  let z : Option (Option U) := some none
  have il : Function.Injective l := by
    intro a b h; cases a <;> cases b <;> simp_all only [l,Option.map_none,Option.map_some,
      reduceCtorEq,Option.some.injEq]
  have miss (x : Option U) : l x ≠ z := by cases x <;> simp [l,z]
  let M := N.map fun r => (l ∘ r.1,r.2)
  let K := part (l ∘ e) f z M
  let J : Option (Option U) → F → Prop := fun i j => ∃ a b, C a b ∧ i=l a ∧ j=id b
  have mv : W ((l ∘ e,f)::M) J :=
    ExtendedGlue.sendWeb @wt (by intros; rfl) @W (by intros; rfl) _ _ (same v p) l id il
      Function.injective_id
  have mk := splitEdge mv z (by
    rintro j ⟨a,b,_,q,_⟩
    exact miss a q.symm)
  have old (x : Option U) : degree K (l x) = degree L x := by
    rw [show K=part (l ∘ e) f z M from rfl,partDeg,if_neg (miss x).symm,add_zero]
    have pt : degree L x=degree ((e,f)::N) x := (p.map _).sum_eq
    rw [pt]
    change degree (((e,f)::N).map (fun r => (l ∘ r.1,r.2))) (l x)=_
    simp [degree,wt,il.eq_iff,Function.comp_def]
  have new : degree K z=2 := by
    rw [show K=part (l ∘ e) f z M from rfl,partDeg,if_pos rfl]
    change degree (((e,f)::N).map (fun r => (l ∘ r.1,r.2))) z+2=2
    simp [degree,wt,miss,Function.comp_def]
  refine ⟨Option U,inferInstance,inferInstance,K,_,some i,(old none).trans d,
    (old (some i)).trans b,?_,?_,fun j => .inl ⟨none,j,u j,rfl,rfl⟩,
    fun j => .inl ⟨some i,j,w j,rfl,rfl⟩,mk⟩
  · rw [optionBag,show (degree K ∘ some) none=2 from new,
      show (degree K ∘ some) ∘ some=degree L ∘ some from funext (fun x => old (some x)),m,
      Multiset.replicate_succ,Multiset.cons_swap]
  have eq : faces L=faces ((e,f)::N) := Multiset.coe_eq_coe.mpr (p.map _)
  rw [eq]
  simp [faces,K,part,M,Function.comp_def]

theorem Geo.repeat [DecidableEq F] {a n : ℕ} {D : Multiset (Bool → F)}
    (g : Geo a n D) (f : Bool → F) (h : f∈D) (k : ℕ) :
    Geo a (k+n) (Multiset.replicate k f+D) := by
  induction k with
  | zero => simpa using g
  | succ k ih =>
    rw [Multiset.replicate_succ,Multiset.cons_add,Nat.succ_add]
    exact ih.step (Multiset.mem_add.mpr (.inr h))
abbrev FF (m : ℕ) := Option (Fin m)
def rootEdge {m : ℕ} (f : Bool → FF m) : Rect (Option Unit) (FF m) :=
  (side none (some ()), f)

theorem pairCore {m : ℕ} (L : List (Bool → FF m))
    (h : ∀ j, (L.map fun f => wt f j).sum=2)
    (r : ∀ j, j=none ∨ side none j∈L) : Geo L.length 0 (L:Multiset (Bool → FF m)) := by
  let e := side (none : Option Unit) (some ())
  let M := L.map rootEdge
  have p (f) (g : f∈L) : (e,f)∈M := List.mem_map.mpr ⟨f,g,rfl⟩
  have a (x : Option Unit) : ∃ b, e b=x := by
    cases x with
    | none => exact ⟨false,rfl⟩
    | some u => exact ⟨true,rfl⟩
  have v (x : Option Unit) : wt e x=1 := by cases x <;> simp [e,wt,side]
  have dx (x : Option Unit) : degree M x=L.length := by
    change (L.map rootEdge |>.map fun r => wt r.1 x).sum=_
    rw [List.map_map]
    change (L.map fun _ => wt e x).sum=_
    simp [v]
  have all (j : FF m) : ∃ f∈L, ∃ c, f c=j := by
    by_contra bad
    have q : (L.map fun f => wt f j).sum=0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
      have a (c) : f c≠j := fun w => bad ⟨_,hf,c,w⟩
      simp [wt,a]
    rw [h] at q
    contradiction
  refine ⟨Unit,inferInstance,inferInstance,M,fun _ _ => True,(),dx _,dx _,?_,?_,
    fun _ => trivial,fun _ => trivial,?_,by simp,?_,?_,?_⟩
  · simp [dx]
  · simp [faces,M,rootEdge,Function.comp_def]
  · intro i j
    change Even (((L.map rootEdge).map fun r => wt r.1 i * wt r.2 j).sum)
    rw [List.map_map]
    change Even ((L.map fun f => wt e i * wt f j).sum)
    simp only [v,one_mul,h]
    exact ⟨1,rfl⟩
  · intro z hz i j k _ _
    obtain ⟨b,rfl⟩ := a i
    have g (j) : z (e b) none=z (e b) j := by
      rcases r j with rfl|h
      · rfl
      exact hz _ (p _ h) b
    exact (g j).symm.trans (g k)
  · intro z hz j i k _ _
    obtain ⟨f,hf,c,rfl⟩ := all j
    have eq : z none (f c)=z (some ()) (f c) := hz _ (p _ hf) c
    cases i <;> cases k <;> simp [eq]
  intro z hz i j k l _ _
  have g (i) (j) : z i j=z none none := by
    obtain ⟨b,rfl⟩ := a i
    rcases r j with rfl|h
    · obtain ⟨f,hf,c,eq⟩ := all none
      have e' := (hz _ (p _ hf) b c).trans (hz _ (p _ hf) false c).symm
      change z (e b) (f c)=z none (f c) at e'
      rwa [eq] at e'
    exact hz _ (p _ h) b true
  exact (g _ _).trans (g _ _).symm

def fare [DecidableEq F] (D : Multiset (Bool → F)) (j : F) :=
  (D.map fun f => wt f j).sum

theorem fare_add [DecidableEq F] (D : Multiset (Bool → F)) (j : F) (f : Bool → F) (n : ℕ) :
    fare (Multiset.replicate n f+D) j=n*wt f j+fare D j := by
  simp [fare]

theorem Geo.tile {a n m b x y : ℕ} {A B : Multiset ℕ} {D : Multiset (Bool → FF m)}
    (g : Geo a n D) (j : Fin m)
    (ha : a=x ∨ x=0)
    (ex : a ::ₘ Multiset.replicate n 2=if x=0 then A else x ::ₘ A)
    (eb : fare D none=b) (ey : fare D (some j)=y) (hy : y≠0)
    (e : univ.val.map (fare D ∘ some)=y ::ₘ B) : T a b x y A B := by
  obtain ⟨U,fu,du,L,C,i,d,p,r,rfl,u,w,v⟩ := g
  have z (b) : (L.map fun r => wt r.2 b).sum=fare (faces L) b := by
    simp [fare,faces,Function.comp_def]
  refine ⟨U,fu,du,m,L,C,if x=0 then none else some i,some j,d,(z _).trans eb,r.trans ex,?_,
    ?_,⟨(z _).trans ey,hy⟩,u _,?_,v⟩
  · rw [if_neg hy,show (fun b => (L.map fun r => wt r.2 b).sum)=fare (faces L) from funext z,e]
  · by_cases h : x=0
    · rw [if_pos h]; exact h
    rw [if_neg h]
    exact ⟨p.trans (ha.resolve_right h),h⟩
  split
  · exact u _
  exact w _
def ringSide : Bool → FF 1 := side none (some 0)
def upSide : Bool → FF 2 := side none (some 0)
def lowSide : Bool → FF 2 := side none (some 1)
def betweenSide : Bool → FF 2 := side (some 0) (some 1)

theorem ringCore : Geo (F:=FF 1) 2 0 ([ringSide,ringSide] : List (Bool → FF 1)) := by
  apply pairCore [ringSide,ringSide]
  · decide
  rintro (_|i)
  · exact .inl rfl
  right
  fin_cases i; exact List.mem_cons_self

theorem fanCore : Geo (F:=FF 2) 3 0 ([upSide,lowSide,betweenSide] : List (Bool → FF 2)) := by
  apply pairCore [upSide,lowSide,betweenSide]
  · decide
  rintro (_|i)
  · exact .inl rfl
  right
  fin_cases i <;> simp [upSide,lowSide]

theorem cycleTile (y x : ℕ) (hy : 2≤y) (hx : x=2 ∨ x=0) :
    T 2 y x y (Multiset.replicate (if x=0 then y-1 else y-2) 2) 0 := by
  have f := ringCore.repeat ringSide (by simp) (y-2)
  let D : Multiset (Bool → FF 1) := Multiset.replicate (y-2) ringSide +
    ([ringSide,ringSide] : List (Bool → FF 1))
  have a : fare D none=y := by
    unfold D
    rw [fare_add,show wt ringSide none=1 from rfl,mul_one]
    change y-2+2=y
    omega
  have b : fare D (some 0)=y := by
    unfold D
    rw [fare_add,show wt ringSide (some 0)=1 from rfl,mul_one]
    change y-2+2=y
    omega
  refine Geo.tile (D:=D) f 0 (by omega) ?_ a b (by omega) ?_
  · rw [add_zero]
    split
    · rw [show y-1=y-2+1 by omega,Multiset.replicate_succ]
    rw [show x=2 by omega]
  rw [show (univ : Finset (Fin 1)).val=0 ::ₘ 0 by decide,Multiset.map_cons,
    Multiset.map_zero,Function.comp_apply,b]

theorem fanTile (y z : ℕ) (hy : 2≤y) (hz : 2≤z) :
    T 3 (max y z-min y z+2) 3 y (Multiset.replicate (max y z-2) 2) {z} := by
  let m := min y z-2
  let r := y-min y z
  let s := z-min y z
  let U := ([upSide,lowSide,betweenSide] : List (Bool → FF 2))
  let D : Multiset (Bool → FF 2) := Multiset.replicate s lowSide +
    (Multiset.replicate r upSide+(Multiset.replicate m betweenSide+U))
  have f : Geo 3 (s+(r+(m+0))) D := by
    have g := fanCore.repeat betweenSide (by simp) m
    have h := g.repeat upSide (by simp) r
    exact h.repeat lowSide (by simp) s
  have a : fare D none=max y z-min y z+2 := by
    unfold D
    rw [fare_add,fare_add,fare_add]
    change s*1+(r*1+(m*0+2))=_
    unfold s r m
    omega
  have b : fare D (some 0)=y := by
    unfold D
    rw [fare_add,fare_add,fare_add]
    change s*0+(r*1+(m*1+2))=_
    unfold s r m
    omega
  have c : fare D (some 1)=z := by
    unfold D
    rw [fare_add,fare_add,fare_add]
    change s*1+(r*0+(m*1+2))=_
    unfold s r m
    omega
  refine f.tile 0 (.inl rfl) ?_ a b (by omega) ?_
  · rw [show s+(r+(m+0))=max y z-2 by unfold s r m; omega]
    rfl
  rw [show (univ : Finset (Fin 2)).val=0 ::ₘ 1 ::ₘ 0 by decide,Multiset.map_cons,
    Multiset.map_cons,Multiset.map_zero,Function.comp_apply,Function.comp_apply,b,c]
  rfl
theorem glue {a b x y u w : ℕ} {A B I J : Multiset ℕ} (t : T a b x y A B) (p : P u w I J) :
    P (if x=0 then u+a else x) (if y=0 then w+b else y)
      (if x=0 then A + I else A + ((u+a) ::ₘ I)) (if y=0 then B + J else B + ((w+b) ::ₘ J)) :=
  ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) t p

theorem leafTile : T 1 2 1 0 0 0 := by
  let e : Rect (Option Unit) (FF 0) := (side none (some ()),fun _ => none)
  have q (i : FF 0) : i=none := by cases i with
    | none => rfl
    | some i => exact Fin.elim0 i
  refine ⟨Unit,inferInstance,inferInstance,0,[e],fun _ _ => True,some (),none,rfl,
    rfl,by decide,by decide,⟨rfl,by decide⟩,rfl,trivial,trivial,?_,by simp,?_,?_,?_⟩
  · intro i j
    rw [q j]
    cases i <;> exact ⟨1,rfl⟩
  · intro z _ i j k _ _
    rw [q j,q k]
  · intro z h j i k _ _
    rw [q j]
    have t : z none none=z (some ()) none := h _ List.mem_cons_self false
    cases i <;> cases k <;> simp [t]
  intro z h i j k l _ _
  rw [q j,q l]
  have t : z (some ()) none=z none none := h _ List.mem_cons_self true false
  cases i <;> cases k <;> simp [t]

theorem IH.allow {x y n : ℕ} {I J : Multiset ℕ}
    (ih : IH 1 n) (lt : I.card+J.card<n)
    (lo : 1≤x) (ly : 4≤y) (hi : ∀ i∈I, 1≤ i) (hj : ∀ j∈J, 1≤j)
    (cost : x+I.sum=2*(I.card+J.card+2)) (bal : y+J.sum=x+I.sum)
    (extra : x=1 → ∃ i∈I, 3≤ i) : P x y I J := by
  by_cases e : x=1
  · subst x
    obtain ⟨i,m,h⟩ := extra rfl
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem m
    rw [Multiset.card_cons] at lt cost
    rw [Multiset.sum_cons] at cost bal
    have p := ih (i-1) (y-2) K J (by omega) (by omega) (by omega)
      (fun _ a => hi _ (Multiset.mem_cons_of_mem a)) hj (by omega) (by omega)
    simpa [show i-1+1=i by omega,show y-2+2=y by omega] using glue leafTile p
  exact ih x y I J lt (by omega) (by omega) hi hj cost bal

theorem useFan {y z a b : ℕ} {K L : Multiset ℕ}
    (hy : 6≤y) (hz : 6≤z) (ha : 4≤a) (hb : max y z≤b)
    (hi : ∀ i∈K, 1≤ i) (hj : ∀ j∈L, 1≤j)
    (extra : a=4 → ∃ i∈K, 3≤ i)
    (ih : IH 1 ((Multiset.replicate (max y z-2) 2+(a ::ₘ K)).card+(z ::ₘ b ::ₘ L).card))
    (sx : 3+(Multiset.replicate (max y z-2) 2+(a ::ₘ K)).sum =
      2*((Multiset.replicate (max y z-2) 2+(a ::ₘ K)).card+(z ::ₘ b ::ₘ L).card+2))
    (sy : y+(z ::ₘ b ::ₘ L).sum=3+(Multiset.replicate (max y z-2) 2+(a ::ₘ K)).sum) :
    P 3 y (Multiset.replicate (max y z-2) 2+(a ::ₘ K)) (z ::ₘ b ::ₘ L) := by
  simp only [Multiset.card_add,Multiset.card_replicate,Multiset.card_cons,Multiset.sum_add,
    Multiset.sum_replicate,smul_eq_mul,Multiset.sum_cons] at ih sx sy
  have tight : max y z-min y z+2+4≤b := by
    clear extra
    omega
  have sum : y+z=max y z+min y z := by
    rcases le_total y z with le|le
    · rw [min_eq_left le,max_eq_right le,add_comm]
    rw [min_eq_right le,max_eq_left le]
  have p := ih.allow (x:=a-3) (y:=b-(max y z-min y z+2))
    (by omega) (by omega) (by clear extra; omega) hi hj (by clear extra; omega)
    (by clear extra; omega)
    (fun h => extra (by omega))
  have g := glue (fanTile y z (by omega) (by omega)) p
  simp only [if_neg (by decide : (3:ℕ)≠0),if_neg (show y≠0 by omega),
    Nat.sub_add_cancel (show 3≤a by omega),Nat.sub_add_cancel
      (show max y z-min y z+2≤b by exact (Nat.le_add_right _ 4).trans tight),
    Multiset.singleton_add] at g
  exact g
theorem useCycle {x y b : ℕ} {I L : Multiset ℕ}
    (hy : 6≤y) (hb : y+2≤b)
    (hi : ∀ i∈I, 1≤ i) (hj : ∀ j∈b ::ₘ L, 1≤j)
    (ih : IH 1 (I.card+(b ::ₘ L).card))
    (sx : x+I.sum=2*(I.card+(b ::ₘ L).card+2)) (sy : y+(b ::ₘ L).sum=x+I.sum)
    (pick : (x=2 ∧ ∃ a K, 4≤a ∧ I=Multiset.replicate (y-2) 2+(a ::ₘ K)) ∨
      (4≤x ∧ ∃ K, I=Multiset.replicate (y-1) 2+K)) :
    P x y I (b ::ₘ L) := by
  have f : Fits y (b ::ₘ L) y y 0 := by
    refine ⟨Multiset.zero_le _,?_⟩
    rw [if_neg (show y≠0 by omega),tsub_zero]
    exact ⟨rfl,b,Multiset.mem_cons_self _ _,hb⟩
  rcases pick with ⟨rfl,a,K,h,p⟩|⟨h,K,p⟩
  · refine insertSphere ih hi hj sx sy (cycleTile y 2 (by omega) (.inl rfl)) ?_ f ?_
    · rw [p]
      refine ⟨le_add_of_nonneg_right (Multiset.zero_le _),?_⟩
      simp only [if_neg (by decide : (2:ℕ)≠0),add_tsub_cancel_left]
      exact ⟨trivial,a,Multiset.mem_cons_self _ _,h⟩
    simp [show y≠0 by omega]; omega
  refine insertSphere ih hi hj sx sy (cycleTile y 0 (by omega) (.inr rfl)) ?_ f ?_
  · rw [p]
    exact ⟨le_add_of_nonneg_right (Multiset.zero_le _),by simpa using h⟩
  simp [show y≠0 by omega]; omega
end C
namespace Shuttle
theorem big {A : Bag} (g : 0<excess A) : ∃ i∈A, 4≤ i := by
  induction A using Multiset.induction_on with
  | empty => simp [excess] at g
  | cons i A ih =>
    rw [excess_cons] at g
    by_cases h : 4≤ i
    · exact ⟨i,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨j,m,f⟩ := ih (by omega)
    exact ⟨j,Multiset.mem_cons_of_mem m,f⟩

set_option maxHeartbeats 1000000 in
theorem many {x y k : ℕ} {I J A : Bag} (g : Profile (x ::ₘ I) (y ::ₘ J) A k)
    (hx : 2≤x) (hi : ∀ i∈I, 2≤ i) (hy : 6≤y) (hj : ∀ j∈J, 6≤j)
    (ih : C.IH 1 (I.card+J.card)) (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (p : 5≤excess A) : P x y I J := by
  have h := big (A:=A) (by omega)
  by_cases bnd : ∀ j∈J, j≤y+1
  · exact largest g hx hi hy hj h bnd
  have ne : J≠0 := by intro e; apply bnd; simp [e]
  obtain ⟨b,N,rfl,t⟩ := maxLab id ne
  have hb : y+2≤b := by
    by_contra h
    apply bnd
    intro i m
    rcases Multiset.mem_cons.mp m with rfl|m
    · omega
    have a : i≤b := t _ m
    omega
  have cost := g.cost
  rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.card_cons,Multiset.card_cons] at cost
  have lb : ∀ j∈N, 6≤j := fun _ m => hj _ (Multiset.mem_cons_of_mem m)
  let c := k+excess A
  have c₁ : y≤ c := by have := leastSum N lb; unfold c; omega
  have e := g.eq
  rw [expand,add_comm A,← add_assoc,← Multiset.replicate_add] at e
  change x ::ₘ I=Multiset.replicate c 2+A at e
  by_cases u : x=3
  · subst x
    obtain ⟨U,f⟩ := Multiset.exists_cons_of_mem (g.vertex.resolve_left (by decide))
    rw [f,Multiset.add_cons] at e
    have r := (Multiset.cons_inj_right _).mp e
    have po := p
    rw [f,excess_cons] at p
    obtain ⟨a,m,ha⟩ := big (A:=U) (by omega)
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem m
    have ca := g.count
    rw [expand,Multiset.card_add,Multiset.card_replicate,f,Multiset.card_cons,
      Multiset.card_cons,Multiset.card_cons,Multiset.card_cons,excess_cons] at ca
    cases N using Multiset.induction_on with
    | empty => simp at ca; omega
    | cons z L _ =>
      have hz := lb _ (Multiset.mem_cons_self _ _)
      have zle : z≤b := t _ (Multiset.mem_cons_self _ _)
      have ll : ∀ j∈L, 6≤j := fun _ m => lb _ (Multiset.mem_cons_of_mem m)
      have c₂ : max y z-2≤ c := by
        have := leastSum L ll
        rw [Multiset.sum_cons,Multiset.card_cons] at cost
        unfold c
        omega
      let K := Multiset.replicate (c-(max y z-2)) 2+V
      have ie : I=Multiset.replicate (max y z-2) 2+(a ::ₘ K) := by
        unfold K
        rw [← Multiset.add_cons,← add_assoc,← Multiset.replicate_add,Nat.add_sub_of_le c₂,r]
      rw [ie] at hi ih sx sy ⊢
      rw [Multiset.cons_swap b z] at ih sx sy ⊢
      refine C.useFan hy hz ha (by omega) ?_ (fun j h => by have := ll _ h; omega)
        ?_ ih sx sy
      · intro i m
        have u := hi i (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem m)))
        omega
      intro eq
      rw [excess_cons] at p
      obtain ⟨i,mi,q⟩ := big (A:=V) (by omega)
      exact ⟨i,Multiset.mem_add.mpr (.inr mi),by omega⟩
  refine C.useCycle hy hb (fun i m => by have := hi _ m; omega)
    (fun j m => by have := hj _ m; omega) ih sx sy ?_
  rcases g.vertex with rfl|m
  · obtain ⟨a,ma,ha⟩ := h
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ma
    left
    refine ⟨rfl,a,Multiset.replicate (c-(y-1)) 2+V,ha,?_⟩
    apply (Multiset.cons_inj_right 2).mp
    rw [e,← Multiset.add_cons a,← add_assoc,← Multiset.replicate_add,← Multiset.cons_add,
      ← Multiset.replicate_succ,show y-2+(c-(y-1))+1=c by omega]
  have := g.high _ m
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem m
  right
  refine ⟨by omega,Multiset.replicate (c-(y-1)) 2+V,?_⟩
  rw [Multiset.add_cons] at e
  rw [(Multiset.cons_inj_right _).mp e,← add_assoc,← Multiset.replicate_add,
    Nat.add_sub_of_le (by omega)]

theorem allSix (x y : ℕ) (I J : Bag)
    (ih : C.IH 1 (I.card+J.card))
    (hx : 2≤x) (hy : 6≤y) (hi : ∀ i∈I, 2≤ i) (hj : ∀ j∈J, 6≤j)
    (sx : x+I.sum=2*(I.card+J.card+2)) (sy : y+J.sum=x+I.sum)
    (lo : 2∈x ::ₘ I) : P x y I J := by
  obtain ⟨A,k,g⟩ := profile (X:=x ::ₘ I) (Y:=y ::ₘ J)
    (fun i h => (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hx) (hi _))
    (fun j h => (Multiset.mem_cons.mp h).elim (fun e => e.symm ▸ hy) (hj _))
    (by rw [Multiset.sum_cons,Multiset.card_cons,Multiset.card_cons]; omega)
    (by rw [Multiset.sum_cons,Multiset.sum_cons,sy])
  by_cases u : excess A≤4
  · exact smallReal g hx hi hy hj u lo
  exact many g hx hi hy hj ih sx sy (by omega)
end Shuttle

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro x y I J
  exact Shuttle.allSix x y I J
