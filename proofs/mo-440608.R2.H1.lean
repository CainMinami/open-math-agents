import OMAReductions.R_mo_440608_R2
import Mathlib

/-!
# Spanning double rays in graphs with a metabelian quotient of a transitive group

Let G be an infinite, connected, locally finite graph, and let Γ be a group of automorphisms of G that acts transitively
on the vertices. MathOverflow question 440608 asks whether every vertex-transitive G has a spanning tree without leaves, a
spanning family of disjoint rays, and a spanning family of disjoint double rays (two-way infinite paths). This file proves
all three statements when Γ has a normal subgroup N with infinitely many orbits on the vertices and with Γ/N metabelian.
This contains every Cayley graph, for a finite generating set, of a group with an infinite metabelian quotient. The
general question is not treated.

The double rays are given by a permutation p of the vertices that moves every vertex to a neighbour and has no finite
cycle.

Outline
1. Balance, Slots. If some orbit of directed edges has different in- and outdegrees, a height function and Hall's theorem
   give the permutation at once. Otherwise all these degrees agree.
2. Layer, Char. A normal subgroup T of Γ (Γ itself or its commutator subgroup) has finitely many orbits, and a nonzero
   homomorphism to the complex numbers that vanishes on the vertex stabilizers in T.
3. Eigen, Affine. This homomorphism can be chosen as a common eigenvector for the conjugation by Γ. It then gives a map
   from the vertices to the complex plane on which Γ acts by translations and by finitely many rotations.
4. Rows, Turn. The finitely many rotations give the states. For a subgroup of the states there is a closed tour through
   exactly the states of this subgroup, each once, whose total displacement in the plane is not zero.
5. Match, Period. Hall's theorem realizes each step of this tour by a bijection between the classes of vertices that belong
   to two successive states, along edges of G. The resulting permutation is carried to the vertices of the other states by
   elements of Γ. A finite cycle would have total displacement zero, which is impossible.

CREDIT
Question by the MathOverflow user Agelos. Proof and Lean text of the parts by GPT-6.3 Astra; assembly by Claude Opus 5.6.
The indexing of the orbits by double rays and the passage from double rays to the tree and the rays are adapted from the
reduction mo-440608.R1, which is by another contributor.
-/

section
namespace Mta
open SimpleGraph MulAction Function
universe u

variable {V : Type u} {G : SimpleGraph V}

structure Base (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)) : Prop where
  conn : G.Connected
  loc : ∀ x, (G.neighborSet x).Finite
  tr : ∀ x y : V, ∃ g : Γ, g • x = y

def Factor (G : SimpleGraph V) : Prop :=
  ∃ p : Equiv.Perm V, (∀ x, G.Adj x (p x)) ∧
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x

-- Both abelian layers use the same quotient and the same test for characters.
abbrev OrbitAb {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (T : Subgroup Γ) (o : V) :=
  Abelianization T ⧸ (stabilizer T o).map Abelianization.of

structure Layer {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (T : Subgroup Γ) (o : V) : Prop where
  few : Finite (orbitRel.Quotient T V)
  large : Infinite (OrbitAb T o)
  fg : Group.FG (OrbitAb T o)
  test : ∃ S : Finset T, ∀ t : T, ∃ r ∈ Subgroup.closure (S : Set T), r • o = t • o

def LayerLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    ∀ T : Subgroup Γ, T.Normal → Finite (orbitRel.Quotient T V) →
    Infinite (orbitRel.Quotient (commutator T) V) → ∀ o : V, Layer T o

structure Period {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (T : Subgroup Γ) (f : T → ℂ) : Prop where
  mul : ∀ a b : T, f (a * b) = f a + f b
  fix : ∀ (a : T) (x : V), a • x = x → f a = 0

def CharLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    ∀ (T : Subgroup Γ) [T.Normal] (o : V), Layer T o →
    ∃ f : T → ℂ, Period T f ∧ f ≠ 0 ∧
      (Set.range fun g : Γ => fun t : T => f (MulAut.conjNormal g t)).Finite

def EigenLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G))
    (T : Subgroup Γ) [T.Normal], commutator Γ ≤ T →
    ∀ f : T → ℂ, Period T f → f ≠ 0 →
    (Set.range fun g : Γ => fun t : T => f (MulAut.conjNormal g t)).Finite →
    ∃ (l : T → ℂ) (ρ : Γ →* ℂˣ), Period T l ∧ l ≠ 0 ∧
      (Set.range ρ).Finite ∧ ∀ (g : Γ) (t : T), l (MulAut.conjNormal g t) = (ρ g : ℂ) * l t

def Covariant {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (ρ : Γ →* ℂˣ) (p : V → ℂ) : Prop :=
  ∀ (g : Γ) (x y : V), p (g • y) - p (g • x) = (ρ g : ℂ) * (p y - p x)

def AffineLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    ∀ (T : Subgroup Γ) [T.Normal], Finite (orbitRel.Quotient T V) →
    ∀ (l : T → ℂ) (ρ : Γ →* ℂˣ), Period T l → l ≠ 0 → (Set.range ρ).Finite →
    (∀ (g : Γ) (t : T), l (MulAut.conjNormal g t) = (ρ g : ℂ) * l t) →
    ∀ o : V, ∃ p : V → ℂ, Covariant ρ p ∧ ∃ g : Γ, ρ g = 1 ∧ p (g • o) ≠ p o

-- The two exits from the balance argument.
def row {α β : Type*} (R : α → β → Prop) (x : α) : Set β := {y | R x y}

def Uphill (G : SimpleGraph V) : Prop :=
  ∀ (R : V → V → Prop) (a b : ℕ), 0 < b → b < a →
    (∀ x y, R x y → G.Adj x y) →
    (∀ x, (row R x).ncard = a) → (∀ y, {x | R x y}.ncard = b) →
    ∀ h : V → ℤ, (∀ x y, R x y → h y = h x + 1) → Factor G

def SlotsLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V), (∀ x, (G.neighborSet x).Finite) → Uphill G

def Balanced {G : SimpleGraph V} (Γ : Subgroup (G ≃g G)) : Prop :=
  ∀ x y : V, G.Adj x y →
    (orbit (stabilizer Γ x) y).ncard = (orbit (stabilizer Γ y) x).ncard

def BalanceLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    Uphill G → Factor G ∨ Balanced Γ

def Matched {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)} (ρ : Γ →* ℂˣ) : Prop :=
  ∀ x y : V, G.Adj x y → ∃ m : V → V, Set.BijOn m (orbit ρ.ker x) (orbit ρ.ker y) ∧
    ∀ v ∈ orbit ρ.ker x, ∃ k : ρ.ker, k • x = v ∧ k • y = m v

def MatchLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    Balanced Γ → ∀ ρ : Γ →* ℂˣ, (Set.range ρ).Finite → Matched ρ

-- A chain records all sources exactly once. The last target is not counted.
inductive Chain {U : Type} (E : U → U → ℂ → Prop) : U → U → Set U → ℂ → Prop
  | nil (x : U) : Chain E x x ∅ 0
  | cons {x y z : U} {A : Set U} {d e : ℂ} :
      E x y d → Chain E y z A e → x ∉ A → Chain E x z (insert x A) (d + e)

variable {U : Type} {E : U → U → ℂ → Prop}

theorem Chain.edge {x y : U} {d : ℂ} (h : E x y d) : Chain E x y {x} d := by
  simpa using Chain.cons h (Chain.nil (E := E) y) (by simp)

theorem Chain.append {x y z : U} {A B : Set U} {d e : ℂ}
    (p : Chain E x y A d) (q : Chain E y z B e) (h : Disjoint A B) :
    Chain E x z (A ∪ B) (d + e) := by
  induction p with
  | nil => simpa using q
  | @cons x a b S i j f _ fresh ih =>
    obtain ⟨hx,hs⟩ := Set.disjoint_insert_left.mp h
    rw [Set.insert_union, add_assoc]
    exact Chain.cons f (ih q hs) (fun e => e.elim fresh hx)

def Tour {U : Type} [CommGroup U] (E : U → U → ℂ → Prop) : Prop :=
  ∃ (L : Subgroup U) (z : ℂ), z ≠ 0 ∧ Chain E 1 1 (L : Set U) z

def RowsLaw : Prop :=
  ∀ (D : Subgroup ℂˣ), (D : Set ℂˣ).Finite →
    ∀ (E : ℂˣ → ℂˣ → ℂ → Prop) (a b : ℂˣ) (c : ℂ),
    a ∈ D → b ∈ D → a ^ 2 ≠ 1 → b ≠ 1 → c ≠ 0 →
    (∀ u v d, E u v d → E v u (-d)) →
    (∀ u ∈ D, E u (u * a) 0) → (∀ u ∈ D, E u (u * b) ((u : ℂ) * c)) → Tour E

structure Chart {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (ρ : Γ →* ℂˣ) (o : V) {U : Type} [CommGroup U] (s : V → U) : Prop where
  one : s o = 1
  move : ∀ (g : Γ) (x : V), s (g • x) = s (g • o) * s x
  fiber : ∀ x y : V, s y = s x ↔ y ∈ orbit ρ.ker x

def Step (G : SimpleGraph V) (s : V → U) (p : V → ℂ) (u v : U) (z : ℂ) : Prop :=
  ∃ x y : V, G.Adj x y ∧ s x = u ∧ s y = v ∧ p y - p x = z

def TurnLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    ∀ (o : V) (ρ : Γ →* ℂˣ) (p : V → ℂ), (Set.range ρ).Finite → Covariant ρ p →
    (∃ g : Γ, ρ g = 1 ∧ p (g • o) ≠ p o) →
    ∃ (U : Type) (_ : CommGroup U) (s : V → U) (q : V → ℂ),
      Chart ρ o s ∧ Covariant ρ q ∧ Tour (Step G s q)

def PeriodLaw : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)), Base G Γ →
    ∀ (o : V) (ρ : Γ →* ℂˣ), Matched ρ →
    ∀ (U : Type) [CommGroup U] (s : V → U) (p : V → ℂ),
    Chart ρ o s → Covariant ρ p → Tour (Step G s p) → Factor G

-- Common auxiliary results. All finite-image arguments concern the stated subgroup.
variable {Γ : Subgroup (G ≃g G)}

theorem Base.images (b : Base G Γ) (x y : V) :
    {z | ∃ g : Γ, g • x = x ∧ g • y = z}.Finite := by
  obtain ⟨p⟩ := b.conn y x
  induction p with
  | nil => exact (Set.finite_singleton _).subset (by rintro _ ⟨g,h,rfl⟩; exact h)
  | @cons u v w e _ ih =>
    apply (ih.biUnion (fun a _ => b.loc a)).subset
    rintro _ ⟨g,h,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨g • v,⟨g,h,rfl⟩,g.val.map_adj_iff.mpr e.symm⟩

theorem Base.chart (b : Base G Γ) (o : V) (ρ : Γ →* ℂˣ)
    [CommGroup U] (r : ℂˣ →* U)
    (ker : ∀ a, r a = 1 ↔ a ∈ (stabilizer Γ o).map ρ) :
    ∃ s : V → U, Chart ρ o s ∧ ∀ g : Γ, s (g • o) = r (ρ g) := by
  choose t ht using b.tr o
  let s x := r (ρ (t x))
  have atBase (g : Γ) : s (g • o) = r (ρ g) := by
    have h : g⁻¹ * t (g • o) ∈ stabilizer Γ o := by
      rw [mem_stabilizer_iff, mul_smul, ht, inv_smul_smul]
    have e := (ker _).mpr ⟨_,h,rfl⟩
    rw [map_mul,map_inv,map_mul,map_inv,inv_mul_eq_one] at e
    exact e.symm
  refine ⟨s, ⟨?_,?_,?_⟩, atBase⟩
  · simpa using atBase 1
  · intro g x
    obtain ⟨k,rfl⟩ := b.tr o x
    rw [← mul_smul, atBase, atBase, atBase, map_mul, map_mul]
  · intro x y
    obtain ⟨g,rfl⟩ := b.tr o x
    obtain ⟨h,rfl⟩ := b.tr o y
    rw [atBase,atBase]
    constructor
    · intro eq
      obtain ⟨k,hk,ek⟩ := (ker (ρ (h⁻¹ * g))).mp (by simp [eq])
      refine ⟨⟨h * k * g⁻¹, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_mul, ek, map_mul, map_inv, map_inv]
        simp
      · change (h * k * g⁻¹) • (g • o) = h • o
        rw [mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hk]
    · rintro ⟨k,e⟩
      have he : (k.val * g) • o = h • o := (mul_smul _ _ _).trans e
      rw [← atBase h, ← he, atBase, map_mul, MonoidHom.mem_ker.mp k.property, one_mul]

-- Segments use natural indices. The terminal value may repeat the initial value.
def band (f : ℕ → U) (i j : ℕ) := f '' Set.Ico i j

theorem Chain.forward (f : ℕ → U) {i j : ℕ} (le : i ≤ j)
    (inj : Set.InjOn f (Set.Ico i j))
    (step : ∀ k, i ≤ k → k < j → E (f k) (f (k+1)) 0) :
    Chain E (f i) (f j) (band f i j) 0 := by
  induction j,le using Nat.le_induction with
  | base => simpa [band] using Chain.nil (E := E) (f i)
  | succ j le ih =>
    have sub : Set.Ico i j ⊆ Set.Ico i (j+1) := fun k h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    have e := ih (inj.mono sub) (fun k a c => step k a (Nat.lt_succ_of_lt c))
    have hj : f j ∉ band f i j := by
      rintro ⟨k,hk,eq⟩
      exact hk.2.ne (inj (sub hk) ⟨le, Nat.lt_succ_self j⟩ eq)
    have split : band f i (j+1) = band f i j ∪ {f j} := by
      have h : Set.Ico i (j+1) = Set.Ico i j ∪ {j} := by
        ext k
        simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
        omega
      rw [band, h, Set.image_union, Set.image_singleton, band]
    rw [split]
    simpa only [add_zero] using e.append (Chain.edge (step j le (by omega)))
      (Set.disjoint_singleton_right.mpr hj)

theorem Chain.backward (f : ℕ → U) {i j : ℕ} (le : i ≤ j)
    (inj : Set.InjOn f (Set.Ico (i+1) (j+1)))
    (step : ∀ k, i ≤ k → k < j → E (f (k+1)) (f k) 0) :
    Chain E (f j) (f i) (band f (i+1) (j+1)) 0 := by
  induction j,le using Nat.le_induction with
  | base => simpa [band] using Chain.nil (E := E) (f i)
  | succ j le ih =>
    have sub : Set.Ico (i+1) (j+1) ⊆ Set.Ico (i+1) (j+1+1) :=
      fun k h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    have e := ih (inj.mono sub) (fun k a c => step k a (Nat.lt_succ_of_lt c))
    have hj : f (j+1) ∉ band f (i+1) (j+1) := by
      rintro ⟨k,hk,eq⟩
      exact hk.2.ne (inj (sub hk) ⟨by omega, by omega⟩ eq)
    have h : Set.Ico (i+1) (j+1+1) = insert (j+1) (Set.Ico (i+1) (j+1)) := by
      ext k
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    rw [band, h, Set.image_insert_eq]
    simpa only [zero_add, band] using Chain.cons (step j le (by omega)) e hj

/-- On a cyclic subgroup it suffices to have two choices at its first state. -/
theorem Tour.flex [CommGroup U] (a : U) (fin : IsOfFinOrder a)
    (step : ∀ i : ℕ, ∃ d, E (a ^ i) (a ^ (i+1)) d)
    {d e : ℂ} (h : E 1 a d) (k : E 1 a e) (ne : d ≠ e) : Tour E := by
  classical
  let m := orderOf a
  let f (i : ℕ) := a ^ i
  have inj : Set.InjOn f (Set.Iio m) := pow_injOn_Iio_orderOf
  have tail (i : ℕ) (le : i ≤ m) : ∃ z, Chain E (f i) (f m) (band f i m) z := by
    induction le using Nat.decreasingInduction with
    | self => exact ⟨0,by simpa [band] using Chain.nil (E := E) (f m)⟩
    | of_succ i lt ih =>
      obtain ⟨z,p⟩ := ih
      obtain ⟨w,hw⟩ := step i
      have hi : f i ∉ band f (i+1) m := by
        rintro ⟨j,hj,eq⟩
        exact (Nat.ne_of_gt hj.1) (inj hj.2 lt eq)
      have split : Set.Ico i m = insert i (Set.Ico (i+1) m) := by
        ext j
        simp only [Set.mem_Ico, Set.mem_insert_iff]
        omega
      rw [band, split, Set.image_insert_eq]
      exact ⟨w + z, Chain.cons hw p hi⟩
  obtain ⟨z,p⟩ := tail 1 fin.orderOf_pos
  have ends : f m = 1 := pow_orderOf_eq_one a
  have start : f 1 = a := pow_one a
  rw [ends,start] at p
  have fresh : (1 : U) ∉ band f 1 m := by
    rintro ⟨i,hi,eq⟩
    exact (Nat.ne_of_gt hi.1) (inj hi.2 fin.orderOf_pos (eq.trans (pow_zero a).symm))
  have cover : (Subgroup.zpowers a : Set U) = insert 1 (band f 1 m) := by
    ext x
    rw [SetLike.mem_coe, fin.mem_zpowers_iff_mem_range_orderOf, Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => exact Or.inl (pow_zero a)
      | succ i => exact Or.inr ⟨i+1,⟨by omega,Finset.mem_range.mp hi⟩,rfl⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨0,Finset.mem_range.mpr fin.orderOf_pos, pow_zero a⟩
      · exact ⟨i,Finset.mem_range.mpr hi.2,rfl⟩
  refine ⟨Subgroup.zpowers a, ?_⟩
  rw [cover]
  by_cases hz : d + z = 0
  · exact ⟨e + z,fun he => ne (add_right_cancel (hz.trans he.symm)),Chain.cons k p fresh⟩
  · exact ⟨d + z,hz,Chain.cons h p fresh⟩

end Mta
end

section
/-
Assembly of the proof of mo-440608.R2.H1 from its parts.
The orbit indexing, line forest and consequences below are adapted from the reduction mo-440608.R1.
-/

namespace Mta
open SimpleGraph MulAction Finset
open scoped Classical
universe u

private theorem finer {V : Type u} {A B : Type u} [Group A] [Group B]
    [MulAction A V] [MulAction B V]
    (h : ∀ (a : A) (x : V), ∃ b : B, b • x = a • x)
    (inf : Infinite (orbitRel.Quotient B V)) : Infinite (orbitRel.Quotient A V) := by
  let f : orbitRel.Quotient A V → orbitRel.Quotient B V :=
    Quotient.map id (by
      rintro x y ⟨a,rfl⟩
      exact h a y)
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ x,rfl⟩
  exact Infinite.of_surjective f sur

private theorem selectLayer {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (b : Base G Γ) (N : Subgroup Γ) (inf : Infinite (orbitRel.Quotient N V))
    (le : ⁅commutator Γ, commutator Γ⁆ ≤ N) :
    ∃ T : Subgroup Γ, T.Normal ∧ commutator Γ ≤ T ∧ Finite (orbitRel.Quotient T V) ∧
      Infinite (orbitRel.Quotient (commutator T) V) := by
  by_cases h : Finite (orbitRel.Quotient (commutator Γ) V)
  · refine ⟨commutator Γ, inferInstance, le_rfl, h, finer ?_ inf⟩
    rw [← Subgroup.map_subtype_commutator] at le
    intro a x
    exact ⟨⟨a.val.val, le ⟨a.val,a.property,rfl⟩⟩, rfl⟩
  · refine ⟨⊤, inferInstance, le_top, ?_, finer (B := ↥(commutator Γ)) ?_ ⟨h⟩⟩
    · have : IsPretransitive (⊤ : Subgroup Γ) V := by
        constructor
        intro x y
        obtain ⟨g,hg⟩ := b.tr x y
        exact ⟨⟨g,Subgroup.mem_top g⟩,hg⟩
      have : Subsingleton (orbitRel.Quotient (⊤ : Subgroup Γ) V) :=
        (pretransitive_iff_subsingleton_quotient _ _).mp inferInstance
      infer_instance
    · intro a x
      have ha : a.val.val ∈ commutator Γ := by
        have hm : a.val.val ∈ (commutator (⊤ : Subgroup Γ)).map (⊤ : Subgroup Γ).subtype :=
          ⟨a.val, a.property, rfl⟩
        rw [Subgroup.map_subtype_commutator] at hm
        exact hm
      exact ⟨⟨a.val.val,ha⟩,rfl⟩

private def Doubles {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c,i)) (e (c,i+1))

private theorem index_orbits {V : Type u} (f : Equiv.Perm V)
    (aper : ∀ x : V, ∀ n : ℕ, 0 < n → (f ^ n) x ≠ x) (G : SimpleGraph V)
    (step : ∀ x, G.Adj x (f x)) : Doubles G := by
  classical
  let r := Equiv.Perm.SameCycle.setoid f
  let C := Quotient r
  let π (x : V) : C := Quotient.mk r x
  let b (a : C) := Quotient.out a
  let ev (a : C × ℤ) := (f ^ a.2) (b a.1)
  have cls (a : C) (i : ℤ) : π ((f^i) (b a)) = a := by
    calc
      _ = π (b a) := Quotient.sound (Equiv.Perm.SameCycle.symm ⟨i,rfl⟩)
      _ = a := Quotient.out_eq _
  have free (x : V) {i j : ℤ} (lt : i < j) : (f^i) x ≠ (f^j) x := by
    intro eq
    let n := (j-i).toNat
    have pos : 0 < n := by dsimp [n]; omega
    have add : (n : ℤ) + i = j := by dsimp [n]; omega
    have fix : (f^n) ((f^i) x) = (f^j) x := by
      rw [← add,zpow_add,Equiv.Perm.mul_apply,zpow_natCast]
    exact aper _ n pos (fix.trans eq.symm)
  have inj : Function.Injective ev := by
    rintro ⟨a,i⟩ ⟨b',j⟩ eq
    have ab : a = b' := (cls a i).symm.trans ((congrArg π eq).trans (cls b' j))
    subst b'
    have ij : i = j := by
      rcases lt_trichotomy i j with l | e | l
      · exact (free (b a) l eq).elim
      · exact e
      · exact (free (b a) l eq.symm).elim
    subst j; rfl
  have sur : Function.Surjective ev := by
    intro x
    have same : f.SameCycle (b (π x)) x := Quotient.exact (Quotient.out_eq (π x))
    obtain ⟨i,hi⟩ := same
    exact ⟨(π x,i),hi⟩
  refine ⟨C,Equiv.ofBijective ev ⟨inj,sur⟩,?_⟩
  intro c i
  change G.Adj ((f^i) (b c)) ((f^(i+1)) (b c))
  rw [add_comm i 1,zpow_add,Equiv.Perm.mul_apply,zpow_one]
  exact step _

private def lines (C : Type u) : SimpleGraph (C × ℤ) where
  Adj x y := x.1 = y.1 ∧ (x.2+1=y.2 ∨ y.2+1=x.2)
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h => by rcases h.2 with he | he <;> omega⟩

private theorem lines_acyclic (C : Type u) : (lines C).IsAcyclic := by
  have bridge (c : C) (i : ℤ) : (lines C).IsBridge s((c,i),(c,i+1)) := by
    rw [isBridge_iff,reachable_iff_reflTransGen]
    let left (a : C × ℤ) := a.1 = c ∧ a.2 ≤ i
    have stays {a b : C × ℤ} (ha : left a)
        (edge : ((lines C).deleteEdges {s((c,i),(c,i+1))}).Adj a b) : left b := by
      obtain ⟨h,keep⟩ := deleteEdges_adj.mp edge
      obtain ⟨ab,up | down⟩ := h
      · refine ⟨ab ▸ ha.1,?_⟩
        by_contra! beyond
        have ha' := ha.2
        have eq1 : a = (c,i) := Prod.ext ha.1 (by dsimp; omega)
        have eq2 : b = (c,i+1) := Prod.ext (ab.symm.trans ha.1) (by dsimp; omega)
        exact keep (by simp [eq1,eq2])
      · exact ⟨ab.symm.trans ha.1,by have := ha.2; omega⟩
    intro reach
    have follow {v : C × ℤ} (h : Relation.ReflTransGen
        (((lines C).deleteEdges {s((c,i),(c,i+1))}).Adj) (c,i) v) : left v := by
      induction h with
      | refl => exact ⟨rfl,le_rfl⟩
      | tail _ step ih => exact stays ih step
    have bad : i+1 ≤ i := (follow reach).2
    omega
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro ⟨c,i⟩ ⟨d,j⟩ ⟨rfl,h⟩
  rcases h with eq | eq
  · change i+1=j at eq
    subst j; exact bridge c i
  · change j+1=i at eq
    subst i; rw [Sym2.eq_swap]; exact bridge c j

private theorem consequences {V : Type u} (G : SimpleGraph V) (con : G.Connected) (ds : Doubles G) :
    (∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
    ∃ (D : Type u) (j : D × ℕ ≃ V), ∀ d i, G.Adj (j (d,i)) (j (d,i+1)) := by
  obtain ⟨C,e,step⟩ := ds
  let L := (lines C).comap e.symm
  have transport (a b : C × ℤ) (h : (lines C).Adj a b) : L.Adj (e a) (e b) := by
    simpa [L,SimpleGraph.comap] using h
  have le : L ≤ G := by
    intro x y he
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective y
    change (lines C).Adj (e.symm (e (c,i))) (e.symm (e (d,j))) at he
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    obtain ⟨rfl,h | h⟩ := he
    · change i+1=j at h; subst j; exact step c i
    · change j+1=i at h; subst i; exact (step c j).symm
  obtain ⟨T,lt,tg,tree⟩ := con.exists_isTree_le_of_le_of_isAcyclic le
    ((lines_acyclic C).of_comap e.symm.toEmbedding)
  refine ⟨⟨T,tg,tree,?_⟩,?_⟩
  · intro x unique
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    have a := lt (transport (c,i) (c,i+1) ⟨rfl,Or.inl rfl⟩)
    have b := lt (transport (c,i) (c,i-1) ⟨rfl,Or.inr (by dsimp; omega)⟩)
    have eq := congrArg Prod.snd (e.injective (unique.unique a b))
    dsimp at eq; omega
  · let split : Bool × ℕ ≃ ℤ :=
      { toFun := fun x => if x.1 then (x.2 : ℤ) else Int.negSucc x.2
        invFun := fun z => match z with | .ofNat n => (true,n) | .negSucc n => (false,n)
        left_inv := by rintro ⟨b,n⟩; cases b <;> rfl
        right_inv := by rintro (n|n) <;> rfl }
    let iso := ((Equiv.prodAssoc C Bool ℕ).trans ((Equiv.refl C).prodCongr split)).trans e
    refine ⟨C × Bool,iso,?_⟩
    rintro ⟨c,b⟩ n
    cases b
    · change G.Adj (e (c,Int.negSucc n)) (e (c,Int.negSucc (n+1)))
      have eq : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      simpa only [eq] using (step c (Int.negSucc (n+1))).symm
    · exact step c n

/-- The theorem for graphs on an arbitrary infinite vertex type. -/
def Goal : Prop :=
    ∀ (V : Type u) [Infinite V] (G : SimpleGraph V),
      G.Connected →
      (∀ v, (G.neighborSet v).Finite) →
      (∀ v w, ∃ f : G ≃g G, f v = w) →
      (∃ Γ : Subgroup (G ≃g G), (∀ x y : V, ∃ g : Γ, g • x = y) ∧
        ∃ N : Subgroup Γ, N.Normal ∧ Infinite (MulAction.orbitRel.Quotient N V) ∧
          ⁅commutator Γ, commutator Γ⁆ ≤ N) →
      (∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
      (∃ (C : Type u) (e : C × ℕ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∧
      (∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)))

/-- The ten package proofs suffice for the full first branch, in every universe. -/
theorem target (layer : LayerLaw.{u}) (chars : CharLaw.{u}) (eigen : EigenLaw.{u})
    (affine : AffineLaw.{u}) (slots : SlotsLaw.{u}) (balance : BalanceLaw.{u})
    (matching : MatchLaw.{u}) (rows : RowsLaw) (turn : RowsLaw → TurnLaw.{u})
    (period : PeriodLaw.{u}) : Goal.{u} := by
  rintro V _ G con loc _ ⟨Γ,tr,N,_,inf,le⟩
  have b : Base G Γ := ⟨con,loc,tr⟩
  have fac : Factor G := by
    rcases balance G Γ b (slots G loc) with done | bal
    · exact done
    obtain ⟨T,norm,der,few,many⟩ := selectLayer b N inf le
    have : T.Normal := norm
    let o := Classical.arbitrary V
    obtain ⟨f,pf,nf,fin⟩ := chars G Γ b T o (layer G Γ b T norm few many o)
    obtain ⟨l,ρ,pl,nl,fr,eq⟩ := eigen G Γ T der f pf nf fin
    obtain ⟨p,cov,move⟩ := affine G Γ b T few l ρ pl nl fr eq o
    obtain ⟨U,grp,s,q,chart,cq,tour⟩ := turn rows G Γ b o ρ p fr cov move
    exact period G Γ b o ρ (matching G Γ b bal ρ fr) U s q chart cq tour
  obtain ⟨p,step,aper⟩ := fac
  have ds := index_orbits p aper G step
  obtain ⟨tree,rays⟩ := consequences G con ds
  exact ⟨tree,rays,ds⟩

end Mta
end

section
namespace Mta.Rows

variable {E : ℂˣ → ℂˣ → ℂ → Prop} {D : Subgroup ℂˣ} {a b r u : ℂˣ} {c : ℂ}
variable {f : ℕ → ℂˣ} {i j m : ℕ}

private theorem splitFirst (inj : Set.InjOn f (Set.Iio m)) (lt : i < m) :
    f i ∉ band f (i+1) m ∧ band f i m = insert (f i) (band f (i+1) m) := by
  constructor
  · rintro ⟨k,hk,e⟩
    exact (Nat.ne_of_gt hk.1) (inj hk.2 lt e)
  · have h : Set.Ico i m = insert i (Set.Ico (i+1) m) := by
      ext k
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    rw [band, h, Set.image_insert_eq]
    rfl

private theorem merge (f : ℕ → ℂˣ) (l : i ≤ j) (r : j ≤ m) :
    band f i j ∪ band f j m = band f i m := by
  rw [band, band, ← Set.image_union, Set.Ico_union_Ico_eq_Ico l r]
  rfl

private theorem separate (inj : Set.InjOn f (Set.Iio m)) (le : j ≤ m) :
    Disjoint (band f i j) (band f j m) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,e⟩
  exact (Nat.ne_of_gt (hk.2.trans_le hl.1)) (inj hl.2 (hk.2.trans_le le) e)

private theorem finishRow (inj : Set.InjOn f (Set.Iio m)) (lt : i < m)
    (step : ∀ k, E (f k) (f (k+1)) 0) {v : ℂˣ} {e : ℂ} (last : E (f (m-1)) v e) :
    Chain E (f i) v (band f i m) e := by
  have p := Chain.forward f (show i ≤ m-1 by omega)
    (inj.mono (fun k hk => show k < m from lt_of_lt_of_le hk.2 (Nat.sub_le _ _)))
    (fun k _ _ => step k)
  have fresh : f (m-1) ∉ band f i (m-1) := by
    rintro ⟨k,hk,h⟩
    exact hk.2.ne (inj (show k < m by have := hk.2; omega) (show m-1 < m by omega) h)
  have split : Set.Ico i m = Set.Ico i (m-1) ∪ {m-1} := by
    ext k
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [band, split, Set.image_union, Set.image_singleton]
  simpa only [zero_add, band] using
    p.append (Chain.edge last) (Set.disjoint_singleton_right.mpr fresh)

-- Replace one horizontal step by a passage through the other rows.
private theorem splice (inj : Set.InjOn f (Set.Iio m)) (lt : j+1 < m)
    (step : ∀ k, E (f k) (f (k+1)) 0) {T : Set ℂˣ} (sep : Disjoint (band f 0 m) T)
    {d : ℂ} (bridge : Chain E (f j) (f (j+1)) (insert (f j) T) d)
    {v : ℂˣ} {e : ℂ} (last : E (f (m-1)) v e) :
    Chain E (f 0) v (band f 0 m ∪ T) (d + e) := by
  have lj : j < m := by omega
  obtain ⟨fresh,eq⟩ := splitFirst inj lj
  have start := Chain.forward f (Nat.zero_le j)
    (inj.mono (fun _ h => h.2.trans lj)) (fun k _ _ => step k)
  have tail := finishRow inj lt step last
  have sub (k) : band f k m ⊆ band f 0 m :=
    Set.image_mono fun x hx => ⟨Nat.zero_le x,hx.2⟩
  have mid := bridge.append tail (Set.disjoint_insert_left.mpr
    ⟨fresh,(sep.mono_left (sub _)).symm⟩)
  rw [Set.insert_union, Set.union_comm T, ← Set.insert_union, ← eq] at mid
  have sub' : band f 0 j ⊆ band f 0 m :=
    Set.image_mono fun _ hx => ⟨hx.1,hx.2.trans lj⟩
  have p := start.append mid (Set.disjoint_union_right.mpr
    ⟨separate inj lj.le, sep.mono_left sub'⟩)
  rwa [zero_add, ← Set.union_assoc, merge f (Nat.zero_le _) lj.le] at p

private theorem powers {Q : Type} [Group Q] {x y : Q} (fin : IsOfFinOrder x) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : ℕ, k < orderOf x ∧ y = x ^ k := by
  classical
  rw [fin.mem_zpowers_iff_mem_range_orderOf, Finset.mem_image]
  simp only [Finset.mem_range]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private structure Moves (D : Subgroup ℂˣ) (E : ℂˣ → ℂˣ → ℂ → Prop) (a b : ℂˣ) (c : ℂ) : Prop where
  ha : a ∈ D
  hb : b ∈ D
  hc : c ≠ 0
  rev : ∀ x y d, E x y d → E y x (-d)
  hor : ∀ x ∈ D, E x (x * a) 0
  vert : ∀ x ∈ D, E x (x * b) ((x : ℂ) * c)

private theorem single (h : Moves D E a b c) (fin : IsOfFinOrder a)
    (ha : a ^ 2 ≠ 1) (hb : b ≠ 1) (mem : b ∈ Subgroup.zpowers a) : Tour E := by
  obtain ⟨k,lk,rfl⟩ := (powers fin).mp mem
  have pos : 1 ≤ k := Nat.pos_of_ne_zero fun e => hb (by rw [e,pow_zero])
  let f (i : ℕ) := a ^ i
  let m := orderOf a
  have inj : Set.InjOn f (Set.Iio m) := pow_injOn_Iio_orderOf
  have step (i) : E (f i) (f (i+1)) 0 := by
    simpa only [f,pow_succ] using h.hor _ (D.pow_mem h.ha i)
  have back := Chain.backward f pos (inj.mono (fun _ hx => hx.2.trans_le lk))
    (fun i _ _ => by simpa only [neg_zero] using h.rev _ _ _ (step i))
  have jump : E (f 1) (f (k+1)) ((a : ℂ) * c) := by
    simpa only [f,pow_succ',pow_zero,mul_one] using h.vert a h.ha
  have inj' : Set.InjOn f (Set.Iio (k+1)) :=
    inj.mono (Set.Iio_subset_Iio (show k+1 ≤ m from lk))
  have mid := back.append (Chain.edge jump)
    (Set.disjoint_singleton_right.mpr (splitFirst inj' (show 1 < k+1 by omega)).1)
  rw [Set.union_singleton, ← (splitFirst inj' (show 1 < k+1 by omega)).2, zero_add] at mid
  have tail := Chain.forward f (show k+1 ≤ m from lk)
    (inj.mono (fun _ hx => hx.2)) (fun i _ _ => step i)
  have rest := mid.append tail (separate inj lk)
  rw [merge f (show 1 ≤ k+1 by omega) (show k+1 ≤ m from lk),add_zero] at rest
  have first : E (f 0) (f k) c := by simpa [f] using h.vert 1 D.one_mem
  have tour := Chain.cons first rest (splitFirst inj fin.orderOf_pos).1
  have all : (Subgroup.zpowers a : Set ℂˣ) = insert (f 0) (band f 1 m) := by
    have full : (Subgroup.zpowers a : Set ℂˣ) = band f 0 m := by
      ext x
      simp only [SetLike.mem_coe, powers fin, band, Set.mem_image, Set.mem_Ico,
        Nat.zero_le, true_and, f, m]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    rw [full,(splitFirst inj fin.orderOf_pos).2]
  refine ⟨Subgroup.zpowers a, c + (a : ℂ) * c, ?_, ?_⟩
  · rw [← one_add_mul]
    refine mul_ne_zero (fun e => ha (Units.ext ?_)) h.hc
    have neg : (a : ℂ) = -1 := eq_neg_of_add_eq_zero_right e
    simp [neg]
  · rw [all]
    simpa only [f,m,pow_zero,pow_orderOf_eq_one] using tour

variable {Q : Type} [Group Q] {π : ℂˣ →* Q}

private def strip (π : ℂˣ →* Q) (w q : Q) (n : ℕ) : Set ℂˣ :=
  {v | ∃ i : ℕ, i < n ∧ π v = w * q ^ i}

private theorem splitStrip (π : ℂˣ →* Q) (w q : Q) {n : ℕ} (le : n+1 ≤ orderOf q) :
    strip π w q (n+1) = {v | π v = w} ∪ strip π (w*q) q n ∧
    Disjoint {v | π v = w} (strip π (w*q) q n) := by
  constructor
  · ext v
    constructor
    · rintro ⟨_|i,hi,h⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨i,by omega,by simpa only [pow_succ',mul_assoc] using h⟩
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨0,by omega,by rw [pow_zero,mul_one]; exact h⟩
      · exact ⟨i+1,by omega,by rw [pow_succ',← mul_assoc]; exact h⟩
  · apply Set.disjoint_left.mpr
    rintro v (hv : π v = w) ⟨i,hi,h⟩
    have eq : q ^ 0 = q ^ (i+1) := by
      apply mul_left_cancel (a := w)
      rw [pow_zero,mul_one,pow_succ',← mul_assoc,← h,hv]
    have inj : Set.InjOn (fun j : ℕ => q ^ j) (Set.Iio (orderOf q)) := pow_injOn_Iio_orderOf
    exact (Nat.succ_ne_zero i) (inj (show i+1 < orderOf q by omega)
      (show 0 < orderOf q by omega) eq.symm)

private theorem fullRow (u : ℂˣ) (ker : π.ker = Subgroup.zpowers r) (fin : IsOfFinOrder r) :
    band (fun i : ℕ => u * r ^ i) 0 (orderOf r) = {v | π v = π u} := by
  ext v
  have eq : π v = π u ↔ u⁻¹ * v ∈ Subgroup.zpowers r := by
    rw [← ker, MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,eq_comm]
  rw [Set.mem_ofPred_eq,eq,powers fin]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk.2,inv_mul_cancel_left _ _⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,⟨Nat.zero_le _,hk⟩,by change u * r ^ k = v; rw [← h,mul_inv_cancel_left]⟩

private theorem flipMoves (h : Moves D E r b c) : Moves D E r⁻¹ b c := by
  refine ⟨D.inv_mem h.ha,h.hb,h.hc,h.rev,?_,h.vert⟩
  intro x hx
  simpa only [inv_mul_cancel_right,neg_zero] using
    h.rev _ _ _ (h.hor _ (D.mul_mem hx (D.inv_mem h.ha)))

private def changeAt (u r : ℂˣ) (c : ℂ) (j : ℕ) : ℂ :=
  ((u * r ^ j : ℂˣ) : ℂ) * (1 - (r : ℂ)) * c

private theorem choice (u : ℂˣ) (big : 2 < orderOf r) (hc : c ≠ 0) (z : ℂ) :
    ∃ j : ℕ, j ≤ 1 ∧ changeAt u r c j ≠ z := by
  by_cases h : changeAt u r c 0 = z
  · refine ⟨1,le_rfl,?_⟩
    have ne : (r : ℂ) ≠ 1 := fun e => by
      have he := orderOf_eq_one_iff.mpr (show r = 1 from Units.ext e)
      omega
    rw [← h]
    simp only [changeAt, pow_zero, mul_one, pow_one, Units.val_mul]
    intro eq
    exact ne (mul_left_cancel₀ u.ne_zero
      ((mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (mul_right_cancel₀ hc eq)).trans
        (mul_one (u : ℂ)).symm))
  · exact ⟨0,Nat.zero_le _,h⟩

private theorem rowData (h : Moves D E r b c) (big : 2 < orderOf r) (hu : u ∈ D) :
    let f (i : ℕ) := u * r ^ i
    Set.InjOn f (Set.Iio (orderOf r)) ∧ (∀ k, E (f k) (f (k+1)) 0) ∧
      f (orderOf r - 1) = u * r⁻¹ := by
  refine ⟨fun _ hi _ hj eq => pow_injOn_Iio_orderOf hi hj (mul_left_cancel eq),?_,?_⟩
  · intro k
    simpa only [pow_succ,mul_assoc] using h.hor _ (D.mul_mem hu (D.pow_mem h.ha k))
  · apply mul_right_cancel (b := r)
    simp only [mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ orderOf r by omega),
      pow_orderOf_eq_one,inv_mul_cancel]

-- The final edge is supplied by the caller. It counts the omitted endpoint once.
private theorem traverse (b : ℂˣ) (c : ℂ) (π : ℂˣ →* Q) (n : ℕ)
    (le : n+1 ≤ orderOf (π b)) (h : Moves D E r b c) (big : 2 < orderOf r)
    (ker : π.ker = Subgroup.zpowers r) (hu : u ∈ D) (z : ℂ) :
    ∃ d : ℂ, (n = 0 → d = 0) ∧ (0 < n → d ≠ z) ∧
      ∀ v e, E (u * r⁻¹) v e → Chain E u v (strip π (π u) (π b) (n+1)) (d + e) := by
  induction n generalizing r u z with
  | zero =>
    refine ⟨0,fun _ => rfl,by omega,?_⟩
    intro v e last
    let f (i : ℕ) := u * r ^ i
    have data : Set.InjOn f (Set.Iio (orderOf r)) ∧ (∀ k, E (f k) (f (k+1)) 0) ∧
        f (orderOf r - 1) = u * r⁻¹ := rowData h big hu
    obtain ⟨inj,step,stop⟩ := data
    rw [← stop] at last
    have eq : strip π (π u) (π b) 1 = band f 0 (orderOf r) := by
      rw [fullRow u ker (orderOf_pos_iff.mp (by omega))]
      ext x
      simp [strip]
    rw [eq,zero_add]
    simpa only [f,pow_zero,mul_one] using finishRow inj (show 0 < orderOf r by omega) step last
  | succ n ih =>
    let f (i : ℕ) := u * r ^ i
    have data : Set.InjOn f (Set.Iio (orderOf r)) ∧ (∀ k, E (f k) (f (k+1)) 0) ∧
        f (orderOf r - 1) = u * r⁻¹ := rowData h big hu
    obtain ⟨inj,step,stop⟩ := data
    have mem (k) : f k ∈ D := D.mul_mem hu (D.pow_mem h.ha k)
    have proj (k) : π (f k) = π u := by
      have hr : π r = 1 := MonoidHom.mem_ker.mp (ker.symm ▸ Subgroup.mem_zpowers r)
      simp [f,hr]
    obtain ⟨j,hj,avoid⟩ := choice u big h.hc z
    obtain ⟨d,base,avoid',path⟩ := ih (by omega) (flipMoves h)
      (by rw [orderOf_inv]; exact big) (by rw [Subgroup.zpowers_inv]; exact ker)
      (D.mul_mem (mem j) h.hb) (z - changeAt u r c j)
    refine ⟨d + changeAt u r c j, by omega, fun _ => ?_, ?_⟩
    · by_cases hn : n = 0
      · rwa [base hn,zero_add]
      · exact fun e => avoid' (Nat.pos_of_ne_zero hn) (eq_sub_iff_add_eq.mpr e)
    intro v e last
    have ret := h.rev _ _ _ (h.vert _ (mem (j+1)))
    have endpt : f j * b * (r⁻¹)⁻¹ = f (j+1) * b := by
      rw [inv_inv,mul_right_comm]
      simp only [f,pow_succ,mul_assoc]
    rw [← endpt] at ret
    have inside := path _ _ ret
    rw [map_mul,proj] at inside
    obtain ⟨cover,sep⟩ := splitStrip π (π u) (π b) le
    rw [← fullRow u ker (orderOf_pos_iff.mp (by omega))] at cover sep
    have fresh : f j ∉ strip π (π u * π b) (π b) (n+1) :=
      Set.disjoint_left.mp sep ⟨j,⟨Nat.zero_le _,by omega⟩,rfl⟩
    have bridge := Chain.cons (h.vert _ (mem j)) inside fresh
    rw [← stop] at last
    have p := splice inj (show j+1 < orderOf r by omega) step sep bridge last
    have delta : (f j : ℂ) * c + (d + -((f (j+1) : ℂ) * c)) = d + changeAt u r c j := by
      simp only [changeAt,f,pow_succ,Units.val_mul]
      ring
    rw [delta,show f 0 = u by simp [f]] at p
    rw [cover]
    exact p

private theorem several (h : Moves D E a b c) (big : 2 < orderOf a)
    (mem : b ∉ Subgroup.zpowers a) (π : ℂˣ →* Q) (ker : π.ker = Subgroup.zpowers a)
    (fb : IsOfFinOrder (π b)) : Tour E := by
  have two : 1 < orderOf (π b) := by
    have p := fb.orderOf_pos
    have ne : orderOf (π b) ≠ 1 :=
      fun e => mem (ker ▸ (MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp e) : b ∈ π.ker))
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show orderOf (π b) ≠ 0 by omega)
  obtain ⟨d,_,nz,path⟩ := traverse b c π n hn.ge h big ker D.one_mem 0
  have last : E (1 * a⁻¹) 1 0 := by
    simpa using h.hor _ (D.inv_mem h.ha)
  have p := path 1 0 last
  rw [add_zero,← show orderOf (π b) = n+1 from hn,map_one] at p
  refine ⟨(Subgroup.zpowers (π b)).comap π,d,nz (by omega),?_⟩
  have cover : ((Subgroup.zpowers (π b)).comap π : Set ℂˣ) =
      strip π 1 (π b) (orderOf (π b)) := by
    ext x
    simp only [strip,Set.mem_ofPred_eq,SetLike.mem_coe,Subgroup.mem_comap,powers fb,one_mul]
  rwa [cover]

private theorem finiteOrder {G : Type} [Group G] {H : Subgroup G}
    (fin : (H : Set G).Finite) {x : G} (hx : x ∈ H) : IsOfFinOrder x := by
  let : Finite H := fin.to_subtype
  exact H.subtype.isOfFinOrder (x := ⟨x,hx⟩) (isOfFinOrder_of_finite _)

private theorem largeOrder {G : Type} [Group G] {x : G}
    (fin : IsOfFinOrder x) (ne : x ^ 2 ≠ 1) : 2 < orderOf x := by
  have p := fin.orderOf_pos
  have h1 : orderOf x ≠ 1 := fun e => ne (by rw [orderOf_eq_one_iff.mp e,one_pow])
  have h2 : orderOf x ≠ 2 := fun e => ne (by rw [← e,pow_orderOf_eq_one])
  omega

private theorem projection {G : Type} [CommGroup G] (A : Subgroup G) :
    ∃ (Q : Type) (_ : Group Q) (π : G →* Q), π.ker = A :=
  ⟨G ⧸ A, inferInstance, QuotientGroup.mk' A, QuotientGroup.ker_mk' A⟩

theorem rows : RowsLaw := by
  intro D hD E a b c ha hb ha2 hb1 hc rev hor vert
  have h : Moves D E a b c := ⟨ha,hb,hc,rev,hor,vert⟩
  have fin := finiteOrder hD ha
  by_cases mem : b ∈ Subgroup.zpowers a
  · exact single h fin ha2 hb1 mem
  obtain ⟨Q,inst,π,ker⟩ := projection (Subgroup.zpowers a)
  exact several h (largeOrder fin ha2) mem π ker (π.isOfFinOrder (finiteOrder hD hb))

end Mta.Rows
end

section
namespace Mta.Slots
open Function Finset
universe u

variable {V : Type u} {G : SimpleGraph V}

-- On opposite colors use the permutation and its inverse.
private theorem pairColor {α : Type u} (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (c : α → Prop) (opp : ∀ x y, R x y → (c x ↔ ¬c y))
    (p : Equiv.Perm α) (edge : ∀ x, R x (p x)) :
    ∃ m : α → α, Involutive m ∧ ∀ x, R x (m x) := by
  classical
  have back (x) : R x (p.symm x) := sym _ _ (by simpa using edge (p.symm x))
  refine ⟨fun x => if c x then p x else p.symm x, ?_, ?_⟩
  · intro x
    by_cases h : c x
    · simp [h, (opp _ _ (edge x)).mp h]
    · have h' : c (p.symm x) := by simpa using (opp _ _ (sym _ _ (back x))).mpr h
      simp [h,h']
  · intro x
    dsimp only
    split
    · exact edge x
    · exact back x

-- Double counting the common mass on a finite set and its neighbors gives Hall.
private theorem hallMass {α : Type u} (w : α → α → ℕ) (sym : ∀ x y, w x y = w y x)
    {k : ℕ} (hk : 0 < k)
    (mass : ∀ x, ∃ s : Finset α, (∀ y, w x y ≠ 0 → y ∈ s) ∧ ∑ y ∈ s, w x y = k) :
    ∃ p : Equiv.Perm α, ∀ x, w x (p x) ≠ 0 := by
  classical
  choose s cover total using mass
  let N (x) := (s x).filter (fun y => w x y ≠ 0)
  have bound (x) (u : Finset α) : ∑ y ∈ u, w x y ≤ k := by
    rw [← total x, sum_subset (subset_union_right (s₁ := u) (s₂ := s x))
      (f := w x) (fun y _ h => not_ne_iff.mp fun hn => h (cover x y hn))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have hall (u : Finset α) : u.card ≤ (u.biUnion N).card := by
    let v := u.biUnion N
    apply le_of_mul_le_mul_right _ hk
    calc
      u.card * k = ∑ x ∈ u, ∑ y ∈ v, w x y := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro x hx
        have a : (∑ y ∈ N x, w x y) = k := by
          rw [← total x]
          exact sum_subset (filter_subset _ _) fun y hy h =>
            not_ne_iff.mp fun hn => h (mem_filter.mpr ⟨hy,hn⟩)
        rw [← a]
        exact sum_subset (fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)
          (fun y _ h => not_ne_iff.mp fun hn => h (mem_filter.mpr ⟨cover x y hn,hn⟩))
      _ ≤ v.card * k := by
        rw [sum_comm,← smul_eq_mul,← sum_const]
        exact sum_le_sum fun y _ => (sum_congr rfl (fun x _ => sym x y)).le.trans (bound y u)
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have step (x) := (mem_filter.mp (he x)).2
  obtain ⟨g,b,e⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hf
    (fun x y => w x y ≠ 0) step (fun x => (sym _ _).trans_ne (step x))
  exact ⟨Equiv.ofBijective g b,e⟩

private theorem noReturn (p : Equiv.Perm V)
    (escape : ∀ U : Finset V, U.Nonempty →
      ∃ x ∈ U, p x ∉ U ∨ p.symm x ∉ U) :
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
  classical
  intro x n hn ret
  let f (i : ℕ) := (p ^ i) x
  let U := (range n).image f
  have step (i) : p (f i) = f (i+1) := by simp [f,pow_succ']
  have ends : f n = f 0 := by simpa [f] using ret
  have mem (i) (hi : i < n) : f i ∈ U := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  obtain ⟨z,hz,h⟩ := escape U ⟨_,mem 0 hn⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have lt := mem_range.mp hi
  rcases h with h | h
  · apply h
    rw [step]
    rcases lt_or_eq_of_le (show i+1 ≤ n by omega) with l | e
    · exact mem _ l
    · rw [e,ends]; exact mem _ hn
  · apply h
    have prev (j) : p.symm (f (j+1)) = f j := by rw [← step, p.symm_apply_apply]
    cases i with
    | succ j => rw [prev]; exact mem _ (by omega)
    | zero =>
      rw [← ends, show n = (n-1)+1 by omega,prev]
      exact mem _ (by omega)

private structure Regular (G : SimpleGraph V) (S : V → V → Prop) : Prop where
  sym : ∀ ⦃x y⦄, S x y → S y x
  adj : ∀ ⦃x y⦄, S x y → G.Adj x y
  deg : ∀ x, (row S x).ncard = 2

private def Seal (G : SimpleGraph V) : Prop :=
  ∀ S : V → V → Prop, Regular G S →
    (∀ U : Finset V, U.Nonempty → ∃ x ∈ U, ∃ y, S x y ∧ y ∉ U) → Factor G

variable {S : V → V → Prop}

private theorem Regular.hit (reg : Regular G S) (x : V) : ∃ y, S x y :=
  Set.nonempty_of_ncard_ne_zero (s := row S x) (by rw [reg.deg]; decide)

private theorem otherNeighbor (reg : Regular G S) (x a : V) (ha : S x a) :
    ∃ b, S x b ∧ b ≠ a ∧ ∀ c, S x c → c ≠ a → c = b := by
  have one : (row S x \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show a ∈ row S x from ha), reg.deg]
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp one
  have mem : b ∈ row S x \ {a} := by rw [hb]; exact Set.mem_singleton _
  refine ⟨b, mem.1, mem.2, fun c hc ne => ?_⟩
  have h : c ∈ row S x \ {a} := ⟨hc, ne⟩
  rw [hb] at h
  exact h

-- Removing x leaves at most one internal edge whose orientation we must respect.
private theorem orientFinite (reg : Regular G S)
    (escape : ∀ U : Finset V, U.Nonempty → ∃ x ∈ U, ∃ y, S x y ∧ y ∉ U)
    (U : Finset V) :
    ∃ f : V → V, (∀ x, S x (f x)) ∧
      ∀ x ∈ U, ∀ y ∈ U, S x y → (f x = y ↔ f y ≠ x) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx, a, ha, out⟩ := escape U hU
      obtain ⟨b, hb, ne, uniq⟩ := otherNeighbor reg x a ha
      obtain ⟨f, edge, ok⟩ := ih _ (erase_ssubset hx)
      let g (y : V) := if y = x then (if f b = x then a else b) else f y
      have atX (y) (hy : y ∈ U) (h : S x y) : g x = y ↔ g y ≠ x := by
        have e := uniq y h (fun eq => out (eq ▸ hy))
        subst y
        have bx : b ≠ x := (reg.adj hb).ne.symm
        by_cases eq : f b = x <;> simp [g, bx, eq, ne.symm]
      refine ⟨g, ?_, ?_⟩
      · intro y
        by_cases e : y = x
        · subst y
          simp only [g, if_true]
          split <;> assumption
        · simpa only [g, if_neg e] using edge y
      · intro u hu v hv huv
        by_cases eu : u = x
        · subst u; exact atX v hv huv
        by_cases ev : v = x
        · subst v; exact iff_not_comm.mp (atX u hu (reg.sym huv))
        simpa only [g, if_neg eu, if_neg ev] using
          ok u (mem_erase.mpr ⟨eu, hu⟩) v (mem_erase.mpr ⟨ev, hv⟩) huv
    · choose f hf using reg.hit
      exact ⟨f, hf, fun x hx => (hU ⟨x, hx⟩).elim⟩

private theorem sealOfLoc (loc : ∀ x, (G.neighborSet x).Finite) : Seal G := by
  classical
  intro S reg escape
  choose m edge ok using orientFinite reg escape
  -- Rado selection preserves the orientation rule on each pair.
  let : ∀ x, Finite ↥(row S x) := fun x =>
    ((loc x).subset (show row S x ⊆ G.neighborSet x from fun _ h => reg.adj h)).to_subtype
  obtain ⟨f, agree⟩ := Finset.rado_selection (β := fun x => ↥(row S x))
    (fun U x => ⟨m U x, edge U x⟩)
  let p (x) := (f x).val
  have dir (x y) (h : S x y) : p x = y ↔ p y ≠ x := by
    obtain ⟨U, sub, eq⟩ := agree {x, y}
    have hx : x ∈ ({x, y} : Finset V) := by simp
    have hy : y ∈ ({x, y} : Finset V) := by simp
    unfold p
    rw [eq x hx, eq y hy]
    exact ok U x (sub hx) y (sub hy) h
  have step (x) : S x (p x) := (f x).property
  -- The unchosen neighbor is precisely the predecessor.
  choose q back ne uniq using fun x => otherNeighbor reg x (p x) (step x)
  have left : LeftInverse q p := fun x =>
    (uniq (p x) x (reg.sym (step x)) ((dir x _ (step x)).mp rfl).symm).symm
  have right : RightInverse q p := fun x => (dir _ _ (reg.sym (back x))).mpr (ne x).symm
  let e : Equiv.Perm V := ⟨p, q, left, right⟩
  refine ⟨e, fun x => reg.adj (step x), noReturn e ?_⟩
  intro U hU
  obtain ⟨x, hx, y, h, out⟩ := escape U hU
  refine ⟨x, hx, ?_⟩
  change p x ∉ U ∨ q x ∉ U
  by_cases eq : y = p x
  · exact Or.inl (eq ▸ out)
  · exact Or.inr (uniq x y h eq ▸ out)

variable {R : V → V → Prop} {a b : ℕ}

-- False is mandatory, true is free. Only a free slot can receive an arc.
private def linked (R : V → V → Prop) (s t : V × Bool) : Prop :=
  (R s.1 t.1 ∧ t.2 = true) ∨ (R t.1 s.1 ∧ s.2 = true)

private noncomputable def weight (R : V → V → Prop) (a b : ℕ) (s t : V × Bool) : ℕ := by
  classical
  exact (if R s.1 t.1 ∧ t.2 = true then (if s.2 then a-b else a+b) else 0) +
        (if R t.1 s.1 ∧ s.2 = true then (if t.2 then a-b else a+b) else 0)

private theorem supported {s t : V × Bool} (e : weight R a b s t ≠ 0) : linked R s t := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  simp [weight, h₁, h₂] at e

private theorem count_on (C : Finset V) (P : V → Prop) [DecidablePred P]
    (sub : ∀ y, P y → y ∈ C) (k : ℕ) :
    (∑ y ∈ C, if P y then k else 0) = {y | P y}.ncard * k := by
  have eq : {y | P y} = ↑(C.filter P) := by
    ext y
    exact (mem_filter.trans (and_iff_right_of_imp (sub y))).symm
  rw [← sum_filter, sum_const, smul_eq_mul, eq, Set.ncard_coe_finset]

private theorem slot_perm (loc : ∀ x, (G.neighborSet x).Finite) (hb : 0 < b) (lt : b < a)
    (adj : ∀ x y, R x y → G.Adj x y)
    (out : ∀ x, (row R x).ncard = a) (inc : ∀ x, {y | R y x}.ncard = b) :
    ∃ p : Equiv.Perm (V × Bool), ∀ s, linked R s (p s) := by
  classical
  have mass (s : V × Bool) : ∃ U : Finset (V × Bool),
      (∀ t, weight R a b s t ≠ 0 → t ∈ U) ∧ ∑ t ∈ U, weight R a b s t = a * (a+b) := by
    obtain ⟨x,i⟩ := s
    let C := (loc x).toFinset
    have fwd (y) (e : R x y) : y ∈ C := (loc x).mem_toFinset.mpr (adj x y e)
    have rev (y) (e : R y x) : y ∈ C := (loc x).mem_toFinset.mpr (adj y x e).symm
    refine ⟨C ×ˢ univ, ?_, ?_⟩
    · intro t e
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      rcases supported e with h | h
      · exact fwd _ h.1
      · exact rev _ h.1
    · have fw (k : ℕ) : (∑ y ∈ C, if R x y then k else 0) = a * k :=
        (count_on C (R x) fwd k).trans (congrArg (· * k) (out x))
      have rv (k : ℕ) : (∑ y ∈ C, if R y x then k else 0) = b * k :=
        (count_on C (fun y => R y x) rev k).trans (congrArg (· * k) (inc x))
      cases i
      · simp [sum_product, weight, fw]
      · simp [sum_product, weight, sum_add_distrib, fw, rv]
        rw [mul_add b, ← add_assoc, ← add_mul, mul_comm (a+b), ← add_mul,
            Nat.sub_add_cancel lt.le]
  have ha := hb.trans lt
  obtain ⟨p,hp⟩ := hallMass (weight R a b) (fun _ _ => add_comm _ _)
    (Nat.mul_pos ha (Nat.add_pos_left ha b)) mass
  exact ⟨p,fun s => supported (hp s)⟩

private theorem slot_pair (h : V → ℤ) (step : ∀ x y, R x y → h y = h x + 1)
    (p : Equiv.Perm (V × Bool)) (hp : ∀ s, linked R s (p s)) :
    ∃ m : V × Bool → V × Bool, Involutive m ∧ ∀ s, linked R s (m s) := by
  refine pairColor (linked R) (fun _ _ e => Or.symm e) (fun s => h s.1 % 2 = 0) ?_ p hp
  intro s t e
  rcases e with ⟨e,_⟩ | ⟨e,_⟩
  · have := step _ _ e
    omega
  · have := step _ _ e
    omega

private theorem project_pair (hs : Seal G) (adj : ∀ x y, R x y → G.Adj x y)
    (h : V → ℤ) (step : ∀ x y, R x y → h y = h x + 1)
    (m : V × Bool → V × Bool) (inv : Involutive m) (edge : ∀ s, linked R s (m s)) :
    Factor G := by
  let n (x : V) (i : Bool) := (m (x,i)).1
  have up (x) : R x (n x false) ∧ (m (x,false)).2 = true := by
    simpa [linked,n] using edge (x,false)
  -- A second mate at the same vertex would reuse the free slot or point back down.
  have diff (x) : n x false ≠ n x true := by
    intro eq
    rcases edge (x,true) with e | e
    · have same := inv.injective (show m (x,false) = m (x,true) from
        Prod.ext eq ((up x).2.trans e.2.symm))
      cases same
    · have f : h (n x false) = h x + 1 := step _ _ (up x).1
      have g : h x = h (n x true) + 1 := step _ _ e.1
      rw [eq] at f
      omega
  let S : V → V → Prop := fun x y => ∃ i, n x i = y
  refine hs S ⟨?_,?_,?_⟩ ?_
  · rintro x y ⟨i,rfl⟩
    refine ⟨(m (x,i)).2, ?_⟩
    exact congrArg Prod.fst (inv (x,i))
  · rintro x y ⟨i,rfl⟩
    rcases edge (x,i) with e | e
    · exact adj _ _ e.1
    · exact (adj _ _ e.1).symm
  · intro x
    have eq : row S x = {n x false, n x true} := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        cases i <;> simp
      · rintro (rfl | h)
        · exact ⟨false,rfl⟩
        · exact ⟨true,(Set.mem_singleton_iff.mp h).symm⟩
    rw [eq, Set.ncard_pair (diff x)]
  · intro U hu
    obtain ⟨x,hx,maximal⟩ := U.exists_max_image h hu
    refine ⟨x,hx,n x false,⟨false,rfl⟩,?_⟩
    intro mem
    have le := maximal _ mem
    rw [step _ _ (up x).1] at le
    omega

theorem slots : SlotsLaw := by
  intro V G loc R a b hb lt adj out inc h step
  obtain ⟨p,hp⟩ := slot_perm loc hb lt adj out inc
  obtain ⟨m,inv,edge⟩ := slot_pair h step p hp
  exact project_pair (sealOfLoc loc) adj h step m inv edge

end Mta.Slots
end

section
namespace Mta.Period
open SimpleGraph MulAction Function

universe u
variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    {o : V} {ρ : Γ →* ℂˣ} {U : Type} {s : V → U} {p : V → ℂ}

private theorem liftStep [CommGroup U] (chart : Chart ρ o s) (matchρ : Matched ρ)
    (cov : Covariant ρ p) {i j : U} {d : ℂ} (edge : Step G s p i j d) :
    ∃ m : V → V, Set.BijOn m (s ⁻¹' {i}) (s ⁻¹' {j}) ∧
      ∀ x, s x = i → G.Adj x (m x) ∧ p (m x) = p x + d := by
  obtain ⟨x,y,e,rfl,rfl,rfl⟩ := edge
  obtain ⟨m,bij,arc⟩ := matchρ x y e
  have fiber (a : V) : s ⁻¹' {s a} = orbit ρ.ker a :=
    Set.ext fun b => chart.fiber a b
  refine ⟨m, by rwa [fiber, fiber], ?_⟩
  intro v hv
  obtain ⟨k,hx,hy⟩ := arc v ((chart.fiber x v).mp hv)
  have adj : G.Adj (k • x) (k • y) := k.val.val.map_adj_iff.mpr e
  have delta : p (k • y) - p (k • x) = p y - p x := by
    have h := cov k.val x y
    rw [MonoidHom.mem_ker.mp k.property, Units.val_one, one_mul] at h
    exact h
  rw [hx,hy] at adj delta
  exact ⟨adj, sub_eq_iff_eq_add'.mp delta⟩

private theorem combine {f : V → V} {a b c d : Set V}
    (h : Set.BijOn f a b) (k : Set.BijOn f c d) (src : Disjoint a c)
    (dst : Disjoint b d) : Set.BijOn f (a ∪ c) (b ∪ d) := by
  apply h.union k
  refine (Set.injOn_union src).mpr ⟨h.injOn,k.injOn,?_⟩
  intro x hx y hy eq
  exact Set.disjoint_left.mp dst (eq ▸ h.mapsTo hx : f y ∈ b) (k.mapsTo hy)

-- The tail is open even when the whole chain closes. Its iterate rules apply
-- to any extension, so prepending an edge leaves them available unchanged.
private theorem liftChain [CommGroup U] (chart : Chart ρ o s) (matchρ : Matched ρ)
    (cov : Covariant ρ p) {i j : U} {A : Set U} {z : ℂ}
    (path : Chain (Step G s p) i j A z) (ends : j ∈ A → j = i) :
    ∃ (B : Set U) (f : V → V) (k : ℕ),
      insert i B = insert j A ∧ (i ∈ B ↔ j ∈ A) ∧
      Set.BijOn f (s ⁻¹' A) (s ⁻¹' B) ∧ (∀ x, s x ∈ A → G.Adj x (f x)) ∧
      ∀ F : V → V, Set.EqOn f F (s ⁻¹' A) →
        (∀ x, s x ∈ A → ∃ n : ℕ, s (F^[n] x) = j) ∧
        ∀ x, s x = i → s (F^[k] x) = j ∧ p (F^[k] x) = p x + z := by
  classical
  induction path with
  | nil i =>
    refine ⟨∅,id,0,rfl,Iff.rfl,?_,?_,?_⟩
    · simpa only [Set.preimage_empty] using Set.bijOn_empty (id : V → V)
    · exact fun _ h => h.elim
    · exact fun _ _ => ⟨fun _ h => h.elim, fun _ h => ⟨h,(add_zero _).symm⟩⟩
  | @cons i h j C d e edge _ fresh ih =>
    have last : j ∉ C := fun hj => fresh (ends (Or.inr hj) ▸ hj)
    obtain ⟨B,t,k,cover,first,bt,atail,run⟩ := ih last.elim
    have free : h ∉ B := mt first.mp last
    obtain ⟨m,bm,step⟩ := liftStep chart matchρ cov edge
    let f (x : V) := if s x = i then m x else t x
    have head (x : V) (hx : s x = i) : f x = m x := if_pos hx
    have tail (x : V) (hx : s x ∈ C) : f x = t x :=
      if_neg (fun eq : s x = i => fresh (eq ▸ hx))
    refine ⟨insert h B,f,k+1,?_,?_,?_,?_,?_⟩
    · rw [cover, Set.insert_comm]
    · rw [cover, Set.mem_insert_iff, Set.mem_insert_iff]
      simp only [fresh, last, or_false, eq_comm]
    · rw [Set.insert_eq, Set.insert_eq h, Set.preimage_union, Set.preimage_union]
      refine combine (bm.congr (fun x hx => (head x hx).symm))
        (bt.congr (fun x hx => (tail x hx).symm)) ?_ ?_
      · exact Set.disjoint_left.mpr fun x (hx : s x = i) (hy : s x ∈ C) => fresh (hx ▸ hy)
      · exact Set.disjoint_left.mpr fun x (hx : s x = h) (hy : s x ∈ B) => free (hx ▸ hy)
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · rw [head x hx]
        exact (step x hx).1
      · rw [tail x hx]
        exact atail x hx
    · intro F agree
      obtain ⟨reach,travel⟩ := run F (fun x hx => (tail x hx).symm.trans (agree (Or.inr hx)))
      have full (x : V) (hx : s x = i) :
          s (F^[k+1] x) = j ∧ p (F^[k+1] x) = p x + (d + e) := by
        have start : F x = m x := (agree (show x ∈ s ⁻¹' insert i C from Or.inl hx)).symm.trans
          (head x hx)
        rw [iterate_succ_apply, start]
        obtain ⟨arrive,shift⟩ := travel (m x) (bm.mapsTo hx)
        exact ⟨arrive,by rw [shift, (step x hx).2, add_assoc]⟩
      refine ⟨?_,full⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact ⟨k+1,(full x hx).1⟩
      · exact reach x hx

-- A return propagates to the base state. There n tours would have zero displacement.
private theorem noReturn {f : V → V} {A : Set U} {j : U} {z : ℂ} {k : ℕ}
    (nz : z ≠ 0) (reach : ∀ x, s x ∈ A → ∃ r : ℕ, s (f^[r] x) = j)
    (travel : ∀ x, s x = j → s (f^[k] x) = j ∧ p (f^[k] x) = p x + z)
    (x : V) (hx : s x ∈ A) (n : ℕ) (pos : 0 < n) : f^[n] x ≠ x := by
  intro ret
  obtain ⟨r,hr⟩ := reach x hx
  let y := f^[r] x
  have fixed : f^[n] y = y := (Function.Commute.iterate_iterate_self f n r x).trans
    (congrArg (f^[r]) ret)
  have many (m : ℕ) : s ((f^[k])^[m] y) = j ∧ p ((f^[k])^[m] y) = p y + m • z := by
    induction m with
    | zero => exact ⟨hr,by simp⟩
    | succ m ih =>
      rw [iterate_succ_apply']
      obtain ⟨arrive,shift⟩ := travel _ ih.1
      exact ⟨arrive,by rw [shift, ih.2, succ_nsmul, add_assoc]⟩
  have eq := (many n).2
  rw [iterate_comm f n k, iterate_fixed fixed] at eq
  exact nz ((nsmul_eq_zero_iff_right pos.ne').mp (add_eq_left.mp eq.symm))

-- Use only cosets met by the chart. The same transporter works throughout a coset.
private theorem translate [CommGroup U] (base : Base G Γ) (chart : Chart ρ o s)
    (L : Subgroup U) (f : V → V) (bij : Set.BijOn f (s ⁻¹' ↑L) (s ⁻¹' ↑L))
    (adj : ∀ x, s x ∈ L → G.Adj x (f x))
    (free : ∀ x, s x ∈ L → ∀ n : ℕ, 0 < n → f^[n] x ≠ x) : Factor G := by
  let τ (x : V) : U ⧸ L := s x
  let idx (x : V) : Set.range τ := ⟨τ x,x,rfl⟩
  have reps (i : Set.range τ) : ∃ g : Γ, τ (g • o) = i.val := by
    obtain ⟨x,hx⟩ := i.property
    obtain ⟨g,hg⟩ := base.tr o x
    exact ⟨g, by rw [hg,hx]⟩
  choose g hg using reps
  have index (i : Set.range τ) (x : V) : idx (g i • x) = i ↔ s x ∈ L := by
    rw [Subtype.ext_iff]
    change (↑(s (g i • x)) : U ⧸ L) = i.val ↔ _
    rw [chart.move, QuotientGroup.mk_mul, show (↑(s (g i • o)) : U ⧸ L) = i.val from hg i,
      mul_eq_left, QuotientGroup.eq_one_iff]
  let down (x : V) := (g (idx x))⁻¹ • x
  have up (x : V) : g (idx x) • down x = x := smul_inv_smul _ _
  have mem (x : V) : s (down x) ∈ L := (index (idx x) _).mp (by rw [up])
  let P (x : V) := g (idx x) • f (down x)
  have stay (x : V) : idx (P x) = idx x := (index _ _).mpr (bij.mapsTo (mem x))
  have step (i : Set.range τ) (y : V) (hy : s y ∈ L) : P (g i • y) = g i • f y := by
    unfold P down
    rw [(index i y).mpr hy, inv_smul_smul]
  have perm : Bijective P := by
    constructor
    · intro x y eq
      have same := (stay x).symm.trans ((congrArg idx eq).trans (stay y))
      change g (idx x) • f (down x) = g (idx y) • f (down y) at eq
      rw [same] at eq
      have back := bij.injOn (mem x) (mem y) (smul_left_cancel _ eq)
      exact (up x).symm.trans (by rw [same,back,up])
    · intro x
      obtain ⟨y,hy,eq⟩ := bij.surjOn (mem x)
      exact ⟨g (idx x) • y, by rw [step _ _ hy, eq, up]⟩
  refine ⟨Equiv.ofBijective P perm, ?_, ?_⟩
  · intro x
    have e : G.Adj (g (idx x) • down x) (P x) :=
      (g (idx x)).val.map_adj_iff.mpr (adj _ (mem x))
    rwa [up] at e
  · intro x n hn
    rw [Equiv.Perm.coe_pow]
    change P^[n] x ≠ x
    have iter (i : Set.range τ) (y : V) (hy : s y ∈ L) (m : ℕ) :
        P^[m] (g i • y) = g i • f^[m] y := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply' f, ih, step _ _ (bij.mapsTo.iterate m hy)]
    intro eq
    apply free _ (mem x) n hn
    apply smul_left_cancel (g (idx x))
    rw [← iter _ _ (mem x), up, eq]

theorem period : PeriodLaw := by
  intro V G Γ base o ρ matchρ U inst s p chart cov tour
  obtain ⟨L,z,nz,path⟩ := tour
  obtain ⟨B,f,k,cover,first,bij,adj,run⟩ := liftChain chart matchρ cov path (fun _ => rfl)
  rw [Set.insert_eq_of_mem (first.mpr L.one_mem), Set.insert_eq_of_mem L.one_mem] at cover
  subst B
  obtain ⟨reach,travel⟩ := run f (fun _ _ => rfl)
  exact translate base chart L f bij adj (noReturn nz reach travel)

end Mta.Period
end

section
namespace Mta.Match
open SimpleGraph MulAction Function
universe u

variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}

private theorem degreeIndex (H : Type*) [Group H] [MulAction H V] (x y : V) :
    (stabilizer H y).relIndex (stabilizer H x) = (orbit (stabilizer H x) y).ncard :=
  index_stabilizer (stabilizer H x) y

private theorem restrictedDegree {H : Type*} [Group H] [MulAction H V]
    (L : Subgroup H) (x y : V) :
    (orbit (stabilizer L x) y).ncard = (stabilizer H y).relIndex (L ⊓ stabilizer H x) := by
  rw [← degreeIndex L x y]
  change ((stabilizer H y).comap L.subtype).relIndex ((stabilizer H x).comap L.subtype) = _
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, Subgroup.range_subtype]

-- Count the triple intersection in two orders inside each stabilizer.
private theorem cancelIndex {H : Type*} [Group H] (L X Y : Subgroup H)
    (bal : Y.relIndex X = X.relIndex Y) (eq : L.relIndex X = L.relIndex Y)
    (pos : 0 < L.relIndex X) :
    Y.relIndex (L ⊓ X) = X.relIndex (L ⊓ Y) := by
  have count (A B : Subgroup H) :
      B.relIndex (L ⊓ A) * L.relIndex A = L.relIndex (B ⊓ A) * B.relIndex A := by
    rw [Subgroup.relIndex_inf_mul_relIndex, Subgroup.relIndex_inf_mul_relIndex, inf_comm B L]
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [count X Y, eq, count Y X, bal, inf_comm Y X]

private theorem kernelBalance (b : Base G Γ) (bal : Balanced Γ)
    (ρ : Γ →* ℂˣ) (fin : (Set.range ρ).Finite) {x y : V} (e : G.Adj x y) :
    (orbit (stabilizer ρ.ker x) y).ncard = (orbit (stabilizer ρ.ker y) x).ncard := by
  have same : (stabilizer Γ x).map ρ = (stabilizer Γ y).map ρ := by
    obtain ⟨g,rfl⟩ := b.tr x y
    have hc : ρ.comp (MulAut.conj g).toMonoidHom = ρ := by
      apply MonoidHom.ext
      intro k
      change ρ (g * k * g⁻¹) = ρ k
      rw [map_mul, map_mul, map_inv, mul_comm (ρ g), mul_assoc, mul_inv_cancel, mul_one]
    rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, hc]
  rw [restrictedDegree, restrictedDegree]
  apply cancelIndex
  · rw [degreeIndex, degreeIndex]
    exact bal x y e
  · rw [Subgroup.relIndex_ker, Subgroup.relIndex_ker, same]
  · rw [Subgroup.relIndex_ker]
    have hf : ((stabilizer Γ x).map ρ : Set ℂˣ).Finite := by
      apply fin.subset
      rintro _ ⟨g, _, rfl⟩
      exact ⟨g,rfl⟩
    exact (Set.ncard_pos hf).mpr ⟨1, Subgroup.one_mem _⟩

section Orbits
variable (H : Type*) [Group H] [MulAction H V]

private def paired (x y : V) (v : orbit H x) (w : orbit H y) : Prop :=
  ∃ k : H, k • x = v.val ∧ k • y = w.val

-- At h • x the neighbors are the h-translates of the original stabilizer orbit.
private theorem rowSize (x y : V) (fin : (orbit (stabilizer H x) y).Finite)
    (v : orbit H x) :
    (row (paired H x y) v).Finite ∧
      (row (paired H x y) v).ncard = (orbit (stabilizer H x) y).ncard := by
  obtain ⟨h,hv⟩ := mem_orbit_iff.mp v.property
  have im : Subtype.val '' row (paired H x y) v = (h • ·) '' orbit (stabilizer H x) y := by
    ext z
    constructor
    · rintro ⟨w, ⟨k,hx,hy⟩, rfl⟩
      have fix : h⁻¹ * k ∈ stabilizer H x := by
        rw [mem_stabilizer_iff, mul_smul, hx, ← hv, inv_smul_smul]
      refine ⟨(h⁻¹ * k) • y, ⟨⟨_,fix⟩,rfl⟩, ?_⟩
      change h • ((h⁻¹ * k) • y) = w.val
      rw [mul_smul, smul_inv_smul, hy]
    · rintro ⟨_, ⟨k,rfl⟩, rfl⟩
      refine ⟨⟨_,mem_orbit y (h * k.val)⟩, ⟨h * k.val, ?_, rfl⟩, mul_smul h k.val y⟩
      rw [mul_smul, mem_stabilizer_iff.mp k.property, hv]
  have inj : Injective (Subtype.val : orbit H y → V) := Subtype.val_injective
  rw [← Set.finite_image_iff inj.injOn, ← Set.ncard_image_of_injective _ inj, im,
    Set.ncard_image_of_injective _ (MulAction.injective h)]
  exact ⟨fin.image _, rfl⟩

end Orbits

open Finset
private theorem hallInj {α β : Type*} (R : α → β → Prop) {k : ℕ} (hk : 0 < k)
    (out : ∀ x, (row R x).Finite ∧ k ≤ (row R x).ncard)
    (inc : ∀ y, {x | R x y}.Finite ∧ {x | R x y}.ncard ≤ k) :
    ∃ f : α → β, Injective f ∧ ∀ x, R x (f x) := by
  classical
  let N x := (out x).1.toFinset
  have hall (s : Finset α) : s.card ≤ (s.biUnion N).card := by
    apply le_of_mul_le_mul_right _ hk
    apply card_mul_le_card_mul R
    · intro x hx
      apply (out x).2.trans
      rw [Set.ncard_eq_toFinset_card _ (out x).1]
      apply card_le_card
      intro y hy
      exact (mem_bipartiteAbove _).mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,
        (out x).1.mem_toFinset.mp hy⟩
    · intro y _
      apply le_trans _ (inc y).2
      rw [Set.ncard_eq_toFinset_card _ (inc y).1]
      exact card_le_card fun x hx => (inc y).1.mem_toFinset.mpr
        ((mem_bipartiteBelow _).mp hx).2
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f,hf,fun x => (out x).1.mem_toFinset.mp (he x)⟩

private theorem pairBij (H : Type*) [Group H] [MulAction H V] (x y : V)
    (outFin : (orbit (stabilizer H x) y).Finite)
    (inFin : (orbit (stabilizer H y) x).Finite)
    (eq : (orbit (stabilizer H x) y).ncard = (orbit (stabilizer H y) x).ncard) :
    ∃ f : orbit H x → orbit H y, Bijective f ∧ ∀ v, paired H x y v (f v) := by
  have pos := (Set.ncard_pos outFin).mpr (nonempty_orbit y)
  have out := rowSize H x y outFin
  have inc (w : orbit H y) : {v | paired H x y v w}.Finite ∧
      {v | paired H x y v w}.ncard = (orbit (stabilizer H x) y).ncard := by
    have rev : {v | paired H x y v w} = row (paired H y x) w := by
      ext v
      simp only [row, Set.mem_ofPred_eq, paired, and_comm]
    rw [rev,eq]
    exact rowSize H y x inFin w
  obtain ⟨f,hf,he⟩ := hallInj (paired H x y) pos
    (fun v => ⟨(out v).1,(out v).2.ge⟩) (fun w => ⟨(inc w).1,(inc w).2.le⟩)
  obtain ⟨g,hg,ge⟩ := hallInj (fun w v => paired H x y v w) pos
    (fun w => ⟨(inc w).1,(inc w).2.ge⟩) (fun v => ⟨(out v).1,(out v).2.le⟩)
  exact Function.Embedding.schroeder_bernstein_of_rel hf hg (paired H x y) he ge

theorem matching : MatchLaw := by
  classical
  intro V G Γ b bal ρ fin x y e
  have small (a c : V) : (orbit (stabilizer ρ.ker a) c).Finite := by
    apply (b.images a c).subset
    rintro _ ⟨k,rfl⟩
    exact ⟨k.val.val,k.property,rfl⟩
  obtain ⟨f,hf,he⟩ := pairBij ρ.ker x y (small x y) (small y x) (kernelBalance b bal ρ fin e)
  let m (v : V) := if hv : v ∈ orbit ρ.ker x then (f ⟨v,hv⟩).val else v
  have hm (v : V) (hv : v ∈ orbit ρ.ker x) : m v = (f ⟨v,hv⟩).val := dif_pos hv
  refine ⟨m, ⟨?_,?_,?_⟩, ?_⟩
  · intro v hv
    rw [hm v hv]
    exact (f ⟨v,hv⟩).property
  · intro v hv w hw h
    rw [hm v hv, hm w hw] at h
    exact congrArg Subtype.val (hf.1 (Subtype.ext h))
  · intro w hw
    obtain ⟨v,hv⟩ := hf.2 ⟨w,hw⟩
    exact ⟨v.val,v.property,(hm _ v.property).trans (congrArg Subtype.val hv)⟩
  · intro v hv
    rw [hm v hv]
    exact he ⟨v,hv⟩

end Mta.Match
end

section
namespace Mta.Turn
open SimpleGraph MulAction
universe u

variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
  {o : V} {ρ : Γ →* ℂˣ} {p : V → ℂ} {U : Type} [CommGroup U]

-- Pull each edge back to the basepoint. If all such differences vanish,
-- the position is constant along every walk.
private theorem movingEdge (B : Base G Γ) (hp : Covariant ρ p)
    {z : V} (hz : p z ≠ p o) :
    ∃ t : Γ, G.Adj o (t • o) ∧ p (t • o) - p o ≠ 0 := by
  by_contra none
  have along (x y : V) (h : G.Adj x y) : p y = p x := by
    obtain ⟨g,rfl⟩ := B.tr o x
    obtain ⟨t,ht⟩ := B.tr o (g⁻¹ • y)
    have edge : G.Adj o (t • o) := by
      rw [ht]
      exact g.val.map_adj_iff.mp (by simpa using h : G.Adj (g • o) (g • (g⁻¹ • y)))
    have zero : p (t • o) - p o = 0 := by
      by_contra ne
      exact none ⟨t,edge,ne⟩
    have e := hp g o (t • o)
    rw [zero, mul_zero, ht, smul_inv_smul] at e
    exact sub_eq_zero.mp e
  apply hz
  obtain ⟨w⟩ := B.conn o z
  clear hz none
  induction w with
  | nil => rfl
  | cons h _ ih => exact ih.trans (along _ _ h)

private theorem translated {s : V → U} (C : Chart ρ o s) (hp : Covariant ρ p)
    {t : Γ} (ht : G.Adj o (t • o)) (g : Γ) :
    Step G s p (s (g • o)) (s (g • o) * s (t • o))
      ((ρ g : ℂ) * (p (t • o) - p o)) :=
  ⟨g • o, g • (t • o), g.val.map_adj_iff.mpr ht, rfl, C.move g _, hp g _ _⟩

-- A second displacement on the first step suffices, even for a loop.
private theorem flexEdge (fin : (Set.range ρ).Finite) {s : V → U}
    (C : Chart ρ o s) (r : ℂˣ →* U) (hs : ∀ g : Γ, s (g • o) = r (ρ g))
    (hp : Covariant ρ p) {t : Γ} (ht : G.Adj o (t • o))
    {e : ℂ} (extra : Step G s p 1 (s (t • o)) e) (ne : e ≠ p (t • o) - p o) :
    Tour (Step G s p) := by
  have : Finite ρ.range := fin.to_subtype
  have ord : IsOfFinOrder (s (t • o)) := by
    rw [hs]
    exact r.isOfFinOrder (ρ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (ρ.rangeRestrict t)))
  refine Tour.flex _ ord ?_ extra ⟨o, t • o, ht, C.one, rfl, rfl⟩ ne
  intro i
  exact ⟨_, by simpa only [hs, map_pow, pow_succ] using translated C hp ht (t ^ i)⟩

private theorem fixedStep {s : V → U} (C : Chart ρ o s) (hp : Covariant ρ p)
    {t k : Γ} (ht : G.Adj o (t • o)) (hk : k ∈ stabilizer Γ o) :
    Step G s p 1 (s (t • o)) ((ρ k : ℂ) * (p (t • o) - p o)) := by
  simpa only [mem_stabilizer_iff.mp hk, C.one, one_mul] using translated C hp ht k

private theorem loop {s : V → U} (C : Chart ρ o s) {t : Γ}
    (ht : G.Adj o (t • o)) (h : s (t • o) = 1) (ne : p (t • o) - p o ≠ 0) :
    Tour (Step G s p) := by
  refine ⟨⊥, _, ne, ?_⟩
  rw [Subgroup.coe_bot]
  exact Chain.edge ⟨o, t • o, ht, C.one, h, rfl⟩

-- Shift the center to kill one edge while preserving the given translation.
private theorem center {s : V → ℂˣ} (C : Chart ρ o s)
    (hs : ∀ g : Γ, s (g • o) = ρ g) (hp : Covariant ρ p)
    {g t : Γ} (hg : ρ g = 1) (move : p (g • o) ≠ p o) (ht : ρ t ≠ 1) :
    ∃ q : V → ℂ, Covariant ρ q ∧ q (g • o) ≠ q o ∧ q (t • o) = q o := by
  let w := (p (t • o) - p o) / (1 - (ρ t : ℂ))
  let q (x : V) := p x + (s x : ℂ) * w
  refine ⟨q, ?_, ?_, ?_⟩
  · intro k x y
    dsimp only [q]
    rw [C.move k y, C.move k x, hs, Units.val_mul, Units.val_mul, add_sub_add_comm, hp k x y]
    ring
  · simpa only [q, hs, hg, C.one, ne_eq, add_left_inj] using move
  · have hn : 1 - (ρ t : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt Units.val_eq_one.mp ht))
    have hw : (1 - (ρ t : ℂ)) * w = p (t • o) - p o := mul_div_cancel₀ _ hn
    dsimp only [q]
    rw [hs, C.one, Units.val_one, one_mul]
    rw [sub_mul, one_mul] at hw
    exact (sub_eq_sub_iff_add_eq_add.mp hw.symm).trans (add_comm _ _)

private theorem negOne {a : ℂˣ} (h : a ^ 2 = 1) (ne : a ≠ 1) : a = -1 :=
  (Units.sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)).resolve_left ne

private theorem centeredTour (rows : RowsLaw) (B : Base G Γ) (fin : (Set.range ρ).Finite)
    {s : V → ℂˣ} (C : Chart ρ o s) (hs : ∀ g : Γ, s (g • o) = ρ g)
    (hp : Covariant ρ p) {z : V} (move : p z ≠ p o)
    {t : Γ} (ht : G.Adj o (t • o)) (nt : ρ t ≠ 1) (zero : p (t • o) = p o)
    (pick : ρ t ^ 2 = 1 → ∀ k : Γ, G.Adj o (k • o) → ρ k ^ 2 = 1) :
    Tour (Step G s p) := by
  obtain ⟨k,hk,nk⟩ := movingEdge B hp move
  by_cases one : ρ k = 1
  · exact loop C hk ((hs k).trans one) nk
  by_cases sq : ρ t ^ 2 = 1
  · have eq : s (k • o) = s (t • o) := by
      rw [hs, hs, negOne (pick sq k hk) one, negOne sq nt]
    apply flexEdge fin C (MonoidHom.id ℂˣ) hs hp ht (e := p (k • o) - p o)
    · exact ⟨o, k • o, hk, C.one, eq, rfl⟩
    · rwa [zero, sub_self]
  refine rows ρ.range fin (Step G s p) (ρ t) (ρ k) _ ⟨t,rfl⟩ ⟨k,rfl⟩ sq one nk ?_ ?_ ?_
  · rintro u v d ⟨x,y,h,rfl,rfl,rfl⟩
    exact ⟨y,x,h.symm,rfl,rfl,(neg_sub _ _).symm⟩
  · rintro _ ⟨g,rfl⟩
    simpa only [hs, zero, sub_self, mul_zero] using translated C hp ht g
  · rintro _ ⟨g,rfl⟩
    simpa only [hs] using translated C hp hk g

theorem turn : RowsLaw → TurnLaw := by
  intro rows V G Γ B o ρ p fin hp move
  obtain ⟨g,hg,ng⟩ := move
  obtain ⟨t,ht,nt⟩ := movingEdge B hp ng
  by_cases trivial : ∀ k : Γ, k ∈ stabilizer Γ o → ρ k = 1
  · obtain ⟨s,C,hs⟩ := B.chart o ρ (MonoidHom.id ℂˣ) (by
      intro a
      change a = 1 ↔ _
      constructor
      · rintro rfl
        exact Subgroup.one_mem _
      · rintro ⟨k,hk,rfl⟩
        exact trivial k hk)
    change ∀ k : Γ, s (k • o) = ρ k at hs
    refine ⟨ℂˣ, inferInstance, s, ?_⟩
    by_cases one : ρ t = 1
    · exact ⟨p,C,hp,loop C ht ((hs t).trans one) nt⟩
    -- Prefer a multiplier of order greater than two whenever available.
    obtain ⟨a,ha,na,pick⟩ : ∃ a : Γ, G.Adj o (a • o) ∧ ρ a ≠ 1 ∧
        (ρ a ^ 2 = 1 → ∀ k : Γ, G.Adj o (k • o) → ρ k ^ 2 = 1) := by
      by_cases all : ∀ k : Γ, G.Adj o (k • o) → ρ k ^ 2 = 1
      · exact ⟨t,ht,one,fun _ => all⟩
      push Not at all
      obtain ⟨a,ha,h⟩ := all
      exact ⟨a,ha,fun e => h (by rw [e, one_pow]),fun e => (h e).elim⟩
    obtain ⟨q,hq,nq,zero⟩ := center C hs hp hg ng na
    exact ⟨q,C,hq,centeredTour rows B fin C hs hq nq ha na zero pick⟩
  · push Not at trivial
    obtain ⟨k,hk,nk⟩ := trivial
    let H := (stabilizer Γ o).map ρ
    let r : ℂˣ →* (ℂˣ ⧸ H) := QuotientGroup.mk' H
    have ker : ∀ a, r a = 1 ↔ a ∈ H := fun a => QuotientGroup.eq_one_iff (N := H) a
    obtain ⟨s,C,hs⟩ := B.chart (U := ℂˣ ⧸ H) o ρ r ker
    refine ⟨ℂˣ ⧸ H, inferInstance, s, p, C, hp, ?_⟩
    refine flexEdge fin C r hs hp ht (fixedStep C hp ht hk) ?_
    intro eq
    exact nk (Units.val_eq_one.mp (mul_right_cancel₀ nt (eq.trans (one_mul _).symm)))

end Mta.Turn
end

section
namespace Mta.Eigen

open Module

-- Within a minimal invariant subspace every nonzero eigenspace is the whole space.
private theorem common {M I : Type*} [AddCommGroup M] [Module ℂ M]
    (R : I → End ℂ M) (W : Submodule ℂ M) [FiniteDimensional ℂ W] (hne : W ≠ ⊥)
    (stable : ∀ i, ∀ x ∈ W, R i x ∈ W)
    (comm : ∀ i j, ∀ x ∈ W, R i (R j x) = R j (R i x)) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, R i x = c • x := by
  let good (P : Submodule ℂ M) :=
    P ≤ W ∧ P ≠ ⊥ ∧ ∀ i, ∀ x ∈ P, R i x ∈ P
  obtain ⟨P, ⟨le, ne, inv⟩, minimal⟩ :=
    exists_minimalFor_of_wellFoundedLT good (fun P => finrank ℂ P) ⟨W, le_rfl, hne, stable⟩
  have : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le le
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨x, le hx, nx, fun i => ?_⟩
  obtain ⟨c, hc⟩ := End.exists_eigenvalue ((R i).restrict (inv i))
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let B := P ⊓ (R i).eigenspace c
  have hb : good B := by
    refine ⟨inf_le_left.trans le, B.ne_bot_iff.mpr ⟨v, ⟨v.property, ?_⟩, ?_⟩, ?_⟩
    · exact End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)
    · exact fun e => hv.2 (Subtype.ext e)
    · rintro j y ⟨hy, ey⟩
      refine ⟨inv j y hy, End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm i j y (le hy), End.mem_eigenspace_iff.mp ey, map_smul]
  have eq : B = P := by
    by_contra h
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left h)
    exact lt.not_ge (minimal hb lt.le)
  have hxB : x ∈ B := eq.symm ▸ hx
  exact ⟨c, End.mem_eigenspace_iff.mp hxB.2⟩

variable {V : Type*} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
    (T : Subgroup Γ) [T.Normal]

private noncomputable def pull (g : Γ) : End ℂ (T → ℂ) where
  toFun w t := w (MulAut.conjNormal g t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pull_one (w : T → ℂ) : pull T 1 w = w := by
  funext t
  change w (MulAut.conjNormal (1 : Γ) t) = w t
  rw [map_one, MulAut.one_apply]

private theorem pull_mul (g h : Γ) (w : T → ℂ) :
    pull T (g * h) w = pull T h (pull T g w) := by
  funext t
  change w (MulAut.conjNormal (g * h) t) = _
  rw [map_mul]
  rfl

variable {T} {f : T → ℂ}

private theorem pull_period (hf : Period T f) (g : Γ) : Period T (pull T g f) := by
  constructor
  · intro a b
    change f (MulAut.conjNormal g (a * b)) = _
    rw [map_mul, hf.mul]
    rfl
  · intro a x hx
    apply hf.fix _ (g • x)
    change ((g * a.val * g⁻¹) : Γ) • (g • x) = g • x
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact congrArg (g • ·) hx

-- Both the period identities and finite orbits pass to the span.
private theorem span_period (hf : Period T f) (fin : (Set.range fun g => pull T g f).Finite)
    (w : T → ℂ) (hw : w ∈ Submodule.span ℂ (Set.range fun g => pull T g f)) :
    Period T w ∧ (Set.range fun g => pull T g w).Finite := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, rfl⟩ := hw
    refine ⟨pull_period hf g, fin.subset ?_⟩
    rintro _ ⟨h, rfl⟩
    exact ⟨g * h, pull_mul T g h f⟩
  | zero =>
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    simp only [map_zero]
    exact Set.finite_range_const
  | add u v _ _ hu hv =>
    refine ⟨⟨?_, ?_⟩, (Set.Finite.image2 (· + ·) hu.2 hv.2).subset ?_⟩
    · intro a b
      simp only [Pi.add_apply, hu.1.mul, hv.1.mul]
      exact add_add_add_comm ..
    · intro a x h
      simp [hu.1.fix a x h, hv.1.fix a x h]
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, _, ⟨g, rfl⟩, (map_add (pull T g) u v).symm⟩
  | smul c u _ hu =>
    refine ⟨⟨?_, ?_⟩, (hu.2.image (c • ·)).subset ?_⟩
    · intro a b
      simp only [Pi.smul_apply, hu.1.mul, smul_add]
    · intro a x h
      simp [hu.1.fix a x h]
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, (map_smul (pull T g) c u).symm⟩

-- Pullback reverses products, but conjugation by an element of T fixes each period.
private theorem pull_comm (ht : commutator Γ ≤ T) (hf : Period T f) (g h : Γ) :
    pull T g (pull T h f) = pull T h (pull T g f) := by
  have mem : h * g * (g * h)⁻¹ ∈ T := by
    rw [mul_inv_rev, ← mul_assoc]
    exact ht (Subgroup.commutator_mem_commutator (Subgroup.mem_top h) (Subgroup.mem_top g))
  let a : T := ⟨_, mem⟩
  have inner : pull T a.val f = f := by
    funext t
    change f (a * t * a⁻¹) = f t
    apply add_right_cancel (b := f a)
    rw [← hf.mul, inv_mul_cancel_right, hf.mul, add_comm]
  have e : h * g = a.val * (g * h) := (inv_mul_cancel_right _ _).symm
  rw [← pull_mul, ← pull_mul, e, pull_mul, inner]

theorem eigen : Mta.EigenLaw := by
  intro V G Γ T inst ht f hf nz fin
  change (Set.range fun g => pull T g f).Finite at fin
  let W := Submodule.span ℂ (Set.range fun g => pull T g f)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ fin
  have ne : W ≠ ⊥ := W.ne_bot_iff.mpr ⟨f, Submodule.subset_span ⟨1, pull_one T f⟩, nz⟩
  have stable (g : Γ) : W ≤ W.comap (pull T g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨h * g, pull_mul T h g f⟩
  obtain ⟨l, hl, nl, eig⟩ := common (pull T) W ne (fun g _ hw => stable g hw)
    (fun g h w hw => pull_comm ht (span_period hf fin w hw).1 g h)
  obtain ⟨pl, fl⟩ := span_period hf fin l hl
  choose c hc using eig
  have inj := smul_left_injective ℂ nl
  let χ : Γ →* ℂ :=
    { toFun := c
      map_one' := by
        apply inj
        change c 1 • l = (1 : ℂ) • l
        rw [← hc, pull_one, one_smul]
      map_mul' := by
        intro g h
        apply inj
        change c (g * h) • l = (c g * c h) • l
        rw [← hc, pull_mul, hc, map_smul, hc, mul_smul] }
  refine ⟨l, χ.toHomUnits, pl, nl, ?_, fun g t => congrFun (hc g) t⟩
  -- Multiplying l embeds the character range into its finite orbit.
  refine Set.Finite.of_finite_image (f := fun z : ℂˣ => (z : ℂ) • l) ?_
    (inj.comp Units.val_injective).injOn
  apply fl.subset
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g, hc g⟩

end Mta.Eigen
end

section
namespace Mta.Layer
open SimpleGraph MulAction Function
universe u

variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
  {T : Subgroup Γ} {o : V}

private theorem representative (T : Subgroup Γ) (x : V) :
    ∃ t : T, t • (Quotient.mk (orbitRel T V) x).out = x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel T V) x)).symm

private theorem finiteMoves (b : Base G Γ) (T : Subgroup Γ)
    [Finite (orbitRel.Quotient T V)] (o : V) :
    ∃ S : Finset T, ∀ t : T, ∃ r ∈ Subgroup.closure (S : Set T), r • o = t • o := by
  classical
  let π := Quotient.mk (orbitRel T V)
  choose d hd using representative T
  let A := ⋃ i : orbitRel.Quotient T V, G.neighborSet i.out
  have fin : A.Finite := Set.finite_iUnion fun i => b.loc i.out
  have generators := (fin.image d).insert (d o)
  let S := generators.toFinset
  let H := Subgroup.closure (S : Set T)
  have base : d o ∈ H := Subgroup.subset_closure (by simp [S])
  -- Translate each edge back to the representative of its source orbit.
  have reach (x : V) : ∃ h ∈ H, h • (π x).out = x := by
    have p := (reachable_iff_reflTransGen o x).mp (b.conn o x)
    induction p with
    | refl => exact ⟨d o, base, hd o⟩
    | @tail x y _ e ih =>
      obtain ⟨h, hh, hx⟩ := ih
      have adj : G.Adj (h⁻¹ • x) (h⁻¹ • y) := (h⁻¹ : T).val.val.map_adj_iff.mpr e
      rw [← eq_inv_smul_iff.mpr hx] at adj
      have mem : h⁻¹ • y ∈ A := Set.mem_iUnion.mpr ⟨π x, adj⟩
      have step : d (h⁻¹ • y) ∈ H := by
        apply Subgroup.subset_closure
        exact generators.mem_toFinset.mpr (Or.inr ⟨_, mem, rfl⟩)
      refine ⟨_, H.mul_mem hh step, ?_⟩
      have same : π (h⁻¹ • y) = π y := Quotient.sound ⟨h⁻¹, rfl⟩
      rw [mul_smul, ← same, hd, smul_inv_smul]
  refine ⟨S, fun t => ?_⟩
  obtain ⟨h, hh, hx⟩ := reach (t • o)
  have same : π (t • o) = π o := Quotient.sound ⟨t, rfl⟩
  rw [same] at hx
  exact ⟨_, H.mul_mem hh (H.inv_mem base), by
    rw [mul_smul, ← eq_inv_smul_iff.mpr (hd o)]
    exact hx⟩

private def proj (T : Subgroup Γ) (o : V) : T →* OrbitAb T o :=
  (QuotientGroup.mk' ((stabilizer T o).map Abelianization.of)).comp Abelianization.of

private theorem onto (T : Subgroup Γ) (o : V) : Surjective (proj T o) :=
  (QuotientGroup.mk'_surjective ((stabilizer T o).map Abelianization.of)).comp
    (QuotientGroup.mk'_surjective (commutator T))

private theorem projEq (a t : T) :
    proj T o a = proj T o t ↔
      ∃ k ∈ stabilizer T o, Abelianization.of (a * k) = Abelianization.of t := by
  unfold proj
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, e⟩
    exact ⟨k, hk, (map_mul _ _ _).trans e⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (map_mul _ _ _).symm.trans e⟩

private theorem generates (S : Finset T)
    (moves : ∀ t : T, ∃ r ∈ Subgroup.closure (S : Set T), r • o = t • o) :
    Group.FG (OrbitAb T o) := by
  refine Group.fg_iff.mpr ⟨_, ?_, S.finite_toSet.image (proj T o)⟩
  rw [← MonoidHom.map_closure, eq_top_iff]
  intro z _
  obtain ⟨t, rfl⟩ := onto T o z
  obtain ⟨r, hr, e⟩ := moves t
  refine ⟨r, hr, (projEq r t).mpr ⟨r⁻¹ * t, ?_, ?_⟩⟩
  · rw [mem_stabilizer_iff, mul_smul, ← e, inv_smul_smul]
  · rw [mul_inv_cancel_left]

-- Equal projections give the same commutator orbit, even for a nonnormal stabilizer.
private theorem sameOrbit {a t : T} (e : proj T o a = proj T o t) :
    ∃ j : commutator T, j • (a • o) = t • o := by
  obtain ⟨k, hk, he⟩ := (projEq a t).mp e
  have mem : t * (a * k)⁻¹ ∈ commutator T := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨⟨_, mem⟩, ?_⟩
  have fix : (a * k) • o = a • o := by rw [mul_smul, mem_stabilizer_iff.mp hk]
  change (t * (a * k)⁻¹) • (a • o) = t • o
  rw [← fix, mul_smul, inv_smul_smul]

private theorem transport [T.Normal] (g : Γ) (t : T) (x : V) :
    MulAut.conjNormal g t • (g • x) = g • (t • x) := by
  change (g * t.val * g⁻¹) • (g • x) = g • (t.val • x)
  rw [mul_smul, inv_smul_smul, mul_smul]

private theorem infiniteQuotient (b : Base G Γ) (T : Subgroup Γ) [T.Normal]
    [Finite (orbitRel.Quotient T V)] (inf : Infinite (orbitRel.Quotient (commutator T) V))
    (o : V) : Infinite (OrbitAb T o) := by
  choose w hw using onto T o
  choose g hg using fun i : orbitRel.Quotient T V => b.tr o i.out
  let f (p : orbitRel.Quotient T V × OrbitAb T o) :=
    Quotient.mk (orbitRel (commutator T) V) (g p.1 • (w p.2 • o))
  have sur : Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    let i := Quotient.mk (orbitRel T V) x
    obtain ⟨s, hs⟩ := representative T x
    obtain ⟨t, rfl⟩ := (MulAut.conjNormal (H := T) (g i)).surjective s
    have hx : g i • (t • o) = x := by rw [← transport, hg]; exact hs
    obtain ⟨j, hj⟩ := sameOrbit (hw (proj T o t))
    have mem : MulAut.conjNormal (g i) j.val ∈ commutator T :=
      Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : (commutator T).Characteristic) (MulAut.conjNormal (g i)) j.property
    refine ⟨(i, proj T o t), Eq.symm (Quotient.sound ⟨⟨_, mem⟩, ?_⟩)⟩
    change MulAut.conjNormal (g i) j.val • (g i • (w (proj T o t) • o)) = x
    rw [transport, ← hx, ← hj]
    rfl
  exact ⟨fun _ => inf.not_finite (Finite.of_surjective f sur)⟩

theorem layer : Mta.LayerLaw := by
  intro V G Γ b T normal few inf o
  obtain ⟨S, moves⟩ := finiteMoves b T o
  exact ⟨few, infiniteQuotient b T inf o, generates S moves, S, moves⟩

end Mta.Layer
end

section
namespace Mta.Affine
open SimpleGraph MulAction Function
universe u

variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
  {T : Subgroup Γ} {l : T → ℂ} {ρ : Γ →* ℂˣ}

private theorem liftPeriod (hl : Period T l) :
    ∃ F : V → ℂ, ∀ (t : T) (x : V), F (t • x) = l t + F x := by
  let π := Quotient.mk (orbitRel T V)
  have move (x : V) : ∃ t : T, t • (π x).out = x :=
    Quotient.exact (Quotient.out_eq (π x)).symm
  choose d hd using move
  -- Transporters with the same endpoints have the same period.
  have agree (a b : T) (x : V) (h : a • x = b • x) : l a = l b := by
    have hz := hl.fix (b⁻¹ * a) x (by rw [mul_smul, h, inv_smul_smul])
    calc
      l a = l (b * (b⁻¹ * a)) := by rw [mul_inv_cancel_left]
      _ = l b := by rw [hl.mul, hz, add_zero]
  refine ⟨fun x => l (d x), fun t x => ?_⟩
  rw [← hl.mul]
  apply agree _ _ (π (t • x)).out
  have eq : π (t • x) = π x := Quotient.sound ⟨t, rfl⟩
  rw [hd, eq, mul_smul, hd]

variable [T.Normal]

private theorem conjugate (g : Γ) (t : T) (x : V) :
    g • (t • x) = MulAut.conjNormal g t • (g • x) := by
  change g • (t.val • x) = (g * t.val * g⁻¹) • (g • x)
  rw [mul_smul, inv_smul_smul, mul_smul]

-- Reindex by the induced permutation of vertex orbits.
private theorem shiftSum [Fintype (orbitRel.Quotient T V)] (g : Γ) (f : V → ℂ)
    (inv : ∀ (t : T) (x : V), f (t • x) = f x) :
    ∑ i : orbitRel.Quotient T V, f (g • i.out) =
      ∑ i : orbitRel.Quotient T V, f i.out := by
  let π := Quotient.mk (orbitRel T V)
  let σ (i : orbitRel.Quotient T V) := π (g • i.out)
  have sur : Surjective σ := by
    intro i
    refine ⟨π (g⁻¹ • i.out), ?_⟩
    obtain ⟨t, ht⟩ := Quotient.exact (Quotient.out_eq (π (g⁻¹ • i.out)))
    change π (g • (π (g⁻¹ • i.out)).out) = i
    rw [← ht, conjugate, smul_inv_smul]
    exact (orbitRel.Quotient.quotient_smul_eq (g := MulAut.conjNormal g t)
      (a := i.out)).trans (Quotient.out_eq i)
  apply Fintype.sum_bijective σ (Finite.surjective_iff_bijective.mp sur)
  intro i
  obtain ⟨t, ht⟩ := Quotient.exact (Quotient.out_eq (σ i))
  exact (inv t _).symm.trans (congrArg f ht)

private theorem cocycle (b : Base G Γ) (o : V) (hl : Period T l) (ne : l ≠ 0)
    (few : Finite (orbitRel.Quotient T V)) (fin : (Set.range ρ).Finite)
    (eig : ∀ (g : Γ) (t : T), l (MulAut.conjNormal g t) = (ρ g : ℂ) * l t) :
    ∃ c : Γ → ℂ, (∀ g h, c (g * h) = c g + (ρ g : ℂ) * c h) ∧
      {z | ∃ k : Γ, k • o = o ∧ c k = z}.Finite ∧ ∃ g : Γ, ρ g = 1 ∧ c g ≠ 0 := by
  classical
  let I := orbitRel.Quotient T V
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨F, hF⟩ := liftPeriod hl
  let Δ (g : Γ) (x : V) := F (g • x) - (ρ g : ℂ) * F x
  have inv (g : Γ) (t : T) (x : V) : Δ g (t • x) = Δ g x := by
    unfold Δ
    rw [conjugate, hF, eig, hF, mul_add, add_sub_add_left_eq_sub]
  let c (g : Γ) := ∑ i : I, Δ g i.out
  refine ⟨c, ?_, ?_, ?_⟩
  · intro g h
    have step (x : V) : Δ (g * h) x = Δ g (h • x) + (ρ g : ℂ) * Δ h x := by
      unfold Δ
      rw [mul_smul, map_mul, Units.val_mul]
      ring
    unfold c
    simp_rw [step]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact congrArg (· + (ρ g : ℂ) * c h) (shiftSum h (Δ g) (inv g))
  · have choices := Set.Finite.pi' (fun i : I => b.images o i.out)
    let eval (p : (I → V) × ℂˣ) := ∑ i : I, (F (p.1 i) - (p.2 : ℂ) * F i.out)
    apply ((choices.prod fin).image eval).subset
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨(fun i => k • i.out, ρ k), ⟨fun i => ⟨k, hk, rfl⟩, ⟨k, rfl⟩⟩, rfl⟩
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp ne
    change l t ≠ 0 at ht
    have self : MulAut.conjNormal t.val t = t := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, mul_inv_cancel_right]
    have one : ρ t.val = 1 := by
      apply Units.ext
      apply mul_right_cancel₀ ht
      rw [← eig, self, Units.val_one, one_mul]
    refine ⟨t.val, one, ?_⟩
    have const (x : V) : Δ t.val x = l t := by
      change F (t • x) - (ρ t.val : ℂ) * F x = _
      rw [hF, one, Units.val_one, one_mul, add_sub_cancel_right]
    let : Nonempty I := ⟨Quotient.mk (orbitRel T V) o⟩
    simp only [c, const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') ht

private theorem fixedSum (o : V) {c : Γ → ℂ}
    (hc : ∀ g h, c (g * h) = c g + (ρ g : ℂ) * c h)
    (fin : {z | ∃ k : Γ, k • o = o ∧ c k = z}.Finite) :
    ∃ n Z : ℂ, n ≠ 0 ∧ ∀ k : Γ, k • o = o → n * c k + (ρ k : ℂ) * Z = Z := by
  classical
  let A := {z | ∃ k : Γ, k • o = o ∧ c k = z}
  let : Fintype A := fin.fintype
  let : Nonempty A := ⟨⟨c 1, 1, one_smul Γ o, rfl⟩⟩
  refine ⟨Fintype.card A, ∑ z : A, z.val, Nat.cast_ne_zero.mpr Fintype.card_pos.ne', ?_⟩
  intro k hk
  -- The stabilizer permutes its finite set of cocycle values.
  have mem (z : A) : c k + (ρ k : ℂ) * z.val ∈ A := by
    obtain ⟨g, hg, e⟩ := z.property
    exact ⟨k * g, by rw [mul_smul, hg, hk], by rw [hc, e]⟩
  let σ (z : A) : A := ⟨_, mem z⟩
  have inj : Injective σ := by
    intro x y e
    exact Subtype.ext (mul_left_cancel₀ (ρ k).ne_zero
      (add_left_cancel (congrArg Subtype.val e)))
  have eq := (Finite.injective_iff_bijective.mp inj).sum_comp (fun z : A => z.val)
  simpa only [σ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] using eq

theorem affine : AffineLaw := by
  intro V G Γ b T normal few l ρ hl ne fin eig o
  obtain ⟨c, hc, hfin, g, hg, move⟩ := cocycle b o hl ne few fin eig
  obtain ⟨n, Z, hn, fixed⟩ := fixedSum o hc hfin
  let P (a : Γ) := n * c a + (ρ a : ℂ) * Z
  have comp (a k : Γ) : P (a * k) = n * c a + (ρ a : ℂ) * P k := by
    unfold P
    rw [hc, map_mul, Units.val_mul]
    ring
  choose r hr using b.tr o
  let p (x : V) := P (r x)
  have atBase (a : Γ) : p (a • o) = P a := by
    have h : P (a⁻¹ * r (a • o)) = Z :=
      fixed _ (by rw [mul_smul, hr, inv_smul_smul])
    have e := comp a (a⁻¹ * r (a • o))
    rw [mul_inv_cancel_left, h] at e
    exact e
  have act (a : Γ) (x : V) : p (a • x) = n * c a + (ρ a : ℂ) * p x := by
    obtain ⟨k, rfl⟩ := b.tr o x
    rw [← mul_smul, atBase, atBase, comp]
  refine ⟨p, ?_, g, hg, ?_⟩
  · intro a x y
    rw [act, act, add_sub_add_left_eq_sub, mul_sub]
  · rw [act, hg, Units.val_one, one_mul, ne_eq, add_eq_right]
    exact mul_ne_zero hn move

end Mta.Affine
end

section
namespace Mta.Char
open SimpleGraph MulAction Function
universe u

-- An infinite finitely generated abelian group has a free coordinate.
private theorem coordinate (Q : Type*) [CommGroup Q] [Group.FG Q] [Infinite Q] :
    ∃ F : Q → ℂ, (∀ a b, F (a * b) = F a + F b) ∧ F 1 = 0 ∧ ∃ a, F a ≠ 0 := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨d⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive Q)
  cases n with
  | zero =>
    have : Unique (Fin 0 →₀ ℤ) := { uniq := by subsingleton }
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
      Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
    exact (Finite.of_equiv _ d.symm.toEquiv).false.elim
  | succ n =>
    refine ⟨fun a => ((d (Additive.ofMul a)).1 0 : ℂ), ?_, ?_, ?_⟩
    · intro a b
      simp
    · simp
    · obtain ⟨x,hx⟩ := d.surjective (Finsupp.single 0 1, 0)
      exact ⟨x.toMul, by simp [hx]⟩

variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}
  {T : Subgroup Γ} {o : V} {f : T → ℂ}

private theorem sameValue (mul : ∀ a b, f (a * b) = f a + f b)
    (fix : ∀ t : T, t • o = o → f t = 0) {a b : T} (h : a • o = b • o) :
    f a = f b := by
  have e := fix (a⁻¹ * b) (by rw [mul_smul, ← h, inv_smul_smul])
  calc
    f a = f a + f (a⁻¹ * b) := by rw [e, add_zero]
    _ = f b := by rw [← mul, mul_inv_cancel_left]

-- A point fixer has a finite orbit on o, so its powers cannot have distinct values.
private theorem allFixers (b : Base G Γ) (mul : ∀ a c, f (a * c) = f a + f c)
    (fix : ∀ t : T, t • o = o → f t = 0) : Period T f := by
  refine ⟨mul, ?_⟩
  intro t x hx
  have powers (n : ℕ) : f (t ^ n) = (n : ℂ) * f t := by
    induction n with
    | zero => simp [fix 1 (one_smul T o)]
    | succ n ih => rw [pow_succ, mul, ih, Nat.cast_succ, add_mul, one_mul]
  by_contra ht
  have inj : Injective (fun n : ℕ => t ^ n • o) := by
    intro i j h
    have e := sameValue mul fix (a := t ^ i) (b := t ^ j) h
    rw [powers, powers] at e
    exact Nat.cast_injective (mul_right_cancel₀ ht e)
  apply Set.infinite_of_injective_forall_mem inj _ (b.images x o)
  intro n
  refine ⟨(t ^ n).val, ?_, rfl⟩
  change t ^ n • x = x
  exact mem_stabilizer_iff.mp ((stabilizer T x).pow_mem (mem_stabilizer_iff.mpr hx) n)

private theorem getPeriod (b : Base G Γ) (L : Layer T o) :
    ∃ f : T → ℂ, Period T f ∧ f ≠ 0 := by
  have := L.fg
  have := L.large
  obtain ⟨F, mul, one, a, ha⟩ := coordinate (OrbitAb T o)
  let N := (stabilizer T o).map Abelianization.of
  let q : T →* OrbitAb T o := (QuotientGroup.mk' N).comp Abelianization.of
  refine ⟨fun t => F (q t), allFixers (o := o) b ?_ ?_, ?_⟩
  · intro t s
    rw [map_mul, mul]
  · intro t ht
    have h : q t = 1 := (QuotientGroup.eq_one_iff (Abelianization.of t)).mpr
      ⟨t, mem_stabilizer_iff.mpr ht, rfl⟩
    rw [h, one]
  · have sur : Surjective (Abelianization.of : T →* Abelianization T) :=
      QuotientGroup.mk'_surjective (commutator T)
    have hq : Surjective q := (QuotientGroup.mk'_surjective N).comp sur
    obtain ⟨t,rfl⟩ := hq a
    exact fun h => ha (congrFun h t)

private theorem finiteThrough {A B C : Type*} [Finite B] [Zero C]
    {F : A → C} (p : A → B) (h : FactorsThrough F p) : (Set.range F).Finite := by
  apply (Set.finite_range (extend p F 0)).subset
  rintro _ ⟨a,rfl⟩
  exact ⟨p a, h.extend_apply _ a⟩

private theorem inverse (hf : Period T f) (t : T) : f t⁻¹ = -f t := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf.mul, inv_mul_cancel]
  exact add_left_cancel ((hf.mul 1 1).symm.trans (by rw [one_mul, add_zero]))

private theorem agree (o : V) {g : T → ℂ} (hf : Period T f) (hg : Period T g)
    (S : Finset T) (test : ∀ t : T, ∃ r ∈ Subgroup.closure (S : Set T), r • o = t • o)
    (h : ∀ s ∈ S, f s = g s) : f = g := by
  funext t
  obtain ⟨r,hr,e⟩ := test t
  rw [← sameValue hf.mul (fun a => hf.fix a o) e, ← sameValue hg.mul (fun a => hg.fix a o) e]
  clear e
  induction hr using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => rw [hf.fix 1 o (one_smul _ _), hg.fix 1 o (one_smul _ _)]
  | mul a b _ _ ha hb => rw [hf.mul, hg.mul, ha, hb]
  | inv a _ ha => rw [inverse hf, inverse hg, ha]

variable [T.Normal]

private theorem transport (g : Γ) (t : T) (x : V) :
    MulAut.conjNormal g t • (g • x) = g • (t • x) := by
  change (g * t.val * g⁻¹) • (g • x) = _
  rw [mul_smul, inv_smul_smul, mul_smul]
  rfl

private theorem conjugate (hf : Period T f) (g : Γ) :
    Period T (fun t => f (MulAut.conjNormal g t)) := by
  refine ⟨fun a b => by rw [map_mul, hf.mul], ?_⟩
  intro t x h
  exact hf.fix _ (g • x) (by rw [transport, h])

-- With r fixed, only the image of t • o under the stabilizer matters.
private theorem alongStabilizer (b : Base G Γ) (hf : Period T f) (o : V) (t : T) (r : Γ) :
    (Set.range fun k : stabilizer Γ o => f (MulAut.conjNormal (r * k.val) t)).Finite := by
  let Y := {y : V | ∃ g : Γ, g • o = o ∧ g • (t • o) = y}
  have : Finite Y := (b.images o (t • o)).to_subtype
  let p (k : stabilizer Γ o) : Y :=
    ⟨k.val • (t • o), k.val, mem_stabilizer_iff.mp k.property, rfl⟩
  apply finiteThrough p
  intro k l e
  apply sameValue hf.mul (fun a => hf.fix a (r • o))
  have step (a : stabilizer Γ o) :
      MulAut.conjNormal (r * a.val) t • (r • o) = r • (p a).val := by
    have h := transport (r * a.val) t o
    rw [mul_smul, mem_stabilizer_iff.mp a.property, mul_smul] at h
    exact h
  rw [step, step, e]

private theorem pointwise (b : Base G Γ) (L : Layer T o) (hf : Period T f) (t : T) :
    (Set.range fun g : Γ => f (MulAut.conjNormal g t)).Finite := by
  have := L.few
  choose r hr using fun i : orbitRel.Quotient T V => b.tr o i.out
  apply (Set.finite_iUnion (fun i => alongStabilizer b hf o t (r i))).subset
  rintro _ ⟨g,rfl⟩
  let i := Quotient.mk (orbitRel T V) (g • o)
  obtain ⟨h, hh⟩ : ∃ h : T, h • (g • o) = i.out := Quotient.exact (Quotient.out_eq i)
  have hk : (r i)⁻¹ * (h.val * g) ∈ stabilizer Γ o := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul]
    change (r i)⁻¹ • (h • (g • o)) = o
    rw [hh, ← hr i, inv_smul_smul]
  -- Left multiplication by h ∈ T changes the conjugate by an inner automorphism.
  refine Set.mem_iUnion.mpr ⟨i, ⟨_,hk⟩, ?_⟩
  change f (MulAut.conjNormal (r i * ((r i)⁻¹ * (h.val * g))) t) = _
  rw [mul_inv_cancel_left, map_mul, MulAut.mul_apply, MulAut.conjNormal_val,
    MulAut.conj_apply, hf.mul, hf.mul, inverse hf, add_comm (f h), add_assoc,
    add_neg_cancel, add_zero]

theorem chars : CharLaw := by
  intro V G Γ b T normal o L
  obtain ⟨f,hf,ne⟩ := getPeriod b L
  refine ⟨f,hf,ne,?_⟩
  obtain ⟨S,test⟩ := L.test
  let R (s : S) := Set.range fun g : Γ => f (MulAut.conjNormal g s.val)
  have : ∀ s : S, Finite (R s) := fun s => (pointwise b L hf s.val).to_subtype
  let restrict (g : Γ) (s : S) : R s := ⟨_,g,rfl⟩
  apply finiteThrough restrict
  intro g k e
  apply agree o (conjugate hf g) (conjugate hf k) S test
  exact fun s hs => congrArg Subtype.val (congrFun e ⟨s,hs⟩)

end Mta.Char
end

section
namespace Mta.Balance
open SimpleGraph MulAction

universe u
variable {V : Type u} {G : SimpleGraph V} {Γ : Subgroup (G ≃g G)}

private noncomputable def degree (Γ : Subgroup (G ≃g G)) (x y : V) : ℕ :=
  (stabilizer Γ y).relIndex (stabilizer Γ x)

private theorem degree_eq (Γ : Subgroup (G ≃g G)) (x y : V) :
    degree Γ x y = (orbit (stabilizer Γ x) y).ncard := by
  have sub : (stabilizer Γ y).subgroupOf (stabilizer Γ x) =
      stabilizer (stabilizer Γ x) y := by
    ext
    rfl
  rw [degree, Subgroup.relIndex, sub, index_stabilizer]

private theorem degree_pos (B : Base G Γ) (x y : V) : 0 < degree Γ x y := by
  have fin : (orbit (stabilizer Γ x) y).Finite := by
    apply (B.images x y).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,g.property,rfl⟩
  rw [degree_eq]
  exact (Set.ncard_pos fin).mpr ⟨y,mem_orbit_self y⟩

-- Refining the intersection multiplies both indices by the same nonzero factor.
private theorem refine_ratio {H : Type*} [Group H] (X Y J : Subgroup H)
    (hx : J ≤ X) (hy : J ≤ Y) (hj : J.relIndex X ≠ 0) :
    (Y.relIndex X : ℝ) / X.relIndex Y = (J.relIndex X : ℝ) / J.relIndex Y := by
  have h : J.relIndex (X ⊓ Y) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) hj
  rw [← Subgroup.relIndex_mul_relIndex J (X ⊓ Y) X (le_inf hx hy) inf_le_left,
      ← Subgroup.relIndex_mul_relIndex J (X ⊓ Y) Y (le_inf hx hy) inf_le_right,
      Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr h)]

private noncomputable def ratio (Γ : Subgroup (G ≃g G)) (x y : V) : ℝ :=
  (degree Γ x y : ℝ) / degree Γ y x

private theorem ratio_mul (B : Base G Γ) (x y z : V) :
    ratio Γ x z = ratio Γ x y * ratio Γ y z := by
  let J := stabilizer Γ x ⊓ stabilizer Γ y ⊓ stabilizer Γ z
  have fin (w : V) : J.relIndex (stabilizer Γ w) ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero
      (Subgroup.relIndex_inf_ne_zero (degree_pos B w x).ne' (degree_pos B w y).ne')
      (degree_pos B w z).ne'
  have hx : J ≤ stabilizer Γ x := inf_le_left.trans inf_le_left
  have hy : J ≤ stabilizer Γ y := inf_le_left.trans inf_le_right
  have hz : J ≤ stabilizer Γ z := inf_le_right
  unfold ratio degree
  rw [refine_ratio _ _ J hx hz (fin x), refine_ratio _ _ J hx hy (fin x),
      refine_ratio _ _ J hy hz (fin y), div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (fin y))]

private def arc (Γ : Subgroup (G ≃g G)) (u v x y : V) : Prop :=
  ∃ g : Γ, g • u = x ∧ g • v = y

private theorem reverse_arc {u v x y : V} : arc Γ u v x y ↔ arc Γ v u y x :=
  exists_congr fun _ => and_comm

-- Two transporters with the same source and the same target differ by a stabilizer element.
private theorem row_size (B : Base G Γ) (u v x : V) :
    (row (arc Γ u v) x).ncard = degree Γ u v := by
  obtain ⟨g,rfl⟩ := B.tr u x
  have eq : row (arc Γ u v) (g • u) = (g • ·) '' orbit (stabilizer Γ u) v := by
    ext y
    constructor
    · rintro ⟨k,hu,rfl⟩
      refine ⟨g⁻¹ • (k • v), ⟨⟨g⁻¹ * k, ?_⟩, mul_smul g⁻¹ k v⟩, smul_inv_smul _ _⟩
      rw [mem_stabilizer_iff, mul_smul, hu, inv_smul_smul]
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      refine ⟨g * k.val, ?_, mul_smul _ _ _⟩
      rw [mul_smul, mem_stabilizer_iff.mp k.property]
  rw [eq, Set.ncard_image_of_injective _ (MulAction.injective g), degree_eq]

private theorem degree_arc (B : Base G Γ) {u v x y : V} (e : arc Γ u v x y) :
    degree Γ x y = degree Γ u v := by
  obtain ⟨g,rfl,rfl⟩ := e
  have eq : orbit (stabilizer Γ (g • u)) (g • v) = row (arc Γ u v) (g • u) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨k.val * g, ?_, mul_smul _ _ _⟩
      rw [mul_smul, mem_stabilizer_iff.mp k.property]
    · rintro ⟨k,hu,rfl⟩
      refine ⟨⟨k * g⁻¹, ?_⟩, ?_⟩
      · rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, hu]
      · change (k * g⁻¹) • (g • v) = k • v
        rw [mul_smul, inv_smul_smul]
  rw [degree_eq, eq, row_size B]

private theorem unequal (B : Base G Γ) (up : Uphill G) {u v : V} (e : G.Adj u v)
    (lt : degree Γ v u < degree Γ u v) : Factor G := by
  have base : 1 < ratio Γ u v := by
    unfold ratio
    exact (one_lt_div (by exact_mod_cast degree_pos B v u)).mpr (by exact_mod_cast lt)
  let h (x : V) := ⌊Real.logb (ratio Γ u v) (ratio Γ u x)⌋
  refine up (arc Γ u v) _ _ (degree_pos B v u) lt ?_ (row_size B u v) ?_ h ?_
  · rintro _ _ ⟨g,rfl,rfl⟩
    exact g.val.map_adj_iff.mpr e
  · intro y
    have eq : {x | arc Γ u v x y} = row (arc Γ v u) y := Set.ext fun _ => reverse_arc
    rw [eq, row_size B]
  · intro x y a
    have step : ratio Γ x y = ratio Γ u v := by
      unfold ratio
      rw [degree_arc B a, degree_arc B (reverse_arc.mp a)]
    have nz : ratio Γ u x ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (degree_pos B u x).ne')
        (Nat.cast_ne_zero.mpr (degree_pos B x u).ne')
    unfold h
    rw [ratio_mul B u x y, step, Real.logb_mul nz (zero_lt_one.trans base).ne',
        Real.logb_self_eq_one base, Int.floor_add_one]

theorem balance : BalanceLaw := by
  intro V G Γ B up
  refine or_iff_not_imp_left.mpr fun noFactor u v e => ?_
  rw [← degree_eq, ← degree_eq]
  rcases lt_trichotomy (degree Γ u v) (degree Γ v u) with lt | eq | lt
  · exact (noFactor (unequal B up e.symm lt)).elim
  · exact eq
  · exact (noFactor (unequal B up e lt)).elim

end Mta.Balance
end

/-- Infinite, connected, locally finite graphs with a vertex-transitive group of automorphisms that has a metabelian quotient with infinitely many kernel
orbits have a leafless spanning tree, a spanning family of disjoint rays and a spanning family of disjoint double rays. -/
theorem OMA.solution : OMA.R_mo_440608_R2.H1 :=
  Mta.target.{0} Mta.Layer.layer Mta.Char.chars Mta.Eigen.eigen Mta.Affine.affine Mta.Slots.slots Mta.Balance.balance
    Mta.Match.matching Mta.Rows.rows Mta.Turn.turn Mta.Period.period ℕ
