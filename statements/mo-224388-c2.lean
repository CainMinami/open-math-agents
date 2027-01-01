-- corrects: mo-224388
import Mathlib

namespace OMA.S_mo_224388_c2

open MeasureTheory Function
open scoped ENNReal

/-!
https://mathoverflow.net/questions/224388

The first question is answered uniformly over targets. The source must be
presented by its identities and the partial operation table on X. This is
a condition on the source alone, tested by congruences of the term algebra.
The second question uses a domain predicate for partial operations. The
measure assertion is a separate extension theorem for this guarded setting,
since disjoint union is not a total algebra operation.
-/

variable {A B J : Type}

/-- Commutation whenever the operation is defined and the result stays in X. -/
def PreservesOn (X : Set A) (μ : X → B) (D : (J → A) → Prop)
    (f : (J → A) → A) (g : (J → B) → B) : Prop :=
  ∀ x : J → X, D (fun j => (x j).val) →
    ∀ h : f (fun j => (x j).val) ∈ X, μ ⟨_, h⟩ = g (fun j => μ (x j))

variable {I : Type} {P S G : I → Type}

abbrev Ops (P S : I → Type) (A : Type) :=
  ∀ i, S i → (P i → A) → A

inductive Term (P S : I → Type) (V : Type) where
  | var : V → Term P S V
  | app (i : I) (f : S i) (x : P i → Term P S V) : Term P S V

def Term.eval {V : Type} (a : Ops P S A) (v : V → A) : Term P S V → A
  | .var x => v x
  | .app i f x => a i f (fun j => Term.eval a v (x j))

def Models (a : Ops P S A) (b : Ops P S B) : Prop :=
  ∀ s t : Term P S A, (∀ v : A → A, s.eval a v = t.eval a v) →
    ∀ w : A → B, s.eval b w = t.eval b w

def Closed (a : Ops P S A) (F : ∀ i, Set (S i)) (X : Set A) : Prop :=
  ∀ i (f : S i), f ∈ F i → ∀ x : P i → X, a i f (fun j => (x j).val) ∈ X

def Generates (a : Ops P S A) (X : Set A) : Prop :=
  ∀ C : Set A, X ⊆ C → Closed a (fun _ => Set.univ) C → C = Set.univ

/-- The small algebra on X and the interpretation of its symbols as
constructors in the expanded term algebra. -/
def small (a : Ops P S A) (F : ∀ i, Set (S i)) (X : Set A)
    (hc : Closed a F X) : Ops P (fun i => ↥(F i)) X :=
  fun i f x => ⟨_, hc i f.val f.property x⟩

def embedOps (P : I → Type) (F : ∀ i, Set (S i)) (V : Type) :
    Ops P (fun i => ↥(F i)) (Term P S V) :=
  fun i f => Term.app i f.val

/-- Every congruence containing identity instances, the evaluation
relations of the small algebra, and the defined entries of the added
operations already identifies every pair of terms equal in A. -/
def Presented (a : Ops P S A) (F : ∀ i, Set (S i)) (X : Set A)
    (hc : Closed a F X) : Prop :=
  ∀ R : Setoid (Term P S X),
    (∀ i (f : S i) x y, (∀ j, R.r (x j) (y j)) →
      R.r (.app i f x) (.app i f y)) →
    (∀ s t : Term P S A, (∀ v : A → A, s.eval a v = t.eval a v) →
      ∀ w : A → Term P S X, R.r (s.eval Term.app w) (t.eval Term.app w)) →
    (∀ t : Term P (fun i => ↥(F i)) X,
      R.r (t.eval (embedOps P F X) Term.var) (.var (t.eval (small a F X hc) id))) →
    (∀ i (f : S i), f ∉ F i → ∀ (x : P i → X) (h : a i f (fun j => (x j).val) ∈ X),
      R.r (.app i f (fun j => .var (x j))) (.var ⟨_, h⟩)) →
    ∀ s t : Term P S X, s.eval a Subtype.val = t.eval a Subtype.val → R.r s t

def ExtendsAll (a : Ops P S A) (X : Set A) : Prop :=
  ∀ (B : Type) (G : I → Type) (T : ∀ i, S i → G i) (b : Ops P G B),
    Models a (fun i f => b i (T i f)) →
    ∀ μ : X → B, (∀ i f, PreservesOn X μ (fun _ => True) (a i f) (b i (T i f))) →
    ∃! g : A → B, (∀ x : X, g x.val = μ x) ∧
      ∀ i f (x : P i → A), g (a i f x) = b i (T i f) (fun j => g (x j))

/-- The old operations are empty set and disjoint binary union (encoded
by a content on a ring). The new operation is countable disjoint union. -/
def MeasureExtension : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω) (C : Set (Set Ω)),
    IsSetRing C → m = MeasurableSpace.generateFrom C →
    ∀ μ : AddContent ℝ≥0∞ C,
    PreservesOn C (fun s => μ s.val) (fun x : ℕ → Set Ω => Pairwise (Disjoint on x))
      (fun x => ⋃ n, x n) (fun y => ∑' n, y n) →
    ∀ E : ℕ → Set Ω, (⋃ n, E n) = Set.univ → (∀ n, E n ∈ C) → (∀ n, μ (E n) ≠ ∞) →
    ∃! ν : Measure Ω, ∀ s ∈ C, ν s = μ s

theorem main :
    (∀ {I A : Type} (P S : I → Type) (a : Ops P S A) (F : ∀ i, Set (S i))
      (X : Set A) (hc : Closed a F X), Generates a X →
        (Presented a F X hc ↔ ExtendsAll a X)) ∧ MeasureExtension := by sorry

end OMA.S_mo_224388_c2
