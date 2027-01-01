-- corrects: mo-219726
import Mathlib

/-!
# Model theory of non-reduced schemes (MathOverflow 219726)

Q1. Work modulo the theory of commutative k-algebras, simultaneously in all
models. A point records its model so existential witnesses stay in that model.
The inductive semantics below uses finite systems of polynomial equations,
Boolean connectives, variable substitution and existential quantification.
Intersections of inverse images along the two coordinate projections give
products. Closed subschemes of affine space are specified by their defining
ideals, with coordinate ring k[X]/I. Only the equational fragment is claimed
to correspond to closed subschemes. The scheme-theoretic image is the closed
envelope of the existential image, which can itself fail to be closed.

Q2. A literature precedent is Hans Schoutens, "Schemic Grothendieck rings
and motivic rationality", arXiv:0910.0684 (schemic formulae). Here we allow
all test algebras instead of restricting to Artinian local ones.
-/
namespace OMA.S_mo_219726_c2

open MvPolynomial

abbrev Poly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

structure Point (k : Type) [Field k] (n : ℕ) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  x : Fin n → R


variable {k : Type} [Field k] {n m : ℕ}

instance pointRing (p : Point k n) : CommRing p.R := p.ring
instance pointAlg (p : Point k n) : Algebra k p.R := p.alg

def restrictVars (i : Fin n → Fin m) (p : Point k m) : Point k n :=
  { R := p.R, x := p.x ∘ i }

def zeros (E : Set (Poly k n)) : Set (Point k n) :=
  {p | ∀ f ∈ E, aeval p.x f = 0}

def locus (I : Ideal (Poly k n)) := zeros (I : Set (Poly k n))

inductive Definable (k : Type) [Field k] : {n : ℕ} → Set (Point k n) → Prop
  | equations {n : ℕ} (E : Finset (Poly k n)) : Definable k (zeros (E : Set (Poly k n)))
  | neg {n : ℕ} {A : Set (Point k n)} : Definable k A → Definable k Aᶜ
  | conj {n : ℕ} {A B : Set (Point k n)} :
      Definable k A → Definable k B → Definable k (A ∩ B)
  | substVars {n m : ℕ} (i : Fin n → Fin m) {A : Set (Point k n)} :
      Definable k A → Definable k (restrictVars i ⁻¹' A)
  | existsVars {n m : ℕ} (i : Fin n ↪ Fin m) {A : Set (Point k m)} :
      Definable k A → Definable k (restrictVars i '' A)

/-- Complete types as traces of ultrafilters on the Boolean algebra of
definable sets. Different ultrafilters with the same trace give one point. -/
def traceType (u : Ultrafilter (Point k n)) : Set (Set (Point k n)) :=
  {A | Definable k A ∧ A ∈ u}

def Stone (k : Type) [Field k] (n : ℕ) := ↥(Set.range (@traceType k _ n))

def basic (A : Set (Point k n)) : Set (Stone k n) := {p | A ∈ p.val}

def projectsTo (i : Fin n ↪ Fin m) (p : Stone k m) (q : Stone k n) : Prop :=
  ∀ B : Set (Point k n), Definable k B → (B ∈ q.val ↔ restrictVars i ⁻¹' B ∈ p.val)

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K],
    (∀ n (A B : Set (Point K n)), Definable K A → Definable K B →
      Definable K (A ∪ B) ∧ basic Aᶜ = (basic A)ᶜ ∧
      basic (A ∩ B) = basic A ∩ basic B ∧ (basic A ⊆ basic B ↔ A ⊆ B)) ∧
    (∀ n m (i : Fin n ↪ Fin m) (A : Set (Point K m)), Definable K A →
      Definable K (restrictVars i '' A) ∧
      basic (restrictVars i '' A) = {q | ∃ p ∈ basic A, projectsTo i p q}) ∧
    (∀ n (I J : Ideal (Poly K n)), Definable K (locus I) ∧
      (basic (locus I) ⊆ basic (locus J) ↔ J ≤ I) ∧
      locus (I ⊔ J) = locus I ∩ locus J ∧
      (¬ IsReduced (Poly K n ⧸ I) ↔ basic (locus I.radical) ≠ basic (locus I))) ∧
    (∃ I : Ideal (Poly K 1), ¬ IsReduced (Poly K 1 ⧸ I)) ∧
    (∀ n m (i : Fin n ↪ Fin m) (I : Ideal (Poly K m)) (J : Ideal (Poly K n)),
      basic (restrictVars i '' locus I) ⊆ basic (locus J) ↔
        J ≤ Ideal.comap (rename i : Poly K n →ₐ[K] Poly K m) I) := by sorry

end OMA.S_mo_219726_c2
