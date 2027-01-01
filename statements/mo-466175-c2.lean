-- corrects: mo-466175
import Mathlib

/-!
MathOverflow 466175. Work in a closed matrix presentation (one can embed
GL_d in SL_{d+1} by adjoining the inverse determinant). Over the algebraic
closure, irreducibility expresses connectedness for a smooth algebraic group.
We require the defining ideal to be geometrically reduced. Reductivity
excludes nontrivial connected normal unipotent algebraic subgroups.

For each finite list of distinct integer weights solve the projector equations
over F and equate Laurent coefficients in the finitely many defining equations.
Zero projectors allow redundant weights. Take the union over weight sets.
-/
namespace OMA.S_mo_466175_c2
open MvPolynomial
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Eqn (n : ℕ) (R : Type) [CommSemiring R] := MvPolynomial (Fin n × Fin n) R

def zeros {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K]
    (E : Set (Eqn n F)) : Set (Mat n K) :=
  {x | ∀ p ∈ E, aeval (fun ij : Fin n × Fin n => x ij.1 ij.2) p = 0}

def irreducible {n : ℕ} {K : Type} [Field K] (X : Set (Mat n K)) : Prop :=
  ∀ p q : Eqn n K, (∀ x ∈ X, eval (fun ij : Fin n × Fin n => x ij.1 ij.2) (p*q) = 0) →
    (∀ x ∈ X, eval (fun ij : Fin n × Fin n => x ij.1 ij.2) p = 0) ∨
    (∀ x ∈ X, eval (fun ij : Fin n × Fin n => x ij.1 ij.2) q = 0)

def matrixGroup {n : ℕ} {K : Type} [Field K] (X : Set (Mat n K)) : Prop :=
  1 ∈ X ∧ (∀ x ∈ X, ∀ y ∈ X, x*y ∈ X) ∧
  ∀ x ∈ X, ∃ y ∈ X, x*y = 1 ∧ y*x = 1

def reductive {n : ℕ} {F : Type} [Field F] (E : Finset (Eqn n F)) : Prop :=
  let K := AlgebraicClosure F
  let X : Set (Mat n K) := zeros (E : Set (Eqn n F))
  (Ideal.span ((MvPolynomial.map (algebraMap F K)) '' (E : Set (Eqn n F)))).IsRadical ∧
  matrixGroup X ∧ irreducible X ∧
  ∀ D : Set (Eqn n K), let H : Set (Mat n K) := zeros D
    H ⊆ X → matrixGroup H → irreducible H →
    (∀ g ∈ X, ∀ u ∈ H, ∀ h ∈ X, g*h = 1 → g*u*h ∈ H) →
    (∀ u ∈ H, IsNilpotent (u - 1)) → H = {1}

variable {n : ℕ} {F : Type} [Field F]

noncomputable def curve (s : Finset ℤ) (P : ℤ → Mat n F) (t : Fˣ) : Mat n F :=
  ∑ i ∈ s, (t.val ^ i) • P i

def lands (E : Finset (Eqn n F)) (s : Finset ℤ) (P : ℤ → Mat n F) : Prop :=
  ∀ p ∈ E, aeval (fun ij : Fin n × Fin n => ∑ i ∈ s,
    (AddMonoidAlgebra.single i (P i ij.1 ij.2) : AddMonoidAlgebra F ℤ)) p = 0

/-! A regular map from G_m into this affine group is given by matrix
coordinates in F[T,T⁻¹] annihilating E. A common finite support suffices.
The group laws can be tested on F-points since F is infinite and the
F-points of G_m and its square are Zariski dense. -/
def cocharacter (E : Finset (Eqn n F)) (f : Fˣ → Mat n F) : Prop :=
  (∃ s P, f = curve s P ∧ lands E s P) ∧ f 1 = 1 ∧ ∀ x y, f (x*y) = f x * f y

theorem main : ∀ (F : Type) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] (n : ℕ) (E : Finset (Eqn n F)), reductive E →
    ∀ f : Fˣ → Mat n F, cocharacter E f ↔
      ∃ (s : Finset ℤ) (P : ℤ → Mat n F), f = curve s P ∧ lands E s P ∧
        (∑ i ∈ s, P i) = 1 ∧
        ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 := by sorry
end OMA.S_mo_466175_c2
