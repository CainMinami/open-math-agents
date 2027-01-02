-- corrects: mo-333515
import Mathlib

/-!
# Irreducibility along derivation orbits

https://mathoverflow.net/questions/333515

The edit asks when every iterate of a given element under a derivation
is irreducible. The original automorphism observation is included for context.

On a domain, compare each term with earlier terms. A common nonunit divisor
forces association. Test new terms individually. A return up to a unit
annihilated by the derivation ends the test, since the whole tail then repeats
up to that unit. Over a polynomial ring all units are constants.

For arbitrary polynomial vector fields we give the individual test entirely
in terms of algebraic degrees on one generic line. The two tuples of line
parameters are algebraically independent even over finite fields. The test
can be infinite. In fact, for one fixed linear derivation on the rational
plane, the unique failing index can be prescribed arbitrarily.
-/

namespace OMA.S_mo_333515_c2

open MvPolynomial

def orbitTest {R : Type} [CommRing R] (D : R → R) (x : R) (P : R → Prop) : Prop :=
  let f := fun n : ℕ => D^[n] x
  ∀ n : ℕ, (∀ i j : ℕ, i < j → j < n → ∀ u : Rˣ, D (u : R) = 0 →
      f i * (u : R) ≠ f j) →
    (∃ i < n, Associated (f i) (f n)) ∨
    ((∀ i < n, IsRelPrime (f i) (f n)) ∧ P (f n))

abbrev Parameters (σ k : Type) [Field k] := MvPolynomial (σ ⊕ σ) k

noncomputable def line {σ k : Type} [Field k] (f : MvPolynomial σ k) :
    Polynomial (FractionRing (Parameters σ k)) :=
  (eval₂Hom (Polynomial.C.comp C) (fun i =>
    Polynomial.X * Polynomial.C (X (Sum.inl i)) - Polynomial.C (X (Sum.inr i))) f).map
      (algebraMap (Parameters σ k) (FractionRing (Parameters σ k)))

def rootTest {K : Type} [Field K] (p : Polynomial K) : Prop :=
  0 < p.natDegree ∧ ∀ z : AlgebraicClosure K, Polynomial.aeval z p = 0 →
    p.natDegree / 2 < (minpoly K z).natDegree

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (φ : R ≃+* R) (x : R),
      (∀ n : ℕ, Irreducible ((φ : R → R)^[n] x)) ↔ Irreducible x) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : R →+ R),
      (∀ a b, D (a * b) = a * D b + b * D a) → ∀ x : R,
      (∀ n : ℕ, Irreducible ((D : R → R)^[n] x)) ↔ orbitTest D x Irreducible) ∧
    (∀ (k : Type) [Field k] (m : ℕ)
      (D : Derivation k (MvPolynomial (Fin m) k) (MvPolynomial (Fin m) k))
      (x : MvPolynomial (Fin m) k),
      (∀ n : ℕ, Irreducible ((fun y => D y)^[n] x)) ↔
        orbitTest D x (fun f => rootTest (line f))) ∧
    (∃ D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ),
      D (X 0) = 2 * X 0 ∧ D (X 1) = -X 1 ∧
      ∀ N : ℕ, ∃ x : MvPolynomial (Fin 2) ℚ, x.totalDegree ≤ 2 ∧
        ∀ n : ℕ, Irreducible ((fun y => D y)^[n] x) ↔ n ≠ N) := by sorry

end OMA.S_mo_333515_c2
