-- corrects: mo-464098
import Mathlib

/-!
MathOverflow 464098. We use the functor of points on commutative k-algebras.
Naturality makes each coordinate polynomial by evaluation on the universal
tuple in a polynomial ring, followed by substitution. Thus the maps below are
morphisms over k. Injectivity of the shear on all such points expresses
monomorphy, including the test on nonreduced algebras.
-/

namespace OMA.S_mo_464098_c2

abbrev Point (R : Type) := R × R × R

def mapPoint {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (P : Point R) : Point S :=
  (f P.1, f P.2.1, f P.2.2)

variable (k : Type) [Field k]

structure GaAction where
  act : ∀ (R : Type) [CommRing R] [Algebra k R], R → Point R → Point R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (t : R) (P : Point R),
    mapPoint f (act R t P) = act S (f t) (mapPoint f P)
  unital : ∀ (R : Type) [CommRing R] [Algebra k R] (P : Point R), act R 0 P = P
  assoc : ∀ (R : Type) [CommRing R] [Algebra k R] (s t : R) (P : Point R),
    act R (s + t) P = act R s (act R t P)

structure Auto where
  app : ∀ (R : Type) [CommRing R] [Algebra k R], Point R ≃ Point R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (P : Point R), mapPoint f (app R P) = app S (mapPoint f P)

variable {k}

def GaAction.IsFree (μ : GaAction k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (P : Point R),
    Function.Injective (fun t => μ.act R t P)

def translation {R : Type} [CommRing R] (t : R) (P : Point R) : Point R :=
  (P.1 + t, P.2)

def GaAction.IsConjugateToTranslation (μ : GaAction k) : Prop :=
  ∃ φ : Auto k, ∀ (R : Type) [CommRing R] [Algebra k R] (t : R) (P : Point R),
    φ.app R (μ.act R t P) = translation t (φ.app R P)

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k], ringChar k ≠ 0 →
      ∀ μ : GaAction k, μ.IsFree → μ.IsConjugateToTranslation := by sorry

end OMA.S_mo_464098_c2
