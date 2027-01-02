-- corrects: mo-153781
import Mathlib

namespace OMA.S_mo_153781_c2

/-- First-order deformed product on `A[ε]/(ε^2)` (represented on pairs `A × A`). -/
def starMul {A : Type*} [Ring A] (f : A → A → A) (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + f x.1 y.1)

/-- Second-order deformed product on `A[ε]/(ε^3)` (represented on triples `A × A × A`). -/
def starMul2 {A : Type*} [Ring A] (f g : A → A → A) (x y : A × A × A) : A × A × A :=
  (x.1 * y.1,
   x.1 * y.2.1 + x.2.1 * y.1 + f x.1 y.1,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1 + f x.1 y.2.1 + f x.2.1 y.1 + g x.1 y.1)

/-- Gauge equivalence map `Φ_h(a, a') = (a, a' + h a)` on `A[ε]/(ε^2)`. -/
def gaugeMap {A : Type*} [Ring A] (h : A → A) (x : A × A) : A × A :=
  (x.1, x.2 + h x.1)

/-- Hochschild 1-coboundary `(δ¹ h)(a, b) = a * h b - h (a * b) + h a * b`. -/
def coboundary1 {A : Type*} [Ring A] (h : A → A) (a b : A) : A :=
  a * h b - h (a * b) + h a * b

/-- Hochschild 2-coboundary `(δ² f)(a, b, c) = a * f b c - f (a * b) c + f a (b * c) - f a b * c`. -/
def coboundary2 {A : Type*} [Ring A] (f : A → A → A) (a b c : A) : A :=
  a * f b c - f (a * b) c + f a (b * c) - f a b * c

/-- Gerstenhaber second-order obstruction `obs f a b c = f (f a b) c - f a (f b c)`. -/
def obs {A : Type*} [Ring A] (f : A → A → A) (a b c : A) : A :=
  f (f a b) c - f a (f b c)

/-- Hochschild 3-coboundary `(δ³ φ)(a, b, c, d)`. -/
def coboundary3 {A : Type*} [Ring A] (φ : A → A → A → A) (a b c d : A) : A :=
  a * φ b c d - φ (a * b) c d + φ a (b * c) d - φ a b (c * d) + φ a b c * d

/--
MathOverflow 153781 (`https://mathoverflow.net/questions/153781`) asks how Hochschild-type
cohomology measures quantum deformations of an algebra. The parent statement `mo-153781` only
checked that associativity of a first-order deformation is equivalent to the Hochschild
2-cocycle condition, omitting equivalence via 2-coboundaries (which produces `HH^2(A, A)`) and
the second-order Gerstenhaber obstruction in `HH^3(A, A)`.
This corrected edition states the full Gerstenhaber deformation-cohomology correspondence for
any ring `A` and biadditive maps `f, g : A → A → A`:
1. First-order associativity: `starMul f` is associative iff `coboundary2 f = 0` (`f ∈ Z^2`).
2. First-order gauge equivalence: `gaugeMap h` is an algebra isomorphism from `starMul f` to
   `starMul g` iff `∀ a b, f a b - g a b = coboundary1 h a b` (`f - g ∈ B^2`).
3. Second-order extension obstruction: assuming `f` is biadditive and `coboundary2 f = 0`,
   `starMul2 f g` is associative iff `∀ a b c, obs f a b c = coboundary2 g a b c` (`obs f ∈ B^3`).
4. Cocycle property of the obstruction: for every biadditive 2-cocycle `f`, the obstruction
   `obs f` is a Hochschild 3-cocycle (`∀ a b c d, coboundary3 (obs f) a b c d = 0`).

Not covered: Drinfeld's uniqueness theorem for semisimple enveloping algebras and Davydov-Yetter
cohomology of tensor categories.
Credit: @Kay0k1, @yhay81
-/
theorem main :
    ∀ (A : Type*) [Ring A] (f g : A → A → A) (h : A → A),
      ((∀ x y z : A × A, starMul f (starMul f x y) z = starMul f x (starMul f y z)) ↔
        ∀ a b c : A, coboundary2 f a b c = 0) ∧
      ((∀ x y : A × A, gaugeMap h (starMul f x y) = starMul g (gaugeMap h x) (gaugeMap h y)) ↔
        ∀ a b : A, f a b - g a b = coboundary1 h a b) ∧
      ((∀ a b c, f (a + b) c = f a c + f b c) →
       (∀ a b c, f a (b + c) = f a b + f a c) →
       (∀ a b c, coboundary2 f a b c = 0) →
        ((∀ x y z : A × A × A,
            starMul2 f g (starMul2 f g x y) z = starMul2 f g x (starMul2 f g y z)) ↔
          ∀ a b c : A, obs f a b c = coboundary2 g a b c) ∧
        (∀ a b c d : A, coboundary3 (obs f) a b c d = 0)) := by
  sorry

end OMA.S_mo_153781_c2
