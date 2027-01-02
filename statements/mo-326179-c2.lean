-- corrects: mo-326179
import Mathlib

/-!
# Flattening a connection on a Kähler manifold
https://mathoverflow.net/questions/326179

A sufficient Hodge-theoretic context for the formal question, in the spirit of
Goldman and Millson, *The deformation theory of representations of fundamental
groups of compact Kähler manifolds*, §7. We take the usual linear Hodge
decompositions and Kähler identities as hypotheses. We do not assume the
ddᶜ lemma, formality or any lifting property for connections.

For a harmonic matrix-valued one-form the sole obstruction is the de Rham
class of its wedge square. The canonical normalization takes every coefficient
after the first in im dᶜ on functions. Uniqueness is only in this normalization.
-/

namespace OMA.S_mo_326179_c2
open scoped Manifold ContDiff Matrix.Norms.Elementwise
open Finset

abbrev Coord (m : ℕ) := Fin m → ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

abbrev LocalForms (M : Type) (m k : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] := M → Coord m → Coord m [⋀^Fin k]→L[ℝ] V

section Charts
variable {M : Type} {m k r : ℕ} [TopologicalSpace M] [ChartedSpace (Coord m) M]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth chart representatives, extended by zero outside each chart target. -/
def GlobalForm (a : LocalForms M m k V) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (a p) (chartAt (Coord m) p).target) ∧
  (∀ p x, x ∉ (chartAt (Coord m) p).target → a p x = 0) ∧
  ∀ p q x, x ∈ (chartAt (Coord m) p).target →
    (chartAt (Coord m) p).symm x ∈ (chartAt (Coord m) q).source →
    let t := (chartAt (Coord m) q) ∘ (chartAt (Coord m) p).symm
    ∀ v, a p x v = a q (t x) (fun i => fderiv ℝ t x (v i))

/-- A positive closed real (1,1)-form, with g(u,v) = Ω(u,Jv). -/
def Kahler (Ω : LocalForms M m 2 ℝ) : Prop :=
  GlobalForm Ω ∧ ∀ p x, x ∈ (chartAt (Coord m) p).target →
    extDeriv (Ω p) x = 0 ∧
    (∀ u v, Ω p x ![Complex.I • u, Complex.I • v] = Ω p x ![u,v]) ∧
    ∀ u : Coord m, u ≠ 0 → 0 < Ω p x ![u, Complex.I • u]

/-- A presentation of the entire additive group of smooth End(ℂʳ)-valued k-forms. -/
structure Presentation (M : Type) (m r k : ℕ) [TopologicalSpace M]
    [ChartedSpace (Coord m) M] (X : Type) [AddCommGroup X] where
  rep : X →+ LocalForms M m k (Mat r)
  faithful : Function.Injective rep
  full : ∀ a, (∃ b, rep b = a) ↔ GlobalForm a

def IsD (a : LocalForms M m k (Mat r)) (b : LocalForms M m (k+1) (Mat r)) : Prop :=
  ∀ p x, x ∈ (chartAt (Coord m) p).target → b p x = extDeriv (a p) x

/-- J acts on all arguments of a form. Our convention is dᶜ = J⁻¹ d J. -/
def IsDc (a : LocalForms M m k (Mat r)) (b : LocalForms M m (k+1) (Mat r)) : Prop :=
  ∃ t : LocalForms M m k (Mat r),
    (∀ p x v, t p x v = a p x (fun i => Complex.I • v i)) ∧
    ∀ p x, x ∈ (chartAt (Coord m) p).target →
      ∀ v, b p x (fun i => Complex.I • v i) = extDeriv (t p) x v

/-- Λb = 0, expressed by contraction in unitary frames for Ω. -/
def Primitive (Ω : LocalForms M m 2 ℝ) (b : LocalForms M m 2 (Mat r)) : Prop :=
  ∀ p x, x ∈ (chartAt (Coord m) p).target →
    ∀ e : Module.Basis (Fin m) ℂ (Coord m),
      (∀ i j, Ω p x ![e i, e j] = 0 ∧
        Ω p x ![e i, Complex.I • e j] = if i = j then 1 else 0) →
      ∑ i, b p x ![e i, Complex.I • e i] = 0
end Charts

variable (F A B C : Type) [AddCommGroup F] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The degrees 0 through 3 of the de Rham calculus used below. Multiplication
is wedge with composition in the displayed order. -/
structure Calculus where
  d₀ : F →+ A
  d : A →+ B
  d₂ : B →+ C
  c₀ : F →+ A
  c : A →+ B
  c₂ : B →+ C
  mul : A →+ A →+ B
  left : B →+ A →+ C
  right : A →+ B →+ C
  fa : F → A → A
  af : A → F → A
  fb : F → B → B
  bf : B → F → B
  assoc : ∀ a b e, left (mul a b) e = right a (mul b e)
  deriv : ∀ a b, d₂ (mul a b) = left (d a) b - right a (d b)
  derivC : ∀ a b, c₂ (mul a b) = left (c a) b - right a (c b)
  squareC : ∀ f, c (c₀ f) = 0
  derivFA : ∀ f a, c (fa f a) = mul (c₀ f) a + fb f (c a)
  derivAF : ∀ a f, c (af a f) = bf (c a) f - mul a (c₀ f)
  fb_zero : ∀ f, fb f 0 = 0
  bf_zero : ∀ f, bf 0 f = 0

variable {F A B C}

/-- Linear analytic hypotheses. In standard notation h = d*G, k = (dᶜ)*G,
P is harmonic projection, common to both Laplacians. The mixed identities
come from the Kähler anticommutation relations and commutation with G. -/
structure Hodge (D : Calculus F A B C) where
  P₁ : A →+ A
  P₂ : B →+ B
  h₁ : A →+ F
  h₂ : B →+ A
  h₃ : C →+ B
  k₁ : A →+ F
  k₂ : B →+ A
  split₁ : ∀ a, D.d₀ (h₁ a) + h₂ (D.d a) + P₁ a = a
  split₂ : ∀ b, D.d (h₂ b) + h₃ (D.d₂ b) + P₂ b = b
  splitC : ∀ a, D.c₀ (k₁ a) + k₂ (D.c a) + P₁ a = a
  dP : ∀ a, D.d (P₁ a) = 0
  cP : ∀ a, D.c (P₁ a) = 0
  Pd : ∀ a, P₂ (D.d a) = 0
  Pc : ∀ a, P₂ (D.c a) = 0
  Pc₀ : ∀ f, P₁ (D.c₀ f) = 0
  Ph : ∀ b, P₁ (h₂ b) = 0
  mixed₀ : ∀ f, h₁ (D.c₀ f) = 0
  mixed₂ : ∀ b, D.c (h₂ b) + h₃ (D.c₂ b) = 0

/-- Coordinate interpretation for the trivial Hermitian bundle with its
trivial connection. On one-forms d* = ±Λdᶜ by the Kähler identities. -/
structure Geometry {M : Type} {m : ℕ} [TopologicalSpace M] [ChartedSpace (Coord m) M]
    (Ω : LocalForms M m 2 ℝ) (r : ℕ) (D : Calculus F A B C) (H : Hodge D) where
  f : Presentation M m r 0 F
  a : Presentation M m r 1 A
  b : Presentation M m r 2 B
  e : Presentation M m r 3 C
  d₀ : ∀ u, IsD (f.rep u) (a.rep (D.d₀ u))
  d : ∀ u, IsD (a.rep u) (b.rep (D.d u))
  d₂ : ∀ u, IsD (b.rep u) (e.rep (D.d₂ u))
  c₀ : ∀ u, IsDc (f.rep u) (a.rep (D.c₀ u))
  c : ∀ u, IsDc (a.rep u) (b.rep (D.c u))
  c₂ : ∀ u, IsDc (b.rep u) (e.rep (D.c₂ u))
  wedge : ∀ u v p x y z, b.rep (D.mul u v) p x ![y,z] =
    a.rep u p x ![y] * a.rep v p x ![z] - a.rep u p x ![z] * a.rep v p x ![y]
  harmonic : ∀ u, H.P₁ u = u ↔ D.d u = 0 ∧ Primitive Ω (b.rep (D.c u))

section Deformation
variable {M : Type} {m r : ℕ} [TopologicalSpace M] [ChartedSpace (Coord m) M]

/-- The analytic input is independent of the perturbation and of the formal
parameter. The presentations range over all global smooth forms. -/
def HasHodgeData (Ω : LocalForms M m 2 ℝ) (r : ℕ) : Prop :=
  ∃ (F A B C : Type) (_iF : AddCommGroup F) (_iA : AddCommGroup A)
    (_iB : AddCommGroup B) (_iC : AddCommGroup C)
    (D : Calculus F A B C) (H : Hodge D), Nonempty (Geometry Ω r D H)

/-- Closed and coclosed, using the one-form Kähler identity for d*. -/
def Harmonic (Ω : LocalForms M m 2 ℝ) (η : LocalForms M m 1 (Mat r)) : Prop :=
  GlobalForm η ∧ IsD η 0 ∧ ∃ b, IsDc η b ∧ Primitive Ω b

/-- The obstruction is zero in cohomology. The commutators may be nonzero. -/
def ExactSquare (η : LocalForms M m 1 (Mat r)) : Prop :=
  ∃ β : LocalForms M m 1 (Mat r), GlobalForm β ∧
    ∀ p x, x ∈ (chartAt (Coord m) p).target → ∀ y z,
      extDeriv (β p) x ![y,z] =
        η p x ![y] * η p x ![z] - η p x ![z] * η p x ![y]

/-- All coefficients of the curvature of d + ∑ₙ ℏⁿ⁺¹ aₙ vanish. -/
def Flat (a : ℕ → LocalForms M m 1 (Mat r)) : Prop :=
  (∀ n, GlobalForm (a n)) ∧ IsD (a 0) 0 ∧
    ∀ (n : ℕ) p x, x ∈ (chartAt (Coord m) p).target → ∀ y z,
      extDeriv (a (n+1) p) x ![y,z] =
        -∑ ij ∈ antidiagonal n,
          (a ij.1 p x ![y] * a ij.2 p x ![z] - a ij.1 p x ![z] * a ij.2 p x ![y])

def Normalized (a : ℕ → LocalForms M m 1 (Mat r)) : Prop :=
  ∀ n, ∃ f : LocalForms M m 0 (Mat r), GlobalForm f ∧ IsDc f (a (n+1))
end Deformation

theorem main :
    ∀ (m r : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Coord m) M] [IsManifold 𝓘(ℂ, Coord m) ∞ M]
      (Ω : LocalForms M m 2 ℝ), Kahler Ω → HasHodgeData Ω r →
    ∀ η : LocalForms M m 1 (Mat r), Harmonic Ω η →
      ((∃ a, a 0 = η ∧ Flat a) ↔ ExactSquare η) ∧
      (ExactSquare η → ∃! a, a 0 = η ∧ Flat a ∧ Normalized a) := by sorry

end OMA.S_mo_326179_c2
