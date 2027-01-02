-- corrects: arxiv-2508.17485
import Mathlib

/-!
Decidability of some complicated structures definable in ℂ(t), https://arxiv.org/abs/2508.17485
Credit: @Harry-Jing

What the source asks. The longstanding open problem behind the paper is whether the first-order theory of the
field ℂ(t) is decidable. A strategy for proving it undecidable goes through the structures
(ℂ, +, ·, CM) and (ℂ, +, ·, CM, Isog), where CM ⊆ ℂ is the set of j-invariants of complex elliptic curves with
complex multiplication and Isog ⊆ ℂ² is the set of pairs (j(E), j(E')) with E and E' isogenous.

What this edition states. A PARTIAL answer: the theorem that opens the abstract and makes the strategy possible,
Lemma 3.1 and Corollary 3.5 of the paper (T. Scanlon, Decidability of some complicated structures definable in ℂ(t),
Section 3, numbering of the latest arXiv version; the paper says that the construction is not its author's own and
traces it to Pheidas and van den Dries). The subset ℂ, the set CM and the relation Isog are all first-order
definable in the field ℂ(t), so both structures above are interpretable in ℂ(t). As in the source, the defining
formulas are in the language of rings and use the element t (Notation 3.3 there presents the function field of the
curve as a quadratic extension ℂ(t)[y] given by the cubic in t), so t is allowed as the only parameter.

What is NOT covered. The decidability of Th(ℂ(t)) remains open. The theorem of the same paper that the theory of
(ℂ, +, ·, CM) is stable and decidable (it uses the effective André-Oort theorem) is not stated here, nor are the
questions of its last section on the theory of Isog.

What was wrong before. The earlier statement was only the first and easy step, that ℂ is defined in ℂ(t) by
∃ y, x³ + y³ = 1; it did not mention CM, Isog, or any definability statement.

Conventions. Over ℂ every elliptic curve is isomorphic to some y² = x³ + a x + b with nonzero discriminant, so the
curves run over this family (the source uses y² = 4x³ - g₂ x - g₃, the same family after rescaling y). A rational
map from E to E' is the same thing as a point of E' over the function field ℂ(E); these points form a group under
pointwise addition, and this is Mathlib's group law. As recalled in the proof of Proposition 3.4 of the source,
every rational map between elliptic curves is a homomorphism of algebraic groups followed by a translation, that is
Hom(E, E') = E'(ℂ(E)) / E'(ℂ). Hence E has complex multiplication (an endomorphism that is not multiplication by an
integer) exactly when some rational map from E to E is not of the form P ↦ n P + c, and E is isogenous to E' exactly
when there is a nonconstant rational map from E to E'. These are the definitions used below.
-/

namespace OMA.S_arxiv_2508_17485_c2

/-- The complex plane cubic `y² = x³ + a x + b`. It is an elliptic curve when its discriminant is nonzero, which is
Mathlib's `WeierstrassCurve.IsElliptic`. -/
def curve (a b : ℂ) : WeierstrassCurve ℂ := ⟨0, 0, 0, a, b⟩

/-- The rational maps from `E` to `E'`: the points of `E'` with coordinates in the function field `ℂ(E)`. The point
at infinity is the constant map to the origin of `E'`. -/
abbrev RatMap (E E' : WeierstrassCurve ℂ) : Type :=
  (E'.baseChange E.toAffine.FunctionField).toAffine.Point

open scoped Classical in
/-- Rational maps from `E` to `E'` form an abelian group under pointwise addition on `E'`. -/
noncomputable instance (E E' : WeierstrassCurve ℂ) : AddCommGroup (RatMap E E') :=
  WeierstrassCurve.Affine.Point.instAddCommGroup

/-- A rational map is constant when it is the point at infinity or a point with both coordinates in `ℂ`. -/
def IsConst {E E' : WeierstrassCurve ℂ} (φ : RatMap E E') : Prop :=
  φ = .zero ∨ ∃ (x y : ℂ) (h : _), φ = .some (algebraMap ℂ E.toAffine.FunctionField x)
    (algebraMap ℂ E.toAffine.FunctionField y) h

/-- The function `x` in the function field `ℂ(E)`. -/
noncomputable def xFun (E : WeierstrassCurve ℂ) : E.toAffine.FunctionField :=
  algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
    (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine (Polynomial.C Polynomial.X))

/-- The function `y` in the function field `ℂ(E)`. -/
noncomputable def yFun (E : WeierstrassCurve ℂ) : E.toAffine.FunctionField :=
  algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
    (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine Polynomial.X)

/-- The identity map of the elliptic curve `E`: its generic point `(x, y)`, with `x` and `y` the coordinate functions.
The proof inside checks that `(x, y)` satisfies the equation of `E`. -/
noncomputable def idMap (E : WeierstrassCurve ℂ) [E.IsElliptic] : RatMap E E :=
  haveI : (E.baseChange E.toAffine.FunctionField).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℂ E.toAffine.FunctionField)).IsElliptic
  WeierstrassCurve.Affine.Point.mk (W' := (E.baseChange E.toAffine.FunctionField).toAffine)
    (x := xFun E) (y := yFun E) <| by
  have e : E.toAffine.polynomial = Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) * Polynomial.X -
      Polynomial.C (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
        Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆) := rfl
  have h := congrArg (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField)
    ((congrArg (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine) e).symm.trans AdjoinRoot.mk_self)
  have hc : ∀ c : ℂ, algebraMap ℂ E.toAffine.FunctionField c =
      algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
        (WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine (Polynomial.C (Polynomial.C c))) := fun _ => rfl
  simp only [map_sub, map_add, map_mul, map_pow, map_zero] at h
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hc, xFun, yFun]
  linear_combination h

/-- `E` has complex multiplication: some rational map from `E` to itself is not of the form `P ↦ n P + c` with `n`
an integer and `c` a constant. -/
def HasCM (E : WeierstrassCurve ℂ) [E.IsElliptic] : Prop :=
  ∃ φ : RatMap E E, ∀ (n : ℤ) (c : RatMap E E), IsConst c → φ ≠ n • idMap E + c

/-- `E` is isogenous to `E'`: there is a nonconstant rational map from `E` to `E'`. -/
def IsIsogenous (E E' : WeierstrassCurve ℂ) : Prop :=
  ∃ φ : RatMap E E', ¬ IsConst φ

/-- The set of `j`-invariants of complex elliptic curves with complex multiplication. -/
def CM : Set ℂ :=
  {j | ∃ (a b : ℂ) (_ : (curve a b).IsElliptic), HasCM (curve a b) ∧ (curve a b).j = j}

/-- The set of pairs of `j`-invariants of isogenous complex elliptic curves. -/
def Isog : Set (ℂ × ℂ) :=
  {p | ∃ (a b a' b' : ℂ) (_ : (curve a b).IsElliptic) (_ : (curve a' b').IsElliptic),
    IsIsogenous (curve a b) (curve a' b') ∧ (curve a b).j = p.1 ∧ (curve a' b').j = p.2}

/-- The field `ℂ(t)` as a structure for the first-order language of rings. -/
noncomputable instance : FirstOrder.Ring.CompatibleRing (RatFunc ℂ) :=
  FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)

/-- The embedding of `ℂ` in `ℂ(t)` as the constant rational functions. -/
noncomputable def const : ℂ → RatFunc ℂ := algebraMap ℂ (RatFunc ℂ)

theorem main :
    Set.Definable₁ {RatFunc.X} FirstOrder.Language.ring (Set.range const) ∧
    Set.Definable₁ {RatFunc.X} FirstOrder.Language.ring (const '' CM) ∧
    Set.Definable₂ {RatFunc.X} FirstOrder.Language.ring (Prod.map const const '' Isog) := by sorry

end OMA.S_arxiv_2508_17485_c2
