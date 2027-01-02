-- corrects: mo-412192-c2
import Mathlib

/-!
https://mathoverflow.net/questions/412192

The missing bridge in mo-412192-c2 is twofold: linking the rational X₀(2) correspondence to
elliptic-curve 2-isogenies, and linking those 2-isogenies to the q-expansion of the modular
j-invariant so that the appearance of a² + 3a − 2b as the trace constant term is explained
structurally rather than by matching numerals.

Here we define E₄, E₆, Δ = (E₄³ − E₆²)/1728, and qJ = q · j(q) as formal power series over ℚ,
and place the elliptic curve y² = x³ − (E₄(q)/48) x − (E₆(q)/864) over the field
Frac(ℚ⟦h⟧) where h = q^{1/2} (so q = h² and q² = h⁴). Its Weierstrass invariant is j(q).

For any elliptic curve over a characteristic-zero field with rational two-torsion, translating
each nonzero two-torsion point to x = 0 yields an explicit degree-two quotient curve whose
coordinate map pairs affine points under translation by that two-torsion point. The source and
quotient j-invariants are parametrized by (T + 256)³/T² and (T + 16)³/T, and summing over the
three two-torsion points gives a universal quadratic polynomial J² + c₁ J + c₀ in J whose
constant term at J = 0 is 3 · (16 · (16 − 1)³), since all three parameters equal −256 there.

For the Fourier curve qCurve over Frac(ℚ⟦h⟧), we show that its three two-isogeny neighbours
are j(q²), j(q^{1/2}), and j(−q^{1/2}). Furthermore, for any formal Laurent series
f(q) = q⁻¹ + a + b q + ⋯ satisfying f(q²) + f(q^{1/2}) + f(−q^{1/2}) = f(q)² + c₁ f(q) + c₀,
comparing coefficients forces c₁ = −2a and c₀ = a² + 3a − 2b. Combining this with the J = 0
evaluation structurally explains a² + 3a − 2b = 3 · 16 · 15³ = 2⁴ · 3⁴ · 5³.

The coefficient convolution and trace calculation use the approach of mo-412192-c2.
-/

namespace OMA.S_mo_412192_c3

open PowerSeries

noncomputable def e4 : PowerSeries ℚ :=
  mk fun n => if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, (d : ℚ) ^ 3

noncomputable def e6 : PowerSeries ℚ :=
  mk fun n => if n = 0 then 1 else -504 * ∑ d ∈ n.divisors, (d : ℚ) ^ 5

noncomputable def delta : PowerSeries ℚ :=
  C (1 / 1728) * (e4 ^ 3 - e6 ^ 2)

noncomputable def deltaUnit : PowerSeries ℚ :=
  mk fun n => coeff (n + 1) delta

noncomputable def qJ : PowerSeries ℚ :=
  e4 ^ 3 * invOfUnit deltaUnit 1

noncomputable def substPow (k : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => if k ∣ n then coeff (n / k) f else 0

noncomputable def substNeg (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1) f

def shortModel {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

def pointedModel {R : Type*} [CommRing R] (u v : R) : WeierstrassCurve R :=
  ⟨0, u, 0, v, 0⟩

noncomputable def modelJ {K : Type*} [Field K] (W : WeierstrassCurve K) : K :=
  W.c₄ ^ 3 / W.Δ

noncomputable def quotientModel {K : Type*} [Field K] (u v : K) : WeierstrassCurve K :=
  pointedModel (-2 * u) (u ^ 2 - 4 * v)

noncomputable def quotientX {K : Type*} [Field K] (u v x : K) : K := x + u + v / x

noncomputable def quotientY {K : Type*} [Field K] (v x y : K) : K :=
  y * (1 - v / x ^ 2)

noncomputable def param {K : Type*} [Field K] (r s t : K) : K :=
  256 * (r - s) * (r - t) / (s - t) ^ 2

noncomputable def neighbour {K : Type*} [Field K] (A r : K) : K :=
  modelJ (quotientModel (3 * r) (3 * r ^ 2 + A))

def IsRootTriple {K : Type*} [Field K] (A B r s t : K) : Prop :=
  r + s + t = 0 ∧ r * s + r * t + s * t = A ∧ -(r * s * t) = B

noncomputable def levelTwoTrace {K : Type*} [Field K] (A r s t : K) : K :=
  neighbour A r + neighbour A s + neighbour A t

/-- Field of formal Laurent series in `h = q^{1/2}` (so `q = X ^ 2` and `q ^ 2 = X ^ 4`). -/
abbrev QField := FractionRing (PowerSeries ℚ)

noncomputable def qImage : PowerSeries ℚ →+* QField := algebraMap _ _

/-- Formal Laurent series `j(q^{1/2}) = qJ(h) / h`. -/
noncomputable def jAtHalf : QField := qImage qJ / qImage X

/-- Formal Laurent series `j(-q^{1/2}) = qJ(-h) / (-h)`. -/
noncomputable def jAtNegHalf : QField := qImage (substNeg qJ) / (-qImage X)

/-- Formal Laurent series `j(q) = qJ(h^2) / h^2`. -/
noncomputable def jAtQ : QField := qImage (substPow 2 qJ) / qImage (X ^ 2)

/-- Formal Laurent series `j(q^2) = qJ(h^4) / h^4`. -/
noncomputable def jAtQ2 : QField := qImage (substPow 4 qJ) / qImage (X ^ 4)

/-- The elliptic curve `y² = x³ − (E₄(q)/48) x − (E₆(q)/864)` over `Frac(ℚ⟦q^{1/2}⟧)`. -/
noncomputable def qCurve : WeierstrassCurve QField :=
  shortModel (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864)

theorem main :
    let a := coeff 1 qJ
    let b := coeff 2 qJ
    delta = X * deltaUnit ∧ constantCoeff deltaUnit = 1 ∧
    constantCoeff qJ = 1 ∧ a = 744 ∧ b = 196884 ∧
    (∀ (K : Type) [Field K] (W : WeierstrassCurve K) [W.IsElliptic],
      modelJ W = W.j) ∧
    (∀ (K : Type) [Field K] [CharZero K] (u v : K),
      v ≠ 0 → u ^ 2 - 4 * v ≠ 0 →
      (quotientModel u v).Δ ≠ 0 ∧
      (∀ x y : K, x ≠ 0 → y ^ 2 = x ^ 3 + u * x ^ 2 + v * x →
        let W := (pointedModel u v).toAffine
        W.addX x 0 (y / x) = v / x ∧
        W.addY x 0 y (y / x) = -v * y / x ^ 2 ∧
        quotientY v x y ^ 2 =
          quotientX u v x ^ 3 - 2 * u * quotientX u v x ^ 2 +
            (u ^ 2 - 4 * v) * quotientX u v x) ∧
      (∀ x y : K, x ≠ 0 →
        quotientX u v (v / x) = quotientX u v x ∧
        quotientY v (v / x) (-v * y / x ^ 2) = quotientY v x y) ∧
      (∀ x z : K, x ≠ 0 → z ≠ 0 →
        (quotientX u v x = quotientX u v z ↔ x = z ∨ x * z = v))) ∧
    (∃ c₁ c₀ : ℚ,
      (∀ (K : Type) [Field K] [CharZero K] (A B r s t : K),
        (shortModel A B).Δ ≠ 0 → IsRootTriple A B r s t →
        let J := modelJ (shortModel A B)
        let T := param r s t
        (∀ x : K, (x + r) ^ 3 + A * (x + r) + B =
          x ^ 3 + (3 * r) * x ^ 2 + (3 * r ^ 2 + A) * x) ∧
        T ≠ 0 ∧ J = (T + 256) ^ 3 / T ^ 2 ∧
        neighbour A r = (T + 16) ^ 3 / T ∧
        levelTwoTrace A r s t = J ^ 2 + (c₁ : K) * J + (c₀ : K) ∧
        levelTwoTrace A r s t = (J - (a : K)) ^ 2 + 3 * (a : K) - 2 * (b : K) ∧
        (J = 0 → neighbour A r = 16 * (16 - 1) ^ 3 ∧
          neighbour A s = 16 * (16 - 1) ^ 3 ∧ neighbour A t = 16 * (16 - 1) ^ 3)) ∧
      c₁ = -2 * a ∧ c₀ = a ^ 2 + 3 * a - 2 * b) ∧
    qCurve.Δ ≠ 0 ∧ modelJ qCurve = jAtQ ∧
    (∃ r s t : QField,
      IsRootTriple (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864) r s t ∧
      neighbour (-qImage (substPow 2 e4) / 48) r = jAtQ2 ∧
      neighbour (-qImage (substPow 2 e4) / 48) s = jAtHalf ∧
      neighbour (-qImage (substPow 2 e4) / 48) t = jAtNegHalf) ∧
    (∀ (f : PowerSeries ℚ) (c₁ c₀ : ℚ), constantCoeff f = 1 →
      qImage (substPow 4 f) / qImage (X ^ 4) +
        qImage f / qImage X + qImage (substNeg f) / (-qImage X) =
        (qImage (substPow 2 f) / qImage (X ^ 2)) ^ 2 +
          (c₁ : QField) * (qImage (substPow 2 f) / qImage (X ^ 2)) + (c₀ : QField) →
      c₁ = -2 * coeff 1 f ∧ c₀ = coeff 1 f ^ 2 + 3 * coeff 1 f - 2 * coeff 2 f) ∧
    (∃ r s t : ℂ, IsRootTriple 0 1 r s t ∧ (shortModel (0 : ℂ) 1).Δ ≠ 0 ∧
      modelJ (shortModel (0 : ℂ) 1) = 0) ∧
    a ^ 2 + 3 * a - 2 * b = 3 * (16 * (16 - 1) ^ 3) ∧
    a ^ 2 + 3 * a - 2 * b = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 ∧
    (∀ p : ℕ, p.Prime →
      (p ∣ (a ^ 2 + 3 * a - 2 * b).num.natAbs ↔ p = 2 ∨ p = 3 ∨ p = 5)) := by sorry

end OMA.S_mo_412192_c3
