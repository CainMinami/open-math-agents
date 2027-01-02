-- corrects: arxiv-1805.06062
import Mathlib

/-!
On multiplying curves in the Kauffman bracket skein algebra of the thickened four-holed sphere,
https://arxiv.org/abs/1805.06062
Credit: @Harry-Jing

What the source asks. R. P. Bakshi, S. Mukherjee, J. H. Przytycki, M. Silvero and X. Wang conjecture
(Conjecture 4.10) that products of multicurves in the Kauffman bracket skein algebra of the thickened
four-holed sphere are positive. Part (2), the stronger part: the product of two multicurves decorated by
Chebyshev polynomials of the first kind is a power of A times the sum curve, plus the inverse power times
the difference curve, plus a combination of multicurves decorated by Chebyshev polynomials of the second
kind whose coefficients are polynomials with nonnegative coefficients in A, A⁻¹, R01, R10, R11, y.

What this edition states: a PARTIAL answer. Conjecture 4.10 (2) holds for the two infinite families of
products for which the source gives closed formulas as its evidence for the conjecture (its Theorems 3.5
and 3.6), for their images under the mapping class group PSL(2,ℤ), and for their mirror images: for all
integer vectors u, w with det (u, w) = 1 or -1 and every natural number m, the products (m u) * w and
(m u + w) * w, in both orders, are positive in the sense of the conjecture. With u = (1,0), w = (0,1) these
are the products (m,0) * (0,1) and (m,1) * (0,1) of the source. Since a curve is unchanged by v ↦ -v, this
includes every product of two connected curves whose determinant has absolute value 1, 2, 3, 4 or 6.
The result is that of the source (Theorems 3.5 and 3.6 with the PSL(2,ℤ) action of its Section 4).

What is NOT covered: all other pairs of multicurves, such as (5,2) * (0,1), so the conjecture in general;
and the question about the complexity of the algorithm.
Part (1) of the conjecture (the weaker form, all curves decorated by the first kind) was proved for all
pairs by P. Bousseau, https://arxiv.org/abs/2009.02266; that theorem is not formalized here.

What was wrong before: the earlier statement was an elementary triangle inequality for three fractions,
with no skein algebra in it.

Conventions.
* Coefficients are K = ℤ[A, A⁻¹][a₁, a₂, a₃, a₄], the variables aᵢ being the four boundary curves.
* The skein algebra is given by the presentation of Bullock and Przytycki quoted as Theorem 2.7 of the
  source: generators x = (1,0), y = (0,1), z = (1,1), three commutation relations and the long relation.
  In the long relation the source prints A⁴[(1,1)² + A²(1,0)²]; the factor A² there is a misprint (it
  contradicts Lemma 3.2 of the source and the original presentation), and A⁴[(1,1)² + (1,0)²] is used.
* A multicurve is an integer vector (d, n) up to sign; gcd (d, n) is the number of its components.
  The connected curves are computed from the generators by the determinant one product rule of the source,
  Lemma 3.1: c(v) c(w) = A² c(v+w) + A⁻² c(v-w) + R(v+w) when det (v, w) = 1, along the Farey diagram.
* The conjecture prints the leading powers as A^(±det); this is the exponent for the torus, and for the
  four-holed sphere all formulas of the source (Lemmas 3.1 to 3.3, Theorems 3.5, 3.6, 4.7) have
  A^(±2 det), which is used here.
* Chebyshev polynomials are normalized as in the source: T₀ = 2, T₁ = X, S₀ = 1, S₁ = X, and both satisfy
  Pₙ₊₂ = X Pₙ₊₁ - Pₙ. In Mathlib they are Polynomial.Chebyshev.C and Polynomial.Chebyshev.S.
* Multicurves form a basis of the algebra (Przytycki), so the expansion is unique up to u ↦ -u; this known
  fact is not part of the statement, which asserts that an expansion of the conjectured shape exists.
-/

namespace OMA.S_arxiv_1805_06062_c2

/-- The coefficient ring `ℤ[A, A⁻¹][a₁, a₂, a₃, a₄]`; the variable `aᵢ` is `MvPolynomial.X (i - 1)`. -/
abbrev K : Type := MvPolynomial (Fin 4) (LaurentPolynomial ℤ)

/-- The power `A ^ k` in the coefficient ring, for an integer `k`. -/
noncomputable def A (k : ℤ) : K := MvPolynomial.C (LaurentPolynomial.T k)

/-- The boundary curves `a₁, a₂, a₃, a₄` (indexed from `0`). -/
noncomputable def a (i : Fin 4) : K := MvPolynomial.X i

/-- `R_{1,0} = a₁ a₄ + a₂ a₃`. -/
noncomputable def R10 : K := a 0 * a 3 + a 1 * a 2

/-- `R_{0,1} = a₁ a₂ + a₃ a₄`. -/
noncomputable def R01 : K := a 0 * a 1 + a 2 * a 3

/-- `R_{1,1} = a₁ a₃ + a₂ a₄`. -/
noncomputable def R11 : K := a 0 * a 2 + a 1 * a 3

/-- The central element `y = a₁² + a₂² + a₃² + a₄² + a₁ a₂ a₃ a₄ + (A² - A⁻²)²`. -/
noncomputable def y : K :=
  a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 0 * a 1 * a 2 * a 3 + (A 2 - A (-2)) ^ 2

/-- The free algebra on the three generators `(1,0)`, `(0,1)`, `(1,1)`, numbered `0`, `1`, `2`. -/
abbrev Free : Type := FreeAlgebra K (Fin 3)

/-- The free generator number `i`. -/
noncomputable def g (i : Fin 3) : Free := FreeAlgebra.ι K i

/-- The defining relations of the skein algebra of the thickened four-holed sphere
(Bullock and Przytycki; equations (5) to (8) of the source, with the misprint in (8) corrected). -/
inductive Rel : Free → Free → Prop
  | xy : Rel (A 2 • (g 0 * g 1) - A (-2) • (g 1 * g 0))
      ((A 4 - A (-4)) • g 2 + ((A 2 - A (-2)) * R11) • (1 : Free))
  | yz : Rel (A 2 • (g 1 * g 2) - A (-2) • (g 2 * g 1))
      ((A 4 - A (-4)) • g 0 + ((A 2 - A (-2)) * R10) • (1 : Free))
  | zx : Rel (A 2 • (g 2 * g 0) - A (-2) • (g 0 * g 2))
      ((A 4 - A (-4)) • g 1 + ((A 2 - A (-2)) * R01) • (1 : Free))
  | long : Rel (A 2 • (g 0 * g 1 * g 2))
      (A 4 • (g 2 ^ 2 + g 0 ^ 2) + A (-4) • g 1 ^ 2
        + A 2 • (R10 • g 0 + R11 • g 2) + (A (-2) * R01) • g 1
        + (y - 2 * (A 4 + A (-4))) • (1 : Free))

/-- The Kauffman bracket skein algebra of the thickened four-holed sphere, by its presentation. -/
def Skein : Type := RingQuot Rel

/-- The ring structure of the skein algebra, as a quotient of the free algebra. -/
noncomputable instance : Ring Skein := RingQuot.instRing Rel

/-- The skein algebra is an algebra over the coefficient ring. -/
noncomputable instance : Algebra K Skein := RingQuot.instAlgebra Rel

/-- The generators `(1,0)`, `(0,1)`, `(1,1)` of the skein algebra, numbered `0`, `1`, `2`. -/
noncomputable def gen (i : Fin 3) : Skein := RingQuot.mkAlgHom K Rel (g i)

/-- Curves along the Farey diagram. Let `L`, `R` be the curves of two vectors `v`, `w` with
`det (v, w) = 1`, let `M` be the curve of the mediant `v + w`, and let `p`, `q`, `r` be the central elements
`R_v`, `R_w`, `R_{v+w}` (indices modulo 2). Then `farey L R M p q r i j` is the connected curve with the
slope of `i v + j w`. It descends to the pair `(v, v + w)` when `i ≥ j` and to `(v + w, w)` when `i < j`, and
the new mediants `2 v + w` and `v + 2 w` are computed by the product rule for determinant one. -/
noncomputable def farey (L R M : Skein) (p q r : K) : ℕ → ℕ → Skein
  | _, 0 => L
  | 0, _ + 1 => R
  | i + 1, j + 1 =>
    if j ≤ i then
      farey L M (A (-2) • (L * M - A (-2) • R - q • (1 : Skein))) p r q (i - j) (j + 1)
    else
      farey M R (A (-2) • (M * R - A (-2) • L - p • (1 : Skein))) r q p (i + 1) (j - i)
termination_by i j => i + j

/-- The connected curve in the four-holed sphere with the slope of the integer vector `v = (d, n)`; it
depends on `v` only up to a nonzero factor. Vectors with `d n ≥ 0` are combinations of `(1,0)` and `(0,1)`,
whose mediant is `(1,1)`. The others are, up to sign, combinations of `(0,1)` and `(-1,0)`, whose mediant
`(-1,1)` is given by `(1,0) * (0,1) = A² (1,1) + A⁻² (-1,1) + R_{1,1}`. -/
noncomputable def curve (v : ℤ × ℤ) : Skein :=
  if 0 ≤ v.1 * v.2 then
    farey (gen 0) (gen 1) (gen 2) R10 R01 R11 v.1.natAbs v.2.natAbs
  else
    farey (gen 1) (gen 0) (A 2 • (gen 0 * gen 1 - A 2 • gen 2 - R11 • (1 : Skein)))
      R01 R10 R11 v.2.natAbs v.1.natAbs

/-- The multicurve `(d, n)_T`: the Chebyshev polynomial of the first kind `T_r`, `r = gcd (d, n)`,
evaluated at the connected curve of slope `n / d`. In particular `(0,0)_T = 2`. -/
noncomputable def curveT (v : ℤ × ℤ) : Skein :=
  Polynomial.aeval (curve v) (Polynomial.Chebyshev.C ℤ (Int.gcd v.1 v.2))

/-- The multicurve `(d, n)_S`: the Chebyshev polynomial of the second kind `S_r`, `r = gcd (d, n)`,
evaluated at the connected curve of slope `n / d`. In particular `(0,0)_S = 1`, the empty link. -/
noncomputable def curveS (v : ℤ × ℤ) : Skein :=
  Polynomial.aeval (curve v) (Polynomial.Chebyshev.S ℤ (Int.gcd v.1 v.2))

/-- The coefficients which are polynomials in `A`, `A⁻¹`, `R_{0,1}`, `R_{1,0}`, `R_{1,1}`, `y` with
nonnegative integer coefficients. -/
noncomputable def Nonneg : Subsemiring K :=
  Subsemiring.closure {A 1, A (-1), R01, R10, R11, y}

/-- The determinant `d₁ n₂ - n₁ d₂` of two vectors. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- The assertion of Conjecture 4.10 (2) for the product of the multicurves `v` and `w`:
`v_T * w_T = A^(2 det) (v + w)_T + A^(-2 det) (v - w)_T + ∑ f(u) u_S`, a finite sum over vectors `u`, where
all coefficients `f(u)` are nonnegative polynomials. -/
def PositiveProduct (v w : ℤ × ℤ) : Prop :=
  ∃ f : (ℤ × ℤ) →₀ K, (∀ u, f u ∈ Nonneg) ∧
    curveT v * curveT w =
      A (2 * det v w) • curveT (v + w) + A (-(2 * det v w)) • curveT (v - w)
        + f.sum fun u k => k • curveS u

theorem main : ∀ u w : ℤ × ℤ, (det u w = 1 ∨ det u w = -1) → ∀ m : ℕ,
    PositiveProduct (m • u) w ∧ PositiveProduct w (m • u) ∧
      PositiveProduct (m • u + w) w ∧ PositiveProduct w (m • u + w) := by sorry

end OMA.S_arxiv_1805_06062_c2
