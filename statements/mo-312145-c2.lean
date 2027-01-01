-- corrects: mo-312145
import Mathlib

/-!
# Characterization of power series with polynomial inverses

Source: https://mathoverflow.net/questions/312145
MathOverflow 312145 (score 3, 0 answers, 2 comments) asks for a characterization of all
formal power series `f(T) = sum_{k=0}^infty a_k T^k in U(A[[T]])` over a commutative ring `A`
whose inverse `1/f` lies in the polynomial ring `A[T]`, noting that:
- such series form a commutative submonoid of `U(A[[T]])`,
- if `f` is itself a polynomial, `1/f in A[T]` iff `a_0 in A^x` and `a_1, ..., a_n` are
  nilpotent, while `1/(1 - T) = sum T^k` shows higher coefficients need not be nilpotent in
  general,
- a score-5 comment observes that multiplying by the polynomial inverse yields a linear
  recurrence relation with initial conditions, and that over an integral domain partial
  fractions yield a closed form in terms of the roots of the polynomial inverse.

The parent statement `mo-312145` (by @AndrewG179, PR #172015; flagged on 2026-12-13) stated
only the aside that `1/(1 - T)` does not have all higher coefficients nilpotent, without
stating any characterization.

This corrected edition preserves the parent theorem verbatim and states:
1. **Parent `mo-312145` verbatim.**
2. **General commutative-ring characterization** (answering the main question and the score-5
   comment): `f in A[[T]]` has a polynomial inverse iff its coefficients satisfy a finite
   homogeneous linear recurrence `sum_{i=0}^{min d n} c_i a_{n - i} = 0` for all `n >= 1`
   with `c_0 a_0 = 1`; the polynomial inverse is unique; such series form a submonoid of
   `A[[T]]` contained in `U(A[[T]])` (with `p in A[T]` a unit in `A[[T]]` iff `p(0)` is a unit
   in `A`); and when `f` is a polynomial, `f` has a polynomial inverse iff `f` is a unit in
   `A[T]` iff `f(0)` is a unit and all higher coefficients are nilpotent.
3. **Field characterization (Kronecker Hankel rank and exact divisibility):** over any field
   `K`, `f` is rational (`f * p = q` with `p, q in K[T]`, `p(0) != 0`) iff all `(r + 1) x (r + 1)`
   shifted Hankel minors vanish past some index `N`; `f` has a polynomial inverse iff
   additionally `q` divides `p` in `K[T]`.
4. **Partial-fraction closed form for distinct roots** (for any field `K`, matching the
   score-5 comment): for `p(T) = c prod_{j=1}^d (1 - lam_j T)` with `c != 0`, `d >= 1`, and
   pairwise distinct nonzero `lam_j`, the unique power-series inverse `f` satisfies
   `coeff n f = c^{-1} sum_{j=1}^d lam_j^{n + d - 1} / prod_{l != j} (lam_j - lam_l)` for
   all `n >= 0`.

Not covered: explicit recognition algorithms for repeated-root factorizations over general
commutative rings (with zero divisors) or a classification beyond the recurrence, Hankel-rank,
and partial-fraction characterizations.

Parent formalization: @AndrewG179 (PR #172015).
Credit: @yhay81
-/

namespace OMA.S_mo_312145_c2

/-- `f` admits a polynomial inverse in `PowerSeries A`. -/
def HasPolyInverse (A : Type*) [CommRing A] (f : PowerSeries A) : Prop :=
  ∃ p : Polynomial A, f * (p : PowerSeries A) = 1

/-- The commutative submonoid of `PowerSeries A` consisting of series with polynomial inverses. -/
def polyInvSubmonoid (A : Type*) [CommRing A] : Submonoid (PowerSeries A) where
  carrier := {f | HasPolyInverse A f}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨q * p, ?_⟩
    rw [Polynomial.coe_mul, ← mul_assoc, mul_assoc f g, hq, mul_one, hp]

/-- An `r x r` submatrix of the infinite Hankel matrix `(coeff (N + i + j) f)`. -/
noncomputable def hankelSubmatrix {K : Type*} [CommRing K] (f : PowerSeries K) (r N : ℕ)
    (rows cols : Fin r → ℕ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => PowerSeries.coeff (N + rows i + cols j) f

theorem main :
    (∀ (A : Type) [CommRing A] [Nontrivial A],
      ∃ f : PowerSeries A, (∃ p : Polynomial A, f * (p : PowerSeries A) = 1) ∧
        ¬ ∀ k : ℕ, 1 ≤ k → IsNilpotent (PowerSeries.coeff k f)) ∧
    (∀ (A : Type) [CommRing A],
      (∀ f : PowerSeries A,
        HasPolyInverse A f ↔
          ∃ (d : ℕ) (c : Fin (d + 1) → A),
            c 0 * PowerSeries.coeff 0 f = 1 ∧
            ∀ n : ℕ, 1 ≤ n →
              ∑ i : Fin (d + 1),
                (if i.val ≤ n then c i * PowerSeries.coeff (n - i.val) f else 0) = 0) ∧
      (∀ f : PowerSeries A, ∀ p q : Polynomial A,
        f * (p : PowerSeries A) = 1 → f * (q : PowerSeries A) = 1 → p = q) ∧
      (∀ f : PowerSeries A, HasPolyInverse A f →
        IsUnit f ∧ IsUnit (PowerSeries.coeff 0 f)) ∧
      (∀ p : Polynomial A, IsUnit (p : PowerSeries A) ↔ IsUnit (p.coeff 0)) ∧
      (∀ p : Polynomial A,
        HasPolyInverse A (p : PowerSeries A) ↔
          IsUnit p ∧ IsUnit (p.coeff 0) ∧ ∀ k : ℕ, 1 ≤ k → IsNilpotent (p.coeff k)) ∧
      (∀ f g : PowerSeries A,
        f ∈ polyInvSubmonoid A → g ∈ polyInvSubmonoid A →
          f * g ∈ polyInvSubmonoid A ∧ (1 : PowerSeries A) ∈ polyInvSubmonoid A)) ∧
    (∀ (K : Type) [Field K] (f : PowerSeries K),
      ((∃ p q : Polynomial K, p.coeff 0 ≠ 0 ∧
          f * (p : PowerSeries K) = (q : PowerSeries K)) ↔
        (∃ r N : ℕ, ∀ rows cols : Fin (r + 1) → ℕ,
          (hankelSubmatrix f (r + 1) N rows cols).det = 0)) ∧
      (HasPolyInverse K f ↔
        ∃ p q : Polynomial K, p.coeff 0 ≠ 0 ∧
          f * (p : PowerSeries K) = (q : PowerSeries K) ∧ q ∣ p)) ∧
    (∀ (K : Type) [Field K] (d : ℕ), 1 ≤ d →
      ∀ (c : K), c ≠ 0 → ∀ (lam : Fin d → K),
        Function.Injective lam → (∀ j : Fin d, lam j ≠ 0) →
        let p : Polynomial K :=
          Polynomial.C c * ∏ j : Fin d, (1 - Polynomial.C (lam j) * Polynomial.X)
        let f : PowerSeries K :=
          PowerSeries.mk fun n =>
            c⁻¹ * ∑ j : Fin d,
              lam j ^ (n + d - 1) * (∏ l ∈ Finset.univ.erase j, (lam j - lam l))⁻¹
        f * (p : PowerSeries K) = 1 ∧ HasPolyInverse K f) := by
  sorry

end OMA.S_mo_312145_c2
