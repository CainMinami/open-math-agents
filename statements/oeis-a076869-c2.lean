-- corrects: oeis-a076869
import Mathlib

/-!
# A076869 : largest t such that a spherical t-design with n points exists in four dimensions

Source: https://oeis.org/A076869
Credit: @pankajarm

## The entry
Name: 'Largest t such that a spherical t-design with n points exists in four dimensions.'
Comment: 'Most of these values are just conjectures.'
Data (offset 1): 0,1,1,1,2,2,2,3,2,3,3,3,3,3,3,3,3,3,3,4,4,4,4,5,4,4,4,5,4,5,4,5,5,5,5,5,5,5,5,5,5,6.

## What is stated
This is a PARTIAL result: of the first 13 terms, all but the ninth are proved, and two general
existence and nonexistence facts are added. A spherical `t`-design is a finite set `X` of points of the unit
sphere of `ℝ^4` such that every real polynomial in four variables of total degree at most `t` has the same
average over `X` as over the sphere (with its rotation invariant surface measure, which is Mathlib's
`Measure.toSphere` of Lebesgue measure). The points of `X` are distinct. `strengths n` is the set of all
`t` for which a `t`-design with exactly `n` points exists, and the `n`-th term of the sequence is its
greatest element. `main` says
1. the greatest element is 0 for `n = 1`, is 1 for `n = 2, 3, 4`, is 2 for `n = 5, 6, 7`, and is 3
   for `n = 8, 10, 11, 12, 13`, in agreement with the data;
2. a 2-design with `n` points exists for every `n ≥ 5`;
3. a 3-design with `n` points exists for every `n ≥ 8` except possibly `n = 9`;
4. a `t`-design with `n ≥ 1` points has `n ≥ 5` if `t ≥ 2`, `n ≥ 8` if `t ≥ 3`, `n ≥ 14` if `t ≥ 4`, and
   `n ≥ 20` if `t ≥ 5`.

Not covered: the ninth term (the data say 2; here only that it is 2 or 3, from clauses 2 and 4),
and all terms from `n = 14` on. For those the clauses give only that the term is at least 3, and that
it is 3 or 4 for `14 ≤ n ≤ 19`.

## How it is settled
Existence: the points `(cos θ, sin θ, cos mθ, sin mθ)/√2` with `θ = 2πk/n`, `k = 0, ..., n-1`, and
`m = 1, 2, 3` for `t = 1, 2, 3`; the sums needed are sums of roots of unity. Nonexistence: the
linear programming bound of Delsarte, Goethals and Seidel. For a point `x` of `X` and a polynomial `f`
of degree at most `t`, nonnegative on `[-1, 1]`, the sum of `f(⟨x, y⟩)` over `y` in `X` is at least `f(1)`, and it
equals `n` times the average of `f(⟨x, y⟩)` over the sphere; take `f(s)` to be `1 + s`, `(s + 1/4)^2`,
`s^2 (s + 1)`, `(6 s^2 + 2 s - 1)^2` and `(s + 1)(6 s^2 - 1)^2`. The moments of the sphere come from its
rotation invariance. These bounds and constructions are known in the literature on designs; no
novelty is claimed.

## Earlier work
The parent defines the sequence as a table of the listed terms and looks up two of them (review
issue 265187 by CydeWeys); designs do not occur in it.
-/

namespace OMA.S_oeis_a076869_c2

open MeasureTheory

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `X` is a spherical `t`-design: each polynomial of total degree at most `t` has the same average
over `X` as over the whole sphere. -/
def IsDesign (t : ℕ) (X : Finset S3) : Prop :=
  ∀ p : MvPolynomial (Fin 4) ℝ, p.totalDegree ≤ t →
    (∑ x ∈ X, MvPolynomial.eval (fun i => x.1 i) p) / X.card =
      ⨍ y : S3, MvPolynomial.eval (fun i => y.1 i) p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- All `t` such that a spherical `t`-design with exactly `n` points exists. The entry's
`n`-th term is the greatest element of this set. -/
def strengths (n : ℕ) : Set ℕ := {t : ℕ | ∃ X : Finset S3, X.card = n ∧ IsDesign t X}

/-- The terms for `n ≤ 13`, `n ≠ 9`, existence of 2-designs and 3-designs, and lower bounds for the
number of points. -/
theorem main :
    IsGreatest (strengths 1) 0 ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 4 → IsGreatest (strengths n) 1) ∧
    (∀ n : ℕ, 5 ≤ n → n ≤ 7 → IsGreatest (strengths n) 2) ∧
    (∀ n : ℕ, 8 ≤ n → n ≤ 13 → n ≠ 9 → IsGreatest (strengths n) 3) ∧
    (∀ n : ℕ, 5 ≤ n → 2 ∈ strengths n) ∧
    (∀ n : ℕ, 8 ≤ n → n ≠ 9 → 3 ∈ strengths n) ∧
    (∀ n t : ℕ, 1 ≤ n → t ∈ strengths n →
      (2 ≤ t → 5 ≤ n) ∧ (3 ≤ t → 8 ≤ n) ∧ (4 ≤ t → 14 ≤ n) ∧ (5 ≤ t → 20 ≤ n)) := by
  sorry

end OMA.S_oeis_a076869_c2
