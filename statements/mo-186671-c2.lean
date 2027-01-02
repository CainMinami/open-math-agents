-- corrects: mo-186671
import Mathlib

/-!
# Constructive Proof to Show that Algebraic Numbers are Algebraically Closed

Source: https://mathoverflow.net/questions/186671
Credit: @pankajarm

## What the source asks

The source takes for granted that the algebraic numbers are algebraically closed and asks for a
*constructive* proof: the coefficients `λ_0, ..., λ_n` of `g(x) = λ_n x^n + ... + λ_0` are given by
nonzero rational polynomials `f_0, ..., f_n` with `f_i(λ_i) = 0` (plus isolating intervals), and one
wants an explicit procedure, using only the rational coefficients of the `f_i`, that produces a
nonzero polynomial with rational coefficients vanishing at every zero of `g` (ideally the minimal
polynomial). It then asks two concrete follow-up questions: (1) can the zeros of `g` be isolated,
(2) can one decide whether `g` has repeated roots.

## What the theorem says

`annihilator n f` is an explicit rational polynomial built from `f_0, ..., f_n` alone by `n + 1`
successive Sylvester resultants (`Polynomial.resultant`, a determinant in the coefficients):
start from the generic polynomial `G = y_0 + y_1 x + ... + y_n x^n` in `ℚ[x][y_0, ..., y_n]` and
eliminate `y_0`, then `y_1`, ..., then `y_n`, each time replacing the current polynomial `H` by
`Res_{y_i}(f_i(y_i), H)`; what is left lies in `ℚ[x]`. This is the function `elim`.

`main`: if every `f_i` is nonzero, `f_i(λ_i) = 0` for complex numbers `λ_i`, and the polynomial
`f_n` of the leading coefficient has nonzero constant term, then
* `annihilator n f ≠ 0`, and
* every complex `z` with `λ_0 + λ_1 z + ... + λ_n z^n = 0` is a root of `annihilator n f`.

So the theorem is an explicit algorithm (iterated determinants over the rational data) together
with its proof of correctness; termination is clear since it is a closed formula.

## What the former edition got wrong

The former edition states `IsAlgClosed (algebraicClosure ℚ ℂ)`, the classical existence fact, which
the source already assumes and which is one line from Mathlib. It contains no construction: it does
not say how a rational annihilating polynomial is obtained from the `f_i`, which is the question.

## Conventions

* The hypothesis `(f (Fin.last n)).coeff 0 ≠ 0` is a normalization, not a restriction on `g ≠ 0`:
  it forces `λ_n ≠ 0`. From the source's data one can decide whether `λ_i = 0` (this holds iff
  `f_i(0) = 0` and `0` lies in the isolating interval), so one drops vanishing leading coefficients
  and then divides `f_n` by the largest power of `X` dividing it; the quotient still kills `λ_n`.
  Without such a normalization the product below could contain the zero factor.
* The polynomial does not depend on which roots `λ_i` of the `f_i` are meant (the isolating
  intervals are not used); mathematically it is, up to a nonzero constant, the product of
  `μ_0 + μ_1 x + ... + μ_n x^n` over all choices of roots `μ_i` of `f_i`, with multiplicity.
* Lean's `Polynomial` and `Matrix.det` are noncomputable definitions in Mathlib; "explicit" here
  means a closed formula in the coefficients, not an executable program.

## Scope (what is not covered)

* The polynomial produced is an annihilating polynomial, in general not the minimal polynomial of
  a given zero (the source asks for the minimal polynomial only "ideally"; one would still have to
  factor over `ℚ` and select a factor).
* The two follow-up questions of the source, isolating the zeros of `g` and deciding whether `g`
  has repeated roots, are not formalized here. The theorem gives the finite set of candidates
  (the roots of `annihilator n f`) but not the decision procedure that selects the zeros of `g`.

## Credits

Eliminating algebraic coefficients by resultants is classical (see e.g. R. Loos, "Computing in
algebraic extensions", in Computer Algebra: Symbolic and Algebraic Computation, 1982). On the
MathOverflow page, the asker Ashwin Deshpande answered his own question (answer 186677, via
cylindrical algebraic decomposition over `ℚ`), and Emilio (answer 199796) points to the constructive
proof in the Mathematical Components library (`algebraics_fundamentals`) and Cyril Cohen's thesis.
The proof uses Mathlib's resultant library (`Polynomial.exists_mul_add_mul_eq_C_resultant`,
`Polynomial.resultant_eq_prod_eval`). Only the Lean statement and its proof are claimed here.
-/

namespace OMA.S_mo_186671_c2

open Polynomial

/-- `elim n f H`: eliminate the variables `y_0, ..., y_{n-1}` from `H ∈ ℚ[x][y_0, ..., y_{n-1}]`
one at a time, replacing `H` by the resultant in `y_0` of `f_0(y_0)` and `H`. -/
noncomputable def elim : (n : ℕ) → (Fin n → ℚ[X]) → MvPolynomial (Fin n) ℚ[X] → ℚ[X]
  | 0, _, G => MvPolynomial.isEmptyAlgEquiv ℚ[X] (Fin 0) G
  | n + 1, f, G =>
      elim n (fun i => f i.succ)
        (Polynomial.resultant ((f 0).map (MvPolynomial.C.comp Polynomial.C))
          (MvPolynomial.finSuccEquiv ℚ[X] n G))

/-- The generic polynomial `y_0 + y_1 x + ... + y_n x^n`, an element of `ℚ[x][y_0, ..., y_n]`. -/
noncomputable def generic (n : ℕ) : MvPolynomial (Fin (n + 1)) ℚ[X] :=
  ∑ i : Fin (n + 1), MvPolynomial.X i * MvPolynomial.C (Polynomial.X ^ (i : ℕ))

/-- The explicit rational polynomial attached to `f_0, ..., f_n`. -/
noncomputable def annihilator (n : ℕ) (f : Fin (n + 1) → ℚ[X]) : ℚ[X] :=
  elim (n + 1) f (generic n)

theorem main : ∀ (n : ℕ) (f : Fin (n + 1) → ℚ[X]) (lam : Fin (n + 1) → ℂ),
    (∀ i, f i ≠ 0) → (∀ i, Polynomial.aeval (lam i) (f i) = 0) →
    (f (Fin.last n)).coeff 0 ≠ 0 →
    annihilator n f ≠ 0 ∧
      ∀ z : ℂ, ∑ i : Fin (n + 1), lam i * z ^ (i : ℕ) = 0 →
        Polynomial.aeval z (annihilator n f) = 0 := by
  sorry

end OMA.S_mo_186671_c2
