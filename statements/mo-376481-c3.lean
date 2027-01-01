-- corrects: mo-376481-c2
import Mathlib

/-!
# Nonnegative bivariate polynomials on a rectangle

Source: https://mathoverflow.net/questions/376481/non-negative-bivariate-polynomials-in-a-rectangle

The moment criterion of mo-376481-c2 is made explicit in the input coefficients.
First substitute (x=a+(b-a)u) and (y=c+(d-c)v). If the resulting coefficients are
(p_{rs}), the entry at monomials (u^i v^j) and (u^h v^m) is
(sum_{r,s} p_{rs}/((r+i+h+1)(s+j+m+1))).
At order \(n\) the matrix has size \((n+1)^2\), with both monomial exponents at most \(n\).
The equivalence includes
rectangles with a singleton side. Any fixed finite set of these moment tests fails on
some polynomial of degree one, even on the unit square.

The direct tensor extension of the univariate Gram test clears the two denominators
after the substitutions (x=(a+b t^2)/(1+t^2)) and (y=(c+d u^2)/(1+u^2)).
Its Gram matrix has size ((k+1)(l+1)) for input bidegree at most ((k,l)).
The linear equations match the coefficients of the cleared polynomial and the Gram form.
This test is sufficient in every bidegree. It is incomplete already in bidegree ((2,2)):
the displayed polynomial on the unit square clears to the Motzkin polynomial.
The failure of a fixed truncation concerns the explicit moment tests above.
-/

namespace OMA.S_mo_376481_c3

open MvPolynomial
noncomputable section

abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Exp₂ := Fin 2 →₀ ℕ
abbrev Grid (k l : ℕ) := Fin (k + 1) × Fin (l + 1)

def nonnegativeOn (a b c d : ℝ) (g : Poly) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 ≤ eval ![x, y] g

def affinePullback (a b c d : ℝ) (g : Poly) : Poly :=
  aeval ![C a + C (b - a) * X 0, C c + C (d - c) * X 1] g

def momentWeight (e : Exp₂) : ℝ :=
  1 / ((e 0 + 1 : ℕ) : ℝ) * (1 / ((e 1 + 1 : ℕ) : ℝ))

def momentMatrix (p : Poly) (s : Finset Exp₂) : Matrix s s ℝ :=
  fun i j => ∑ e ∈ p.support, coeff e p * momentWeight (e + i.val + j.val)

def exponent (i j : ℕ) : Exp₂ :=
  Finsupp.single 0 i + Finsupp.single 1 j

def order (n : ℕ) : Finset Exp₂ :=
  Finset.univ.image fun i : Grid n n => exponent i.1.val i.2.val

def input {k l : ℕ} (A : Grid k l → ℝ) : Poly :=
  ∑ i, monomial (exponent i.1.val i.2.val) (A i)

def cleared {k l : ℕ} (a b c d : ℝ) (A : Grid k l → ℝ) : Poly :=
  ∑ i, C (A i) *
    (C a + C b * X 0 ^ 2) ^ i.1.val * (1 + X 0 ^ 2) ^ (k - i.1.val) *
    (C c + C d * X 1 ^ 2) ^ i.2.val * (1 + X 1 ^ 2) ^ (l - i.2.val)

def gram {k l : ℕ} (Q : Matrix (Grid k l) (Grid k l) ℝ) : Poly :=
  ∑ i, ∑ j, monomial
    (exponent (i.1.val + j.1.val) (i.2.val + j.2.val)) (Q i j)

def counterexample : Grid 2 2 → ℝ :=
  fun i => (![![1, -2, 1], ![-2, 1, 2], ![1, 2, -4]] : Fin 3 → Fin 3 → ℝ) i.1 i.2

theorem main :
    (∀ (a b c d : ℝ) (g : Poly),
      nonnegativeOn a b c d g ↔
        b < a ∨ d < c ∨ ∀ n : ℕ, (momentMatrix (affinePullback a b c d g) (order n)).PosSemidef) ∧
    (∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧
      (momentMatrix (X 0 - C ε) (order n)).PosSemidef ∧
      ¬ nonnegativeOn 0 1 0 1 (X 0 - C ε)) ∧
    (∀ (a b c d : ℝ) (k l : ℕ) (A : Grid k l → ℝ),
      (∃ Q : Matrix (Grid k l) (Grid k l) ℝ, Q.PosSemidef ∧ gram Q = cleared a b c d A) →
        nonnegativeOn a b c d (input A)) ∧
    nonnegativeOn 0 1 0 1 (input counterexample) ∧
    ¬ (∃ Q : Matrix (Grid 2 2) (Grid 2 2) ℝ, Q.PosSemidef ∧
      gram Q = cleared 0 1 0 1 counterexample) := by
  sorry

end
end OMA.S_mo_376481_c3
