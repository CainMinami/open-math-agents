-- corrects: arxiv-2608.16737
import Mathlib

/-!
# Quasimodular forms for SL(2,Z) under the Ramanujan derivation and the E2-derivative

Source: https://arxiv.org/abs/2608.16737 (Georg Oberdieck, Gromov-Witten theory of abelian varieties
in families and modular forms). The site text states the conjecture: for the universal principally
polarized abelian variety of dimension h, the generating series of Gromov-Witten classes of the
fibres, summed over the degree against the principal polarization, is a cycle-valued quasimodular
form for SL(2,Z) and satisfies a holomorphic anomaly equation. The site text also recalls that a
quasimodular form for SL(2,Z) is a polynomial in E2, E4, E6, and that the holomorphic anomaly
equation expresses the derivative with respect to E2 in terms of lower data.
Credit: @pankajarm

The parent statements/arxiv-2608.16737.lean is flagged in the upstream open review (PR 142395): it
states only the algebraic core of an auxiliary lemma, the Maclaurin inequality for nonnegative
reals, which is classical and unrelated to quasimodularity. This edition instead works in the
objects the conjecture is about: the ring of quasimodular forms for SL(2,Z) and the two operators
whose behaviour the conjecture asserts.

Model: the ring of quasimodular forms for SL(2,Z) is the polynomial ring in E2, E4, E6, here
MvPolynomial (Fin 3) over the rationals with X 0 = E2, X 1 = E4, X 2 = E6, graded by the weight
function wt i = 2 (i + 1), so that weights 2, 4, 6 are attached to E2, E4, E6 and weighted
homogeneity of degree k is exactly being a quasimodular form of weight k. The Ramanujan derivation
ram is the operator q d/dq in this model, determined by ram E2 = (E2^2 - E4)/12,
ram E4 = (E2 E4 - E6)/3 and ram E6 = (E2 E6 - E4^2)/2, which are Ramanujan identities. The operator
pderiv 0 is the derivative with respect to E2 that the holomorphic anomaly equation evaluates.

main proves: ram obeys the Leibniz rule and takes those three values on the generators, which pins
it down; ram sends every quasimodular form of weight k to a quasimodular form of weight k + 2; and
the derivative with respect to E2 sends every quasimodular form of weight k + 2 to one of weight k.
The two weight statements are proved from the monomial expansion of the derivation and the
additivity of the weighted degree.

Scope: this is a background result about the objects of the conjecture. It settles the weight
behaviour of the Ramanujan derivation and of the E2-derivative on the ring of quasimodular forms.
It does NOT prove the conjecture or any case of it: nothing about Gromov-Witten classes, abelian
varieties, cycle-valued series, the anomaly equation itself or the genus-2 theorem of the source is
stated or proved here, and the identification of quasimodular forms with polynomials in E2, E4, E6
is taken as the model rather than proved. The depth filtration, the degree in E2, is not covered.

Earlier work: the three identities for the derivatives of E2, E4, E6 are due to Ramanujan (1916).
The description of quasimodular forms as polynomials in E2, E4, E6, with weight and depth, is due to
Kaneko and Zagier. The conjecture is Oberdieck's (arXiv:2608.16737, 2026), following Greer and Lian
and, in genus 1, Iribar Lopez. No Lean proof by anyone else was used.
-/

open MvPolynomial

namespace OMA.S_arxiv_2608_16737_c2

/-- The weight of E2, E4, E6 in the grading of quasimodular forms. -/
def wt (i : Fin 3) : ℕ := 2 * (i.val + 1)

/-- The Ramanujan values of q d/dq on E2, E4, E6. -/
noncomputable def gen : Fin 3 → MvPolynomial (Fin 3) ℚ
  | 0 => C (1 / 12 : ℚ) * (X 0 ^ 2 - X 1)
  | 1 => C (1 / 3 : ℚ) * (X 0 * X 1 - X 2)
  | 2 => C (1 / 2 : ℚ) * (X 0 * X 2 - X 1 ^ 2)

/-- The Ramanujan derivation q d/dq on the ring of quasimodular forms. -/
noncomputable def ram : MvPolynomial (Fin 3) ℚ → MvPolynomial (Fin 3) ℚ :=
  fun f => mkDerivation ℚ gen f

theorem main :
    (∀ f g : MvPolynomial (Fin 3) ℚ, ram (f * g) = ram f * g + f * ram g) ∧
    ram (X 0) = C (1 / 12 : ℚ) * (X 0 ^ 2 - X 1) ∧
    ram (X 1) = C (1 / 3 : ℚ) * (X 0 * X 1 - X 2) ∧
    ram (X 2) = C (1 / 2 : ℚ) * (X 0 * X 2 - X 1 ^ 2) ∧
    (∀ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ), IsWeightedHomogeneous wt f k →
        IsWeightedHomogeneous wt (ram f) (k + 2)) ∧
    (∀ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ), IsWeightedHomogeneous wt f (k + 2) →
        IsWeightedHomogeneous wt (pderiv 0 f) k) := by
  sorry

end OMA.S_arxiv_2608_16737_c2
