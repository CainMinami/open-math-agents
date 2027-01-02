-- corrects: mo-66226
import Mathlib

/-!
# Quasi-algebraic closure: `C₁` and strongly `C₁` fields

Source: https://mathoverflow.net/questions/66226 (score 4, 0 answers, 2 comments)
Parent `statements/mo-66226.lean` (`AI-generated with Codex, submitted by @Genbox`; flagged
2026-12-13) only verified the finite case of three variables and degree at most two over `ZMod 2`
by decision procedure, whereas the question asks about the relationship between `C₁` and strongly
`C₁` fields in general (asking whether there exists a `C₁` field that is not strongly `C₁`, while
citing finite fields `F_q`, `K(X)`, and `K((X))` for algebraically closed `K`).
Credit: @Genbox (Codex), @yhay81

Note on MO 66226 comments: one commenter notes that every nonconstant homogeneous polynomial lacks
a constant term whereas a general polynomial without constant term need not be homogeneous, to
which the asker agrees; thus strongly `C₁` implies `C₁`.

This edition states:
1. The parent finite case verbatim: every polynomial in 3 variables over `ZMod 2` with zero
   constant term and degree at most 2 (parametrized by its 6 coefficients modulo `x² = x`) has a
   nonzero zero.
2. General definitions `IsC1 F` (every homogeneous polynomial `P : MvPolynomial (Fin n) F` of
   degree `d` with `0 < d < n` has a nonzero zero) and `IsStronglyC1 F` (every polynomial
   `P : MvPolynomial (Fin n) F` with `P.constantCoeff = 0` and `P.totalDegree < n` has a nonzero
   zero), and the implication `IsStronglyC1 F → IsC1 F` for every field `F`.
3. Every finite field `F` is strongly `C₁` (and hence `C₁`), via the Chevalley–Warning theorem.
4. Every algebraically closed field `F` is strongly `C₁` (and hence `C₁`).
5. Every `C₁` field `F` (of any characteristic, including finite fields) satisfies the strongly
   `C₁` property for all polynomials `P : MvPolynomial (Fin n) F` with `P.constantCoeff = 0`,
   `P.totalDegree ≤ 2`, and `P.totalDegree < n`.

Not covered: the open question of whether there exists a `C₁` field that is not strongly `C₁`
(in particular, degrees `≥ 3` over general non-finite, non-algebraically-closed `C₁` fields), and
Tsen's theorem showing that `K(X)` and `K((X))` are `C₁` / strongly `C₁` for algebraically closed
`K`.
-/

namespace OMA.S_mo_66226_c2

/-- Parent `ZMod 2` evaluation map for 3-variable polynomials of degree at most 2 with zero
constant term (modulo `x² = x`). -/
def evalQuad (c : Fin 6 → ZMod 2) (x : Fin 3 → ZMod 2) : ZMod 2 :=
  c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 0 * x 1 + c 4 * x 0 * x 2 + c 5 * x 1 * x 2

/-- A field `F` is `C₁` (quasi-algebraically closed) if every homogeneous polynomial over `F` of
positive degree strictly smaller than the number of variables has a nonzero zero. -/
def IsC1 (F : Type) [Field F] : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) F),
    P.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0

/-- A field `F` is strongly `C₁` if every polynomial over `F` with zero constant term and total
degree strictly smaller than the number of variables has a nonzero zero. -/
def IsStronglyC1 (F : Type) [Field F] : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) F),
    P.constantCoeff = 0 → P.totalDegree < n → ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0

/-- The strongly `C₁` condition restricted to polynomials of total degree at most `2`. -/
def StronglyC1Deg2 (F : Type) [Field F] : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) F),
    P.constantCoeff = 0 → P.totalDegree ≤ 2 → P.totalDegree < n →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0

/-- Parent `F₂` degree-2 case, `IsStronglyC1 → IsC1`, finite fields and algebraically closed
fields are strongly `C₁` (and `C₁`), and every `C₁` field is strongly `C₁` in degree at most `2`. -/
theorem main :
    (∀ c : Fin 6 → ZMod 2, ∃ x : Fin 3 → ZMod 2, x ≠ 0 ∧ evalQuad c x = 0) ∧
    (∀ (F : Type) [Field F], IsStronglyC1 F → IsC1 F) ∧
    (∀ (F : Type) [Field F] [Fintype F], IsStronglyC1 F ∧ IsC1 F) ∧
    (∀ (F : Type) [Field F] [IsAlgClosed F], IsStronglyC1 F ∧ IsC1 F) ∧
    (∀ (F : Type) [Field F], IsC1 F → StronglyC1Deg2 F) := by
  sorry

end OMA.S_mo_66226_c2
