-- corrects: mo-323928
import Mathlib

/-!
# Dimension of fixed vectors of a semi-linear operator: all three questions

Source: https://mathoverflow.net/questions/323928 (question by Zhiyu, 2019)
Credit: @pankajarm

Let `σ : L → L` be a field embedding with fixed field `K = L^σ`, let `A ∈ M_n(L)`, and let
`X = {x ∈ Lⁿ : A x = σ(x)}`, a `K`-vector space (`σ` acts coordinatewise). The site text asks:
1. Is `dim_K X ≤ n` always true (at least when `L/K` is algebraic)?
2. When is `dim_K X = n`?
3. What is the answer to 2 for `L = ℂ` and `σ` complex conjugation?
What counts: for 1 a proof or a counterexample; for 2 and 3 a necessary and sufficient condition on `A`, with proof.

Earlier edition: `statements/mo-323928.lean` (statement PR #73994, proof PR #74060, both by @ivillar; an open
shorter proof in batch PR #337191 by @scsa007316). It answers question 1 (yes, for every `L`, `σ`, `A`) and leaves
questions 2 and 3 out. This edition keeps that `main` word for word as the last conjunct and adds 2 and 3.

Earlier work: a search of the repository's issues and PRs for mo-323928 (2027-01-01) found the PRs above and the
review issue #359718 by @Cameron-Lyons, which points out that questions 2 and 3 are omitted and states the expected
answers informally (`A = σ(P) P⁻¹` for some invertible `P`; `A Ā = I` for complex conjugation). The MathOverflow
answer 324040 treats question 1 for invertible `A`. No Lean statement or proof of questions 2 and 3 was found; the
Lean proofs here are new. The case `n = 1` of question 2 is Hilbert's Theorem 90 in the form given in the site text.

Scope: `main` answers all three questions for every field `L`, embedding `σ` and `n`. Question 2 is answered by the
condition `A B = σ(B)` for some invertible `B` (that is, `A = σ(B) B⁻¹`, the `n × n` form of the site's own `n = 1`
criterion `a = σ(x)/x`); question 3 by the condition `A Ā = 1`.

Conventions (as in the earlier edition):
* A field embedding is a ring homomorphism `σ : L →+* L`; `fixedField σ` is `{a | σ a = a}`, acting on
  `Lⁿ = Fin n → L` coordinatewise; `B.map σ` applies `σ` to every entry of the matrix `B`.
* `dim_K X = n` is stated as the existence of `n` solutions of `A x = σ(x)` that are linearly independent over
  `fixedField σ`; by the last conjunct (question 1) there are never more than `n`, so this is `dim_K X = n`.
* In question 3, complex conjugation is `starRingEnd ℂ` and its fixed field is the real subfield of `ℂ`.
-/

namespace OMA.S_mo_323928_c2

/-- The fixed field `L^σ = {a ∈ L | σ a = a}` of a field embedding `σ : L → L`. -/
def fixedField {L : Type*} [Field L] (σ : L →+* L) : Subfield L :=
  RingHom.eqLocusField σ (RingHom.id L)

theorem main :
    (∀ (L : Type) [Field L] (σ : L →+* L) (n : ℕ) (A : Matrix (Fin n) (Fin n) L),
      (∃ v : Fin n → Fin n → L, (∀ i, A.mulVec (v i) = fun k => σ (v i k)) ∧
        LinearIndependent (fixedField σ) v) ↔
      ∃ B : Matrix (Fin n) (Fin n) L, IsUnit B ∧ A * B = B.map σ) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      (∃ v : Fin n → Fin n → ℂ, (∀ i, A.mulVec (v i) = fun k => starRingEnd ℂ (v i k)) ∧
        LinearIndependent (fixedField (starRingEnd ℂ)) v) ↔
      A * A.map (starRingEnd ℂ) = 1) ∧
    (∀ (L : Type) [Field L] (σ : L →+* L) (n m : ℕ)
      (A : Matrix (Fin n) (Fin n) L) (v : Fin m → Fin n → L),
      (∀ i, A.mulVec (v i) = fun k => σ (v i k)) →
      LinearIndependent (fixedField σ) v → m ≤ n) := by
  sorry

end OMA.S_mo_323928_c2
