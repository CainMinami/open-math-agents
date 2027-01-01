-- corrects: mo-112289
import Mathlib

/-!
# Simultaneous monomialization of a set of operators: conditions (a) and (b)

Source: https://mathoverflow.net/questions/112289
Credit: @pankajarm

What the source asks. A matrix is monomial if it is `D P` with `D` diagonal and `P` a
permutation matrix. The question asks under what conditions a set of diagonalizable complex
matrices `A_i` can be simultaneously put in monomial form, and gives two candidate conditions:
is it enough if (a) there exist `n_i` so that the powers `A_i ^ n_i` pairwise commute and are
diagonalizable? Or (b) if the set `{A_i}` is closed under conjugation, that is
`A_i A_j A_i⁻¹ = A_{i(j)}` (which implies (a))? After a comment by Will Sawin that (b) is not
enough as stated, the asker's edit adds to (b) the condition that the set has at most `n`
members, where the matrices are `n × n`.

What is stated here. Neither condition is sufficient.
1. Condition (a) is not sufficient: the claim of the former edition, copied word for word as
   `ClaimA`, is negated.
2. Condition (b) in its final form is not sufficient: `ClaimB` says that every family of at
   most `n` invertible diagonalizable complex `n × n` matrices that is closed under
   conjugation can be put simultaneously in monomial form, and it is negated. The matrices of
   the proof are four `4 × 4` matrices with entries `1` and `-1`.

Conventions and reading choices.
* `IsDiagonalizable`, `IsMonomial` and the simultaneous form (`C⁻¹ * A i * C` monomial for
  all `i` with one invertible `C`) are those of the former edition. A monomial matrix here may
  have zeros on the diagonal of `D`; for invertible `A i` this makes no difference.
* In `ClaimB` the set is given as a family indexed by a finite type `ι` with at most `n`
  elements. The family is assumed injective (the set has exactly `Fintype.card ι` members) and
  the matrices are assumed invertible, as the conjugation `A_i A_j A_i⁻¹` requires. Both
  assumptions only weaken `ClaimB`, so they make its negation stronger.
* Closed under conjugation: for all `i`, `j` there is `k` with `A i * A j * (A i)⁻¹ = A k`.
* The original form of (b), with no bound on the number of matrices, is weaker as a
  hypothesis, so it is not sufficient either; this is not a separate clause.

Not stated. The open-ended part of the question (which conditions are sufficient) and the
remark on representations of knot groups.

Earlier work. Both negative answers are on the page. Will Sawin's answer 112292 (2012-11-13)
refutes (a) with two `2 × 2` integer matrices generating `SL_2(ℤ)` and remarks that the
four-dimensional representation of `A_5` cannot be put in monomial form; its comments say that
adding trivial summands defeats the added condition of at most `n` matrices. Geoff Robinson's
answer 112326 (2012-11-13) gives the general argument that the final form of (b) fails: for a
non-abelian finite simple group that is not doubly transitive and a non-trivial irreducible
character of least degree, that character plus any multiple of the trivial character is not a
sum of characters induced from linear characters. The former edition mo-112289 (statement by
@yhay81; disproofs in upstream pull requests 99386 and 154071 by @yhay81, 150253 by
DanielZagaynov and, shortened, 251675 by keeperxy; review issue 191778 by Tachy, 2026-12-04)
stated and disproved (a) only. As far as our search of upstream main, pull requests and issues
found (2026-12-29), (b) had not been formalised there. That (a) and (b) fail is not ours. Only
the explicit example and the Lean proofs are claimed: one family of four `4 × 4` matrices is
used for both clauses. It is not one of the page's examples in other words: its group is the
binary tetrahedral group (not simple), acting on the quaternions with no trivial summand, and
the argument (a monomial matrix that is a root of `x^2 + 2x + 4` is diagonal) uses no
characters.

Former edition: mo-112289 stated only condition (a), as a positive claim, and was disproved.
-/

namespace OMA.S_mo_112289_c2

open Matrix

/-- `A` is diagonalizable over `ℂ`: some invertible `P` makes `P⁻¹ A P` diagonal. -/
def IsDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ (P⁻¹ * A * P).IsDiag

/-- `M` is monomial: `M = D P` with `D` diagonal and `P` a permutation matrix. -/
def IsMonomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (d : Fin n → ℂ) (σ : Equiv.Perm (Fin n)), M = diagonal d * σ.permMatrix ℂ

/-- The claim that condition (a) suffices (the former edition's statement). -/
def ClaimA : Prop :=
  ∀ (n : ℕ) (ι : Type) (A : ι → Matrix (Fin n) (Fin n) ℂ),
    (∀ i, IsDiagonalizable (A i)) →
    (∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∀ i, IsDiagonalizable (A i ^ m i)) ∧
      ∀ i j, A i ^ m i * A j ^ m j = A j ^ m j * A i ^ m i) →
    ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C.det ∧ ∀ i, IsMonomial (C⁻¹ * A i * C)

/-- The claim that condition (b), in its final form, suffices: at most `n` invertible
diagonalizable `n × n` matrices forming a set closed under conjugation can be put
simultaneously in monomial form. -/
def ClaimB : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (A : ι → Matrix (Fin n) (Fin n) ℂ),
    Fintype.card ι ≤ n → Function.Injective A →
    (∀ i, IsUnit (A i).det) → (∀ i, IsDiagonalizable (A i)) →
    (∀ i j, ∃ k, A i * A j * (A i)⁻¹ = A k) →
    ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C.det ∧ ∀ i, IsMonomial (C⁻¹ * A i * C)

theorem main : ¬ ClaimA ∧ ¬ ClaimB := by
  sorry

end OMA.S_mo_112289_c2
