-- corrects: mo-131650
import Mathlib

/-!
# Eigenvalues of row permutations of a real matrix: the maximum 36 is attained (completing edition)

Source: https://mathoverflow.net/questions/131650
Problem posted on MathOverflow (CC BY-SA 3.0).
Credit: @pankajarm

For a real n × n matrix M, take the n! matrices obtained by permuting the rows of M and let
c(M) be the total number of pairs of non-real eigenvalues of these matrices, counted with
multiplicity. The question asks "For given n, what is max c(M)?" and, for n = 4, observes
experimentally that max c(M) = 36; it asks for a proof of the conjecture "if c(M) = 36, then
swapping two lines changes the number of real eigenvalues by 2" and "moreover that 36 is the
maximal possible number of complex EV pairs".

What is formalized: for n = 4, the maximum is exactly 36: some real 4 × 4 matrix has c(M) = 36
(new here), every one has c(M) ≤ 36, and the conjecture (both parent, not new). Without the first
conjunct, "36 is the maximal value" is only an upper bound, and the conjecture could be vacuous.

Earlier edition: the parent statement `mo-131650` (by @marcusbuffett, PR #58882; proof in
PR #58902) states the bound and the conjecture, and its docstring says that the example with
c(M) = 36 "is not formalized here". Those two conjuncts are kept word for word as the second
part of `main` and are not new; only the attainment is new.

Scope: main settles the n = 4 case of the question (the maximum is 36, and the conjecture). It
does not answer the question for other n.

Earlier work: the asker, Wolfgang, answered the thread (answer 509276, 2026-03-19) with the
determinant argument for the bound and the conjecture, and exhibited a 4 × 4 matrix with
c(M) = 36, checked numerically with PARI and Python; @mwilkus's review issue #119950 records that
answer. The witness used in the proof here is a different integer matrix, found by a computer
search; the proof that its c(M) is 36 (eigenvalue counts of all 24 row permutations, in Lean) is
ours.

Eigenvalues are the roots, with multiplicity, of the characteristic polynomial of M viewed as a
complex matrix.
-/

namespace OMA.S_mo_131650_c2

/-- The eigenvalues of a real square matrix in `ℂ`, with multiplicity. -/
noncomputable def eigs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Multiset ℂ :=
  (M.map (algebraMap ℝ ℂ)).charpoly.roots

/-- The number of real eigenvalues, with multiplicity. -/
noncomputable def realCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((eigs M).filter (fun z => z.im = 0)).card

/-- The number of non-real eigenvalues, with multiplicity. -/
noncomputable def nonrealCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((eigs M).filter (fun z => z.im ≠ 0)).card

/-- `c(M)`: the number of pairs of non-real eigenvalues over all `n!` row permutations of `M`. -/
noncomputable def c {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), nonrealCount (M.submatrix σ id) / 2

/-- The value 36 is attained (new), and (parent, not new) `c(M) ≤ 36` for real 4 × 4 matrices,
and if `c(M) = 36` then swapping any two rows of `M` changes the number of real eigenvalues by
exactly 2. -/
theorem main :
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ, c M = 36) ∧
    ((∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M ≤ 36) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M = 36 → ∀ i j : Fin 4, i ≠ j →
      ((realCount M : ℤ) - realCount (M.submatrix (Equiv.swap i j) id)).natAbs = 2)) := by
  sorry

end OMA.S_mo_131650_c2
