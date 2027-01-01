-- corrects: mo-360516
import Mathlib

/-!
# Invertibility of the trace-form matrix `L` of the monoid `M_n(F)` over a finite field

Source: https://mathoverflow.net/questions/360516
Credit: @pankajarm

The question (asked by Benjamin Steinberg on 2020-05-16, read on 2027-01-01):

  Let F be a finite field of q elements with characteristic p. Let M_n(F) be the ring of n x n
  matrices over F. We define a q^(n^2) x q^(n^2) symmetric matrix L over the natural numbers as
  follows. Let us index rows and columns by matrices in M_n(F). Then
  L_(A,B) = q^(n dim Fix(AB)). Here Fix(X) is the set of fixed vectors of the matrix X, that is,
  the eigenspace of 1. [...]
  Question. Find a combinatorial proof that L is invertible over Q, or even better over any field
  of characteristic different than p, or even better over Z[1/p].

The post explains that invertibility over Q follows from the semisimplicity of the monoid algebra
Q M_n(F) (Putcha and Okninski), whose proof goes through the representation theory of the monoid
M_n(F), and asks for a direct proof. In an update the asker withdrew the two stronger requests
(over fields of characteristic different from p, and over Z[1/p]). The site text asks for a
direct (combinatorial or linear-algebraic) proof that det L is not 0, not relying on the
semisimplicity theorem.

This edition states exactly that: for every finite field `F` and every `n`, the matrix `L` with
rows and columns indexed by `Matrix (Fin n) (Fin n) F` and entries
`L A B = q ^ (n * dim Fix(A * B))` in `ℚ` (with `q = Nat.card F` and `Fix(X)` the eigenspace of
`Matrix.toLin' X` for the eigenvalue `1`) has nonzero determinant. The proof is elementary linear
algebra (see the proof file): it does not use, and Mathlib does not contain, the semisimplicity
theorem.

Earlier edition. The edition mo-360516 (statement by @bry789123-star, pull request 127946 of
lefttosolve2/open-math-agents, merged 2026-12-08; proof by @Salofe, pull request 244435, merged
2026-12-10) states only the setup remark that `L A B` is the number of matrices `C` with
`A * B * C = C`. Community review issue 268508 (CydeWeys, confirmed by Cameron-Lyons and eltociear)
records that the invertibility question is not stated there. This edition keeps that edition's
notation for `L A B` (`Nat.card F`, `Module.End.eigenspace (Matrix.toLin' (A * B)) 1`) and states
the invertibility; the proof reuses that edition's counting lemma, with credit.

Earlier work. The MathOverflow page has no answer. In a comment Vladimir Dotsenko computed the case
n = 1: det L = (q - 1)^(q - 1) times the sign of the inversion permutation of the nonzero elements
of F (which refutes the two stronger requests for n = 1, as the asker then agreed). Invertibility
over Q itself is known through the semisimplicity theorem cited in the post. I found no direct
proof and no Lean proof of the invertibility: GitHub code search for Lean files mentioning
mo_360516, Fix(AB) or the equation ABC = C found nothing related (2027-01-01), and the upstream
issue and pull-request searches for 360516 found only the earlier edition's statement and proofs of
the counting remark.
-/

namespace OMA.S_mo_360516_c2

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ),
    (Matrix.of fun A B : Matrix (Fin n) (Fin n) F =>
      ((Nat.card F : ℚ) ^ (n * Module.finrank F
        (Module.End.eigenspace (Matrix.toLin' (A * B)) 1)))).det ≠ 0 := by
  sorry

end OMA.S_mo_360516_c2
