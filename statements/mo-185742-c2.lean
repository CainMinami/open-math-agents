-- corrects: mo-185742
import Mathlib

/-!
# Sharp exponential asymptotics for 0-1 and sign normal matrices

MathOverflow 185742 (score 4, 2 answers of scores 1 and 0, 7 question comments, 0 answer comments)
asks for asymptotics of `N(n)`, the number of `2n × 2n` matrices with entries in `{0, 1}` that are
normal over `ℤ` (`A * Aᵀ = Aᵀ * A`), noting the symmetric lower bound and asking for upper bounds.
The score-1 answer expects the symmetric lower bound to be asymptotically sharp; the score-0 answer
cites Section 7 of Caden Young, *Sharp exponential asymptotics for normal sign matrices*
(https://arxiv.org/abs/2607.15294, dated June 2026), which proves
`#{A : Aᵀ A = A Aᵀ} = 2^(C(n, 2) + O(n))` for both `{±1}` and `{0, 1}` matrices of size `n × n`.

The parent formalization `mo-185742` (flagged in the 2026-11-30 night audit) states only
`normalCount 2 = 8 ∧ normalCount 3 = 68`. This corrected edition preserves that statement verbatim
and adds the full explicit exponential bounds of `arXiv:2607.15294`:

1. **Parent statement verbatim (`mo-185742`).** `normalCount 2 = 8 ∧ normalCount 3 = 68`.
2. **Symmetric lower bounds (all `n : ℕ`).** `2 ^ (n.choose 2 + n) ≤ normalCount n` and
   `2 ^ (n.choose 2 + n) ≤ normalSignCount n`.
3. **Affine transfer (Section 7 of `arXiv:2607.15294`).** Under `M = 2U - J`, every normal `0-1`
   matrix maps injectively to a normal sign matrix, giving `normalCount n ≤ normalSignCount n` for
   all `n : ℕ`; the converse fails, witnessed by `U = [[0, 0], [1, 0]]`.
4. **Rank-duality reduction (Corollary 4.2).** For all `n : ℕ`,
   `normalSignCount n ≤ 2 ^ n * symCommCount n`, where `symCommCount n` counts commuting pairs of
   symmetric `n × n` matrices over `ZMod 2`.
5. **Commuting symmetric pairs bound (Proposition 5.1).** For all `n : ℕ`,
   `symCommCount n ≤ 2 ^ (n.choose 2 + 4 * n + 5)`.
6. **Sharp exponential asymptotics (Theorem 1.1 & Corollary 7.1).** For all `n : ℕ`,
   `normalSignCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5)` and
   `normalCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5)`, together with the specialized `2n × 2n` bounds
   `2 ^ ((2 * n).choose 2 + 2 * n) ≤ normalCount (2 * n) ≤ 2 ^ ((2 * n).choose 2 + 10 * n + 5)`
   and the asymptotic `O(n)` formulation for `N(n) = normalCount (2 * n)`.

Note: this file states the theorem (`theorem main : ... := by sorry`).

Not covered: the exact `GL_n(F_2)` centralizer product formula (only the `≥ 2^(c(Λ) - n)` lower
bound is stated and proved via the Jacobson-radical projection), the exact optimal constant in the
`O(n)` exponent, complex normal-variety dimension facts mentioned in the score-1 answer, and the
`F_2` algebraic-variety framing in the question comments.

Source: https://mathoverflow.net/questions/185742
Source: https://arxiv.org/abs/2607.15294
Parent formalization: `mo-185742`, AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_185742_c2

/-- The integer matrix of a Boolean array. -/
def toMat {s : ℕ} (B : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => if B i j then 1 else 0

/-- Number of `s x s` 0/1 matrices that are normal. -/
def normalCount (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun B : Fin s → Fin s → Bool =>
    toMat B * (toMat B).transpose = (toMat B).transpose * toMat B)).card

/-- The `±1` sign integer matrix of a Boolean array (`true ↦ 1`, `false ↦ -1`). -/
def toSignMat {s : ℕ} (B : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => if B i j then 1 else -1

/-- Number of `s x s` `±1` sign matrices that are normal. -/
def normalSignCount (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun B : Fin s → Fin s → Bool =>
    toSignMat B * (toSignMat B).transpose = (toSignMat B).transpose * toSignMat B)).card

/-- Number of commuting pairs `(X, Y)` of symmetric `s x s` matrices over `ZMod 2`. -/
def symCommCount (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Matrix (Fin s) (Fin s) (ZMod 2) ×
      Matrix (Fin s) (Fin s) (ZMod 2) =>
    p.1.IsSymm ∧ p.2.IsSymm ∧ p.1 * p.2 = p.2 * p.1)).card

theorem main :
    (normalCount 2 = 8 ∧ normalCount 3 = 68) ∧
    (∀ n : ℕ, 2 ^ (n.choose 2 + n) ≤ normalCount n ∧ 2 ^ (n.choose 2 + n) ≤ normalSignCount n) ∧
    (∀ n : ℕ, normalCount n ≤ normalSignCount n) ∧
    (let U : Fin 2 → Fin 2 → Bool := fun i j => i = 1 && j = 0
     toMat U * (toMat U).transpose ≠ (toMat U).transpose * toMat U ∧
     toSignMat U * (toSignMat U).transpose = (toSignMat U).transpose * toSignMat U) ∧
    (∀ n : ℕ, normalSignCount n ≤ 2 ^ n * symCommCount n) ∧
    (∀ n : ℕ, symCommCount n ≤ 2 ^ (n.choose 2 + 4 * n + 5)) ∧
    (∀ n : ℕ, normalSignCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5) ∧
              normalCount n ≤ 2 ^ (n.choose 2 + 5 * n + 5)) ∧
    (∀ n : ℕ, 2 ^ ((2 * n).choose 2 + 2 * n) ≤ normalCount (2 * n) ∧
              normalCount (2 * n) ≤ 2 ^ ((2 * n).choose 2 + 10 * n + 5)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ ((2 * n).choose 2 : ℝ) ≤ (normalCount (2 * n) : ℝ) ∧
      (normalCount (2 * n) : ℝ) ≤ (2 : ℝ) ^ (((2 * n).choose 2 : ℝ) + C * (n : ℝ))) := by
  sorry

end OMA.S_mo_185742_c2
