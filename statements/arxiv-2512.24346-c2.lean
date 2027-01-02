-- corrects: arxiv-2512.24346
import Mathlib

/-!
# Denominators of the stationary distribution of the finite k-chain

Source: https://arxiv.org/abs/2512.24346 (version 2), Section 3.5, Conjecture 1: "For every λ ∈ R_k,
we have π(λ) = A_λ / M_k, for some integer A_λ", where M_k is the product of the binomial
coefficients (2j choose j) for j = 1, ..., k.

**What was wrong.** The statement was Lemma 3.3 of the source, an identity for a sum over
compositions, which is proved there.

**What changed.** Conjecture 1 is stated. The limit shape, which was the open problem in the first
version of the source, is now a theorem (Theorem 5.5 of version 2), so it is not used.

Notes.
* The states are described as in Section 3.4 of the source (Theorems 3.4 and 3.6): cyclic
  arrangements of the particles 1, ..., k+1 on a ring with k + 1 places. Here the particles are 0,
  ..., k, and an arrangement is a permutation w, with w p the particle at the place p. Arrangements
  that differ by a rotation are the same state.
* A particle can jump to the left, and exchange places with its left neighbour, if the left
  neighbour has a larger number.
* The rate of a jump from λ to μ is φ(μ) / φ(λ), where φ(λ) is the number d_λ / |λ|! of the source.
  If the particle i passes the particle i + 1, then a rectangle with i columns and k + 1 - i rows is
  removed, and the rate has the extra factor 1 / H, with H the product of the hook lengths of the
  rectangle (Section 3.3 and Corollary 3.7).
* The rates at each state add up to 1. This says that φ is a positive eigenvector, and it determines
  φ up to a constant factor, which does not change the rates. So φ is given here by this property
  and not by k-Schur functions.
* π is the stationary distribution. The sum over all permutations is k + 1, since each state is
  counted k + 1 times.
* A computation with these definitions gives the distribution of Figure 3 of the source for k = 3
  (denominator 20) and the table of the source for k = 4 (denominator 280).
* The source reports a check for k ≤ 6.
-/

namespace OMA.S_arxiv_2512_24346_c2

/-- Arrangements of the particles 0, ..., k on a ring with k + 1 places. -/
abbrev Arr (k : ℕ) := Equiv.Perm (Fin (k + 1))

/-- The same arrangement, seen from another starting place. -/
def rotate {k : ℕ} (r : Fin (k + 1)) (w : Arr k) : Arr k := (Equiv.addRight r).trans w

/-- The arrangement after the particle at the place p and its left neighbour are exchanged. -/
def jump {k : ℕ} (w : Arr k) (p : Fin (k + 1)) : Arr k := (Equiv.swap (p - 1) p).trans w

/-- The product of the hook lengths of the rectangle that belongs to the particle i, which has
i + 1 columns and k - i rows (the particles are counted from 0). -/
def hooks (k i : ℕ) : ℕ :=
  ∏ a ∈ Finset.range (i + 1), ∏ b ∈ Finset.range (k - i), (a + b + 1)

/-- The factor 1 / H if the particle at p passes the next larger particle, and 1 otherwise. -/
def factor {k : ℕ} (w : Arr k) (p : Fin (k + 1)) : ℚ :=
  if (w (p - 1)).val = (w p).val + 1 then 1 / (hooks k (w p).val : ℚ) else 1

/-- The positive function φ for which the rates of the jumps add up to 1. -/
def IsDimension {k : ℕ} (φ : Arr k → ℚ) : Prop :=
  (∀ w, 0 < φ w) ∧ (∀ r w, φ (rotate r w) = φ w) ∧
  ∀ w, φ w = ∑ p, if w p < w (p - 1) then factor w p * φ (jump w p) else 0

/-- The probability of the jump of the particle at the place p. -/
def rate {k : ℕ} (φ : Arr k → ℚ) (w : Arr k) (p : Fin (k + 1)) : ℚ :=
  if w p < w (p - 1) then factor w p * φ (jump w p) / φ w else 0

/-- π is the stationary distribution of the chain. -/
def IsStationary {k : ℕ} (φ π : Arr k → ℚ) : Prop :=
  (∀ w, 0 ≤ π w) ∧ (∀ r w, π (rotate r w) = π w) ∧ (∑ w, π w = (k : ℚ) + 1) ∧
  ∀ v, π v = ∑ w, ∑ p, if jump w p = v then π w * rate φ w p else 0

/-- Every stationary probability is an integer divided by the product of the central binomial
coefficients. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ φ π : Arr k → ℚ, IsDimension φ → IsStationary φ π →
    ∀ w : Arr k, ∃ A : ℤ, π w = (A : ℚ) / ((∏ j ∈ Finset.Icc 1 k, j.centralBinom : ℕ) : ℚ) := by
  sorry

end OMA.S_arxiv_2512_24346_c2
