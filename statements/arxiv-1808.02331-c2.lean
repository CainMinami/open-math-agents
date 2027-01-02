-- corrects: arxiv-1808.02331
import Mathlib

/-!
# Composites are rare in the grades of a finite group semiring

Source: Kamalakshya Mahatab, *Composites In Semirings of Boolean Groups*,
https://arxiv.org/abs/1808.02331v1, Section 1, Conjecture 1.

Quote: "Let G be a finite group and let the number of prime factors of n be bounded by k. Then
lim_{P^-(n) → ∞} |Comp(N[G])_n| / |N[G]_n| = 0." Here `P^-(n)` is the least prime factor of `n`.

**What was wrong.** The previous version allowed the trivial group. Then `ℕ[G] = ℕ`, the grade `n`
has the single element `n`, and the ratio is `1` for every composite `n`. This only refutes a
degenerate case: the conjecture extends Theorem 3, on `(ℤ/2ℤ)^l` with `l ≥ 1`.

**What changed.** The hypothesis `[Nontrivial G]` is added. Nothing else is changed.

Notes.
* An element of `ℕ[G]` is its coefficient function `G → ℕ`, and its grade is the sum of the
  coefficients. The units are the elements of grade `1` (stated before Theorem 1), so a composite
  is a product of two elements of grade at least `2`.
* Prime factors are counted with multiplicity. This is the meaning used in the proof of Theorem 3,
  where the number of divisors of `n` is bounded in terms of `k`.
-/

namespace OMA.S_arxiv_1808_02331_c2

open scoped BigOperators

/-- The grade (augmentation) of an element of `ℕ[G]`. -/
def grade {G : Type} [Fintype G] (a : G → ℕ) : ℕ :=
  ∑ x, a x

/-- `a` is a product in `ℕ[G]` of two elements that are neither zero nor units. -/
def IsComposite {G : Type} [Group G] [Fintype G] (a : G → ℕ) : Prop :=
  ∃ b c : G → ℕ, 2 ≤ grade b ∧ 2 ≤ grade c ∧
    ∀ x, a x = ∑ y, b y * c (y⁻¹ * x)

/-- The proportion of composites in the `n`-th grade of `ℕ[G]`. -/
noncomputable def compositeRatio (G : Type) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  (Nat.card {a : G → ℕ // grade a = n ∧ IsComposite a} : ℝ) /
    (Nat.card {a : G → ℕ // grade a = n} : ℝ)

/-- Conjecture 1 of arXiv:1808.02331, for nontrivial finite groups. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → n.primeFactorsList.length ≤ k → B ≤ n.minFac →
        compositeRatio G n < ε := by
  sorry

end OMA.S_arxiv_1808_02331_c2
