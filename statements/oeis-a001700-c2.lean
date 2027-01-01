-- corrects: oeis-a001700
import Mathlib

/-!
# A001700: both conjectures of the entry, the hypergeometric value and Kurkov's binary sum

Source: https://oeis.org/A001700 (OEIS Foundation, CC BY-SA 4.0)

The entry lists two conjectures for a(n) = binomial(2n+1, n+1):

1. a(n) = 4^n GaussHypergeometric(1/2, -n; 2; 1);
2. a(n) = Sum_{k=2^n..2^(n+1)-1} A178244(k) (Mikhail Kurkov, Feb 20 2021), where A178244(k) is
   the number of distinct permutations of the binary digits of k.

The merged statement `oeis-a001700` states the first one only and says that the entry lists
several; the site's problem text lists both. This edition states both. The first conjunct is the
parent's statement word for word; the second is Kurkov's conjecture.

Conventions.
* `hyp` is the parent's terminating value of the hypergeometric series, with Mathlib's
  `ascPochhammer` for rising factorials.
* A178244 is taken in the form the entry itself gives as a formula,
  a(k) = binomial(A070939(k), A000120(k)): the number of binary digits of k choose the number of
  ones among them. That is the count of distinct arrangements of the digit string, and it gives
  the entry's data (1, 1, 2, 1, 3, 3, 3, 1, 4, ...) from k = 0 on.

Earlier work. The first conjecture is the merged statement of this site with its merged proof.
Kurkov's conjecture was proved on paper by Sela Fried (Proof of a conjecture relating A001700 and
A178244, 2025, linked from the entry, which records it as true since Oct 14 2025). We found no
Lean proof of it on this site, in its pull requests or in the public repositories we searched.
-/

namespace OMA.S_oeis_a001700_c2

/-- The terminating value `₂F₁(1/2, -n; 2; 1)`. -/
noncomputable def hyp (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (ascPochhammer ℚ k).eval (1 / 2) * (ascPochhammer ℚ k).eval (-(n : ℚ)) /
      ((ascPochhammer ℚ k).eval 2 * (k.factorial : ℚ))

/-- A178244: the number of binary digits of `k` choose the number of ones among them. -/
def a178244 (k : ℕ) : ℕ := (Nat.digits 2 k).length.choose ((Nat.digits 2 k).count 1)

/-- Both conjectures of A001700. -/
theorem main :
    (∀ n : ℕ, ((Nat.choose (2 * n + 1) (n + 1) : ℕ) : ℚ) = 4 ^ n * hyp n) ∧
    ∀ n : ℕ, ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), a178244 k = Nat.choose (2 * n + 1) (n + 1) := by
  sorry

end OMA.S_oeis_a001700_c2
