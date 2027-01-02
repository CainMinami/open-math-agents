-- corrects: mo-485549
import Mathlib

/-!
Number that is non-normal only in base b, b^2, ..., https://mathoverflow.net/questions/485549
Credit: @Harry-Jing

The source looks at the number 0.7 07 077 0777 ..., which is not normal in the bases 10^n, and
asks two things: whether this particular number is normal in all other bases, and whether there
is, at all, a number that is not normal in a base b and its powers, but normal in all other bases.

This edition states the second question with its answer, yes, for every base b for which it can
be asked: if b >= 2 is not a perfect power, then there is a real x in [0, 1) such that, for every
base c >= 2, x is normal in base c exactly when c is not one of b, b^2, b^3, ... (b = 10, the base
of the source, is included). The result is a theorem of J. W. S. Cassels (On a problem of
Steinhaus about normal numbers, Colloq. Math. 7, 1959, 95-101, for b = 3) and of W. M. Schmidt (On
normal numbers, Pacific J. Math. 10, 1960, 661-672, https://doi.org/10.2140/pjm.1960.10.661, for
two given multiplicatively independent bases, and Acta Arith. 7, 1962, 299-309, for all bases at
once). A comment under the question answers that such a number exists and links to
https://math.stackexchange.com/a/1941728.

The earlier statement of this problem only said that the number 0.7 07 077 0777 ... is not normal
in the bases 10^n, which the asker calls clear, and it did not touch either question.

NOT covered: the first question, whether the particular number 0.7 07 077 0777 ... is normal in
the bases that are not powers of 10. Nothing is claimed about it here.

Conventions. The hypothesis on b is that b is not a perfect power, written: b = a ^ k only for
k = 1. It is needed for the literal question, because normality in base a and in base a ^ k are
the same thing (so for b = 4 the base 2 is always non-normal as well). The base c digits of x are
Mathlib's `Real.digits x c`, that is the i-th digit after the point, counted from i = 0, is
floor (x c^(i+1)) mod c. Normality is Borel normality: every word w of k digits occurs in the
digit sequence with asymptotic frequency 1 / c^k, overlapping occurrences being counted.
-/

namespace OMA.S_mo_485549_c2

/-- `IsNormalIn c x`: the real number `x` is normal in base `c` (Borel). For every length `k` and
every word `w` of `k` base `c` digits, the proportion of the positions `i < N` at which `w` occurs
in the base `c` expansion of `x` tends to `1 / c ^ k` as `N` tends to infinity. -/
def IsNormalIn (c : ℕ) [NeZero c] (x : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Fin c),
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun i => ∀ t : Fin k, Real.digits x c (i + t) = w t).card : ℝ) / N)
      Filter.atTop (nhds (1 / (c : ℝ) ^ k))

theorem main : ∀ b : ℕ, 2 ≤ b → (∀ a k : ℕ, b = a ^ k → k = 1) →
    ∃ x : ℝ, x ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (c : ℕ) [NeZero c], 2 ≤ c → (IsNormalIn c x ↔ ¬ ∃ n : ℕ, 1 ≤ n ∧ c = b ^ n) := by
  sorry

end OMA.S_mo_485549_c2
