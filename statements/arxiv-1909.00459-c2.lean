-- corrects: arxiv-1909.00459
import Mathlib

/-!
# A valid constant in the near-subadditivity bound (2.4) of Buraczewski, Kolesko and Meiners

Source: https://arxiv.org/abs/1909.00459
Credit: @pankajarm

## What the source says

Dariusz Buraczewski, Konrad Kolesko and Matthias Meiners, Self-similar solutions to kinetic-type
evolution equations: beyond the boundary case (arXiv:1909.00459v2, 20 Jul 2020), Section 2, in the
proof of their XlogX lemma, write: First, for p > 0 and x >= 0, we define f_p(x) := (1 + log_+^p x)x
and notice that f_p is nearly submultiplicative in the sense that f_p(xy) <= 2^p f_p(x) f_p(y) for
all x, y >= 0 (2.3).  Similarly, f_p is subadditive up to a multiplicative constant, namely,
f_p(x + y) <= 2(1 + log^p 2)(f_p(x) + f_p(y)) for all x, y >= 0 (2.4).
Here log_+ t = max(0, log t) is Mathlib's Real.posLog and the powers are real powers (Real.rpow).

## What the parent got wrong

The parent statement arxiv-1909.00459 (by @ignaciobernardo, pull request 132794 of
lefttosolve2/open-math-agents) transcribes the displayed bound (2.4) exactly, for every real p > 0
and all x, y >= 0, and the merged proof (pull request 132805, open at the time of writing) is a
disproof with the witness p = 4, x = y = e.  The constant printed in (2.4) is a slip: the review
issue 198956 (@CydeWeys, 2026-12-05) gives the witness p = 3, x = y = e, and pull request 132805
(@ignaciobernardo, 2026-11-30) says in its description that the constant must grow like 2^p.  So
the displayed inequality fails only because of its constant; the function f_p really is subadditive
up to a multiplicative constant, which is what Section 2 uses it for.

## What main states

With the parent's definition f p x = (1 + (log_+ x)^p) * x kept word for word, main is the
conjunction of:
* the inequality exactly as printed in (2.4), with the paper's own constant 2(1 + log^p 2), in the
  range 0 < p <= 1 where that constant is correct;
* the inequality for every p > 0 with the corrected constant 2^(p+1) * (1 + log^p 2), that is, the
  printed constant multiplied by 2^p.

Scope: main supplies a correct explicit constant for the displayed bound (2.4), for all p > 0 and all
x, y >= 0, and it shows the printed constant is already valid for 0 < p <= 1, so the slip concerns
only p > 1.  It does NOT determine the optimal constant in (2.4), it does not claim the factor 2^p is
necessary (only the parent's refutation of the printed constant, already on main, shows the printed
one is too small), it says nothing about the near-submultiplicativity (2.3), and it does not address
the paper's main theorems or the open problem the catalogue attaches to this source.

## Earlier work

* The function f_p, the claim (2.4) and its use are Buraczewski, Kolesko and Meiners'
  (arXiv:1909.00459v2, Section 2, equation 2.4).  Their paper is published work; the mathematics of
  a corrected constant is routine for an analyst, and this edition claims only the Lean
  formalization.
* That the constant of (2.4) must grow like 2^p is stated, before this filing, in the description of
  pull request 132805 of lefttosolve2/open-math-agents (@ignaciobernardo, 2026-11-30), and the
  failure of the printed constant is recorded in issue 198956 (@CydeWeys, 2026-12-05).  Neither
  gives a constant that works, and no Lean proof of a corrected bound was found.
* The parent statement is @ignaciobernardo's (pull request 132794).
* Public Lean found: none.  Searches run on 2027-01-01: GitHub code search for 1909.00459
  language:Lean (0 hits), for posLog with subadditive, language:Lean (11 hits, all in ergodic-theory
  repositories about subadditive cocycles, none about f_p), for kinetic-type language:Lean (3 hits,
  google-deepmind/formal-papers-2024 on arXiv 2410.10608, a different paper); upstream issue and
  pull request search for arxiv-1909.00459-c2 (0) and for arxiv-1909.00459 (issue 198956 and 12
  pull requests, all on the parent statement and its disproof, none a corrected edition); commit
  search for arxiv-1909.00459-c2 (0).
* The ingredients used are in Mathlib: Real.posLog_nat_mul (log_+(n x) <= log n + log_+ x) and
  Real.rpow_add_le_add_rpow ((a+b)^p <= a^p + b^p for 0 <= p <= 1).
-/

namespace OMA.S_arxiv_1909_00459_c2

/-- The paper's function f_p(x) = (1 + (log₊ x)^p) x, as in the parent statement. -/
noncomputable def f (p x : ℝ) : ℝ := (1 + Real.posLog x ^ p) * x

/-- The bound (2.4) of the source with a valid constant: as printed for 0 < p ≤ 1, and with the
printed constant multiplied by 2^p for every p > 0. -/
theorem main :
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        f p (x + y) ≤ 2 * (1 + Real.log 2 ^ p) * (f p x + f p y)) ∧
    (∀ p : ℝ, 0 < p → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        f p (x + y) ≤ 2 ^ (p + 1) * (1 + Real.log 2 ^ p) * (f p x + f p y)) := by
  sorry

end OMA.S_arxiv_1909_00459_c2
