-- corrects: oeis-a299439
import Mathlib

/-!
# A299439, corrected edition: when a(n) = n is possible at all

Source: https://oeis.org/A299439
Credit: @pankajarm

The entry (Chai Wah Wu, Feb 19 2018, offset 1) is named: a(n) is the smallest number k such
that there exists n numbers in the range [1..k] whose product is equal to its sum.
Its comments are:
* For all n > 1, 1 < a(n) <= n since the list (1,..,1,2,n) has both sum and product equal
  to 2n.
* Numbers n such that a(n) = n: 1, 2, 3, 4, 6, 24, 114, 174, 444, ...
* Conjecture: the next number for which a(n) = n is 4354 (see A299438).

What the parent edition (statements/oeis-a299439.lean, @Squee451) states is the third comment
read literally: a(4354) = 4354 together with a(n) != n for 444 < n < 4354. That statement is
false, and the merged submission on the parent is a one-witness disproof of its first
conjunct: 4352 ones together with 4 and 1452 have sum and product 5808, so a(4354) <= 1452.

Why the parent is flagged (upstream issue 182225, reporter Hermessz, 2026-12-02, confirmed by
CydeWeys and jswiergo; site review of 2026-12-13): the refuted conjunct is an evident slip in
the entry, not an open conjecture. Hermessz observes there that n - 2 ones together with x
and y have equal sum and product exactly when (x-1)(y-1) = n - 1, so a(n) = n already forces
n - 1 to be prime; every listed n fits (n - 1 = 2, 3, 5, 23, 113, 173, 443 are prime) while
4353 = 3 * 1451 is not. The printed 4354 is presumably a number carried over from the
cross-referenced A299438, which counts a different quantity.

This edition states that necessary condition as a theorem, in the place of the slip. With
Represents k n as in the parent edition (the n numbers may repeat, as in the entry examples,
and are given as a function Fin n -> N with values in [1, k]), main states:
1. for every n >= 2, Represents n n, i.e. a(n) is defined and a(n) <= n (the entry first
   comment, with the list (1,..,1,2,n) it names);
2. for every n >= 3 whose predecessor n - 1 is not prime, some k < n already has
   Represents k n, by an explicit pair built from a factorisation of n - 1;
3. hence for every n >= 3, if a(n) = n then n - 1 is prime.

Scope: main answers which n can possibly satisfy a(n) = n, namely only those with n - 1
prime, and so records in Lean why the printed value 4354 cannot be one of them. It does NOT
determine a(n) for any n, does NOT say which n with n - 1 prime satisfy a(n) = n, and so does
NOT settle the corrected question, whether there is an n > 444 with a(n) = n; that stays open.
The converse of 3 is false (n = 8 has 7 prime and a(8) = 3), and main does not claim it.

Earlier work: the sequence, the bound a(n) <= n and the list of n with a(n) = n are Chai Wah
Wu (OEIS A299439, Feb 19 2018). The observation that a(n) = n forces n - 1 to be prime, with
the factorisation identity (x-1)(y-1) = n - 1 behind parts 2 and 3, is Hermessz in upstream
issue 182225 (2026-12-02),
https://github.com/lefttosolve2/open-math-agents/issues/182225 ; the mathematics of this
edition is his, and only the Lean formalization is claimed here. The parent statement is
@Squee451, statements/oeis-a299439.lean; the parent proof is the 1452 witness, and
Sakura-Tear-deepsleep reported a Lean disproof of the same witness for the reduction step
oeis-a299439.R1.H2 in upstream issue 261789 (2026-12-12), crediting a desk note of @mburv
(2026-11-30). None of those covers parts 1 to 3. No earlier public Lean proof of these was
found by: upstream search/issues and search/pull-request on a299439 and on
oeis-a299439-c2 (2026 code), search/commits, search/code for A299439 language:Lean (3 hits,
all unrelated generated files in LeanPool/lean-pool and Rul1an/efl13), the repositories
google-deepmind/formal-papers, TauCetiProject/TauCeti, GurdjieffTrader/lean-aportes,
primaryhosting/brockian-mathematics, NOELOO6/lean-conjecture-proofs, mhogrefe/azurite,
cslib-community/cslib-frontier, the-omega-institute/trureturing (0 hits each), and the live
OEIS entry, whose only %H line is Wu table of n, a(n) for n = 1..2000.
-/

namespace OMA.S_oeis_a299439_c2

/-- There are `n` numbers in the range `[1..k]` whose product equals their sum. -/
def Represents (k n : ℕ) : Prop :=
  ∃ v : Fin n → ℕ, (∀ j, 1 ≤ v j ∧ v j ≤ k) ∧ ∏ j, v j = ∑ j, v j

/-- `a(n) <= n` always, and `a(n) = n` forces `n - 1` to be prime. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → Represents n n) ∧
    (∀ n : ℕ, 3 ≤ n → ¬ Nat.Prime (n - 1) → ∃ k : ℕ, k < n ∧ Represents k n) ∧
    (∀ n : ℕ, 3 ≤ n → IsLeast {k : ℕ | Represents k n} n → Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a299439_c2
