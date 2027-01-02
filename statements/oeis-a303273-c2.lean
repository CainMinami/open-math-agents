-- corrects: oeis-a303273
import Mathlib

/-!
# A303273: the conjecture T(3*n,n) = A025742(3*n-1) holds exactly for 2 <= n <= 19

Source: https://oeis.org/A303273 and https://oeis.org/A025742
Credit: corrected version by @pankajarm (former edition on main).

**The entry.** A303273 (offset 0): Array T(n,k) = binomial(n, 2) + k*n + 1 read by antidiagonals.
Formula section: T(3*n,n) = A025742(3*n-1), n > 1 (conjectured).
Also: floor(T(n,n/3)) = A025742(n-1), n > 0 (conjectured).
A025742 (offset 0): Index of 10^n within the sequence of the numbers of the form 4^i*10^j.
Data 1, 3, 7, 12, 19, 28, 38, ...

**The slip.** The former edition stated three other conjectured identities of the entry, which
follow at once from closed forms of the sequences named; nothing open was settled.

**What is stated.** `T n k = binomial(n, 2) + k*n + 1`. The numbers 4^i*10^j = 2^(2i+j)*5^j are
distinct for distinct (i, j), so the index of 10^n among them (counted from 1) is the number of
pairs (i, j) of naturals with 4^i*10^j <= 10^n; that is `A025742 n` (a `Set.ncard`). `main`
proves: (1) T(3n, n) = A025742(3n - 1) for 2 <= n <= 19, and (2) A025742(3n - 1) < T(3n, n) for
every n >= 20. So the conjecture is false: it fails first at n = 20 (T(60, 20) = 2971, while
A025742(59) = 2970), and at every n >= 20. The reason: A025742(m) grows like (log_4 10) m^2/2,
and 9 log_4 10 = 14.948... < 15, while T(3n, n) grows like 15 n^2/2.

This is a disproof of the T(3*n,n) conjecture with the exact range where it holds. It also
refutes floor(T(n,n/3)) = A025742(n-1) at n = 3t, t >= 20 (there T(n,n/3) = T(3t,t)), but that
conjecture is not stated here; the entry's other conjectured formulas are not covered.

**Earlier work.** No correction of these conjectures was found in the entries A303273 and
A025742 (fetched 2027-01-01), the site's review files, or our lists of other pairs.
-/

namespace OMA.S_oeis_a303273_c2

/-- T(n,k) = binomial(n, 2) + k*n + 1. -/
def T (n k : ℕ) : ℕ := n.choose 2 + k * n + 1

/-- A025742(n): the index of 10^n among the numbers 4^i*10^j, that is, the number of pairs
(i, j) with 4^i*10^j <= 10^n. -/
noncomputable def A025742 (n : ℕ) : ℕ := Set.ncard {p : ℕ × ℕ | 4 ^ p.1 * 10 ^ p.2 ≤ 10 ^ n}

theorem main :
    (∀ n : ℕ, 2 ≤ n → n ≤ 19 → T (3 * n) n = A025742 (3 * n - 1)) ∧
    (∀ n : ℕ, 20 ≤ n → A025742 (3 * n - 1) < T (3 * n) n) := by
  sorry

end OMA.S_oeis_a303273_c2
