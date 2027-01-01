-- corrects: mo-334475-c2
import Mathlib

/-!
# MathOverflow 334475 (corrected edition): rigorous waiting-time bounds for simplified factoring

Source: https://mathoverflow.net/questions/334475

## The original question

MathOverflow 334475 asks how to make rigorous a heuristic lower bound on the expected runtime
of a class of simplified integer factorization algorithms. For a composite integer `n`, a
simplified algorithm chooses an urn `{m_n, m_n + 1, ..., M_n}` of size `N_n = M_n - m_n + 1`,
draws candidates `a_1, a_2, ...` uniformly without replacement from the urn, tests whether
`1 < gcd(a_i, n) < n`, and stops at the first success. Letting `Y` be the waiting time until
the first success and `d_n` be the number of factor-revealing candidates `k` in `[m_n, M_n]`,
the post writes:

- `d_n ≈ N_n * (1/p + 1/q - 1/n)` for `n = p * q`, and `d_n ≈ N_n * (2/sqrt(n) - 1/n)` when
  `p ≈ q ≈ sqrt(n)`,
- `Y` is negatively hypergeometrically distributed with `E[Y] = (N_n + 1) / (d_n + 1)`,
- an upper bound `E[Y] ≤ (log n)^c` or `E[Y] ≤ exp(sqrt(log n * log(log n)))` leads to a
  contradiction as `n → ∞`, whereas `E[Y] ≤ sqrt(n)` gives no contradiction.

The question asks for a precise formulation of the model and rigorous replacements for each
approximate step (the count `d_n`, the balanced prime condition `p ≈ q ≈ sqrt(n)`, and the
bound on `E[Y]`) to prove a lower bound on the expected number of steps.

## What `mo-334475-c2` omitted

`mo-334475-c2` only proved an inclusion-exclusion count for distinct primes `p ≠ q` over a
full period `[1, p * q]`, together with two rational identities and a density bound over that
full period. It did not formalize the simplified algorithm model, general windows `[m_n, M_n]`,
prime squares `p = q`, general composite integers, the negative hypergeometric waiting time `Y`
and its expectation `E[Y]`, any step lower bound, the impossibility of polynomial or
sub-exponential expected runtime, or the sharpness of `sqrt(n)`. (The full-period distinct-prime
count from `mo-334475-c2` is subsumed here as a special case of the general composite Euler
totient identity and general-window bounds.)

## What `main` states

We formalize the urn `[m, M]`, the factor-revealing subset `goodIn m M n`, the 1-based waiting
time `waitingTime U G π` of a draw order without replacement `π : Fin U.card ≃ U`, its uniform
expectation `expectedWaitingTime U G`, and `expectedSteps m M n`. The theorem `main` establishes
a complete, rigorous version of the entire heuristic:

1. Exact negative hypergeometric expectation: for every finite urn `U` and nonempty subset
   `G ⊆ U`, `expectedWaitingTime U G = (U.card + 1) / (G.card + 1)`.
2. Exact and general-window divisor counts:
   - For every integer `n ≥ 2`, the exact full-period count is
     `(goodIn 1 n n).card + n.totient + 1 = n`, and on any window `[m, M]` with `m ≤ M`,
     `(goodIn m M n).card ≤ ∑ p ∈ n.primeFactors, (N / p + 1)` where `N = (Icc m M).card`.
   - For distinct primes `p ≠ q` and any window `[m, M]` with `m ≤ M`,
     `|(goodIn m M (p * q)).card - N * (1/p + 1/q - 2/(p*q))| < 4` and
     `(goodIn m M (p * q)).card < N * (1/p + 1/q) + 2`.
   - For prime squares `n = p * p` and any window `[m, M]` with `m ≤ M`,
     `|(goodIn m M (p * p)).card - N * (1/p - 1/(p*p))| < 2` and
     `(goodIn m M (p * p)).card < N / p + 1`.
3. Non-asymptotic step lower bound: for every semiprime `n = p * q` with `p ≤ q` (distinct or
   equal) and every window `[m, M]` containing at least one factor-revealing candidate,
   `(N + 1) / (N * (1/p + 1/q) + 3) < expectedSteps m M (p * q)` and
   `min p N / 5 < expectedSteps m M (p * q)`.
4. Rigorous impossibility of `o(sqrt n)` expected runtime (parts (a) and (c)): for any bound
   `f(n) = o(sqrt n)` and any simplified algorithm `(m, M)` that succeeds on all sufficiently
   large composite `n` with urn size `N_n ≥ 5 * f(n)`, there exist arbitrarily large balanced
   distinct-prime semiprimes `n = p * q` (`p < q ≤ 2 * p`, produced via Bertrand's postulate)
   for which `f(p * q) < expectedSteps (m (p * q)) (M (p * q)) (p * q)`. Both
   `f(n) = (log n)^c` (for every real `c`) and `f(n) = exp(sqrt(log n * log(log n)))` are
   explicitly proved to satisfy `f(n) / sqrt(n) → 0`.
5. Sharpness of `sqrt(n)` (part (b)): for every composite `n ≥ 4`, the trial-division urn
   `[2, Nat.sqrt n]` succeeds with `expectedSteps 2 (Nat.sqrt n) n ≤ sqrt(n) / 2`, and the
   full-period urn `[1, n]` succeeds with `expectedSteps 1 n n ≤ sqrt(n) + 1 / sqrt(n)`
   (and strictly `< sqrt(p * q)` for distinct primes `p ≠ q`).
6. Necessity of a window-size condition: without a lower bound on `N_n`, choosing the singleton
   urn `[n.minFac, n.minFac]` gives `expectedSteps n.minFac n.minFac n = 1` for every composite `n`.
-/

namespace OMA.S_mo_334475_c3

/-- Candidates in `[m, M]` whose gcd with `n` reveals a nontrivial factor of `n`. -/
def goodIn (m M n : ℕ) : Finset ℕ :=
  (Finset.Icc m M).filter fun k => 1 < Nat.gcd k n ∧ Nat.gcd k n < n

/-- The 1-based waiting time until a draw order `π` without replacement from `U` first draws an
element of `G` (or `U.card` if no element of `G` appears in `U`). -/
noncomputable def waitingTime (U G : Finset ℕ) (π : Fin U.card ≃ U) : ℕ :=
  if h : (Finset.univ.filter fun i : Fin U.card => (π i).1 ∈ G).Nonempty then
    ((Finset.univ.filter fun i : Fin U.card => (π i).1 ∈ G).min' h).1 + 1
  else
    U.card

/-- Expected waiting time under uniform random sampling without replacement from `U` until the
first draw in `G`. -/
noncomputable def expectedWaitingTime (U G : Finset ℕ) : ℝ :=
  (∑ π : Fin U.card ≃ U, (waitingTime U G π : ℝ)) / (Fintype.card (Fin U.card ≃ U) : ℝ)

/-- Expected number of gcd tests of a simplified factoring algorithm drawing uniformly without
replacement from the urn `[m, M]` on input `n`. -/
noncomputable def expectedSteps (m M n : ℕ) : ℝ :=
  expectedWaitingTime (Finset.Icc m M) (goodIn m M n)

theorem main :
    (∀ U G : Finset ℕ, G ⊆ U → G.Nonempty →
      expectedWaitingTime U G = ((U.card : ℝ) + 1) / ((G.card : ℝ) + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → (goodIn 1 n n).card + Nat.totient n + 1 = n) ∧
    (∀ m M n : ℕ, m ≤ M → 2 ≤ n →
      ((goodIn m M n).card : ℝ) ≤
        ∑ p ∈ n.primeFactors, (((Finset.Icc m M).card : ℝ) / (p : ℝ) + 1)) ∧
    (∀ p q m M : ℕ, p.Prime → q.Prime → p ≠ q → m ≤ M →
      |((goodIn m M (p * q)).card : ℝ) -
        ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ) - 2 / ((p * q : ℕ) : ℝ))| < 4 ∧
      ((goodIn m M (p * q)).card : ℝ) <
        ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 2) ∧
    (∀ p m M : ℕ, p.Prime → m ≤ M →
      |((goodIn m M (p * p)).card : ℝ) -
        ((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) - 1 / ((p * p : ℕ) : ℝ))| < 2 ∧
      ((goodIn m M (p * p)).card : ℝ) <
        ((Finset.Icc m M).card : ℝ) / (p : ℝ) + 1) ∧
    (∀ p q m M : ℕ, p.Prime → q.Prime → p ≤ q → m ≤ M → (goodIn m M (p * q)).Nonempty →
      (((Finset.Icc m M).card : ℝ) + 1) /
        (((Finset.Icc m M).card : ℝ) * (1 / (p : ℝ) + 1 / (q : ℝ)) + 3) <
        expectedSteps m M (p * q) ∧
      min (p : ℝ) ((Finset.Icc m M).card : ℝ) / 5 < expectedSteps m M (p * q)) ∧
    (∀ (f : ℕ → ℝ),
      Filter.Tendsto (fun n : ℕ => f n / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) →
      ∀ (m M : ℕ → ℕ),
        (∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n → ¬ n.Prime →
          m n ≤ M n ∧ (goodIn (m n) (M n) n).Nonempty ∧
          5 * f n ≤ ((Finset.Icc (m n) (M n)).card : ℝ)) →
        ∀ K : ℕ, ∃ p q : ℕ,
          p.Prime ∧ q.Prime ∧ K ≤ p ∧ p < q ∧ q ≤ 2 * p ∧
          f (p * q) < expectedSteps (m (p * q)) (M (p * q)) (p * q)) ∧
    (∀ c : ℝ,
      Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ c / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        Real.exp (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) /
          Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
      2 ≤ Nat.sqrt n ∧
      (goodIn 2 (Nat.sqrt n) n).Nonempty ∧
      expectedSteps 2 (Nat.sqrt n) n ≤ Real.sqrt (n : ℝ) / 2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      expectedSteps 1 (p * q) (p * q) < Real.sqrt ((p * q : ℕ) : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
      (goodIn 1 n n).Nonempty ∧
      expectedSteps 1 n n ≤ Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
      (goodIn n.minFac n.minFac n).Nonempty ∧
      expectedSteps n.minFac n.minFac n = 1) := by
  sorry

end OMA.S_mo_334475_c3
