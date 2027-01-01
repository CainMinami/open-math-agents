-- corrects: arxiv-2309.07358
import Mathlib

/-!
# Log-concavity with respect to the number of orbits for infinite tuples of commuting permutations

Source: https://arxiv.org/abs/2309.07358

Abdelmalek Abdesselam, *Log-concavity with respect to the number of orbits
for infinite tuples of commuting permutations* (arXiv:2309.07358v2; note the
parent header listed Abdesselam, Brunialti, Doan, and Velie from the companion
paper/earlier listing, while the v2 TeX source lists Abdelmalek Abdesselam as
sole author).

The parent formalization `arxiv-2309.07358` states only Theorem 1.3
(`Ethm`), the log-concavity of the maximal composition product `E(n, k)`.
This corrected edition preserves the parent statement verbatim as conjunct (0)
and states the full mathematical content of the paper, defining `A(p, n, k)`
directly as the cardinality of pairwise commuting `p`-tuples of permutations
of `Fin n` whose generated subgroup has exactly `k` orbits:

- (0) Theorem 1.3 (`Ethm`) verbatim: log-concavity of `E(n, k)` and strict
  log-concavity for `n ≥ k^2 - 2k + 2`.
- (1) Positivity `A(p, n, k) ≥ 1` for `p ≥ 1`, `1 ≤ k ≤ n` (Section 1).
- (2) Arithmetic flag sum `B(p, n)`: multiplicativity, the prime-power
  product formula (eq. `Bformula`), and equality with the number of
  index-`n` additive subgroups of `Fin p → ℤ`.
- (3) Explicit orbit-composition formula (eq. `Aformula`) for `A(p, n, k)`
  in terms of `B(p, n_i) / n_i`.
- (4) Closed form (eq. `Eformula`) for `E(n, k) = b^(k - r) (b + 1)^r`,
  plus Lemmas `weaklem`, `strictlem`, `droplem`, and `binomlem`.
- (5) Theorem 1.2 (`asympthm`): `A(p, n, k) ~ F(n, k) E(n, k)^p` as `p → ∞`.
- (6) Theorem 1.1 (`mainthm`, the `p = ∞` case of Conjecture 1.1):
  `liminf_{p → ∞} A(p, n, k)^2 / (A(p, n, k - 1) A(p, n, k + 1)) ≥ 1` in
  `ENNReal` (`[0, ∞]`), together with existence of the limit in `[0, ∞]`.

Conventions:
- `A p n k` counts `σ : Fin p → Equiv.Perm (Fin n)` with pairwise commuting
  entries whose generated subgroup has `k` orbits on `Fin n`.
- `B p n = flagSum (p - 1) n` encodes `∑_{s_1 ∣ ⋯ ∣ s_{p-1} ∣ n} s_1 ⋯ s_{p-1}`.
- `H n` and `F n k` match Section 1 (eq. `Fdefeq`) over `ℝ`.
- `E n k` matches the parent definition verbatim.

Not covered: the open Conjecture 1.1 (`mainconj`) for finite `p ≥ 2` and the
classical `p = 1` Stirling-number log-concavity remark.

Credit: @marcusbuffett, @yhay81
-/

namespace OMA.S_arxiv_2309_07358_c2

/-- `E(n, k)`: the largest product of `k` positive integers with sum `n`. -/
def E (n k : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)).sup (fun a => ∏ i, a i)

/-- The number of pairwise commuting `p`-tuples of permutations of `Fin n` with `k` orbits. -/
noncomputable def A (p n k : ℕ) : ℕ :=
  Nat.card {σ : Fin p → Equiv.Perm (Fin n) //
    (∀ i j, Commute (σ i) (σ j)) ∧
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure (Set.range σ)) (Fin n)) = k}

/-- Recursive sum over arithmetic flags `s_1 ∣ ⋯ ∣ s_m ∣ n` of `s_1 ⋯ s_m`. -/
def flagSum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ d ∈ n.divisors, d * flagSum m d

/-- `B(p, n) = ∑_{s_1 ∣ ⋯ ∣ s_{p-1} ∣ n} s_1 ⋯ s_{p-1}` (number of index-`n` subgroups of `ℤ^p`). -/
def B (p n : ℕ) : ℕ := flagSum (p - 1) n

/-- The multiplicative arithmetic function `H(n)` from Section 1. -/
noncomputable def H (n : ℕ) : ℝ :=
  ∏ q ∈ n.primeFactors,
    ((q : ℝ) ^ ((n.factorization q).choose 2) / (q : ℝ) ^ (n.factorization q)) /
      ∏ j ∈ Finset.range (n.factorization q), ((q : ℝ) ^ (j + 1) - 1)

/-- The asymptotic prefactor `F(n, k)` from eq. (Fdefeq). -/
noncomputable def F (n k : ℕ) : ℝ :=
  ((n.factorial : ℝ) / (((n % k).factorial : ℝ) * ((k - n % k).factorial : ℝ))) *
    (H (n / k)) ^ (k - n % k) * (H (n / k + 1)) ^ (n % k)

theorem main :
    -- (0) Parent statement (Theorem 1.3, Ethm) verbatim
    ((∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → E n (k - 1) * E n (k + 1) ≤ E n k ^ 2) ∧
     (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → k ^ 2 - 2 * k + 2 ≤ n →
       E n (k - 1) * E n (k + 1) < E n k ^ 2)) ∧
    -- (1) Positivity of A(p, n, k)
    (∀ p n k : ℕ, 1 ≤ p → 1 ≤ k → k ≤ n → 1 ≤ A p n k) ∧
    -- (2) Arithmetic flag sum B(p, n) - multiplicativity, prime-power formula, subgroup count
    (∀ p a b : ℕ, 1 ≤ p → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      B p (a * b) = B p a * B p b) ∧
    (∀ p q m : ℕ, 1 ≤ p → q.Prime →
      B p (q ^ m) * (∏ j ∈ Finset.range m, (q ^ (j + 1) - 1)) =
        ∏ j ∈ Finset.range m, (q ^ (p + j) - 1)) ∧
    (∀ p n : ℕ, 1 ≤ p → 1 ≤ n →
      Nat.card {K : AddSubgroup (Fin p → ℤ) // K.index = n} = B p n) ∧
    -- (3) Explicit formula (eq. Aformula) for A(p, n, k)
    (∀ p n k : ℕ, 1 ≤ p → 1 ≤ k → k ≤ n →
      (A p n k : ℝ) =
        ((n.factorial : ℝ) / (k.factorial : ℝ)) *
          ∑ a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
            ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ)) ∧
    -- (4) Closed form (eq. Eformula) and Lemmas weaklem, strictlem, droplem, binomlem
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      E n k = (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k)) ∧
    (∀ n k : ℕ, 2 ≤ k → k ≤ n →
      E n k * E (n + 1) (k - 1) ≤ E (n + 1) k * E n (k - 1)) ∧
    (∀ k n : ℕ, 2 ≤ k → k ^ 2 - 2 * k + 1 ≤ n →
      E n k * E (n + 1) (k - 1) < E (n + 1) k * E n (k - 1)) ∧
    (∀ n k : ℕ, 2 ≤ k → n ≤ k ^ 2 - k →
      n / (k - 1) - n / k ≤ 1 ∧ n / k - n / (k + 1) ≤ 1) ∧
    (∀ a b c d : ℕ, a + b = c + d → min c d ≤ min a b →
      a.factorial * b.factorial ≤ c.factorial * d.factorial) ∧
    -- (5) Theorem 1.2 (asympthm), A(p, n, k) ~ F(n, k) * E(n, k)^p
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      0 < F n k ∧
      Filter.Tendsto (fun p : ℕ => (A p n k : ℝ) / (F n k * (E n k : ℝ) ^ p))
        Filter.atTop (nhds 1)) ∧
    -- (6) Theorem 1.1 (mainthm), p = ∞ log-concavity (liminf and existence of limit in [0, ∞])
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
      let ratio : ℕ → ENNReal := fun p =>
        (A p n k : ENNReal) ^ 2 / ((A p n (k - 1) : ENNReal) * (A p n (k + 1) : ENNReal))
      (1 : ENNReal) ≤ Filter.liminf ratio Filter.atTop ∧
      ∃ L : ENNReal, 1 ≤ L ∧ Filter.Tendsto ratio Filter.atTop (nhds L)) := by
  sorry

end OMA.S_arxiv_2309_07358_c2
