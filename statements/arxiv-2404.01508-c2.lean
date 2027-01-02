-- corrects: arxiv-2404.01508
import Mathlib

/-!
# A Complete Congruence System for the Erdos-Straus Conjecture

Source: https://arxiv.org/abs/2404.01508
Author: Miguel Angel Lopez (`main.tex`, Sections 1--2 and Appendices I--II)
Credit: @marcusbuffett, @yhay81

Corrected edition of `arxiv-2404.01508`, which stated only Theorems 3, 4
(without the Type II conclusion), and 10. This file keeps all three parent
clauses verbatim and states the remaining proved theorems, propositions,
and corollaries of the paper:

- **Definitions 1--2:** `EgyptianOrder3`, `EgyptianOrder2`,
  `HasTypeASolution`, `HasTypeBSolution`, `HasTypeCSolution`, and
  `HasTypeIISolution` (positive denominators, equations in `ℚ`).
- **Theorem 1 and Theorem 2:** for every prime `p = 4 k + 1`, existence of a
  Type A solution `(d u, d v, d u v)` is equivalent to existence of `t ≥ 0`
  and `w ∣ k + 1 + t` with `(3 + 4 t) ∣ (w + 1)` (with the reverse
  implication holding for all `a = 4 k + 1`), and every ordered Type A
  solution `(d u, d v, d u v)` with `d u ≤ d v` is of Type II.
- **Theorem 3:** parent clause verbatim (`Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24]`).
- **Theorem 4:** parent characterization verbatim for all positive `p, d`,
  plus the Type II conclusion when `p` is prime.
- **Theorem 5 and Corollary:** `jacobiSym (-(n : ℤ)) (4 d n - 1) = -1` for
  all positive `d, n` (and `jacobiSym (n : ℤ) (4 d n - 1) = 1` when
  `4 d n - 1` is prime), so no positive square `m ^ 2` admits a Type B
  solution.
- **Theorem 6 and Corollary:** for every `k : ℕ` (prime or composite
  `4 k + 1`), existence of a Type B solution is equivalent to existence of
  `t : ℕ` and positive `a, b` with `a * b ∣ k + 1 + t` and `a + b = 3 + 4 t`.
- **Theorem 7:** for every prime `p`, `p` has a Type A solution iff
  `∃ d n > 0, (4 d n - 1) ∣ (p + 4 d)`, and every Type A solution for prime
  `p` satisfies `Nat.Coprime u v` and (when ordered `u ≤ v`) is of Type II.
- **Theorem 8:** for every prime `p = 4 k + 1`, exact characterization of
  Type B, Type A, and Type II solutions as images of `P(x, y, t)`,
  `Q(x, y, t)`, and `R(x, y, z, t)` with `x, y, z > 0` and `t : ℕ`.
- **Propositions 1--4:** sharp bound `d ≤ (p + 3) / 8` for Type A
  (`p = 4 k + 1` prime, attained at `p = 13`) and Type B (`p` odd prime,
  attained at `p = 5`), and sharp bound `t ≤ (k - 1) / 3` (attained for all
  `k = 3 u + 1`).
- **Proposition 5:** congruence involution mapping `(d, n)` with
  `(4 d n - 1) ∣ (a + n)` to `(d, u)` with `u = (a + n) / (4 d n - 1)`,
  `4 d u - 1 = (4 a d + 1) / (4 d n - 1)`, and `(4 d u - 1) ∣ (a + u)`.
- **Proposition 6:** a prime `p` has a solution triple that is simultaneously
  of Type A and Type B iff `∃ d > 0, (4 d - 1) ∣ (p + 1)`.
- **Theorem 9 (Type C):** four-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)`
  for every `n = 4 k + 1`.
- **Theorem 10, Corollary, and `4 s`-gap pairs:** parent consecutive-values
  clause verbatim; equivalence between order-2 Egyptianness of
  `(4 d - 1) / (k + d)` and Type II solutions of `4 k + 1` (for prime
  `4 k + 1`, with the explicit composite counterexample `k = 6, d = 4`,
  `n = 25` refuting the unguarded statement); and for every `s ≥ 1`,
  infinitely many pairs `(n, n')` of numbers `≡ 1 [MOD 4]` with
  `n = n' + 4 s` that are both Egyptian of order 3.

Notes on source details (`main.tex`): the paper writes `x, y, z, t ≥ 0` in
Theorem 8, whereas setting any of `x, y, z` to `0` yields a negative value,
so positivity `x, y, z > 0` is stated; Remark 1 writes `R(x, y, t, 1)` and
`R(1, y, t, x)` with `t` and `z` swapped relative to `R(x, y, t, z)`; the
corollary to Theorem 10 claims equivalence with Type II solutions without
requiring primality of `4 k + 1`, whereas `k = 6, d = 4` (`n = 25`) gives
`15 / 10 = 1 / 1 + 1 / 2` with no Type II solution (so the equivalence is
stated for prime `4 k + 1`, alongside the `n = 25` counterexample); and
the `a = 25` counterexample to the converse of Theorem 1 for composites is
consistent with restricting the forward implication of Theorem 1 to primes.

Not covered: the two open conjectures (Type A-or-B and Type A-or-B-or-C for
all primes), the corollary to Theorem 9 (whose wording refers to two square
roots modulo `4 u - 1` and omits a primality assumption on `4 u - 1`), the
experimental verification for the first `10000` primes, and the cited
external results (Schinzel--Yamamoto, Elsholtz--Tao, Monks--Velingker).
-/

namespace OMA.S_arxiv_2404_01508_c2

/-- `a` is Egyptian of order 3: `4 / a = 1 / x + 1 / y + 1 / z` for positive `x, y, z`. -/
def EgyptianOrder3 (a : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / a = 1 / x + 1 / y + 1 / z

/-- `num / den` is Egyptian of order 2: `num / den = 1 / y + 1 / z` for positive `y, z`. -/
def EgyptianOrder2 (num den : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
    (num : ℚ) / den = 1 / y + 1 / z

/-- `a` has a Type A triple `(d * u, d * v, d * u * v)` solving `4 / a = 1 / x + 1 / y + 1 / z`. -/
def IsTypeATriple (a d u v : ℕ) : Prop :=
  0 < d ∧ 0 < u ∧ 0 < v ∧
    (4 : ℚ) / a = 1 / (d * u) + 1 / (d * v) + 1 / (d * u * v)

/-- `a` has a Type A solution. -/
def HasTypeASolution (a : ℕ) : Prop :=
  ∃ d u v : ℕ, IsTypeATriple a d u v

/-- `a` has a Type B solution with parameter `d`: `(d * u * v, d * u * a, d * v * a)`. -/
def HasTypeBSolution (a d : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (4 : ℚ) / a = 1 / (d * u * v) + 1 / (d * u * a) + 1 / (d * v * a)

/-- `a` has a Type C solution: `(u * v, u * w * a, v * w * a)`. -/
def HasTypeCSolution (a : ℕ) : Prop :=
  ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧
    (4 : ℚ) / a = 1 / (u * v) + 1 / (u * w * a) + 1 / (v * w * a)

/-- `(x, y, z)` is a Type II solution for `a`. -/
def IsTypeIITriple (a x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / a = 1 / x + 1 / y + 1 / z ∧
    Nat.Coprime a x ∧ a ∣ y ∧ a ∣ z

/-- `a` has a Type II solution. -/
def HasTypeIISolution (a : ℕ) : Prop :=
  ∃ x y z : ℕ, IsTypeIITriple a x y z

/-- Polynomial `P(x, y, t) = (4 x y - 1)(3 + 4 t) - 4 x^2 y` of Theorem 8. -/
def polyP (x y t : ℕ) : ℤ :=
  (4 * (x : ℤ) * y - 1) * (3 + 4 * t) - 4 * (x : ℤ) ^ 2 * y

/-- Polynomial `Q(x, y, t) = (4 x y - 1)(3 + 4 t) - 4 y` of Theorem 8. -/
def polyQ (x y t : ℕ) : ℤ :=
  (4 * (x : ℤ) * y - 1) * (3 + 4 * t) - 4 * (y : ℤ)

/-- Polynomial `R(x, y, z, t) = (4 x y z - 1)(3 + 4 t) - 4 x^2 y` of Theorem 8. -/
def polyR (x y z t : ℕ) : ℤ :=
  (4 * (x : ℤ) * y * z - 1) * (3 + 4 * t) - 4 * (x : ℤ) ^ 2 * y

/-- Proved theorems, propositions, and corollaries of Miguel Angel Lopez,
*A Complete Congruence System for the Erdos-Straus Conjecture* (arXiv:2404.01508). -/
theorem main :
    -- (0) Parent statement verbatim (Theorems 3, 4, and 10)
    (∀ n : ℕ, Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24]) ∧
    (∀ p d : ℕ, 0 < p → 0 < d →
      (HasTypeBSolution p d ↔
        ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n))) ∧
    (∀ N : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i)) ∧
    -- (1) Theorem 1 and Theorem 2
    (∀ k : ℕ,
      ((∃ t w : ℕ, w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ (w + 1)) → HasTypeASolution (4 * k + 1)) ∧
      ((4 * k + 1).Prime →
        (HasTypeASolution (4 * k + 1) ↔ ∃ t w : ℕ, w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ (w + 1)))) ∧
    (∀ k d u v : ℕ, (4 * k + 1).Prime → IsTypeATriple (4 * k + 1) d u v → u ≤ v →
      IsTypeIITriple (4 * k + 1) (d * u) (d * v) (d * u * v)) ∧
    -- (2) Theorem 4 Type II conclusion for prime p
    (∀ p d u v : ℕ, p.Prime → 0 < d → 0 < u → 0 < v →
      (4 : ℚ) / p = 1 / (d * u * v) + 1 / (d * u * p) + 1 / (d * v * p) →
      IsTypeIITriple p (d * u * v) (d * u * p) (d * v * p)) ∧
    -- (3) Theorem 5 and Corollary
    (∀ d n : ℕ, 0 < d → 0 < n →
      jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 ∧
      ((4 * d * n - 1).Prime → jacobiSym (n : ℤ) (4 * d * n - 1) = 1)) ∧
    (∀ m d : ℕ, 0 < m → 0 < d → ¬ HasTypeBSolution (m ^ 2) d) ∧
    -- (4) Theorem 6 and Corollary (for all k, prime or composite)
    (∀ k : ℕ,
      (∃ d : ℕ, 0 < d ∧ HasTypeBSolution (4 * k + 1) d) ↔
        ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ (a * b) ∣ (k + 1 + t) ∧ a + b = 3 + 4 * t) ∧
    -- (5) Theorem 7
    (∀ p : ℕ, p.Prime →
      (HasTypeASolution p ↔
        ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + 4 * d)) ∧
      (∀ d u v : ℕ, IsTypeATriple p d u v → u ≤ v →
        Nat.Coprime u v ∧ IsTypeIITriple p (d * u) (d * v) (d * u * v))) ∧
    -- (6) Theorem 8
    (∀ k : ℕ, (4 * k + 1).Prime →
      ((∃ d : ℕ, 0 < d ∧ HasTypeBSolution (4 * k + 1) d) ↔
        ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ ((4 * k + 1 : ℕ) : ℤ) = polyP x y t) ∧
      (HasTypeASolution (4 * k + 1) ↔
        ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ ((4 * k + 1 : ℕ) : ℤ) = polyQ x y t) ∧
      (HasTypeIISolution (4 * k + 1) ↔
        ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((4 * k + 1 : ℕ) : ℤ) = polyR x y z t)) ∧
    -- (7) Propositions 1--4 (including sharpness)
    (∀ k d u v : ℕ, (4 * k + 1).Prime → IsTypeATriple (4 * k + 1) d u v → d ≤ (4 * k + 4) / 8) ∧
    (∃ u v : ℕ, IsTypeATriple 13 2 u v ∧ 2 = (13 + 3) / 8) ∧
    (∀ k t w : ℕ, w ∣ k + 1 + t → (3 + 4 * t) ∣ (w + 1) → t ≤ (k - 1) / 3) ∧
    (∀ u : ℕ, ∃ w : ℕ, w ∣ (3 * u + 1) + 1 + u ∧ (3 + 4 * u) ∣ (w + 1)) ∧
    (∀ p d : ℕ, p.Prime → Odd p → 0 < d → HasTypeBSolution p d → d ≤ (p + 3) / 8) ∧
    (HasTypeBSolution 5 1 ∧ 1 = (5 + 3) / 8) ∧
    (∀ k t a b : ℕ, 0 < a → 0 < b → (a * b) ∣ (k + 1 + t) → a + b = 3 + 4 * t →
      t ≤ (k - 1) / 3) ∧
    -- (8) Proposition 5
    (∀ a d n : ℕ, 0 < a → 0 < d → 0 < n → ((4 * d * n : ℤ) - 1) ∣ ((a : ℤ) + n) →
      ∃ u : ℕ, 0 < u ∧ (a : ℤ) + n = ((4 * d * n : ℤ) - 1) * u ∧
        (4 * a * d : ℤ) + 1 = ((4 * d * n : ℤ) - 1) * (4 * d * u - 1) ∧
        ((4 * d * u : ℤ) - 1) ∣ ((a : ℤ) + u)) ∧
    -- (9) Proposition 6
    (∀ p : ℕ, p.Prime →
      ((∃ x y z : ℕ,
        (∃ d u v : ℕ, IsTypeATriple p d u v ∧
          ({x, y, z} : Multiset ℕ) = {d * u, d * v, d * u * v}) ∧
        (∃ D U V : ℕ, 0 < D ∧ 0 < U ∧ 0 < V ∧
          (4 : ℚ) / p = 1 / (D * U * V) + 1 / (D * U * p) + 1 / (D * V * p) ∧
          ({x, y, z} : Multiset ℕ) = {D * U * V, D * U * p, D * V * p})) ↔
      ∃ d : ℕ, 0 < d ∧ ((4 * d : ℤ) - 1) ∣ ((p : ℤ) + 1))) ∧
    -- (10) Theorem 9 (Type C, four-way equivalence)
    (∀ k : ℕ,
      let n := 4 * k + 1
      ((∃ x z t : ℕ, 0 < x ∧ 0 < z ∧ (n : ℤ) = polyR x 1 z t) ↔
        (∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2))) ∧
      ((∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2)) ↔
        HasTypeCSolution n) ∧
      (HasTypeCSolution n ↔
        ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ (a + b))) ∧
    -- (11) Theorem 10 Corollary (for prime 4k+1, plus n=25 counterexample) and infinite 4s-gap pairs
    (∀ k : ℕ, (4 * k + 1).Prime →
      ((∃ d : ℕ, 0 < d ∧ EgyptianOrder2 (4 * d - 1) (k + d)) ↔ HasTypeIISolution (4 * k + 1))) ∧
    (EgyptianOrder2 (4 * 4 - 1) (6 + 4) ∧ ¬ HasTypeIISolution 25) ∧
    (∀ s M : ℕ, 0 < s → ∃ n n' : ℕ, M ≤ n ∧ n ≡ 1 [MOD 4] ∧ n' ≡ 1 [MOD 4] ∧
      n = n' + 4 * s ∧ EgyptianOrder3 n ∧ EgyptianOrder3 n') := by
  sorry

end OMA.S_arxiv_2404_01508_c2
