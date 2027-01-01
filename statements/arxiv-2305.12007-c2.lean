-- corrects: arxiv-2305.12007
import Mathlib

/-!
# Ramanujan sums, orthogonality, row sums, and diagonal weights

Source: https://arxiv.org/abs/2305.12007

Sheila Sundaram, *Ramanujan sums and rectangular power sums*
(arXiv:2305.12007).

The parent formalization `arxiv-2305.12007` states only Proposition 6
(`prop:Ramsum-max`), the upper bound `|c_d(r)| ≤ φ(d)` and its equality
characterization. This corrected edition preserves the parent statement
verbatim as conjunct (0) and states the full number-theoretic core of
Sections 2, 4, and 5 of the paper:

- (1) Theorem `thm:Kluyver1906` (Kluyver–Hölder / von Sterneck formula),
  Corollary `cor:Factorisation`, and Corollary `cor:prime-powers`.
- (2) Proposition `prop:Ramsum0pm1` (exact characterization of `n` for
  which `c_d(n/d) ∈ {-1, 0, 1}` for every divisor `d ∣ n`, plus explicit
  values for squarefree `n` and `n = 4m` with `m` odd squarefree).
- (3) Proposition `prop:Orthogonality1` (`M_n^2 = n I_n`) and
  Proposition `prop:KeyFact`.
- (4) Proposition `prop:trM_n` (trace of `M_n`) and Proposition
  `prop:signed-trM_n` (signed trace of `M_n` for even `n`).
- (5) Theorem `thm:FowlerGarciaKaraali` (explicit prime-power formula for
  row sums `a_d(n)`) and Corollary `cor:Ramrowsum-nonneg`.
- (6) The exact `Y_u[n, k]` coefficient theory from Sections 4–5
  (Lemmas `lem:multiplicativity`, `lem:n-has-SqFreepart`,
  `lem:n-odd-prime-power`, `lem:n-even-prime-power`, multiplicativity and
  squarefree reduction for general `u`, global nonnegativity of `Y_0, Y_1`
  and exact scaling divisibility `n_o √n_e ∣ Y_1[n, k]` underlying Theorem
  `thm:DiagRamSum`, and nonnegativity of `Y_u[n, k]` for all `u` when `n`
  is squarefree or `4m` with `m` odd squarefree underlying Theorem
  `thm:DiagRamSumPowers`).
- (7) Example `nonnegLinCombElls` (`Y_2[8, k]` and `Y_2[9, k]`) and the
  trivial/sign multiplicity obstructions of Proposition
  `prop:prime-powers-u-NOT-pos` (correcting the omission of `n = 4` in
  item (2), clarifying `r ≥ 2` in item (3), and verifying the exception
  values `n = 4, 9, 16, 18`).

Notes on minor slips found in the arXiv TeX source:
- Theorem `thm:DiagRamSumPowers` prints "positive integer combination"
  though individual coefficients can vanish (e.g., `Y_1[2, 1] = 0`,
  exhibited in conjunct (6)).
- Proposition `prop:prime-powers-u-NOT-pos`(2) omits `n = 4` (`q = 2, k = 1`),
  for which `R_{4, u} = p_1^4 + p_2^2` satisfies `Y_u[4, k] ≥ 0` and
  `t(4, u) = 2 ≤ 4` for every `u ≥ 1` (and item (3) requires exponent `r ≥ 2`
  since `2q` is squarefree).
- The proof of Proposition `prop:prime-powers-u-NOT-pos`(3) doubles the
  sum inside the parentheses of its two displayed equations, though the
  resulting factor `2 t(n/2, u)` is correct.

Conventions:
- `ramanujanSum d r` is `∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r`.
- `vonSterneck d r` uses exact natural division `d.totient / (d / d.gcd r).totient`
  (divisibility is stated in conjunct (1)).
- `YCoeff u n k` encodes `Y_u[n, k] = ∑_{d ∣ n} c_k(n/d) c_d(n/d)^u`.
- `scaleFactor n` encodes `n_o √n_e` from Theorem `thm:DiagRamSum`.

Not covered: symmetric-function / representation-theoretic Frobenius
characteristic and Schur positivity statements (Theorem
`thm:Chapoton-Shareshian`, Theorem `thm:Foulkes`, Theorem `thm:Swanson`,
the Schur-positivity conclusions of Theorems `thm:DiagRamSum` and
`thm:DiagRamSumPowers`, and the open Conjecture `conj:Rn2` for `u = 2`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2305_12007_c2

/-- The Ramanujan sum `c_d(r) = ∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r`. -/
noncomputable def ramanujanSum (d r : ℕ) : ℂ :=
  ∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r

/-- The von Sterneck function `(φ(d) / φ(d / gcd(d, r))) * μ(d / gcd(d, r))`. -/
def vonSterneck (d r : ℕ) : ℤ :=
  ((d.totient / (d / d.gcd r).totient : ℕ) : ℤ) * ArithmeticFunction.moebius (d / d.gcd r)

/-- The `d`-th row sum `a_d(n) = ∑_{k ∣ n} c_d(k)` of the Ramanujan matrix `M_n`. -/
def ramRowSum (n d : ℕ) : ℤ :=
  ∑ k ∈ n.divisors, vonSterneck d k

/-- The expansion coefficient `Y_u[n, k] = ∑_{d ∣ n} c_k(n / d) * c_d(n / d)^u`. -/
def YCoeff (u n k : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, vonSterneck k (n / d) * (vonSterneck d (n / d)) ^ u

/-- The scaling factor `n_o * √n_e` from Theorem `thm:DiagRamSum`. -/
def scaleFactor (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    if Odd (n.factorization p) then p ^ (n.factorization p) else p ^ (n.factorization p / 2)

/-- The trivial-representation multiplicity `t(n, u) = ∑_{d ∣ n} c_d(n / d)^u`. -/
def trivMult (n u : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (vonSterneck d (n / d)) ^ u

/-- The sign-representation multiplicity `∑_{d ∣ n} c_d(n / d)^u (-1)^(n - n/d)`. -/
def signMult (n u : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (vonSterneck d (n / d)) ^ u * (-1 : ℤ) ^ (n - n / d)

theorem main :
    -- (0) Parent statement (Proposition 6, prop-Ramsum-max) verbatim
    (∀ d r : ℕ, 0 < d → 0 < r →
      ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ (d.totient : ℝ) ∧
      (‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ = (d.totient : ℝ) ↔
        (∃ k : ℕ, 1 ≤ k ∧ r = k * d) ∨
        (Even d ∧ ∃ k : ℕ, 1 ≤ k ∧ r = (2 * k - 1) * (d / 2)))) ∧
    -- (1a) Theorem thm-Kluyver1906
    (∀ d r : ℕ, 0 < d →
      (d / d.gcd r).totient ∣ d.totient ∧
      ramanujanSum d r = (vonSterneck d r : ℂ)) ∧
    -- (1b) Corollary cor-Factorisation
    (∀ m n x y : ℕ, 0 < m → 0 < n → Nat.Coprime (m * x) (n * y) →
      vonSterneck (m * n) (x * y) = vonSterneck m x * vonSterneck n y) ∧
    -- (1c) Corollary cor-prime-powers
    (∀ q a n : ℕ, q.Prime → 1 ≤ a →
      vonSterneck (q ^ a) n =
        if q ^ a ∣ n then ((q ^ a).totient : ℤ)
        else if q ^ (a - 1) ∣ n then -((q ^ (a - 1) : ℕ) : ℤ)
        else 0) ∧
    -- (2) Proposition prop-Ramsum0pm1
    (∀ n : ℕ, 1 ≤ n →
      ((∀ d ∈ n.divisors,
          vonSterneck d (n / d) = -1 ∨ vonSterneck d (n / d) = 0 ∨ vonSterneck d (n / d) = 1) ↔
        Squarefree n ∨ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ n = 4 * m)) ∧
    (∀ n : ℕ, 1 ≤ n → Squarefree n → ∀ d ∈ n.divisors,
      vonSterneck d (n / d) = ArithmeticFunction.moebius d ∧ |vonSterneck d (n / d)| = 1) ∧
    (∀ m : ℕ, Odd m → Squarefree m → ∀ d ∈ (4 * m).divisors,
      (Squarefree d → |vonSterneck d (4 * m / d)| = 1) ∧
      (4 ∣ d → vonSterneck d (4 * m / d) = 0)) ∧
    -- (3) Propositions prop-Orthogonality1 and prop-KeyFact
    (∀ n d₁ d₂ : ℕ, 0 < n → d₁ ∣ n → d₂ ∣ n →
      (∑ k ∈ n.divisors, vonSterneck k (n / d₁) * vonSterneck d₂ (n / k)) =
        if d₁ = d₂ then (n : ℤ) else 0) ∧
    (∀ n d : ℕ, 0 < n → d ∣ n →
      (∑ k ∈ n.divisors, vonSterneck d (n / k) * ArithmeticFunction.moebius k) =
        if d = n then (n : ℤ) else 0) ∧
    -- (4) Propositions prop-trM_n and prop-signed-trM_n
    (∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ n.divisors, vonSterneck d (n / d)) =
        if IsSquare n then (Nat.sqrt n : ℤ) else 0) ∧
    (∀ n : ℕ, 1 ≤ n → Even n →
      (∑ d ∈ n.divisors, vonSterneck d (n / d) * (-1 : ℤ) ^ (n / d)) =
        if IsSquare n then (Nat.sqrt n : ℤ)
        else if IsSquare (n / 2) ∧ Odd (Nat.sqrt (n / 2)) then 2 * (Nat.sqrt (n / 2) : ℤ)
        else 0) ∧
    -- (5) Theorem thm-FowlerGarciaKaraali and Corollary cor-Ramrowsum-nonneg
    (∀ n d : ℕ, 1 ≤ n → d ∣ n →
      ramRowSum n d =
        ∏ p ∈ n.primeFactors,
          (((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) *
            ((p ^ d.factorization p).totient : ℤ) -
            if d.factorization p = 0 then 0 else ((p ^ (d.factorization p - 1) : ℕ) : ℤ))) ∧
    (∀ n d : ℕ, 1 ≤ n → d ∣ n →
      0 ≤ ramRowSum n d ∧ (ramRowSum n d = 0 ↔ Even n ∧ Odd (n / d))) ∧
    -- (6a) Multiplicativity and squarefree reduction of YCoeff u
    (∀ u n₁ n₂ k₁ k₂ : ℕ, 0 < n₁ → 0 < n₂ → Nat.Coprime n₁ n₂ → k₁ ∣ n₁ → k₂ ∣ n₂ →
      YCoeff u (n₁ * n₂) (k₁ * k₂) = YCoeff u n₁ k₁ * YCoeff u n₂ k₂) ∧
    (∀ u x s z t : ℕ, 0 < x → 0 < s → Squarefree s → Nat.Coprime x s → z ∣ x → t ∣ s →
      YCoeff u (x * s) (z * t) =
        YCoeff u x z * (if Odd u then (if t = s then (s : ℤ) else 0) else ramRowSum s t)) ∧
    -- (6b) Lemmas lem-n-odd-prime-power and lem-n-even-prime-power
    (∀ q r i : ℕ, q.Prime → i ≤ 2 * r + 1 →
      YCoeff 1 (q ^ (2 * r + 1)) (q ^ i) =
        if i = r + 1 then ((q ^ (2 * r + 1) : ℕ) : ℤ) else 0) ∧
    (∀ q r i : ℕ, q.Prime → 1 ≤ r → i ≤ 2 * r →
      YCoeff 1 (q ^ (2 * r)) (q ^ i) =
        if i ≤ r then ((q ^ r * (q ^ i).totient : ℕ) : ℤ) else 0) ∧
    -- (6c) Nonnegativity and divisibility cores of Theorems thm-DiagRamSum and thm-DiagRamSumPowers
    (∀ n k : ℕ, 1 ≤ n → k ∣ n →
      0 ≤ YCoeff 0 n k ∧ 0 ≤ YCoeff 1 n k ∧ (scaleFactor n : ℤ) ∣ YCoeff 1 n k) ∧
    (∀ u n k : ℕ, 1 ≤ n → k ∣ n →
      (Squarefree n ∨ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ n = 4 * m) →
      0 ≤ YCoeff u n k) ∧
    YCoeff 1 2 1 = 0 ∧
    -- (7a) Example nonnegLinCombElls
    (YCoeff 2 8 1 = 6 ∧ YCoeff 2 8 2 = 6 ∧ YCoeff 2 8 4 = -4 ∧ YCoeff 2 8 8 = 0 ∧
     YCoeff 2 9 1 = 5 ∧ YCoeff 2 9 3 = 10 ∧ YCoeff 2 9 9 = -6) ∧
    -- (7b) Multiplicity obstructions of Proposition prop-prime-powers-u-NOT-pos
    (∀ q k u : ℕ, q.Prime → 1 ≤ k → 3 ≤ u →
      ¬ (0 ≤ trivMult (q ^ (2 * k + 1)) u ∧
          trivMult (q ^ (2 * k + 1)) u ≤ ((q ^ (2 * k + 1) : ℕ) : ℤ))) ∧
    (∀ q k u : ℕ, q.Prime → 1 ≤ k → 3 ≤ u →
      q ^ (2 * k) ≠ 4 → (u = 3 → q ^ (2 * k) ≠ 9 ∧ q ^ (2 * k) ≠ 16) →
      ((q ^ (2 * k) : ℕ) : ℤ) < trivMult (q ^ (2 * k)) u) ∧
    (∀ q r u : ℕ, q.Prime → Odd q → 2 ≤ r → 3 ≤ u →
      (u = 3 → 2 * q ^ r ≠ 18) →
      (Even u → ((2 * q ^ r : ℕ) : ℤ) < trivMult (2 * q ^ r) u) ∧
      (Odd u → ¬ (0 ≤ signMult (2 * q ^ r) u ∧ signMult (2 * q ^ r) u ≤ ((2 * q ^ r : ℕ) : ℤ)))) ∧
    -- (7c) Exception values including n = 4 omitted from item (2)
    ((∀ u : ℕ, 0 ≤ YCoeff u 4 1 ∧ 0 ≤ YCoeff u 4 2 ∧ 0 ≤ YCoeff u 4 4 ∧ (1 ≤ u → trivMult 4 u = 2)) ∧
     trivMult 9 3 = 9 ∧ trivMult 16 3 = 10 ∧ signMult 18 3 = 18) := by sorry

end OMA.S_arxiv_2305_12007_c2
