-- corrects: mo-405899
import Mathlib

/-!
# Optimal LCM-type denominator bounds for Pochhammer symbols

Source: https://mathoverflow.net/questions/405899
(MathOverflow question 405899, score 3, 0 answers, 2 comments.)

Parent issue: The parent statement `statements/mo-405899.lean` (PR #102135, @Genbox, Codex;
proof PR #171065 by @AndrewG179 flagged 2026-12-13) only checks that the displayed typo `Gamma(x + n) / Gamma(n)` fails at
`x = 3, n = 1` (`6 != 3`), without addressing the actual question about the least positive
integer `m_k` clearing the denominators of `1 / (alpha, n - j)^j` (`0 <= j <= k`) in the
ring of integers `O_alpha` of `Q(alpha)`.

What is stated here (in `theorem main`):
Let `pochhammerVal x n = prod_{i = 0}^{n - 1} (x + i)` and call `m : Nat` a valid
denominator (`IsPochhammerDenom alpha n k m`) if `0 < m` and for every `0 <= j <= k`,
`m / (pochhammerVal alpha (n - j))^j` lies in the subfield `Q(alpha) = IntermediateField.adjoin Q {alpha}`
and is integral over `Z` (hence lies in the ring of integers `O_alpha` of `Q(alpha)`).
1. Parent discrepancy verbatim (`Gamma (3 + 1) / Gamma 1 != 3`) together with the corrected
   identity `Gamma (x + n) / Gamma x = pochhammerVal x n = (ascPochhammer C n).eval x` and
   nonvanishing for all `x : C` with `x` not a nonpositive integer and all `n : Nat`.
2. Existence, uniqueness, and divisibility characterization of the optimal `m_k(alpha, n)`:
   for every algebraic `alpha : C` not in `Z_{<= 0}` and all `n, k : Nat`, there exists a
   unique `m0 > 0` such that `IsPochhammerDenom alpha n k m <-> 0 < m /\ m0 | m`
   (in particular `m0` is the least valid positive integer and divides every valid `m`).
3. General denominator-clearing algebraic-number bound: for every algebraic `alpha : C`
   not in `Z_{<= 0}`, there exists `c > 0` such that `c * alpha` is integral over `Z`; and
   for every such `c > 0` and all `n, k : Nat`, the minimal-polynomial bound
   `minPolyBound alpha c n k = lcm_{0 <= j <= k} (prod_{t = 0}^{n - j - 1} |f(-c t)|)^j`
   (where `f = minPoly Z (c * alpha)`) is positive and satisfies
   `IsPochhammerDenom alpha n k (minPolyBound alpha c n k)`, hence `m0 | minPolyBound alpha c n k`
   and `m0 <= minPolyBound alpha c n k`.
4. Polynomial-equation bound: for any nonzero `g : Z[X]` with `aeval alpha g = 0` and
   `g(-t) != 0` for all `t < n`, `m0` divides the positive integer
   `lcm_{0 <= j <= k} (prod_{t = 0}^{n - j - 1} |lc(g)|^(deg(g) - 1) * |g(-t)|)^j`.
5. Exact closed form for all rational `alpha = p / q` (`p : Z`, `q > 0`, `gcd(p, q) = 1`) not
   in `Z_{<= 0}` and all `n, k : Nat`:
   `ratDenom p q n k = lcm_{0 <= j <= k} (prod_{t = 0}^{n - j - 1} |p + q t|)^j`
   is positive and satisfies `IsPochhammerDenom (p / q) n k m <-> 0 < m /\ ratDenom p q n k | m`.
6. Exact `alpha = 1` theory for all `n, k : Nat`: `m0 = lcm_{0 <= j <= k} ((n - j)!)^j`,
   exact `p`-adic valuation `v_p(m0) = sup_{0 <= j <= k} j * v_p((n - j)!)` with Legendre's
   formula for every prime `p`, the divisibility `m0 | (n!)^k`, the uniform quadratic
   valuation bound `4 * (p - 1) * v_p(m0) <= n^2` for every prime `p`, and `m0 = (n - 1)!`
   when `k = 1` and `1 <= n`.
7. Sharpness / strictness witnesses: `m_2(1, 4) = 12 < 576 = (4!)^2`, and for the
   algebraic integer `alpha = sqrt(2)` with `n = 3, k = 2`, the exact least denominator is
   `m0 = 2`, strictly smaller than `minPolyBound (sqrt 2) 1 3 2 = 4`.

Not covered: a closed formula for the exact least `m_k(alpha, n)` for arbitrary irrational
algebraic `alpha` accounting for prime-ideal overlaps among distinct factors `alpha + t`,
or sharp asymptotic estimates as `n -> infinity` for fixed algebraic `alpha` and `k`.

Parent statement credit: @Genbox (Codex, PR #102135).
Credit: @yhay81.
-/

open scoped BigOperators

namespace OMA.S_mo_405899_c2

/-- The rising factorial (Pochhammer symbol) `(x, n) = prod_{i = 0}^{n - 1} (x + i)`. -/
noncomputable def pochhammerVal (x : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (x + (i : ℂ))

/-- `m` is a positive rational integer clearing all denominators `(alpha, n - j)^j`
(`0 <= j <= k`) into the ring of integers `O_alpha` of `Q(alpha) subset C`. -/
def IsPochhammerDenom (α : ℂ) (n k m : ℕ) : Prop :=
  0 < m ∧ ∀ j ∈ Finset.range (k + 1),
    (m : ℂ) / (pochhammerVal α (n - j)) ^ j ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) ∧
    IsIntegral ℤ ((m : ℂ) / (pochhammerVal α (n - j)) ^ j)

/-- Minimal-polynomial LCM bound using `f = minPoly Z (c * alpha)`. -/
noncomputable def minPolyBound (α : ℂ) (c n k : ℕ) : ℕ :=
  (Finset.range (k + 1)).lcm fun j =>
    (∏ t ∈ Finset.range (n - j),
      ((minpoly ℤ ((c : ℂ) * α)).eval (-((c * t : ℕ) : ℤ))).natAbs) ^ j

/-- Explicit LCM bound from any annihilating integer polynomial `g : Z[X]`. -/
def polyBound (g : Polynomial ℤ) (n k : ℕ) : ℕ :=
  (Finset.range (k + 1)).lcm fun j =>
    (∏ t ∈ Finset.range (n - j),
      g.leadingCoeff.natAbs ^ (g.natDegree - 1) * (g.eval (-(t : ℤ))).natAbs) ^ j

/-- Exact LCM denominator for rational `alpha = p / q` in lowest terms. -/
def ratDenom (p : ℤ) (q n k : ℕ) : ℕ :=
  (Finset.range (k + 1)).lcm fun j =>
    (∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ)).natAbs) ^ j

/-- Exact LCM denominator for `alpha = 1`. -/
def oneDenom (n k : ℕ) : ℕ :=
  (Finset.range (k + 1)).lcm fun j => ((n - j).factorial) ^ j

theorem main :
    -- (1) Parent discrepancy verbatim + corrected Gamma identity
    Complex.Gamma ((3 : ℂ) + 1) / Complex.Gamma (1 : ℂ) ≠ (3 : ℂ) ∧
    (∀ (x : ℂ) (n : ℕ), (∀ r : ℕ, x ≠ -(r : ℂ)) →
      pochhammerVal x n ≠ 0 ∧
      Complex.Gamma (x + (n : ℂ)) / Complex.Gamma x = pochhammerVal x n ∧
      (ascPochhammer ℂ n).eval x = pochhammerVal x n) ∧
    -- (2) Existence, uniqueness, and divisibility characterization of optimal m_k(alpha, n)
    (∀ (α : ℂ) (n k : ℕ), IsAlgebraic ℚ α → (∀ r : ℕ, α ≠ -(r : ℂ)) →
      ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m) ∧
    -- (3) Existence of clearing factor c > 0 and minPoly Z (c * alpha) bound
    (∀ (α : ℂ), IsAlgebraic ℚ α → ∃ c : ℕ, 0 < c ∧ IsIntegral ℤ ((c : ℂ) * α)) ∧
    (∀ (α : ℂ) (c n k : ℕ), IsAlgebraic ℚ α → (∀ r : ℕ, α ≠ -(r : ℂ)) →
      0 < c → IsIntegral ℤ ((c : ℂ) * α) →
      0 < minPolyBound α c n k ∧ IsPochhammerDenom α n k (minPolyBound α c n k) ∧
      (∀ m₀ : ℕ, (∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m) →
        m₀ ∣ minPolyBound α c n k ∧ m₀ ≤ minPolyBound α c n k)) ∧
    -- (4) Arbitrary nonzero annihilating integer polynomial bound
    (∀ (α : ℂ) (g : Polynomial ℤ) (n k : ℕ), IsAlgebraic ℚ α → (∀ r : ℕ, α ≠ -(r : ℂ)) →
      g ≠ 0 → Polynomial.aeval α g = 0 → (∀ t ∈ Finset.range n, g.eval (-(t : ℤ)) ≠ 0) →
      0 < polyBound g n k ∧ IsPochhammerDenom α n k (polyBound g n k) ∧
      (∀ m₀ : ℕ, (∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m) →
        m₀ ∣ polyBound g n k ∧ m₀ ≤ polyBound g n k)) ∧
    -- (5) Exact closed form for rational alpha = p / q not in Z_{<= 0}
    (∀ (p : ℤ) (q n k : ℕ), 0 < q → Int.gcd p (q : ℤ) = 1 →
      (∀ r : ℕ, (p : ℂ) / (q : ℂ) ≠ -(r : ℂ)) →
      0 < ratDenom p q n k ∧
      ∀ m : ℕ, IsPochhammerDenom ((p : ℂ) / (q : ℂ)) n k m ↔ 0 < m ∧ ratDenom p q n k ∣ m) ∧
    -- (6) Exact alpha = 1 theory (valuation, Legendre formula, (n!)^k, quadratic bound, k = 1)
    (∀ (n k : ℕ),
      0 < oneDenom n k ∧
      (∀ m : ℕ, IsPochhammerDenom (1 : ℂ) n k m ↔ 0 < m ∧ oneDenom n k ∣ m) ∧
      oneDenom n k ∣ (n.factorial) ^ k ∧
      (∀ p : ℕ, p.Prime →
        (oneDenom n k).factorization p =
          (Finset.range (k + 1)).sup (fun j => j * (n - j).factorial.factorization p) ∧
        4 * (p - 1) * (oneDenom n k).factorization p ≤ n ^ 2 ∧
        (∀ r : ℕ, r.factorial.factorization p =
          ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ e)) ∧
      (k = 1 → 1 ≤ n → oneDenom n k = (n - 1).factorial)) ∧
    -- (7) Sharpness and strictness witnesses
    (oneDenom 4 2 = 12 ∧ 12 < (Nat.factorial 4) ^ 2 ∧
      (∀ m : ℕ, IsPochhammerDenom ((Real.sqrt 2 : ℝ) : ℂ) 3 2 m ↔ 0 < m ∧ 2 ∣ m) ∧
      minPolyBound ((Real.sqrt 2 : ℝ) : ℂ) 1 3 2 = 4 ∧ 2 < 4) := by
  sorry

end OMA.S_mo_405899_c2
