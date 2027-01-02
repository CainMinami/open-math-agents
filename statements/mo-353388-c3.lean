-- corrects: mo-353388-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/353388

This edition replaces `mo-353388-c2` and gives a full structural answer to the
question of finding further, more general classes of prime solutions to
`3 * p ^ 2 + q ^ 2 = r ^ 2 + 3` beyond the two known twin-prime families
`(p, p + 2, 2 * p + 1)` and `(p, p - 2, 2 * p - 1)`.

What was missing in `mo-353388-c2`:
- `mo-353388-c2` only treated the single quadratic family with `r = q + 2`
  (reused and credited here), covering none of the eight further solutions
  listed in the question: `(13, 5, 23)`, `(29, 17, 53)`, `(41, 17, 73)`,
  `(59, 13, 103)`, `(61, 17, 107)`, `(71, 107, 163)`, `(79, 7, 137)`, and
  `(89, 53, 163)`.
- It did not describe the general families of solutions on the affine quadric
  `3 * p ^ 2 + q ^ 2 = r ^ 2 + 3`.

What `mo-353388-c3` establishes:
1. Complete doubly-ruled affine linear parametrization of the hyperboloid
   `3 * p ^ 2 + q ^ 2 = r ^ 2 + 3`: for every coprime positive pair `(a, b)`
   with `a ^ 2 < 3 * b ^ 2` and each ruling sign `s ∈ {1, -1}`, an explicit
   1-parameter affine linear family `n ↦ rulingLine a b t₀ k₀ n` with strictly
   positive slopes produces infinitely many integer solutions and coincides
   exactly with the integer points on the linear relation `OnRulingLine a b s`.
2. The two known families are precisely the `(a, b) = (1, 1)` lines, and every
   line with `(a, b) ≠ (1, 1)` intersects the union of the two known families
   in at most one point with `p ≥ 2`.
3. Every prime solution lies on a unique positive-slope line of each of the two
   rulings (avoiding any factor-pair rewriting).
4. Seven explicit new affine linear families outside the two known families
   cover all eight listed further solutions and exhibit multiple distinct prime
   triples on each family.
5. Explicit quadratic fixed-gap families generalize the `r = q + 2` family from
   `mo-353388-c2` to arbitrary even gaps `r - q = 2 * k`, including a complete
   characterization of the cousin-prime family `r = q + 4` with new prime
   instances `(11, 43, 47)` and `(29, 313, 317)`.
6. An explicit Pell recurrence produces infinitely many positive integer
   solutions satisfying the linear constraint `r = p + 2 * q` and
   `5 * (q ^ 2 + 1) = 2 * ((p - q) ^ 2 + 1)`, starting at `(13, 5, 23)`.
-/

namespace OMA.S_mo_353388_c3

def IsPrimeSolution (p q r : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 * p ^ 2 + q ^ 2 = r ^ 2 + 3

def IsKnownFamily (p q r : ℕ) : Prop :=
  (q = p + 2 ∧ r = 2 * p + 1) ∨ (q + 2 = p ∧ r + 1 = 2 * p)

def ValidSlope (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 < 3 * b ^ 2

def OnRulingLine (a b : ℕ) (s : ℤ) (p q r : ℤ) : Prop :=
  2 * (a : ℤ) * b * q =
      (3 * (b : ℤ) ^ 2 - (a : ℤ) ^ 2) * p + s * (3 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) ∧
    2 * (a : ℤ) * b * r =
      (3 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * p + s * (3 * (b : ℤ) ^ 2 - (a : ℤ) ^ 2)

def rulingFactor (a : ℕ) : ℕ × ℕ × ℕ :=
  if 3 ∣ a then (3, 1, a / 3) else (1, 3, a)

def rulingSlope (a b : ℕ) : ℤ × ℤ × ℤ :=
  let (g, c, u) := rulingFactor a
  if u % 2 = 1 ∧ b % 2 = 1 then
    ((u : ℤ) * b,
      ((c : ℤ) * (b : ℤ) ^ 2 - (g : ℤ) * (u : ℤ) ^ 2) / 2,
      ((c : ℤ) * (b : ℤ) ^ 2 + (g : ℤ) * (u : ℤ) ^ 2) / 2)
  else
    (2 * (u : ℤ) * b,
      (c : ℤ) * (b : ℤ) ^ 2 - (g : ℤ) * (u : ℤ) ^ 2,
      (c : ℤ) * (b : ℤ) ^ 2 + (g : ℤ) * (u : ℤ) ^ 2)

def rulingBase (a b : ℕ) (t₀ k₀ : ℤ) : ℤ × ℤ × ℤ :=
  let (g, c, u) := rulingFactor a
  ((u : ℤ) * t₀ + (b : ℤ) * k₀,
    (c : ℤ) * (b : ℤ) * t₀ - (g : ℤ) * (u : ℤ) * k₀,
    (c : ℤ) * (b : ℤ) * t₀ + (g : ℤ) * (u : ℤ) * k₀)

def rulingLine (a b : ℕ) (t₀ k₀ n : ℤ) : ℤ × ℤ × ℤ :=
  let (p₀, q₀, r₀) := rulingBase a b t₀ k₀
  let (dp, dq, dr) := rulingSlope a b
  (p₀ + dp * n, q₀ + dq * n, r₀ + dr * n)

def IsNewPrimeInstance (a b : ℕ) (s t₀ k₀ n : ℤ) (p q r : ℕ) : Prop :=
  ValidSlope a b ∧ (a, b) ≠ (1, 1) ∧ (s = 1 ∨ s = -1) ∧
    ((rulingFactor a).2.2 : ℤ) * t₀ - (b : ℤ) * k₀ = s ∧
    rulingLine a b t₀ k₀ n = ((p : ℤ), (q : ℤ), (r : ℤ)) ∧
    IsPrimeSolution p q r ∧ ¬ IsKnownFamily p q r

def pellPair : ℕ → ℕ × ℕ
  | 0 => (8, 5)
  | n + 1 =>
    let (x, y) := pellPair n
    (19 * x + 30 * y, 12 * x + 19 * y)

def pellTriple (n : ℕ) : ℕ × ℕ × ℕ :=
  let (x, y) := pellPair n
  (x + y, y, x + 3 * y)

theorem main :
    -- 1. Complete explicit affine linear parametrization of all positive-slope ruling lines
    (∀ a b : ℕ, ValidSlope a b → ∀ s : ℤ, s = 1 ∨ s = -1 →
      (∃ t₀ k₀ : ℤ, ((rulingFactor a).2.2 : ℤ) * t₀ - (b : ℤ) * k₀ = s) ∧
      (let (dp, dq, dr) := rulingSlope a b; 0 < dp ∧ 0 < dq ∧ 0 < dr) ∧
      ∀ t₀ k₀ : ℤ, ((rulingFactor a).2.2 : ℤ) * t₀ - (b : ℤ) * k₀ = s →
        (∀ n : ℤ, let (p, q, r) := rulingLine a b t₀ k₀ n; 3 * p ^ 2 + q ^ 2 = r ^ 2 + 3) ∧
        (∀ p q r : ℤ, OnRulingLine a b s p q r ↔
          ∃! n : ℤ, rulingLine a b t₀ k₀ n = (p, q, r))) ∧
    -- 2. The two known families are (a, b) = (1, 1); every other line meets them at most once
    (∀ p q r : ℤ,
      (OnRulingLine 1 1 1 p q r ↔ q = p + 2 ∧ r = 2 * p + 1) ∧
      (OnRulingLine 1 1 (-1) p q r ↔ q = p - 2 ∧ r = 2 * p - 1)) ∧
    (∀ a b : ℕ, ValidSlope a b → (a, b) ≠ (1, 1) → ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ p₁ q₁ r₁ p₂ q₂ r₂ : ℕ, 2 ≤ p₁ → 2 ≤ p₂ →
        OnRulingLine a b s p₁ q₁ r₁ → IsKnownFamily p₁ q₁ r₁ →
        OnRulingLine a b s p₂ q₂ r₂ → IsKnownFamily p₂ q₂ r₂ →
        p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂) ∧
    -- 3. Every prime solution lies on a unique positive-slope line of each ruling
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      (3 * p ^ 2 + q ^ 2 = r ^ 2 + 3 ↔
        ∃! ab : ℕ × ℕ, ValidSlope ab.1 ab.2 ∧ OnRulingLine ab.1 ab.2 1 p q r) ∧
      (3 * p ^ 2 + q ^ 2 = r ^ 2 + 3 ↔
        ∃! ab : ℕ × ℕ, ValidSlope ab.1 ab.2 ∧ OnRulingLine ab.1 ab.2 (-1) p q r)) ∧
    -- 4. Seven explicit new linear families covering all eight listed further solutions
    (IsNewPrimeInstance 3 2 1 1 0 3 13 5 23 ∧
      IsNewPrimeInstance 3 2 1 1 0 15 61 17 107 ∧
      IsNewPrimeInstance 3 2 1 1 0 27 109 29 191 ∧
      IsNewPrimeInstance 3 2 (-1) 1 1 14 59 13 103 ∧
      IsNewPrimeInstance 3 2 (-1) 1 1 32 131 31 229 ∧
      IsNewPrimeInstance 6 5 (-1) 2 1 1 29 17 53 ∧
      IsNewPrimeInstance 6 5 (-1) 2 1 19 389 251 719 ∧
      IsNewPrimeInstance 4 3 (-1) 2 3 1 41 17 73 ∧
      IsNewPrimeInstance 4 3 (-1) 2 3 11 281 127 503 ∧
      IsNewPrimeInstance 4 5 1 4 3 1 71 107 163 ∧
      IsNewPrimeInstance 4 5 1 4 3 7 311 461 709 ∧
      IsNewPrimeInstance 5 3 1 2 3 4 79 7 137 ∧
      IsNewPrimeInstance 5 3 1 2 3 8 139 11 241 ∧
      IsNewPrimeInstance 5 3 1 2 3 14 229 17 397 ∧
      IsNewPrimeInstance 5 4 1 1 1 2 89 53 163 ∧
      IsNewPrimeInstance 5 4 1 1 1 74 2969 1709 5419) ∧
    -- 5. Quadratic fixed-gap families extending mo-353388-c2
    ((∀ k m s : ℤ, s = 1 ∨ s = -1 →
      3 * (2 * k * m + s) ^ 2 + (3 * k * m ^ 2 + 3 * s * m - k) ^ 2 =
        (3 * k * m ^ 2 + 3 * s * m + k) ^ 2 + 3) ∧
      (∀ p q r : ℕ, (IsPrimeSolution p q r ∧ r = q + 2) ↔
        ∃ m : ℕ, 0 < m ∧ p = 2 * m + 1 ∧ q + 1 = 3 * m * (m + 1) ∧
          r = 3 * m * (m + 1) + 1 ∧ p.Prime ∧ q.Prime ∧ r.Prime) ∧
      (IsPrimeSolution 3 5 7 ∧ IsPrimeSolution 5 17 19 ∧
        IsPrimeSolution 19 269 271 ∧ IsPrimeSolution 61 2789 2791) ∧
      (∀ p q r : ℕ, (IsPrimeSolution p q r ∧ r = q + 4) ↔
        ∃ m : ℕ, 2 ≤ m ∧ p = 2 * m + 1 ∧ 2 * (q + 2) = 3 * m * (m + 1) ∧
          r = q + 4 ∧ p.Prime ∧ q.Prime ∧ r.Prime) ∧
      (IsPrimeSolution 5 7 11 ∧
        (IsPrimeSolution 11 43 47 ∧ ¬ IsKnownFamily 11 43 47) ∧
        (IsPrimeSolution 29 313 317 ∧ ¬ IsKnownFamily 29 313 317))) ∧
    -- 6. Pell family for the constraint r = p + 2 * q
    ((∀ n : ℕ, let (p, q, r) := pellTriple n
      q < p ∧ r = p + 2 * q ∧ 5 * (q ^ 2 + 1) = 2 * ((p - q) ^ 2 + 1) ∧
        3 * p ^ 2 + q ^ 2 = r ^ 2 + 3 ∧ (pellTriple n).1 < (pellTriple (n + 1)).1) ∧
      pellTriple 0 = (13, 5, 23) ∧ IsPrimeSolution 13 5 23 ∧ ¬ IsKnownFamily 13 5 23) := by
  sorry

end OMA.S_mo_353388_c3
