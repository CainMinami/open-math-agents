-- corrects: mo-404172
import Mathlib

/-!
# What does this exponential sum evaluate to?
Source: https://mathoverflow.net/questions/404172, asked by user147650.

The question is about a sum in C. Hooley, "On the Barban-Davenport-Halberstam theorem VIII",
J. reine angew. Math. 499 (1998), pp. 16-17:
`S = ∑_{0 < a' ≤ k', (a', k') = 1, a' ≡ b mod q} e(h l' a' / k')`, where `e(x) = exp(2πix)`,
`h, k', q` are natural numbers, `(b, q) = 1`, and `(h, l') = (k', l) = 1` from the context.
Hooley writes `k'' = ∏_{p^α ‖ k', p ∤ q} p^α` and claims that `(k'/(k',q), q) = 1` is necessary
and sufficient for `S ≠ 0`, with `S = μ(k'/(k',q)) e(h l' a'/k')`, `a'` the root modulo `k'` of
`a ≡ 0 mod k'/(k',q)`, `a ≡ b mod (k',q)`. The asker asks: when is `S` nonzero, and what is its
value?

The earlier statement mo-404172 only said that `S` equals its own reduction modulo a cyclotomic
polynomial, which gives neither the condition nor the value.

How `main` matches the question.
* `S h l' k' q b` is the source's sum. Its summand `e(h l' a'/k')` depends only on `a'` modulo
  `k'`, and the congruence `a' ≡ b (mod q)` is read, as in Hooley's next display (where it
  becomes `a' ≡ b mod (k', q)`), as a condition on the residue class of `a'` modulo `k'`: the
  class contains an integer `x ≡ b (mod q)`. Part (0) of `main` shows that when `q ∣ k'` this is
  literally `a' ≡ b (mod q)` for the integers `0 < a' ≤ k'` (`Slit`). (When `q ∤ k'` the literal
  integer condition is not a condition on classes modulo `k'`, and Hooley's formula fails for it:
  `k' = 1`, `q = 3`, `b = 2` gives an empty sum.)
* `n = h l'`, `g = (k', q)`, `k'' = kpp k' q` is Hooley's `k''`, `k₁ = k'/k''` (the part of `k'`
  made of primes dividing `q`), and `m = k''/(n, k'')`.
* Part (1) gives a root `a*` of `a ≡ 0 mod k''`, `a ≡ b mod k₁`; part (2) gives the exact value
  for all natural `h, l'`: `S = (k₁/g) μ(m) φ(k'')/φ(m) e(n a*/k')` if `k₁/g ∣ n`, and `S = 0`
  otherwise (the same for every root `a*`). Part (3) is the exact nonvanishing criterion:
  `S ≠ 0` iff `k₁/g ∣ n` and `m` is squarefree.
* Part (4) is the case `(h l', k') = 1`, where Hooley's formula applies (the context
  hypotheses alone do not give it; parts (2)-(3) cover every case): there `S ≠ 0` iff
  `(k'/g, q) = 1` and `k'/g` is squarefree, and when `(k'/g, q) = 1`,
  `S = μ(k'/g) e(h l' a'/k')` for every root `a'` of `a ≡ 0 mod k'/g`, `a ≡ b mod g`. So in this
  case Hooley's value is right, while his condition also needs `k'/g` squarefree (`k' = 4`,
  `q = 1`, `h l' = 1` gives `S = μ(4) = 0`).
* The context hypotheses `(h, l') = (k', l) = 1` are not needed and are dropped, so `main` covers
  them; `k', q ≥ 1` and `b` is any integer prime to `q`.

Prior work: none found for this exact question (no answers on MathOverflow). The value in the
case `(h l', k') = 1` is Hooley's (paper above, pp. 16-17); the general case uses the classical
evaluation of Ramanujan's sum (Hölder, 1936).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_404172_c2

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

open scoped Classical in
/-- Hooley's sum `S = ∑ e(h l' a'/k')` over `0 < a' ≤ k'` with `(a', k') = 1` and
`a' ≡ b (mod q)`, the congruence read on the residue class of `a'` modulo `k'`: some integer
`x ≡ a' (mod k')` has `x ≡ b (mod q)`. -/
noncomputable def S (h l' k' q : ℕ) (b : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Ioc 0 k').filter
      (fun a => Nat.Coprime a k' ∧ ∃ x : ℤ, x ≡ a [ZMOD k'] ∧ x ≡ b [ZMOD q]),
    e ((h : ℝ) * l' * a / k')

/-- The same sum with the congruence read literally on the integers `0 < a' ≤ k'`. -/
noncomputable def Slit (h l' k' q : ℕ) (b : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Ioc 0 k').filter (fun a => Nat.Coprime a k' ∧ (a : ℤ) ≡ b [ZMOD q]),
    e ((h : ℝ) * l' * a / k')

/-- Hooley's `k'' = ∏_{p^α ‖ k', p ∤ q} p^α`: the part of `k'` made of primes not dividing
`q`. -/
def kpp (k' q : ℕ) : ℕ := ∏ p ∈ k'.primeFactors with ¬ p ∣ q, p ^ k'.factorization p

/-- For `k', q ≥ 1` and `(b, q) = 1`, with `n = h l'`, `g = (k', q)`, `k''` Hooley's `k''`,
`k₁ = k'/k''` and `m = k''/(n, k'')`:
(0) if `q ∣ k'` the sum is the literal one;
(1) `a ≡ 0 mod k''`, `a ≡ b mod k₁` has a root `a*`;
(2) `S = (k₁/g) μ(m) φ(k'')/φ(m) e(n a*/k')` if `k₁/g ∣ n`, and `S = 0` otherwise;
(3) `S ≠ 0` iff `k₁/g ∣ n` and `m` is squarefree;
(4) if `(n, k') = 1`: `S ≠ 0` iff `(k'/g, q) = 1` and `k'/g` is squarefree, and when
`(k'/g, q) = 1`, `S = μ(k'/g) e(n a'/k')` for every root `a'` of `a ≡ 0 mod k'/g`,
`a ≡ b mod g` (Hooley's formula). -/
theorem main : ∀ (h l' k' q : ℕ) (b : ℤ), 0 < k' → 0 < q → Int.gcd b q = 1 →
    let n := h * l'
    let g := Nat.gcd k' q
    let k'' := kpp k' q
    let k₁ := k' / k''
    let m := k'' / Nat.gcd n k''
    (q ∣ k' → S h l' k' q b = Slit h l' k' q b) ∧
    (∃ a : ℤ, a ≡ 0 [ZMOD k''] ∧ a ≡ b [ZMOD k₁]) ∧
    (∀ a : ℤ, a ≡ 0 [ZMOD k''] → a ≡ b [ZMOD k₁] →
      S h l' k' q b =
        if k₁ / g ∣ n then
          ((k₁ / g : ℕ) : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
            ((Nat.totient k'' : ℂ) / Nat.totient m) * e ((n : ℝ) * a / k')
        else 0) ∧
    (S h l' k' q b ≠ 0 ↔ k₁ / g ∣ n ∧ Squarefree m) ∧
    (Nat.Coprime n k' →
      (S h l' k' q b ≠ 0 ↔ Nat.Coprime (k' / g) q ∧ Squarefree (k' / g)) ∧
      (Nat.Coprime (k' / g) q → ∀ a : ℤ, a ≡ 0 [ZMOD (k' / g : ℕ)] → a ≡ b [ZMOD g] →
        S h l' k' q b = (ArithmeticFunction.moebius (k' / g) : ℂ) * e ((n : ℝ) * a / k'))) := by
  sorry

end OMA.S_mo_404172_c2
