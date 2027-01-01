-- corrects: mo-483445
import Mathlib

/-!
# Multiplicative functions and Dirichlet characters
Source: https://mathoverflow.net/questions/483445, asked by Fatima Majeed.

The asker is working through the proof of Lemma 3.3 of G. A. Hiary, "An explicit hybrid
estimate for L(1/2+it, χ)", https://arxiv.org/abs/1510.00950, and asks how to prove the identity
displayed there as (29). Setting: `χ = χ₁ ⋯ χ_ω` is a Dirichlet character modulo
`q = p₁^{a₁} ⋯ p_ω^{a_ω}` (distinct primes, `aⱼ ≥ 1`, `χⱼ` a character modulo `pⱼ^{aⱼ}`);
`C₁(p^a) = p^{⌈a/2⌉}` and `D₁(p^a) = p^{a-⌈a/2⌉}`, both extended multiplicatively, with
`C₁ = C₁(q)`, `D₁ = D₁(q)`, so `C₁ D₁ = q`; the integers `L̃ⱼ` satisfy
`χⱼ(1 + C₁(pⱼ^{aⱼ}) x) = exp(2πi L̃ⱼ x / D₁(pⱼ^{aⱼ}))` for all integers `x`, and
`L̃ = q ∑ⱼ L̃ⱼ / pⱼ^{aⱼ}`. The identity is `χ(1 + C₁x) = ∏ⱼ χⱼ(1 + C₁x) = exp(2πi L̃ x / D₁)`.
The asker reduces it to an identity between two exponentials and asks how the multiplicativity
of `C₁` and `D₁` proves it.

The earlier statement mo-483445 formalised the post's copy of this step, which evaluates each `χⱼ`
at `1 + C₁(pⱼ^{aⱼ}) x` rather than at `1 + C₁x` (dropping the factors `C₁/C₁(pⱼ^{aⱼ})`), and
refuted that transcription instead of the identity the asker is studying.

Here every `χⱼ` is evaluated at `1 + C₁x`, the point at which the post evaluates `χ` and at which
Hiary's (29) evaluates each `χⱼ`. `D₁(p^a) = p^{a-⌈a/2⌉}` is Hiary's definition (11); the post's
exponent `⌈a/2⌉ - a` is a sign slip (the post's own relation `C₁ D₁ = q` needs `a - ⌈a/2⌉`).
How `main` matches: the primes `pⱼ` are the prime factors of `q` and `aⱼ = q.factorization pⱼ`,
so a family indexed by `q.primeFactors` is the post's `j = 1, …, ω`. `C1`, `D1` are the
multiplicative functions with the stated values at prime powers (`⌈a/2⌉` is `Nat.ceil (a/2)`).
`χ` is any Dirichlet character modulo `q ≥ 1`, and `χ = χ₁ ⋯ χ_ω` is the hypothesis
`χ(n) = ∏ⱼ χⱼ(n)` for every integer `n`. The next hypothesis is the given local identity
(Hiary's (28)) with integers `L̃ⱼ` (written `L p`). The conclusion, for every integer `x`, is the
chain `χ(1 + C₁x) = ∏ⱼ χⱼ(1 + C₁x) = exp(2πi x ∑ⱼ L̃ⱼ (C₁/C₁(pⱼ^{aⱼ})) / D₁(pⱼ^{aⱼ}))
= exp(2πi x C₁ ∑ⱼ L̃ⱼ / pⱼ^{aⱼ}) = exp(2πi L̃ x / D₁)`; its third equality is the post's final
display with the factors `C₁/C₁(pⱼ^{aⱼ})` in place.

Prior work: the identity is display (29), with (28) and (30), in the proof of Lemma 3.3 of
Hiary's paper, where it follows the local identity with "Hence" and no computation. The comment
by tomos on the MathOverflow page gives the Chinese remainder decomposition
`a ≡ ∑ⱼ aⱼ (q/qⱼ)^{-1} (q/qⱼ) (mod q)` with `a ≡ aⱼ (mod qⱼ)`, which underlies `χ = ∏ⱼ χⱼ`.
The other comments (the asker; Alec Rhea, who edited the title) concern the wording of the post.
No answers on the page.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_483445_c2

open Complex

/-- Hiary's `C₁`, extended multiplicatively: `C1 n = ∏_{p^a ∥ n} p^{⌈a/2⌉}`; in particular
`C1 (p^a) = p^{⌈a/2⌉}` for a prime `p` and `C1 1 = 1`. -/
def C1 (n : ℕ) : ℕ := n.factorization.prod fun p a => p ^ ⌈(a : ℚ) / 2⌉₊

/-- Hiary's `D₁`, extended multiplicatively: `D1 n = ∏_{p^a ∥ n} p^{a - ⌈a/2⌉}`; in particular
`D1 (p^a) = p^{a - ⌈a/2⌉}` for a prime `p`, so that `C1 n * D1 n = n`. -/
def D1 (n : ℕ) : ℕ := n.factorization.prod fun p a => p ^ (a - ⌈(a : ℚ) / 2⌉₊)

/-- Hiary's identity (29): let `χ` be a Dirichlet character modulo `q ≥ 1` with
`χ = ∏_{p ∣ q} χ_p`, where `χ_p` is a character modulo `p^{a_p}`, `a_p = q.factorization p`, and
let the integers `L p` satisfy `χ_p(1 + C₁(p^{a_p}) y) = exp(2πi (L p) y / D₁(p^{a_p}))` for all
integers `y`. Then for every integer `x`, with `C₁ = C1 q`, `D₁ = D1 q` and
`L̃ = q ∑_p (L p)/p^{a_p}`:
`χ(1 + C₁x) = ∏_p χ_p(1 + C₁x) = exp(2πi x ∑_p (L p)(C₁/C₁(p^{a_p}))/D₁(p^{a_p}))
 = exp(2πi x C₁ ∑_p (L p)/p^{a_p}) = exp(2πi L̃ x / D₁)`. -/
theorem main : ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q)
    (χj : (p : ℕ) → DirichletCharacter ℂ (p ^ q.factorization p)),
    (∀ n : ℤ, χ (n : ZMod q) =
      ∏ p ∈ q.primeFactors, χj p (n : ZMod (p ^ q.factorization p))) →
    ∀ (L : ℕ → ℤ),
    (∀ p ∈ q.primeFactors, ∀ y : ℤ,
      χj p ((1 + (C1 (p ^ q.factorization p) : ℤ) * y : ℤ) : ZMod (p ^ q.factorization p)) =
        exp (2 * Real.pi * I * (L p : ℂ) * (y : ℂ) / (D1 (p ^ q.factorization p) : ℂ))) →
    ∀ x : ℤ,
    χ ((1 + (C1 q : ℤ) * x : ℤ) : ZMod q) =
        ∏ p ∈ q.primeFactors,
          χj p ((1 + (C1 q : ℤ) * x : ℤ) : ZMod (p ^ q.factorization p)) ∧
      ∏ p ∈ q.primeFactors,
          χj p ((1 + (C1 q : ℤ) * x : ℤ) : ZMod (p ^ q.factorization p)) =
        exp (2 * Real.pi * I * (x : ℂ) * ∑ p ∈ q.primeFactors,
          (L p : ℂ) * ((C1 q : ℂ) / (C1 (p ^ q.factorization p) : ℂ)) /
            (D1 (p ^ q.factorization p) : ℂ)) ∧
      exp (2 * Real.pi * I * (x : ℂ) * ∑ p ∈ q.primeFactors,
          (L p : ℂ) * ((C1 q : ℂ) / (C1 (p ^ q.factorization p) : ℂ)) /
            (D1 (p ^ q.factorization p) : ℂ)) =
        exp (2 * Real.pi * I * (x : ℂ) * (C1 q : ℂ) *
          ∑ p ∈ q.primeFactors, (L p : ℂ) / ((p : ℂ) ^ q.factorization p)) ∧
      exp (2 * Real.pi * I * (x : ℂ) * (C1 q : ℂ) *
          ∑ p ∈ q.primeFactors, (L p : ℂ) / ((p : ℂ) ^ q.factorization p)) =
        exp (2 * Real.pi * I *
          ((q : ℂ) * ∑ p ∈ q.primeFactors, (L p : ℂ) / ((p : ℂ) ^ q.factorization p)) *
          (x : ℂ) / (D1 q : ℂ)) := by
  sorry

end OMA.S_mo_483445_c2
