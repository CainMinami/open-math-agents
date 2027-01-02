-- corrects: mo-204519-c2
import Mathlib

/-!
MathOverflow 204519, Largest Fourier coefficient of sparse boolean function.
https://mathoverflow.net/questions/204519

For a Boolean function `f : GF(2)^n -> Bool` with support size `s` and
complement-reduced size `s' = min s (2^n - s)`, the Walsh-Hadamard transform
is `walsh f γ = ∑ x ∈ support f, (-1)^(x · γ)`. Since replacing `f` by its
complement negates `walsh f γ` for every nonzero `γ`, the maximum nonzero
magnitude `max_{γ ≠ 0} |walsh f γ|` depends on `s` only through `s'`.

The prior statement `mo-204519-c2` established the definitions above and a
one-sided shortened Plotkin lower bound in the linear regime `s ≤ c n`, but did
not settle the exact extremal value in the small-support regime `s' ≤ n` (in
particular missing equality `|walsh f γ| = n` at `s = n`), did not provide the
stronger `2k`-th moment lower bound for larger `s' / n`, and did not prove an
existential upper bound showing optimality.

This statement gives a complete characterization across all `n ≥ 1` and
`0 ≤ s ≤ 2^n`:
1. Exact small-support regime: `|walsh f γ| ≤ s'` for all `γ ≠ 0`, with equality
   attained at some `γ ≠ 0` whenever `s' ≤ n`.
2. Shortened Plotkin lower bound (reused from `mo-204519-c2`): for `0 < k ≤ n`,
   some `γ ≠ 0` satisfies `(2^k - 1) * walsh f γ ≥ 2^k * min s (n - k) - s`,
   yielding `walsh f γ ≥ min s (n / 4)` whenever `2 * k ≤ n` and
   `4 * s ≤ 2^k * n`.
3. `2k`-th moment lower bound: for every `k`, some `γ ≠ 0` satisfies
   `(2^n - 1) * (walsh f γ)^(2k) ≥ 2^n * ∏_{i < k} (s' - i)(2i + 1) - (s')^(2k)`
   (recovering Parseval at `k = 1`), and whenever `n ≤ s'` this yields
   `s' * n ≤ 160 * log (2 * s' / n) * (walsh f γ)^2`, i.e.
   `|walsh f γ| ≥ Ω(√(s' n / log (2 s' / n)))`.
4. Matching existential upper bound: for every `0 ≤ s ≤ 2^n`, there exists `f`
   with `(support f).card = s` such that for all `γ ≠ 0`,
   `(walsh f γ)^2 ≤ 2 * log 2 * s' * (n + 1)`, i.e.
   `max_{γ ≠ 0} |walsh f γ| ≤ √(2 log 2 · s' (n + 1))`.

In the linear regime `s = c n` asked in the source, parts (2)-(4) establish the
optimal order `Θ_c(n)` (and for general `n ≤ s' ≤ 2^(n-1)`, match up to the
classical `√(log (2 s' / n))` factor).
-/

namespace OMA.S_mo_204519_c3

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def support {n : ℕ} (f : Cube n → Bool) : Finset (Cube n) :=
  Finset.univ.filter fun x => f x = true

def dot {n : ℕ} (x γ : Cube n) : ZMod 2 := ∑ i, x i * γ i

def sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

def walsh {n : ℕ} (f : Cube n → Bool) (γ : Cube n) : ℤ :=
  ∑ x ∈ support f, sign (dot x γ)

theorem main :
    (∀ (n : ℕ) (f : Cube n → Bool),
      0 < n →
      let s' := min (support f).card (2^n - (support f).card)
      (∀ γ : Cube n, γ ≠ 0 → |walsh f γ| ≤ (s' : ℤ)) ∧
      (s' ≤ n → ∃ γ : Cube n, γ ≠ 0 ∧ |walsh f γ| = (s' : ℤ))) ∧
    (∀ (n k : ℕ) (f : Cube n → Bool),
      let s := (support f).card
      0 < k → k ≤ n →
      ∃ γ : Cube n, γ ≠ 0 ∧
        ((2 : ℤ)^k - 1) * walsh f γ ≥
          (2 : ℤ)^k * (min s (n - k) : ℕ) - (s : ℤ) ∧
        (2 * k ≤ n → 4 * s ≤ 2^k * n →
          min (4 * (s : ℤ)) (n : ℤ) ≤ 4 * walsh f γ)) ∧
    (∀ (n : ℕ) (f : Cube n → Bool),
      0 < n →
      let s' := min (support f).card (2^n - (support f).card)
      (∀ k : ℕ, ∃ γ : Cube n, γ ≠ 0 ∧
        ((2 : ℤ)^n - 1) * (walsh f γ)^(2 * k) ≥
          (2 : ℤ)^n * ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ) -
            (s' : ℤ)^(2 * k)) ∧
      (n ≤ s' → ∃ γ : Cube n, γ ≠ 0 ∧
        (s' : ℝ) * (n : ℝ) ≤
          160 * Real.log (2 * (s' : ℝ) / (n : ℝ)) * ((walsh f γ : ℝ))^2)) ∧
    (∀ (n s : ℕ), 0 < n → s ≤ 2^n →
      let s' := min s (2^n - s)
      ∃ f : Cube n → Bool, (support f).card = s ∧
        ∀ γ : Cube n, γ ≠ 0 →
          ((walsh f γ : ℝ))^2 ≤
            2 * Real.log 2 * (s' : ℝ) * ((n + 1 : ℕ) : ℝ)) := by sorry

end OMA.S_mo_204519_c3
