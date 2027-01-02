-- corrects: mo-492531-c2
import Mathlib

/-!
Sharp asymptotics for partial sums of coefficients of `(1 + x + ... + x^(p - 1))^a`.

Original source: https://mathoverflow.net/questions/492531

Let `a` and `p` be positive integers and write `(1 + x + ... + x^(p - 1))^a = ∑_{i=0}^{a(p-1)} a_i x^i`.
The question asks for an asymptotic estimate of `∑_{i=0}^b a_i` (generalizing Concrete Mathematics
Exercise 9.42 for `p = 2`), with fixed `p` and constant ratio `b / a` as `a → ∞`.

What was missing in `mo-492531-c2`:
- `mo-492531-c2` established two-sided bounds up to a factor `a * p + 1` and the logarithmic growth
  rate `log(partialSum (d * n) p (r * n)) / (d * n) → I` for rational ratios `r / d`, leaving an
  undetermined polynomial factor and omitting irrational ratios.
- It did not provide a sharp asymptotic (ratio tending to `1`) with the exact leading polynomial
  factor `a^(-1/2)` and saddle-point constant, nor the central limit behavior around `b ≈ a(p-1)/2`
  or the sharp upper-tail asymptotic for `p^a - partialSum a p b`.

This corrected statement `mo-492531-c3` establishes the complete sharp asymptotic across all regimes:
1. Exact boundary identities for `p ≥ 1`: `partialSum a p 0 = 1` and `partialSum a p b = p^a`
   for `b ≥ a * (p - 1)` (which covers `p = 1` completely).
2. For every `p ≥ 2`, the tilted mean `m_p(x) = (∑_{j < p} j x^j) / (∑_{j < p} x^j)` is a bijection
   from `(0, ∞)` onto `(0, p - 1)`.
3. Lower large-deviation regime `0 < α < (p - 1) / 2`: sharp saddle-point asymptotic (both for
   arbitrary `b(a) / a → α` using the moving saddle point `x_a`, and for fixed saddle point `x`
   whenever `(b(a) - α a) / √a → 0`, covering `b(a) = ⌊α a⌋` and rational scaling `b(d n) = r n`).
4. Central regime `(b(a) - ((p - 1) / 2) a) / (√(v_p(1)) √a) → u`: full normal CDF limit
   `partialSum a p (b a) / p^a → 1/2 + ∫_0^u exp(-y^2 / 2) / √(2π) dy` (giving `1/2` at `u = 0`).
5. Upper regime `α > (p - 1) / 2`: `partialSum a p (b a) / p^a → 1` for all `b(a) / a → α`, and
   for `(p - 1) / 2 < α < p - 1` the sharp saddle-point asymptotic for the complementary tail
   `p^a - partialSum a p (b a)` (both moving-saddle and fixed-saddle forms).
-/

open scoped Topology
open Filter Finset Real
namespace OMA.S_mo_492531_c3

/-- Partial sum `∑_{i=0}^b a_i` of the coefficients of `(1 + x + ... + x^(p - 1))^a`. -/
noncomputable def partialSum (a p b : ℕ) : ℝ :=
  ∑ i ∈ range (b + 1), ((∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j) ^ a).coeff i

/-- The base polynomial `P_p(x) = ∑_{j=0}^{p-1} x^j`. -/
def basePoly (p : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range p, x ^ j

/-- The tilted mean `m_p(x) = (∑_{j=0}^{p-1} j x^j) / P_p(x)`. -/
noncomputable def tiltedMean (p : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ range p, (j : ℝ) * x ^ j) / basePoly p x

/-- The tilted variance `v_p(x) = (∑_{j=0}^{p-1} (j - m_p(x))^2 x^j) / P_p(x)`. -/
noncomputable def tiltedVar (p : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ range p, ((j : ℝ) - tiltedMean p x) ^ 2 * x ^ j) / basePoly p x

theorem main :
    (∀ p : ℕ, 1 ≤ p →
      (∀ a : ℕ, partialSum a p 0 = 1) ∧
      (∀ a b : ℕ, a * (p - 1) ≤ b → partialSum a p b = (p : ℝ) ^ a)) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ α : ℝ, 0 < α → α < (p : ℝ) - 1 →
        ∃! x : ℝ, 0 < x ∧ tiltedMean p x = α) ∧
      (∀ α : ℝ, 0 < α → α < ((p : ℝ) - 1) / 2 →
        (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
          ∀ x : ℕ → ℝ, (∀ᶠ a in atTop, 0 < x a ∧ tiltedMean p (x a) = (b a : ℝ) / (a : ℝ)) →
            Tendsto (fun a : ℕ =>
              partialSum a p (b a) /
                (basePoly p (x a) ^ a /
                  (x a ^ b a * (1 - x a) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
              atTop (𝓝 1)) ∧
        (∀ x : ℝ, 0 < x → tiltedMean p x = α →
          ∀ b : ℕ → ℕ,
            Tendsto (fun a : ℕ => ((b a : ℝ) - α * (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) →
            Tendsto (fun a : ℕ =>
              partialSum a p (b a) /
                (basePoly p x ^ a /
                  (x ^ b a * (1 - x) * Real.sqrt (2 * Real.pi * tiltedVar p x * (a : ℝ)))))
              atTop (𝓝 1))) ∧
      (∀ u : ℝ, ∀ b : ℕ → ℕ,
        Tendsto (fun a : ℕ =>
          ((b a : ℝ) - ((p : ℝ) - 1) / 2 * (a : ℝ)) /
            (Real.sqrt (tiltedVar p 1) * Real.sqrt (a : ℝ))) atTop (𝓝 u) →
        Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop
          (𝓝 (1 / 2 + ∫ y in (0 : ℝ)..u, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)))) ∧
      (∀ α : ℝ, ((p : ℝ) - 1) / 2 < α →
        (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
          Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop (𝓝 1)) ∧
        (α < (p : ℝ) - 1 →
          (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
            ∀ x : ℕ → ℝ, (∀ᶠ a in atTop, 0 < x a ∧ tiltedMean p (x a) = (b a : ℝ) / (a : ℝ)) →
              Tendsto (fun a : ℕ =>
                ((p : ℝ) ^ a - partialSum a p (b a)) /
                  (basePoly p (x a) ^ a /
                    (x a ^ b a * (x a - 1) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
                atTop (𝓝 1)) ∧
          (∀ x : ℝ, 0 < x → tiltedMean p x = α →
            ∀ b : ℕ → ℕ,
              Tendsto (fun a : ℕ => ((b a : ℝ) - α * (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) →
              Tendsto (fun a : ℕ =>
                ((p : ℝ) ^ a - partialSum a p (b a)) /
                  (basePoly p x ^ a /
                    (x ^ b a * (x - 1) * Real.sqrt (2 * Real.pi * tiltedVar p x * (a : ℝ)))))
                atTop (𝓝 1))))) := by
  sorry

end OMA.S_mo_492531_c3
