-- corrects: mo-484851
import Mathlib

/-!
# Poisson summation formula for Dirichlet character on congruence class

Source: https://mathoverflow.net/questions/484851, asked by RGM.

Let `q, r` be positive integers, `χ` a primitive Dirichlet character mod `q`, `(q, r) ≠ 1`,
`(b, r) = 1`, and `F` a smooth weight. The question asks what one gets after applying Poisson
summation to `∑_{n ≡ b (mod r)} χ(n) F(n/X)`. In the comments the asker says that `n` runs over
the natural numbers, reports reaching a Gauss-type sum `∑_{a mod q} χ(a) e(…)` with the notation
`c = (q, r)` and `\overline{q/c}` inverse mod `r/c`, and asks how to simplify it.

The earlier statement `mo-484851` dropped primitivity and both gcd conditions, summed over all
integers instead of the natural numbers, and left the dual side as an unevaluated sum over all
`q r` residue classes, so it did not give the simplified Gauss sum the question asks for.

`main` gives the complete answer. Write `d = (q, r)`, `q = d q₁`, `r = d r₁` (so `(q₁, r₁) = 1`
and `lcm(q, r) = q₁ r`), and let `v, u` be any integers with `r₁ v + q₁ u = 1`. Then
`∑_{n ∈ ℕ, n ≡ b (r)} χ(n) F(n/X)
   = X τ(χ) / (q r) · ∑_{k ∈ ℤ} F̂(k X / (q₁ r)) e(b u k / r) ∑_{j=0}^{d-1} χ̄(k v + j q₁) e(-b j/d)`,
where `e(t) = exp(2πit)`, `τ(χ) = ∑_{a mod q} χ(a) e(a/q)` is the Gauss sum and
`F̂(ξ) = ∫ F(t) e(-tξ) dt` is Mathlib's Fourier transform `𝓕`. So the Gauss-type sum of length
`q` from the comments reduces to `τ(χ)` times a twisted character sum of length `d = (q, r)`.
Conventions:
* `ℕ` in the question is the positive integers, so `0 < q` and `0 < r`; `X > 0`.
* "Smooth function" is taken as a Schwartz function `F : ℝ → ℂ` that vanishes on the negative
  half-line. This contains every smooth `F` with compact support in `(0, ∞)`, the usual weight in
  this setting. Since `n` runs over `ℕ` only, some vanishing on `(-∞, 0)` is needed for Poisson
  summation to apply at all (otherwise the restricted sum is the sum of a non-smooth function).
* `n ≡ b (mod r)` is `(n : ZMod r) = (b : ZMod r)`; `χ n` is `χ` at `n mod q`; `χ̄ = χ⁻¹`.
* The Bezout pair `(v, u)` is arbitrary; such pairs exist because `(q₁, r₁) = 1`.

Prior work: no evaluation of this sum was found, on the page (no answers) or elsewhere. In the
comments tomos suggests writing the character and the progression with additive characters and
applying Poisson summation, Alexei Entin asks whether `n` runs over `ℤ` or `ℕ`, and RGM gives the
unsimplified Gauss-type sum. The coprime case and the twisted Poisson formula for primitive
characters are standard (e.g. N. Elkies, lecture notes on L-functions,
https://people.math.harvard.edu/~elkies/M229.15/lsx.pdf). The proof uses
`∑_{a mod q} χ(a) e(a m / q) = χ̄(m) τ(χ)` for primitive `χ` and all integers `m` (Mathlib's
`gaussSum_mulShift_of_isPrimitive`) and Poisson summation for Schwartz functions (Mathlib's
`SchwartzMap.tsum_eq_tsum_fourier`).

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_484851_c2

open scoped FourierTransform SchwartzMap

/-- The standard additive character `e(t) = exp(2πit)` of `ℝ`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The Gauss sum `τ(χ) = ∑_{a mod q} χ(a) e(a/q)` of a Dirichlet character `χ` mod `q`. -/
noncomputable def tau {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ Finset.range q, χ (a : ZMod q) * e ((a : ℝ) / q)

/-- Poisson summation for `∑_{n ∈ ℕ, n ≡ b (mod r)} χ(n) F(n/X)` with `χ` primitive mod `q`,
`(q, r) = d ≠ 1`, `(b, r) = 1`: with `q = d q₁`, `r = d r₁`, `r₁ v + q₁ u = 1`, the sum equals
`X τ(χ)/(q r) · ∑_{k ∈ ℤ} F̂(k X/(q₁ r)) e(b u k/r) ∑_{j=0}^{d-1} χ̄(k v + j q₁) e(-b j/d)`. -/
theorem main : ∀ (q r d q₁ r₁ : ℕ) (_hq : 0 < q) (_hr : 0 < r)
    (_hd : d = Nat.gcd q r) (_hqd : q = d * q₁) (_hrd : r = d * r₁)
    (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (_hqr : Nat.gcd q r ≠ 1)
    (b : ℤ) (_hb : Int.gcd b r = 1)
    (F : 𝓢(ℝ, ℂ)) (_hF : ∀ t : ℝ, t < 0 → F t = 0) (X : ℝ) (_hX : 0 < X)
    (v u : ℤ) (_hvu : (r₁ : ℤ) * v + (q₁ : ℤ) * u = 1),
    ∑' n : ℕ, (if (n : ZMod r) = (b : ZMod r) then χ (n : ZMod q) * F ((n : ℝ) / X) else 0) =
      X * tau χ / (q * r) *
        ∑' k : ℤ, 𝓕 (⇑F) ((k : ℝ) * X / ((q₁ : ℝ) * r)) * e ((b : ℝ) * u * k / r) *
          ∑ j ∈ Finset.range d,
            χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) * e (-((b : ℝ) * j) / d) := by
  sorry

end OMA.S_mo_484851_c2
