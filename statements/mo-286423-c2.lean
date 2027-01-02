-- corrects: mo-286423
import Mathlib

/-!
# Cubic analogue of a quadratic norm result
Source: https://mathoverflow.net/questions/286423, asked by Stanley Yao Xiao.

For a quadratic field with discriminant `D`, a positive integer `m` is the norm of an ideal of the
ring of integers if and only if `∑_{n ∣ m} (D/n) ≥ 1` (1). The question asks for the cubic
analogue. Let `K` be a cubic field and let `F` be an integral binary cubic form whose
`GL₂(ℤ)`-class corresponds to `𝓞 K` under the Delone–Faddeev correspondence. Is there a criterion
depending only on `F`, analogous to (1), that decides whether a given integer `m` is the norm of an
ideal of `𝓞 K`?

The earlier statement mo-286423 used as its criterion the existence of an index-`m` subgroup of
`(ℤ/m)³` stable under the multiplication table of `F`; that is a restatement of "there is an ideal
of norm `m`", not a criterion.

How `main` answers the question.
* The form is `F(x, y) = a x³ + b x² y + c x y² + d y³` (`binaryCubic a b c d`).
* "`F` represents `𝓞 K`" is expressed by `IsDeloneFaddeevBasis a b c d B`: `𝓞 K` has a `ℤ`-basis
  `1, ω, θ` with `ωθ = -ad`, `ω² = -ac + bω - aθ`, `θ² = -bd + dω - cθ`. This is the multiplication
  table of the cubic ring `R(F)` attached to `F` by Delone–Faddeev, written in the basis
  `1, -ω₀, -θ₀`, where `1, ω₀, θ₀` is the normal basis of Gan–Gross–Savin and
  Bhargava–Shankar–Tsimerman (§2, (10)–(11)), whose table reads `ω₀θ₀ = -ad`,
  `ω₀² = -ac - bω₀ + aθ₀`, `θ₀² = -bd - dω₀ + cθ₀`. So the hypothesis says exactly that
  `R(F) ≅ 𝓞 K`. Every form `F` in the `GL₂(ℤ)`-class of `𝓞 K` has such a basis, so `main` applies
  to any representative, as the question allows. (The earlier statement used the same table.)
* The norm of an ideal `I` is Mathlib's absolute norm `Ideal.absNorm I = #(𝓞 K ⧸ I)`.
* The criterion: `m` is the norm of an ideal of `𝓞 K` if and only if `3 ∣ v_p(m)` for every prime
  `p` at which `F` is anisotropic, i.e. `F(x, y) ≡ 0 (mod p)` has only the solution `x ≡ y ≡ 0`
  (`AnisotropicMod a b c d p`). It uses only `a, b, c, d` and `m`.
* How this matches (1). Since `∑_{n ∣ m} (D/n) = ∏_{p^e ∥ m} ∑_{k ≤ e} (D/p)^k` and a factor
  vanishes exactly when `(D/p) = -1` and `e` is odd, (1) says: `v_p(m)` is even at every prime `p`
  with `(D/p) = -1`, i.e. at every prime where the norm form of the quadratic ring is anisotropic
  modulo `p`. In `main` the primes where `F` is anisotropic modulo `p` are the inert primes of `K`
  and the exponent `2` becomes `3`. The question asks for a criterion deciding whether `m` is a
  norm, and `main` gives one; it makes no claim about the number of ideals of norm `m` (in the
  quadratic case the left side of (1) also has a counting meaning).
* `m` ranges over the natural numbers, since ideal norms are nonnegative. `m = 0` is included and
  harmless: the zero ideal has absolute norm `0`, and `v_p(0) = 0` in Mathlib, so both sides hold.
* `Module.finrank ℚ K = 3` says that `K` is a cubic field (it also follows from the basis).

Prior work: no answer or comment on MathOverflow. The ingredients are classical: for the maximal
cubic ring `R(F)` the splitting of `p` follows the factorisation of `F` modulo `p` (Delone–Faddeev;
Davenport–Heilbronn; Bhargava–Shankar–Tsimerman, Invent. Math. 193 (2013)), and the description of
norms through inert primes is used as a known fact in work on norm-Euclidean cubic fields
(Heilbronn; McGown–Tucker, Ann. Inst. Fourier 73 (2023), §6). The quadratic criterion (1) is from
A. Granville's notes. No source stating the criterion in terms of `F` was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_286423_c2

open NumberField

/-- The binary cubic form `F(x, y) = a x³ + b x² y + c x y² + d y³` with integer coefficients
`a, b, c, d`, evaluated at `x, y` in a commutative ring `R`. -/
def binaryCubic {R : Type*} [CommRing R] (a b c d : ℤ) (x y : R) : R :=
  a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

/-- The form `F = (a, b, c, d)` is anisotropic modulo `p`: the congruence `F(x, y) ≡ 0 (mod p)`
has only the trivial solution `x ≡ y ≡ 0`. -/
def AnisotropicMod (a b c d : ℤ) (p : ℕ) : Prop :=
  ∀ x y : ZMod p, binaryCubic a b c d x y = 0 → x = 0 ∧ y = 0

/-- The `ℤ`-basis `B = (1, ω, θ)` of the commutative ring `R` is a Delone–Faddeev basis for the
form `F = (a, b, c, d)`: `B 0 = 1`, `ωθ = -ad`, `ω² = -ac + bω - aθ` and `θ² = -bd + dω - cθ`.
Then `R` is isomorphic to the cubic ring attached to `F` by the Delone–Faddeev correspondence. -/
def IsDeloneFaddeevBasis {R : Type*} [CommRing R] (a b c d : ℤ)
    (B : Module.Basis (Fin 3) ℤ R) : Prop :=
  B 0 = 1 ∧ B 1 * B 2 = ((-(a * d) : ℤ) : R) ∧
    B 1 * B 1 = ((-(a * c) : ℤ) : R) + b • B 1 - a • B 2 ∧
    B 2 * B 2 = ((-(b * d) : ℤ) : R) + d • B 1 - c • B 2

/-- Let `K` be a cubic field and `F = (a, b, c, d)` a binary cubic form representing `𝓞 K`, i.e.
`𝓞 K` has a Delone–Faddeev basis for `F`. Then a natural number `m` is the norm of an ideal of
`𝓞 K` if and only if `3` divides the exponent of `p` in `m` for every prime `p` such that
`F(x, y) ≡ 0 (mod p)` has only the trivial solution. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (a b c d : ℤ) (B : Module.Basis (Fin 3) ℤ (𝓞 K)), IsDeloneFaddeevBasis a b c d B →
    ∀ m : ℕ, (∃ I : Ideal (𝓞 K), Ideal.absNorm I = m) ↔
      ∀ p : ℕ, p.Prime → AnisotropicMod a b c d p → 3 ∣ m.factorization p := by
  sorry

end OMA.S_mo_286423_c2
