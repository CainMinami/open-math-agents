-- corrects: mo-255310
import Mathlib

/-!
# Completions of K(x): the p-adic digits of a rational function
Source: https://mathoverflow.net/questions/255310, asked by Chilote.

Let `K` be a field and `p ∈ K[x]` irreducible. The source asks for books or articles on the
completion of `K(x)` for the `p`-adic absolute value `|·|_p`, and for a description of the
coefficients of the `p`-adic expansion of a rational function in that completion. For `p = x` these
are the coefficients of the expansion in `K((x))`, and they form an eventually linearly recurrent
sequence: `r (n + k) = c₁ r n + c₂ r (n + 1) + ⋯ + c_k r (n + k - 1)` with constants `cᵢ ∈ K`. The
source asks what happens for `p ≠ x`.

The earlier statement mo-255310 stated only the identity `(1 - X - X²) F = X` for the Fibonacci
power series, one example of the case `p = x`, and said nothing about `p ≠ x`.

How `main` matches the source.
* The completion of `(K(x), |·|_p)` is Mathlib's `adicCompletion` of `RatFunc K` at the height-one
  prime `(p)` of `K[x]` (`Completion p hp`). Its valuation is the `p`-adic valuation, so its
  topology is the one of `|·|_p`.
* The `p`-adic expansion of `f ∈ K(x)` is `f = ∑_{n ≥ 0} aₙ p^(n - m)` in the completion
  (`IsExpansion`, an unconditionally convergent sum), with a shift `m ∈ ℕ` that allows a pole at `p`
  and digits `aₙ ∈ K[x]` of degree less than `deg p` (`IsDigitSeq`). This is the usual `p`-adic
  expansion of polynomials (MacLane's `φ`-adic expansion): the digits are the canonical
  representatives of the residue field `K[x]/(p)`, as `0, 1, …, p - 1` are the digits of `p`-adic
  numbers. For `p = x` the digits are the constants of the Laurent series in `K((x))`, so this is the
  expansion of the source's example.
* Parts one and two of `main`: every `f ∈ K(x)` has such an expansion, and for fixed `f` and `m`
  the digits are unique. So "the coefficients of the `p`-adic expansion" are well defined.
* Part three: a digit sequence is the expansion of some rational function if and only if it is
  linearly recurrent in the source's sense with constants in `K` (`IsLinRec`; the digits lie in the
  `K`-vector space `K[x]`), if and only if it is eventually linearly recurrent
  (`IsEventuallyLinRec`), if and only if for every `j` the sequence in `K` of the coefficients of
  `x^j` in the digits is linearly recurrent exactly as the source defines it. So the answer for
  `p ≠ x` is the same as for `p = x`, and the description is complete (both directions).
* Every irreducible `p` is allowed; this covers all `p ≠ x`. The request for books or articles is
  not a mathematical statement and is not formalised.

On the convention. K. Conrad's comment on the question notes that the completion is also a Laurent
series field `L((π))`, `π = p`, over a subfield `L ≅ K[x]/(p)`, for example `ℚ(i)((π))` for
`p = x² + 1`. Coefficients in such a subfield `L` depend on `L` (a subfield `L ⊇ K` of this kind is
unique when `K[x]/(p)` is separable over `K`, and need not exist otherwise), and for `deg p ≥ 2` they
are not linearly recurrent in general: for `p = x² + 1` over `ℚ`, `x = i (1 - π)^(1/2)` has the
coefficients of `(1 - π)^(1/2)` up to the factor `i`. The statement uses the digit expansion above,
which needs no choice and is the one that the source's example `p = x` extends.

Prior work: for `p = x` this is the classical fact that a power series is rational if and only if
its coefficients are eventually linearly recurrent (Stanley, Enumerative Combinatorics I,
Theorem 4.1.1). The analogue for `p`-adic numbers is that a `p`-adic number is rational if and only
if its digits are eventually periodic
(https://proofwiki.org/wiki/Canonical_P-adic_Expansion_of_Rational_is_Eventually_Periodic).
K. Conrad's comment on the question is described above. No public statement of this
characterisation for general `p` was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_255310_c2

open Polynomial IsDedekindDomain

/-- The place of `K(x)` at the irreducible polynomial `p`: the height-one prime ideal `(p)` of the
Dedekind domain `K[x]`. Its valuation on `K(x) = RatFunc K` is the `p`-adic valuation. -/
noncomputable def place {K : Type*} [Field K] (p : K[X]) (hp : Irreducible p) :
    HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {p}
  isPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  ne_bot := by simpa using hp.ne_zero

/-- The completion of `(K(x), |·|_p)`: Mathlib's `adicCompletion` of `RatFunc K` at `place p hp`. -/
abbrev Completion {K : Type*} [Field K] (p : K[X]) (hp : Irreducible p) : Type _ :=
  (place p hp).adicCompletion (RatFunc K)

/-- `a` is a sequence of `p`-adic digits: every `a n` is a polynomial of degree less than `deg p`
(the zero polynomial included). -/
def IsDigitSeq {K : Type*} [Field K] (p : K[X]) (a : ℕ → K[X]) : Prop :=
  ∀ n, (a n).degree < p.degree

/-- `IsExpansion p hp f m a`: in the completion of `(K(x), |·|_p)`,
`f = ∑_{n ≥ 0} a n * p ^ (n - m)`, an unconditionally convergent sum with exponents in `ℤ`. The
shift `m` allows a pole of order at most `m` at `p`. -/
def IsExpansion {K : Type*} [Field K] (p : K[X]) (hp : Irreducible p) (f : RatFunc K) (m : ℕ)
    (a : ℕ → K[X]) : Prop :=
  HasSum (fun n : ℕ => algebraMap K[X] (Completion p hp) (a n) *
      algebraMap K[X] (Completion p hp) p ^ ((n : ℤ) - m))
    (algebraMap (RatFunc K) (Completion p hp) f)

/-- The source's definition: `r` is linearly recurrent if there are `k ≥ 1` and constants
`c₁, …, c_k ∈ K` with `r (n + k) = c₁ r n + c₂ r (n + 1) + ⋯ + c_k r (n + k - 1)` for all `n`
(here `c i` is `c_{i+1}`). It is stated for sequences in any `K`-vector space `V`, so that it
applies to sequences in `K`, as in the source, and to sequences of digits in `K[x]`, always with
constants in `K`. -/
def IsLinRec (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (r : ℕ → V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → K, ∀ n, r (n + k) = ∑ i, c i • r (n + i)

/-- Eventually linearly recurrent: the recurrence of `IsLinRec` holds for all `n ≥ N₀`. -/
def IsEventuallyLinRec (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (r : ℕ → V) : Prop :=
  ∃ N₀ k : ℕ, 0 < k ∧ ∃ c : Fin k → K, ∀ n, N₀ ≤ n → r (n + k) = ∑ i, c i • r (n + i)

/-- For every field `K` and every irreducible `p ∈ K[x]`:
(1) every `f ∈ K(x)` has a `p`-adic expansion `f = ∑ aₙ p^(n - m)` with digits of degree less than
`deg p`; (2) for fixed `f` and `m` the digits are unique; (3) a digit sequence is the expansion of
some rational function if and only if it is linearly recurrent with constants in `K`, if and only if
it is eventually linearly recurrent, if and only if for every `j` the sequence in `K` of the
coefficients of `x^j` in its digits is linearly recurrent. -/
theorem main : ∀ {K : Type*} [Field K] (p : K[X]) (hp : Irreducible p),
    (∀ f : RatFunc K, ∃ m : ℕ, ∃ a : ℕ → K[X], IsDigitSeq p a ∧ IsExpansion p hp f m a) ∧
    (∀ (f : RatFunc K) (m : ℕ) (a b : ℕ → K[X]), IsDigitSeq p a → IsDigitSeq p b →
      IsExpansion p hp f m a → IsExpansion p hp f m b → a = b) ∧
    (∀ a : ℕ → K[X], IsDigitSeq p a →
      ((∃ (f : RatFunc K) (m : ℕ), IsExpansion p hp f m a) ↔ IsLinRec K a) ∧
      (IsLinRec K a ↔ IsEventuallyLinRec K a) ∧
      (IsLinRec K a ↔ ∀ j : ℕ, IsLinRec K (fun n => (a n).coeff j))) := by
  sorry

end OMA.S_mo_255310_c2
