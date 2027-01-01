-- corrects: mo-277517-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/277517

In the source question (Revision 6, 2017-07-31 14:12:48 UTC), the formal power series is
the MacMahon plane-partition generating function `g(z) = ∏_{m ≥ 1} (1 - z^m)^{-m}`, and the
postscript conjectures that `∑_{l ∣ n} (μ(l) / l^2) * N_{n / l}` is an integer for every
`n ≥ 1`. Earlier revisions (Revisions 1-5) wrote positive exponents `(1 - z^m)^m`; after a
comment noted that this gave the inverse MacMahon series, the question author acknowledged
the inversion error in a comment (2017-07-31 14:12:06 UTC) and 42 seconds later updated
the question body (Revision 6) to `∏_{m ≥ 1} (1 - z^m)^{-m}` and restored the factor `1 / l^2`.

Edition `mo-277517-c2` replaced the MacMahon product by its reciprocal `∏_{m ≥ 1} (1 - z^m)^m`,
encoding the integrality conjecture for a different sequence than the one in the source.
This edition restores the negative-exponent MacMahon product `g(z) = ∏_{m ≥ 1} (1 - z^m)^{-m}`
matching the current source text. The partition and formal-series encoding structure
(`unitSeries`, `multiply`, `seriesPower`, `Multiplicities`, `partitions`, `present`, `weight`,
`number`, `mobiusCorrection`) is reused from `mo-277517` and `mo-277517-c2`.
-/

namespace OMA.S_mo_277517_c3

/-- Coefficients of the constant formal power series `1`. -/
def unitSeries (a : ℕ) : ℤ := if a = 0 then 1 else 0

/-- Cauchy product of formal power series represented by their coefficient sequences. -/
def multiply (u v : ℕ → ℤ) (a : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (a + 1), u i * v (a - i)

/-- The `e`-th formal power of a power series `u`. -/
def seriesPower (u : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => unitSeries
  | e + 1 => multiply (seriesPower u e) u

/-- Partial MacMahon product `∏_{m = 1}^k (1 - z^m)^{-m}`.
Each factor `(1 - z^m)^{-1}` has coefficient `1` at multiples of `m` and `0` elsewhere. -/
def macMahonPartial : ℕ → ℕ → ℤ
  | 0 => unitSeries
  | k + 1 => multiply (macMahonPartial k)
      (seriesPower (fun a => if a % (k + 1) = 0 then 1 else 0) (k + 1))

/-- Coefficient `[z^d]` of the infinite MacMahon product `g(z) = ∏_{m ≥ 1} (1 - z^m)^{-m}`.
Factors `(1 - z^m)^{-m}` with `m > d` equal `1 + O(z^m)` and do not affect `[z^d]`. -/
def macMahon (d : ℕ) : ℤ := macMahonPartial d d

/-- Multiplicity vector `(a_1, ..., a_n)` representing a partition of `n`, where
`(a j).val` is the multiplicity of part size `j.val + 1`. -/
abbrev Multiplicities (n : ℕ) := Fin n → Fin (n + 1)

/-- All partitions `λ = (j^{a_j}) ⊢ n`, represented by multiplicity vectors with
`∑_j j * a_j = n`. -/
def partitions (n : ℕ) : Finset (Multiplicities n) :=
  Finset.univ.filter (fun a => (∑ j : Fin n, (j.val + 1) * (a j).val) = n)

/-- The set `N(λ) = {j : a_j ≠ 0}` of distinct part sizes occurring in `λ`. -/
def present {n : ℕ} (a : Multiplicities n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (a j).val ≠ 0)

/-- The exponent `S_j(λ) = ∑_{i ∈ N(λ)} a_i * min(i, j)`. -/
def weight {n : ℕ} (a : Multiplicities n) (j : Fin n) : ℕ :=
  ∑ i ∈ present a, (a i).val * min (i.val + 1) (j.val + 1)

/-- The rational number `N_n` defined by the partition sum in the question. -/
def number (n : ℕ) : ℚ :=
  (∑ a ∈ partitions n,
    ((present a).card : ℚ) / ((∑ j : Fin n, (a j).val : ℕ) : ℚ) *
      ∏ j ∈ present a, (seriesPower macMahon (weight a j) (a j).val : ℚ)) / (n : ℚ)

/-- The Möbius-inverted quantity `∑_{l ∣ n} (μ(l) / l^2) * N_{n / l}`. -/
def mobiusCorrection (n : ℕ) : ℚ :=
  ∑ l ∈ n.divisors, (ArithmeticFunction.moebius l : ℚ) / (l : ℚ) ^ 2 * number (n / l)

/-- The postscript integrality conjecture: for every integer `n ≥ 1`,
`∑_{l ∣ n} (μ(l) / l^2) * N_{n / l}` is an integer. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ m : ℤ, mobiusCorrection n = (m : ℚ) := by
  sorry

end OMA.S_mo_277517_c3
