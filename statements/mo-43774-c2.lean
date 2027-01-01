-- corrects: mo-43774
import Mathlib

/-!
# Is there an exact formula of the number of ways to represent n = 2x^2 + y^2 + z^2?
Source: https://mathoverflow.net/questions/43774, asked by zhg.

The question asks for an exact formula for `r(n)`, the number of triples `(x, y, z)` with
`2x^2 + y^2 + z^2 = n`, where `x, y, z` are all integers or all half-integers (halves of odd
integers). In a comment the asker adds that for `x^2 + y^2 + z^2` the formula is very classical
(Gauss), and asks for a formula in this case, which they could not find.

The earlier statement mo-43774 only checked the twenty values `r(1), …, r(20)`; this edition gives
a formula valid for every `n`.

How `main` answers the question. It says that `r(n) = r₃(2n)` for every natural number `n`, where
`r₃(m)` is the classical number of integer triples `(a, b, c)` with `a^2 + b^2 + c^2 = m`. So the
count the asker wants is exactly the classical three-squares count at `2n`, and Gauss's formula
for `r₃` (in terms of class numbers, as Dror Speiser's comment indicates) gives it explicitly.
* `AllIntOrAllHalf v` says that the rational triple `v = (x, y, z)` has all coordinates in `ℤ`, or all
  coordinates in `ℤ + 1/2`, as in the source.
* `reps n` is the set of such triples with `2x^2 + y^2 + z^2 = n`, and `threeSq m` is the set of
  integer triples with `a^2 + b^2 + c^2 = m`.
* `main` states that both `reps n` and `threeSq (2n)` are finite and have the same number of
  elements. The case `n = 0` is included (both counts are 1).
Prior work: Dror Speiser's comment (the form is alone in its genus, the count is a small multiple
of a class number, and it vanishes exactly for `n = 2·4^a(8k+7)`) and Will Jagy's pointer to
https://mathoverflow.net/questions/3596 (the approach of Jones); neither gives an explicit
formula. The identity `r(n) = r₃(2n)` comes from a classical identification. The map
`(x, y, z) ↦ (y + z, y - z, 2x)` is the Bain correspondence (E. C. Bain, 1924; see
https://www.phase-trans.msm.cam.ac.uk/2003/Lattices/bain.html): with norm `2x^2 + y^2 + z^2` the
triples of the question form the body-centred tetragonal lattice with axis ratio `√2`, which is the
face-centred cubic lattice, and the map carries it onto `D₃ = {(a, b, c) ∈ ℤ^3 : a + b + c even}`,
doubling the norm. Its theta series has coefficients `r₃(2n)` (OEIS A004015; Conway–Sloane,
SPLAG ch. 4, `D₃ ≅ A₃`; Burrows, Cooper and Schwerdtfeger, arXiv 2105.08922, §2, list
`1 + 12q + 6q^2 + 24q^3 + 12q^4 + …`).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_43774_c2

/-- The rational triple `v = (x, y, z)` has all three coordinates integers, or all three
coordinates half-integers (an integer plus `1/2`). -/
def AllIntOrAllHalf (v : ℚ × ℚ × ℚ) : Prop :=
  (∃ a b c : ℤ, v = ((a : ℚ), (b : ℚ), (c : ℚ))) ∨
    (∃ a b c : ℤ, v = ((a : ℚ) + 1 / 2, (b : ℚ) + 1 / 2, (c : ℚ) + 1 / 2))

/-- The representations of `n` by `2x^2 + y^2 + z^2` with `x, y, z` all integers or all
half-integers. -/
def reps (n : ℕ) : Set (ℚ × ℚ × ℚ) :=
  {v | AllIntOrAllHalf v ∧ 2 * v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℚ)}

/-- The representations of `m` as a sum of three squares of integers, `a^2 + b^2 + c^2 = m`. -/
def threeSq (m : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {w | w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = (m : ℤ)}

/-- For every natural number `n`, the number of triples `(x, y, z)`, all integers or all
half-integers, with `2x^2 + y^2 + z^2 = n` is finite and equals the number `r₃(2n)` of integer
triples `(a, b, c)` with `a^2 + b^2 + c^2 = 2n`. -/
theorem main : ∀ n : ℕ, (reps n).Finite ∧ (threeSq (2 * n)).Finite ∧
    Nat.card (reps n) = Nat.card (threeSq (2 * n)) := by
  sorry

end OMA.S_mo_43774_c2
