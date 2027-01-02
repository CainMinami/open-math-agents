-- corrects: oeis-a152661
import Mathlib

/-!
# A152661 and A077613, counted on the permutations

Source: https://oeis.org/A152661 and https://oeis.org/A077613
Credit: completing edition by @pankajarm (former edition by @KoaOkano).

**The entries.** A152661 (offset 2): Number of permutations of [n] for which the first two entries
have the same parity (n>=2). Data 0, 2, 8, 48, 288, 2160, 17280, ... A077613 (offset 1): Number of
adjacent pairs of form (even,odd) among all permutations of {1,2,...,n}. Also, number of adjacent
pairs of form (odd,even). Data 0, 1, 4, 24, 144, 1080, ... The site asks to prove or disprove
R. J. Mathar's recurrence (3-n) a(n) + 2(n-2) a(n-1) + (n-1)(n-2)(n-3) a(n-2) = 0 for n >= 4, and
a(n) = 2 b(n-1) for n >= 2, where b(m) is the total number of adjacent (odd, even) pairs among all
permutations of {1,...,m}.

**The former edition** (statement by @KoaOkano; proof on main by @Cameron-Lyons, site receipt 152729) defines both sequences by the closed forms
`sameParity n = (e(e-1) + o(o-1)) (n-2)!` and `evenOddPairs n = e o (n-1)!`, with e = floor(n/2)
even and o = ceil(n/2) odd labels, and proves the two identities for those formulas. It does not
define the permutations or the adjacent pairs that the two entries count.

**What is stated here.** A permutation of {1,...,n} is `σ : Equiv.Perm (Fin n)`; position `i`
(counted from 0) holds the label `lab σ i = σ i + 1` (and `lab σ i = 0` when `i ≥ n`, a value that
is never used). `A n` is the number of permutations whose first two labels have the same parity,
with the convention `A n = 0` for `n < 2` (the entry starts at n = 2). `B m` is the total, over all
permutations of {1,...,m}, of the number of positions `i` with `i + 1 < m` such that the label at
`i` is odd and the label at `i + 1` is even. `main` says that `A` and `B` are the former edition's
formulas, and then states the two identities of the site question for `A` and `B` themselves: the
recurrence for n = t + 4 (so n ≥ 4) and `A (t + 2) = 2 B (t + 1)` (so n ≥ 2).
-/

namespace OMA.S_oeis_a152661_c2

/-- The former edition's closed form for A152661. -/
def sameParity (n : ℕ) : ℤ :=
  let e : ℤ := (n / 2 : ℕ)
  let o : ℤ := ((n + 1) / 2 : ℕ)
  (e * (e - 1) + o * (o - 1)) * (n - 2).factorial

/-- The former edition's closed form for A077613. -/
def evenOddPairs (n : ℕ) : ℤ :=
  ((n / 2 : ℕ) : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) * (n - 1).factorial

/-- The label at position `i` of the permutation `σ` of {1,...,n} (0 outside the word). -/
def lab {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i, h⟩ : ℕ) + 1 else 0

/-- A152661(n): the permutations of {1,...,n} whose first two entries have the same parity
(0 for n < 2). -/
def A (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => 2 ≤ n ∧ lab σ 0 % 2 = lab σ 1 % 2).card

/-- A077613(m): the adjacent pairs (odd, even), summed over all permutations of {1,...,m}. -/
def B (m : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin m),
    ((Finset.range m).filter fun i => i + 1 < m ∧ lab σ i % 2 = 1 ∧ lab σ (i + 1) % 2 = 0).card

/-- The counts are the former edition's formulas, and they satisfy Mathar's recurrence and the
identity with A077613. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → (A n : ℤ) = sameParity n) ∧
    (∀ m : ℕ, (B m : ℤ) = evenOddPairs m) ∧
    (∀ t : ℕ, (-((t : ℤ) + 1)) * (A (t + 4) : ℤ) + 2 * ((t : ℤ) + 2) * (A (t + 3) : ℤ) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * (A (t + 2) : ℤ) = 0) ∧
    (∀ t : ℕ, A (t + 2) = 2 * B (t + 1)) := by
  sorry

end OMA.S_oeis_a152661_c2
