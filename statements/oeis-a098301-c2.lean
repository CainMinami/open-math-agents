-- corrects: oeis-a098301
import Mathlib

/-!
# A098301: Dement's identity between four Pell-type sequences, at the index where it fits

Source: https://oeis.org/A098301 (offset 0, data 0, 1, 16, 225, 3136, ...), formula section:
  Conjecture: 4*A007655(n+1) + A046184(n) = A055793(n+2) + a(n+1). - Creighton Dement, Nov 01 2004

Correction. With the current offsets of the four entries the last index is off by one. At n = 1
the left side is 4*1 + 1 = 5, while A055793(3) + a(2) = 4 + 16 = 20. With a(n) in place of a(n+1)
the identity fits all listed terms: 5 = 4 + 1, 65 = 49 + 16, 901 = 676 + 225, ... This is the
printed line when A098301 is counted from 1 (a(n+1) is then the (n+1)-th listed term). It is stated
here with a(n), for every n ≥ 1. All definitions are those of the previous edition.

Reading of the source (all offsets are the current OEIS offsets):
* A098301 (offset 0): the member r = 16 of the Chebyshev family S_r(n) of A092184, that is
  a(n) = (T(n,7) - 1)/6 with T the Chebyshev polynomial of the first kind, as the entry says.
* A007654 (offset 1, data 0, 3, 48, 675, ...): numbers k such that the standard deviation
  sqrt(k*(k+1)/12) of 1, ..., k is an integer; A007654(n) is the n-th such k.
* A007655 (offset 1, data 0, 1, 14, 195, ...): the standard deviations of A007654.
* A046184 (offset 1, data 1, 9, 121, ...): indices m ≥ 1 of octagonal numbers m*(3m-2) that are
  squares; A046184(n) is the n-th such index.
* A055793 (offset 1, data 0, 1, 4, 49, ...): numbers k such that k and floor(k/3) are both squares;
  A055793(n) is the n-th such k.
-/

namespace OMA.S_oeis_a098301_c2

/-- A098301 (offset 0): `a(n) = (T(n,7) - 1)/6`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 - 1) / 6

/-- `k` is a term of A007654: `sqrt(k*(k+1)/12)` is an integer. -/
def IsA007654 (k : ℕ) : Prop := 12 ∣ k * (k + 1) ∧ IsSquare (k * (k + 1) / 12)

/-- A007654, 1-indexed. -/
noncomputable def A007654 (n : ℕ) : ℕ := Nat.nth IsA007654 (n - 1)

/-- A007655: the standard deviation of `1, ..., A007654(n)`. -/
noncomputable def A007655 (n : ℕ) : ℕ := Nat.sqrt (A007654 n * (A007654 n + 1) / 12)

/-- `m` is a term of A046184: `m ≥ 1` and the octagonal number `m*(3m-2)` is a square. -/
def IsA046184 (m : ℕ) : Prop := 1 ≤ m ∧ IsSquare (m * (3 * m - 2))

/-- A046184, 1-indexed. -/
noncomputable def A046184 (n : ℕ) : ℕ := Nat.nth IsA046184 (n - 1)

/-- `k` is a term of A055793: `k` and `floor(k/3)` are both squares. -/
def IsA055793 (k : ℕ) : Prop := IsSquare k ∧ IsSquare (k / 3)

/-- A055793, 1-indexed. -/
noncomputable def A055793 (n : ℕ) : ℕ := Nat.nth IsA055793 (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      4 * (A007655 (n + 1) : ℤ) + A046184 n = A055793 (n + 2) + a n := by
  sorry

end OMA.S_oeis_a098301_c2
