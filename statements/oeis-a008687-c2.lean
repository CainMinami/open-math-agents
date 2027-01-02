-- corrects: oeis-a008687
import Mathlib

/-!
# A008687: the number of 1's in the two's complement representation of -n, counted on the words

Source: https://oeis.org/A008687
Credit: completing edition by @pankajarm (former edition oeis-a008687, statement and proof merged on
upstream main).

**The entry.** A008687 (R. H. Hardin), offset 0: Number of 1's in 2's complement representation
of -n. Data 0, 1, 1, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 3, 2, 2, 1, 5, ... Lines of the entry used here:
  a(n) = A000120(A010078(n)), n>0 (Reinhard Zumkeller, Dec 04 2015), where A010078 is the
  shortest representation of -n in 2's-complement format;
  a(n) = if n<=1 then n else (n mod 2) + a((n mod 2) + floor(n/2)) (Reinhard Zumkeller, Feb 05 2007);
  Conjecture: a(n)+1 is the length of the Hirzebruch (negative) continued fraction for the
  Stern-Brocot tree fraction A007305(n)/A007306(n) (Andrei Zabolotskii, Apr 17 2020).

**What is stated.** Scope: the entry's name (the number of 1's of the two's complement
representation of -n) is proved to be the former edition's `a008687`, and the former edition's
theorem (Zabolotskii's conjecture, proved there) is kept word for word as the last conjunct, so it
holds for the number named in the entry. A two's complement word is a list of bits from the least
significant bit on; `twosValue` is its value, the last bit being the sign bit. The entry's word
length is that of the shortest representation (A010078, quoted above, and the entry's data:
-2 is 10, not 110). `IsShortestRep m w` says that `w` has value `m` and no word of value `m` is
shorter. The first conjunct says that -n has a shortest representation for every n; the second
says that every shortest representation of -n has exactly `a008687 n` ones.

**Empty case.** For n = 0 the shortest word of value 0 is the empty word (the one-bit word 0 is
the usual written form; both have no 1), so the count is 0 = a(0). For n = 1 the shortest word is
the one-bit word 1.

**Earlier edition.** The former edition oeis-a008687 (statement and proof merged on upstream
main; their authors and pull requests were not looked up, because GitHub search is rationed and
the repository API is not enabled in this session) defines `a008687` by Zumkeller's recursion and
proves Zabolotskii's conjecture for it; it does not define the two's complement representation or
count its ones. Its definitions and theorem are kept word for word here, and its proof is reused
with credit. New here is only the Lean proof that the count of ones in the shortest two's
complement word of -n is that recursion.

**Earlier work.** The equality of the count with the recursion is Zumkeller's formula (2007) in
the entry. No Lean proof of it for the two's complement words was found (the site's list of taken
corrected editions built 2027-01-01, the upstream statements and proofs folders, chalu72's branch
list and our lanes' branches).
-/

namespace OMA.S_oeis_a008687_c2


/-- OEIS A008687: number of 1's in 2's complement representation of `-n`,
satisfying `a(0) = 0`, `a(1) = 1`, and `a(n) = (n % 2) + a((n % 2) + n / 2)` for `n ≥ 2`. -/
def a008687 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ((n + 2) % 2) + a008687 (((n + 2) % 2) + (n + 2) / 2)
termination_by n => n

/-- The `m`-th interval `((a, b), (c, d))` in the Stern-Brocot subtree on `(0, 1)` (`m ≥ 1`),
starting from `sbInterval 1 = ((0, 1), (1, 1))`, with left child `2*m` and right child `2*m + 1`. -/
def sbInterval : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (1, 1))
  | 1 => ((0, 1), (1, 1))
  | n + 2 =>
      let ((a, b), (c, d)) := sbInterval ((n + 2) / 2)
      if (n + 2) % 2 = 0 then ((a, b), (a + c, b + d))
      else ((a + c, b + d), (c, d))
termination_by n => n

/-- The Stern-Brocot fraction `A007305(n) / A007306(n)` for `n ≥ 2` (mediant of `sbInterval (n - 1)`). -/
def sbFrac (n : ℕ) : ℕ × ℕ :=
  let ((a, b), (c, d)) := sbInterval (n - 1)
  (a + c, b + d)

/-- Length of the Hirzebruch (negative) continued fraction `[b_0; b_1, ..., b_{L-1}]^-`
for a positive rational `p / q` (`q ≥ 1`): equals `1` if `q ∣ p`, and otherwise
`1 + hirzLen q ((p / q + 1) * q - p)`. -/
def hirzLen (p q : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else if q ∣ p then 1
  else 1 + hirzLen q ((p / q + 1) * q - p)
termination_by q
decreasing_by
  have hlt : p % q < q := Nat.mod_lt p (Nat.pos_of_ne_zero hq)
  have _hne : p % q ≠ 0 := fun h => ‹¬q ∣ p› (Nat.dvd_of_mod_eq_zero h)
  have hdiv : q * (p / q) + p % q = p := Nat.div_add_mod p q
  have hmul : (p / q + 1) * q = q * (p / q) + q := by ring
  omega

/-- The value of a two's complement word, listed from the least significant bit: for
`w = [b₀, b₁, ..., b_(k-1)]` with `k ≥ 1` it is
`b₀ + 2 b₁ + ... + 2^(k-2) b_(k-2) - 2^(k-1) b_(k-1)` (the last bit is the sign bit, of
weight `-2^(k-1)`); the empty word has value `0`. -/
def twosValue : List Bool → ℤ
  | [] => 0
  | [b] => if b then -1 else 0
  | b :: c :: w => (if b then 1 else 0) + 2 * twosValue (c :: w)

/-- `w` is a shortest two's complement representation of the integer `m`: its value is `m`, and no
word of value `m` is shorter. -/
def IsShortestRep (m : ℤ) (w : List Bool) : Prop :=
  twosValue w = m ∧ ∀ v : List Bool, twosValue v = m → w.length ≤ v.length

/-- The number of 1's in the two's complement representation of `-n` is `a008687 n`, and the
former edition's theorem (Zabolotskii's conjecture) for it. -/
theorem main :
    (∀ n : ℕ, ∃ w : List Bool, IsShortestRep (-(n : ℤ)) w) ∧
    (∀ n : ℕ, ∀ w : List Bool, IsShortestRep (-(n : ℤ)) w → w.count true = a008687 n) ∧
    (∀ n : ℕ, 2 ≤ n → hirzLen (sbFrac n).1 (sbFrac n).2 = a008687 n + 1) := by
  sorry

end OMA.S_oeis_a008687_c2
