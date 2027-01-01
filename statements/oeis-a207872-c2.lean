-- corrects: oeis-a207872
import Mathlib

/-!
# Numerator of Z(n,1/2) and the reversed Zeckendorf word (OEIS A207872, conjecture of G. Beck)
Source: https://oeis.org/A207872 (see also https://oeis.org/A207873 and https://oeis.org/A207813),
conjecture by George Beck (Sep 02 2020) in the entry by Clark Kimberling.

Kimberling's Zeckendorf polynomial (A207813): if n = c(k-2)F(k) + ... + c(1)F(3) + c(0)F(2) is
the Zeckendorf representation of n (F(2) = 1, F(3) = 2, ..., digits c(j) in {0,1}, no two
consecutive ones, leading digit c(k-2) = 1), then Z(n,x) = c(k-2)x^(k-2) + ... + c(1)x + c(0).
A207872 and A207873 are the denominator and the numerator of Z(n,1/2) in lowest terms.
Beck's comment reads: "Conjecture: a(n) is also the reverse binarization of the Zeckendorf
representation of n in base Fibonacci. For example, 11 = 1x8 + 0x5 +1x3 +0x2 + 0x1, so
11 =10100 in base Fibonacci. Now read that as binary but in reverse, 00101 = 101 = 5 =
A207873(11)." The example ends in A207873(11) = 5, the numerator (Z(11,1/2) = 1/4 + 1/16 = 5/16,
while A207872(11) = 16). So the comment, although filed in A207872, is a claim about the
numerators: for every n >= 1, the numerator of Z(n,1/2) is the number whose binary digits,
most significant first, are the Zeckendorf digits of n read from the units end.

The earlier statement oeis-a207872 asserted this for the denominator, which fails at n = 2
(Z(2,1/2) = 1/2, reversed word 01 = 1); the community review of its disproof (PR 32378) noted that
the comment is misfiled and that the intended claim, numerator = reversed binary word, was not
addressed. This edition states that intended claim.

How `main` matches the question.
* A digit list `bs` is written from the units end: `bs[j]` is the digit c(j) of F(j+2). So
  `fibValue bs 1 2 = n` says the digits represent n, `noAdjacent bs` says no two consecutive
  Fibonacci numbers are used, and `bs.getLast? = some true` says the leading digit is 1 (no
  leading zeros, as in Beck's "10100"). These three conditions say that `bs` is the Zeckendorf
  representation of n; Zeckendorf's theorem makes it unique.
* `atHalf bs` is c(0) + c(1)/2 + c(2)/4 + ... = Z(n,1/2), and `Rat.num` is its numerator in
  lowest terms, i.e. A207873(n).
* The Zeckendorf word written in the usual way (most significant digit first) is `bs` reversed;
  reversing it gives `bs` itself, and `reversedBinary bs` reads `bs` as a binary numeral with
  `bs[0]` the most significant bit. For n = 11, `bs = [0,0,1,0,1]` and the value is 0b00101 = 5.
* `main` also asserts that such a representation exists for every n >= 1, so the universal part
  is not vacuous. The range n >= 1 is the offset of the sequence.
Prior work: Clark Kimberling (A207813, A207872, A207873, 2012); George Beck (the conjecture, 2020);
the community review note on PR 32378 (the numerator reading). No proof found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a207872_c2

/-- Test that two consecutive Fibonacci weights are never selected (no two adjacent ones in the
digit list). -/
def noAdjacent : List Bool → Bool
  | [] => true
  | [_] => true
  | b :: c :: bs => !(b && c) && noAdjacent (c :: bs)

/-- Sum the selected Fibonacci weights, the first digit getting weight `f`, the next `g`, and
each later digit the sum of the two previous weights. With `f = 1, g = 2` the weights are
F(2), F(3), F(4), ... = 1, 2, 3, 5, ... -/
def fibValue : List Bool → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: bs, f, g => (if b then f else 0) + fibValue bs g (f + g)

/-- Evaluate at `x = 1/2` the polynomial whose coefficient of `x^j` is the `j`-th digit (units
end first): this is Kimberling's Zeckendorf polynomial at 1/2. -/
def atHalf : List Bool → ℚ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + atHalf bs / 2

/-- Read the units-first digit list (the reversed Zeckendorf word) as a binary numeral, its first
entry being the most significant bit. -/
def reversedBinary (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- Beck's conjecture in its intended (numerator) form: every `n ≥ 1` has a Zeckendorf digit list,
and for the Zeckendorf digit list `bs` of `n` the numerator of `Z(n,1/2)` in lowest terms equals
the binary value of the reversed Zeckendorf word. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ bs : List Bool, bs.getLast? = some true ∧ noAdjacent bs = true ∧ fibValue bs 1 2 = n) ∧
    ∀ bs : List Bool, bs.getLast? = some true → noAdjacent bs = true → fibValue bs 1 2 = n →
      (atHalf bs).num = reversedBinary bs := by
  sorry

end OMA.S_oeis_a207872_c2
