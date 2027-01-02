-- corrects: oeis-a227183-c2
import Mathlib

/-!
# OEIS A227183, A227368, and A227370

Sources:
- https://oeis.org/A227183
- https://oeis.org/A227368
- https://oeis.org/A227370

`A227183(k)` is the sum of parts of the unique unordered partition encoded in the run lengths
of the binary expansion of `k`: scanning maximal runs of equal bits from least significant to
most significant gives run lengths `r_1, r_2, ..., r_m`; subtracting `1` from every run length
after the first and taking partial sums yields the nondecreasing parts `r_1, r_1 + r_2 - 1, ...`,
and `A227183(k)` is their sum (with `A227183(0) = 0`).

The OEIS entry `A227183` states that every `n : ℕ` occurs `A000041(n)` (the partition number
`p(n)`) times in total, occurs for the first time at `A227368(n)`, and occurs for the last
time at `A000225(n) = 2 ^ n - 1`, and refers to the comments and conjectures at `A227368` and
`A227370`:
- At `A227368`: find a direct method to compute `A227368(n)` without blind search, and prove
  that the binary width of `A227368(n + 1)` equals `A000267(n) = ⌊√(4n + 1)⌋`.
- At `A227370`: let `π` be the permutation sorting `A227368` into ascending order (`A227369`).
  Conjecture 1 states that `π` is an involution; Conjecture 2 states that `π` is the product
  of the disjoint adjacent transpositions `(2k - 1, 2k)` for positive `k ∈ A061887`, i.e.,
  positive `k` lying in `[2j^2, 2j^2 + 2j]` for some `j : ℕ`.

How `oeis-a227183-c3` fixes `oeis-a227183-c2`:
1. Restores the direct run-length binary definition of `A227183` from `oeis-a227183` instead of
   the auxiliary top-down `score` reformulation.
2. Restores the occurrence-count (`A000041(n)`) and last-occurrence (`2 ^ n - 1`) assertions
   from `A227183` that were omitted in `oeis-a227183-c2`.
3. Replaces the existential first-occurrence function of `oeis-a227183-c2` with an explicit
   closed-form formula `firstOcc n` for `A227368(n)`, while keeping the full `A000267`
   binary-width conjecture and both `A227370` conjectures (reusing the `swapEnd` predicate
   formulation from `oeis-a227183-c2` and the run-length definitions from `oeis-a227183`).
-/

namespace OMA.S_oeis_a227183_c3

/-- Run lengths of a bit list, tracking the current bit `b` and current run length `c`. -/
def runsAux : List Bool → Bool → ℕ → List ℕ
  | [], _, c => [c]
  | x :: l, b, c => if x = b then runsAux l b (c + 1) else c :: runsAux l x 1

/-- Lengths of the maximal runs of equal bits in a list, in order. -/
def runs : List Bool → List ℕ
  | [] => []
  | x :: l => runsAux l x 1

/-- Parts after the first: each new part is the previous part plus the run length minus one. -/
def partsAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, r :: rs => (p + r - 1) :: partsAux (p + r - 1) rs

/-- The parts of the partition encoded by a list of run lengths. -/
def parts : List ℕ → List ℕ
  | [] => []
  | r :: rs => r :: partsAux r rs

/-- `A227183(n)`: sum of the parts of the partition encoded by the binary run lengths of `n`,
read from the least significant bit. -/
def a (n : ℕ) : ℕ :=
  (parts (runs (Nat.bits n))).sum

/-- The `2k`-bit integer whose binary expansion is `k` copies of `10`. -/
def alt : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * alt k + 2

/-- Maximum value of `a x` among all `x < 2 ^ L`: `⌊(L + 1) / 2⌋ * ⌊(L + 2) / 2⌋`. -/
def maxVal (L : ℕ) : ℕ :=
  ((L + 1) / 2) * ((L + 2) / 2)

/-- The `(2q + 1)`-bit integer formed by `k` copies of `10`, a single `0`, and `q - k` copies
of `10`. -/
def prefixBits (q k : ℕ) : ℕ :=
  alt k * 2 ^ (2 * (q - k) + 1) + alt (q - k)

/-- Explicit closed-form formula for `A227368(n)`, the least `k` with `a k = n`. -/
def firstOcc : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let L := Nat.sqrt (4 * n + 1)
    let q := L / 4
    let d := (n + 1) - maxVal (L - 1)
    let k := (d + 1) / 2
    match L % 4 with
    | 0 =>
      if d % 2 = 1 then
        prefixBits q k * 2 ^ (2 * q - 1) + (2 ^ (2 * q - 1) - 1)
      else
        prefixBits q k * 2 ^ (2 * q - 1)
    | 1 =>
      if d = 2 * q + 1 then
        alt q * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1)
      else if d % 2 = 1 then
        prefixBits q k * 2 ^ (2 * q) + (2 ^ (2 * q - 1) - 1)
      else
        prefixBits q k * 2 ^ (2 * q)
    | 2 =>
      if d = 2 * q + 1 then
        alt (q + 1) * 2 ^ (2 * q)
      else if d % 2 = 1 then
        prefixBits q k * 2 ^ (2 * q + 1)
      else
        prefixBits q k * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1)
    | _ =>
      if d = 2 * q + 1 then
        alt (q + 1) * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1)
      else if d = 2 * q + 2 then
        alt (q + 1) * 2 ^ (2 * q + 1)
      else if d % 2 = 1 then
        prefixBits q k * 2 ^ (2 * q + 2) + (2 ^ (2 * q + 1) - 1)
      else
        prefixBits q k * 2 ^ (2 * q + 2) + 2 ^ (2 * q + 1)

/-- Upper endpoint `2k` of a transposed pair `(2k - 1, 2k)` in `A227370`, for positive
`k ∈ A061887`. -/
def swapEnd (n : ℕ) : Prop :=
  ∃ k j : ℕ, 0 < k ∧ n = 2 * k ∧ 2 * j ^ 2 ≤ k ∧ k ≤ 2 * j ^ 2 + 2 * j

theorem main :
    (∀ n : ℕ, Set.ncard {k : ℕ | a k = n} = Fintype.card (Nat.Partition n)) ∧
    (∀ n : ℕ, IsGreatest {k : ℕ | a k = n} (2 ^ n - 1)) ∧
    (∀ n : ℕ, IsLeast {k : ℕ | a k = n} (firstOcc n)) ∧
    (∀ n : ℕ, (firstOcc (n + 1)).log2 + 1 = Nat.sqrt (4 * n + 1)) ∧
    (∃ π : ℕ → ℕ,
      StrictMono (firstOcc ∘ π) ∧
      Function.Involutive π ∧
      (∀ n : ℕ,
        (swapEnd n → π n = n - 1) ∧
        (swapEnd (n + 1) → π n = n + 1) ∧
        (¬swapEnd n → ¬swapEnd (n + 1) → π n = n))) := by
  sorry

end OMA.S_oeis_a227183_c3
