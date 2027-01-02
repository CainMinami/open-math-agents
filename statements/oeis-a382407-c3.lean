-- corrects: oeis-a382407-c2
import Mathlib

/-!
# A382407: Full zero-set characterization for partitions with square pairwise-product sum

Source: https://oeis.org/A382407

OEIS A382407 counts unordered partitions `n = x + y + z` into three positive integers
(`1 ≤ x ≤ y ≤ z`) such that `x * y + y * z + x * z` is a perfect square. The entry's comment
states the conjecture that `a(k) = 0` iff `k ∈ {2, 4, 8, 13} ∪ A000244 ∪ A005030`, where
`A000244 = {3^j : j ≥ 0}` and `A005030 = {5 * 3^j : j ≥ 0}`. However, `a(10) = 0` appears in the
entry's own listed terms and b-file, so the printed conjecture has a typo omitting `10`.

How `oeis-a382407-c3` corrects `oeis-a382407-c2`:
- `oeis-a382407-c2` proves only a 3-adic descent lemma (`9 ∣ n` forces `3 ∣ x, y, z, r`) and
  nonexistence of partitions for `k = 3^j`, leaving out the remaining zeros `{2, 4, 8, 10, 13}`
  and `{5 * 3^j : j ≥ 0}` as well as the entire converse direction (`a(k) > 0` for every other
  positive integer `k`).
- `oeis-a382407-c3` states the complete if-and-only-if characterization of the zero set of
  A382407 for all `k ≥ 1`, with the omitted zero `10` restored.
- The proof reuses the 3-adic descent argument from `oeis-a382407-c2` for the `9 ∣ n` step.
-/

namespace OMA.S_oeis_a382407_c3

/-- A382407(n): the number of triples `1 ≤ x ≤ y ≤ z` with `x + y + z = n` and
`x * y + y * z + x * z` a perfect square. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsSquare (t.1 * t.2.1 + t.2.1 * t.2.2 + t.1 * t.2.2))).card

/-- Full zero-set characterization of OEIS A382407 (with the typo `10` restored): for all
`k ≥ 1`, `a(k) = 0` iff `k ∈ {2, 4, 8, 10, 13} ∪ {3^j : j ≥ 0} ∪ {5 * 3^j : j ≥ 0}`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    (a k = 0 ↔
      k ∈ ({2, 4, 8, 10, 13} : Set ℕ) ∨ (∃ j : ℕ, k = 3 ^ j) ∨ (∃ j : ℕ, k = 5 * 3 ^ j)) := by
  sorry

end OMA.S_oeis_a382407_c3
