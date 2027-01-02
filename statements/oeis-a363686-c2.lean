-- corrects: oeis-a363686
import Mathlib

/-!
# Residue classes of a Collatz predecessor tree (OEIS A363686)

Source: OEIS A363686, comment: "Conjecture: With the associated residue classes, this sequence forms
a complete decomposition of the odd integers. In other words: If we form the complete residue
classes to each number from this sequence, then all odd numbers > 1 occur once."

**What was wrong.** The earlier statement used another line of the entry, "Every odd number > 1 is
congruent to a(k) mod 2^(A056792(floor(k/2))) for some k". For k = 1 the modulus there is 2^0 = 1,
so k = 1 always works and the statement is trivial.

**What changed.** `main` is the conjecture quoted above, with the modulus that the comments attach
to each entry of the tree, and "occur once" is read as: in exactly one of the classes.

Notes.
* The tree is a binary tree. Its root is 5 with modulus 8. An entry m with modulus M has two
  children: the u-predecessor (2m' - 1)/3 with modulus 2M and the d-predecessor (4m' - 1)/3 with
  modulus 4M, where m' is the first of m, m + M, m + 2M for which the division by 3 is exact.
* A vertex of the tree is given by the list of the choices from the root, the last choice first,
  with `false` for u and `true` for d.
* Since 2M is not divisible by 3, one of the three values m' always works.
* Checked by computer: the first 31 listed entries; down to depth 16 no odd number below 4000 is in
  two classes; every odd number from 3 to 200000 is in some class.
* The conjecture would follow from the Collatz conjecture and the disjointness of the classes: the
  class of n is found by following the Collatz steps of n until a number ≡ 5 (mod 8).
-/

namespace OMA.S_oeis_a363686_c2

/-- The predecessor with factor `e` (`2` or `4`) of an entry `q.1` with modulus `q.2`, together
with its modulus. -/
def child (e : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  let m := if 3 ∣ e * q.1 - 1 then q.1
    else if 3 ∣ e * (q.1 + q.2) - 1 then q.1 + q.2
    else q.1 + 2 * q.2
  ((e * m - 1) / 3, e * q.2)

/-- The entry and the modulus at a vertex of the tree. -/
def node : List Bool → ℕ × ℕ
  | [] => (5, 8)
  | c :: w => child (if c then 4 else 2) (node w)

/-- The decomposition conjecture of OEIS A363686. -/
theorem main :
    ∀ n : ℕ, Odd n → 1 < n → ∃! w : List Bool, n ≡ (node w).1 [MOD (node w).2] := by
  sorry

end OMA.S_oeis_a363686_c2
