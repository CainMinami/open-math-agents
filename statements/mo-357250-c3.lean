-- corrects: mo-357250-c2
import Mathlib

/-!
# Complete characterization of 3-bit flip equivalence classes on a circle

Source: https://mathoverflow.net/questions/357250

Consider a circle of `n` bits (`n ≥ 1`), modeled as `Circle n := ZMod n → Bool`.
A 3-bit flip replaces three distinct cyclically consecutive equal bits
(`000 ↔ 111`) by their complements; no rotations or other operations are allowed.
For `n = 1` and `n = 2`, a circle has fewer than three bits, so no three distinct
consecutive positions exist and every configuration is frozen.

What was missing in `mo-357250-c2`:
1. `mo-357250-c2` excluded `n = 1` and `n = 2` instead of resolving the 3-bit flip
   convention for circles of fewer than 3 bits.
2. `mo-357250-c2` only encoded brute-force graph search over all `2^n` configurations
   (`search (2 ^ n) {A}`), without giving a structural invariant or classification of
   the equivalence classes as requested by the source question.

This statement reuses the `Circle` representation and 3-bit flip structure from
`mo-357250-c2` (requiring three distinct positions so `n = 1, 2` are included), and
gives the complete algebraic classification of all equivalence classes for every
`n ≥ 1`:
- Frozen configurations (those admitting no 3-bit flip) form singleton classes.
- Non-frozen configurations are equivalent if and only if their cyclic reductions
  in `ZMod 3 * ZMod 3` (computed by `cycReduce` via stack cancellation of `000` and
  `111`, preserving index phase modulo 3) agree up to cyclic rotation by a multiple
  of 3 (`Rot3Eq`). When `3 ∤ n`, `Rot3Eq` is arbitrary cyclic rotation; when
  `3 ∣ n`, it preserves index residues modulo 3.
- Moreover, the non-frozen classes realize precisely the `Rot3Eq`-orbits of all
  cyclically reduced binary words `u` with `u.length < n` and `u.length ≡ n [MOD 3]`.
-/

namespace OMA.S_mo_357250_c3

/-- A circle of `n` bits indexed by `ZMod n`. -/
abbrev Circle (n : ℕ) := ZMod n → Bool

/-- One 3-bit flip at position `i`: three distinct cyclically consecutive bits
`i, i + 1, i + 2` are equal and all complemented. For `n = 1` or `n = 2`, no three
distinct positions exist, so no flip is possible. -/
def Flip {n : ℕ} (A B : Circle n) : Prop :=
  ∃ i : ZMod n, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧
    A i = A (i + 1) ∧ A (i + 1) = A (i + 2) ∧
    ∀ j : ZMod n, B j = if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j

/-- A configuration is frozen if no 3-bit flip applies to it. -/
def IsFrozen {n : ℕ} (A : Circle n) : Prop :=
  ¬ ∃ B : Circle n, Flip A B

/-- Read an `n`-bit circle into the list `[A 0, A 1, ..., A (n - 1)]`. -/
def toList {n : ℕ} (A : Circle n) : List Bool :=
  (List.range n).map fun i => A (i : ZMod n)

/-- Stack step canceling three consecutive equal bits (free product `ZMod 3 * ZMod 3`). -/
def pushBit (b : Bool) : List Bool → List Bool
  | b₁ :: b₂ :: rest => if b = b₁ ∧ b = b₂ then rest else b :: b₁ :: b₂ :: rest
  | s => b :: s

/-- Linear reduction of a bit list by repeatedly canceling `000` and `111`. -/
def linReduce (w : List Bool) : List Bool :=
  w.foldr pushBit []

/-- Fuel-bounded cyclic reduction preserving index phase modulo 3. -/
def cycReduceAux : ℕ → List Bool → List Bool
  | 0, w => linReduce w
  | k + 1, w =>
    let s1 := linReduce w
    if s1.length < 3 then s1
    else
      let s2 := linReduce (s1.rotate 3)
      if s2.length < s1.length then cycReduceAux k s2
      else
        let s3 := linReduce (s2.rotate 3)
        if s3.length < s2.length then cycReduceAux k s3
        else s1

/-- Cyclic reduction of a bit list in `ZMod 3 * ZMod 3`, preserving phase modulo 3. -/
def cycReduce (w : List Bool) : List Bool :=
  cycReduceAux w.length w

/-- A bit list is cyclically reduced if no cyclic rotation begins with three equal bits
(equivalently, it has length `< 3` or no three cyclically consecutive equal bits). -/
def IsCycReduced (w : List Bool) : Prop :=
  ∀ (k : ℕ) (b : Bool), (w.rotate k).take 3 ≠ [b, b, b]

/-- Equivalence of bit lists up to cyclic rotation by a multiple of 3. -/
def Rot3Eq (u v : List Bool) : Prop :=
  ∃ k : ℕ, u = v.rotate (3 * k)

theorem main : ∀ n : ℕ, [NeZero n] →
    (∀ A B : Circle n,
      Relation.ReflTransGen Flip A B ↔
        (IsFrozen A ∧ A = B) ∨
        (¬ IsFrozen A ∧ ¬ IsFrozen B ∧
          Rot3Eq (cycReduce (toList A)) (cycReduce (toList B)))) ∧
    (∀ u : List Bool,
      (∃ A : Circle n, ¬ IsFrozen A ∧ Rot3Eq (cycReduce (toList A)) u) ↔
        IsCycReduced u ∧ u.length < n ∧ u.length ≡ n [MOD 3]) := by sorry

end OMA.S_mo_357250_c3
