-- corrects: mo-476596
import Mathlib

/-!
MathOverflow 476596. A common denominator problem over the number field ℚ.

For each parameter n and row x, the columns z enumerate nonempty sets of
unit fractions 1/(D(n,x,z,w)+1). Can one choose a fraction in each column
so that one nonzero multiplier y clears all their denominators in ℤ?
The multiplier may depend on the row. Indices use absolute numerators,
so all natural indices occur. The test uses the ring of integers of ℚ.

The first assertion gives a recursive zero test on reduced fraction data
(signs are immaterial). The second realizes every Π⁰₄ family uniformly in n
by this same arithmetic problem, with all four quantifiers ranging over ℚ.
-/
namespace OMA.S_mo_476596_c2

abbrev Table := ℕ × ℕ × ℕ × ℕ → ℕ

def clears (D : Table) (n : ℕ) (x y z w : ℚ) : Prop :=
  y ≠ 0 ∧ ∃ m : ℤ,
    y / ((D (n, x.num.natAbs, z.num.natAbs, w.num.natAbs) : ℚ) + 1) = m

def commonDenominators (D : Table) (n : ℕ) : Prop :=
  ∀ x : ℚ, ∃ y : ℚ, ∀ z : ℚ, ∃ w : ℚ, clears D n x y z w

theorem main :
    (∀ D : Table, Computable D →
      ∃ φ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable φ ∧
        ∀ (n : ℕ) (x y z w : ℚ),
          clears D n x y z w ↔
            φ (n, x.num.natAbs, y.num.natAbs, y.den, z.num.natAbs, w.num.natAbs) = 0) ∧
    (∀ f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable f →
      ∃ D : Table, Computable D ∧ ∀ n : ℕ,
        commonDenominators D n ↔
          ∀ i : ℕ, ∃ k : ℕ, ∀ j : ℕ, ∃ t : ℕ, f (n, i, k, j, t) = 0) := by sorry

end OMA.S_mo_476596_c2
