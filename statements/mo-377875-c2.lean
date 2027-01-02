-- corrects: mo-377875
import Mathlib

/-!
Quotients by algebraic group actions at the level of the Grothendieck ring,
https://mathoverflow.net/questions/377875
Credit: @pankajarm
Background result (finite-field point count of the question's main example): for a finite field
`F` with `q` elements, the set of orbits of `Fˣ` acting on `F^n` by scaling has `N` elements with
`N * (q - 1) = q^n + q - 2`, i.e. `N = #P^{n-1}(F) + 1`; for `n = 2`, `N = q + 2`, the count of
`P^1 ⊔ {pt}` that YCor expects for `G\[X]`, and for `q ≥ 3` this differs from the stack count
`q^n / (q - 1)` (Dan Petersen's comment). It does not construct `G\[X]` in the Grothendieck ring
or show it is well defined; that question is not covered. Proof: Burnside's lemma.
-/

namespace OMA.S_mo_377875_c2

/-- The set of orbits of the unit group `Fˣ` acting on `F^n` by scalar multiplication. -/
abbrev ScalingOrbits (F : Type) [Field F] (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient Fˣ (Fin n → F)

theorem main : ∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
    (Nat.card (ScalingOrbits F n) : ℤ) * ((Fintype.card F : ℤ) - 1) =
        (Fintype.card F : ℤ) ^ n + Fintype.card F - 2 ∧
    Nat.card (ScalingOrbits F 2) = Fintype.card F + 2 ∧
    (3 ≤ Fintype.card F →
      (Nat.card (ScalingOrbits F n) : ℚ) ≠ (Fintype.card F : ℚ) ^ n / ((Fintype.card F : ℚ) - 1)) := by
  sorry

end OMA.S_mo_377875_c2
