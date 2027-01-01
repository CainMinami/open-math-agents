-- corrects: mo-243621
import Mathlib

/-!
MathOverflow 243621, by @pankajarm. We use the integer rings A and B of F and K.
These are complete DVRs of mixed characteristic with finite residue fields.
The rank is the field degree, the equality of maximal ideals after extension
expresses unramifiedness, and the integral trace agrees with the field trace.
All roots of unity are integral.

The second question has a finite recipe. Compute M from the finite ring B/(p²),
factor X^M - 1 over B and take the largest normalized valuation of the traces
of its linear roots. This includes possible p-power torsion. The result is
positive and gives the exact cutoff for every exponent. Infinity means that
one of the traces is zero and there is no largest natural exponent.
-/

namespace OMA.S_mo_243621_c2

open IsLocalRing IsDiscreteValuationRing Polynomial

noncomputable def bound (B : Type) [CommRing B] (p : ℕ) : ℕ :=
  Nat.card (B ⧸ Ideal.span {((p : B) ^ 2)})ˣ

noncomputable def cutoff (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [Algebra A B] (p : ℕ) : ℕ∞ := by
  classical
  exact ((X ^ bound B p - C (1 : B)).roots.toFinset).sup
    (fun x => addVal A (Algebra.trace A B x))

theorem main : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
    [CharZero A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField A)] (p l : ℕ),
    p.Prime → l.Prime → l ≠ p → (p : A) ∈ IsLocalRing.maximalIdeal A →
    Function.Injective (algebraMap A B) → Module.finrank A B = l →
    (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B →
    0 < bound B p ∧ 1 ≤ cutoff A B p ∧
    (∀ t : ℕ, (∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧
      Algebra.trace A B ζ ∈ IsLocalRing.maximalIdeal A ^ t) ↔ (t : ℕ∞) ≤ cutoff A B p) ∧
    (cutoff A B p = ⊤ ↔ ∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧
      Algebra.trace A B ζ = 0) := by sorry

end OMA.S_mo_243621_c2
