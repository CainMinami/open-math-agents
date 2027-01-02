-- corrects: mo-485976-c2
import Mathlib

/-!
MathOverflow 485976: The reduced trace of semisimple group algebras.
Source: https://mathoverflow.net/questions/485976

Let `G` be a finite group and `K` a field such that `KG` is semisimple. Then `KG` is separable
and admits a reduced trace `trd : KG →ₗ[K] K` (as in Curtis-Reiner, Methods of Representation
Theory, Vol. I). Both `(a, b) ↦ trd (a * b)` and the canonical group-basis pairing
`⟨a, b⟩ = (a * b).coeff 1` are non-degenerate, symmetric, associative bilinear forms on `KG`,
so there is a unique central unit `ζ ∈ Z(KG)` satisfying `trd (a * b) = ⟨a, b * ζ⟩` for all
`a, b ∈ KG`.

The previous edition `mo-485976-c2` formulated the Wedderburn decomposition over
`L = AlgebraicClosure K`, the existence and decomposition-independence of `trd`, and the
existence and uniqueness of `ζ` with the immediate pairing consequence
`ζ.coeff g = trd (single g⁻¹ 1)`, without giving an explicit formula for `ζ` or `trd`.

This edition (`mo-485976-c3`) builds on `Blocks` and the Wedderburn/pairing setup of
`mo-485976-c2` and gives the complete explicit description of `trd`, `ζ`, and `ζ⁻¹`:
1. `(Nat.card G : K) ≠ 0`, and for every Wedderburn decomposition `e : LG ≃ₐ[L] Blocks L d`,
   `n = Nat.card (ConjClasses G)` and every block degree satisfies `(d i : L) ≠ 0`.
2. On the group basis, `trd (single g 1)` is the cast of an integer, and after extending scalars
   to `L`, `trd (single g 1) = ∑ i, χ_i(g)` is the sum of the absolutely irreducible characters
   `χ_i(g) = Matrix.trace (e (single g 1) i)`, while `ζ = ∑ g, (∑ i, χ_i(g⁻¹)) • g` in `LG`.
3. In every Wedderburn decomposition `e : LG ≃ₐ[L] Blocks L d`, the primitive central
   idempotents are `e_i = (d_i / |G|) • ∑ g, χ_i(g⁻¹) • g`, and `ζ` and `ζ⁻¹` act on the `i`-th
   block by the central scalars `|G| / d_i` and `d_i / |G|`, so
   `ζ = ∑ i, (|G| / d_i) • e_i` and `ζ⁻¹ = ∑ i, (d_i / |G|) • e_i` in `LG`.
4. Purely in terms of `G` inside `KG` (without scalar extension or characters),
   `ζ ^ 2 = ∑ x, ∑ y, x * y * x⁻¹ * y⁻¹` (the sum of all commutators in `KG`), and
   `trd ζ = |G| * |ConjClasses G|`.
-/

namespace OMA.S_mo_485976_c3

open MonoidAlgebra

/-- The product of matrix algebras over `L` with block sizes `d : Fin n → ℕ`. -/
abbrev Blocks (L : Type) {n : ℕ} (d : Fin n → ℕ) :=
  ∀ i, Matrix (Fin (d i)) (Fin (d i)) L

/-- Explicit description of the reduced trace `trd` and the Frobenius central unit `ζ` of a
semisimple group algebra `KG`. -/
theorem main : ∀ (K G : Type) [Field K] [Group G] [Finite G]
    [IsSemisimpleRing (MonoidAlgebra K G)],
    let L := AlgebraicClosure K
    let ι : MonoidAlgebra K G →+* MonoidAlgebra L G := mapRingHom G (algebraMap K L)
    (Nat.card G : K) ≠ 0 ∧
    (∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra L G ≃ₐ[L] Blocks L d)) ∧
    ∃ trd : MonoidAlgebra K G →ₗ[K] K,
      (∀ g : G, ∃ m : ℤ, trd (single g 1) = (m : K)) ∧
      (∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
        ∀ (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d),
          n = Nat.card (ConjClasses G) ∧
          (∀ i, (d i : L) ≠ 0) ∧
          (∀ x : MonoidAlgebra K G,
            algebraMap K L (trd x) = ∑ i, Matrix.trace (e (ι x) i)) ∧
          (∀ g : G,
            algebraMap K L (trd (single g 1)) = ∑ i, Matrix.trace (e (single g 1) i))) ∧
      ∃ ζ : (MonoidAlgebra K G)ˣ,
        (∀ x : MonoidAlgebra K G, x * ζ.val = ζ.val * x) ∧
        (∀ g : G, ζ.val.coeff g = trd (single g⁻¹ 1)) ∧
        (∀ a b : MonoidAlgebra K G, trd (a * b) = (a * (b * ζ.val)).coeff 1) ∧
        (∀ w : MonoidAlgebra K G, (∀ a b, trd (a * b) = (a * (b * w)).coeff 1) → w = ζ.val) ∧
        ζ.val ^ 2 = ∑ᶠ x : G, ∑ᶠ y : G, single (x * y * x⁻¹ * y⁻¹) (1 : K) ∧
        trd ζ.val = (Nat.card G : K) * (Nat.card (ConjClasses G) : K) ∧
        (∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
          ∀ (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d),
            (∀ i, e (ι ζ.val) i = ((Nat.card G : L) / (d i : L)) • 1) ∧
            (∀ i, e (ι ζ.inv) i = ((d i : L) / (Nat.card G : L)) • 1) ∧
            ι ζ.val = ∑ i, ((Nat.card G : L) / (d i : L)) • e.symm (Pi.single i 1) ∧
            ι ζ.inv = ∑ i, ((d i : L) / (Nat.card G : L)) • e.symm (Pi.single i 1) ∧
            (∀ i, e.symm (Pi.single i 1) =
              ((d i : L) / (Nat.card G : L)) •
                ∑ᶠ g : G, Matrix.trace (e (single g⁻¹ (1 : L)) i) • single g (1 : L)) ∧
            ι ζ.val =
              ∑ᶠ g : G, (∑ i, Matrix.trace (e (single g⁻¹ (1 : L)) i)) • single g (1 : L)) := by
  sorry

end OMA.S_mo_485976_c3
