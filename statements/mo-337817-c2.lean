-- corrects: mo-337817
import Mathlib

/-!
Automorphisms of curves of arithmetic genus one, https://mathoverflow.net/questions/337817
Credit: @pankajarm
Partial answer: geometrically irreducible nodal curves over a finite field K of odd order q.
As Angelo notes on the page, such a singular curve is a rational curve with one node, i.e. ℙ¹ with
two conjugate or rational points glued; its automorphisms over K are the elements of PGL₂(K) that
preserve this pair of points. We take the pair to be the zeros of X² - dY² with d ≠ 0, and prove
that this group has order 2(q - 1) if d is a square in K and 2(q + 1) if not; both cases occur, so
the maximum is 2(q + 1).
The description of the curve and its automorphisms by ℙ¹ with a pair of points is taken as the
model, not proved. Smooth curves, reducible curves and characteristic 2 are not covered.
-/

namespace OMA.S_mo_337817_c2

open Matrix

section
variable {K : Type} [Field K]

/-- The vectors over the algebraic closure representing the two points `X² = d Y²` of `ℙ¹`. -/
def pair (d : K) : Set (Fin 2 → AlgebraicClosure K) :=
  {v | v 0 ^ 2 = algebraMap K (AlgebraicClosure K) d * v 1 ^ 2}

/-- The matrices in `GL₂(K)` whose action on `ℙ¹` over the algebraic closure preserves the pair. -/
def pairStab (d : K) : Subgroup (GL (Fin 2) K) where
  carrier := {M | ∀ v, (M.1.map (algebraMap K (AlgebraicClosure K))) *ᵥ v ∈ pair d ↔ v ∈ pair d}
  mul_mem' := by
    intro M N hM hN v
    rw [Units.val_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, hM, hN]
  one_mem' := by
    intro v
    simp
  inv_mem' := by
    intro M hM v
    rw [← hM, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]
    simp

/-- Automorphisms over `K` of `ℙ¹` with the two points `X² = d Y²` glued to a node. -/
def nodalAut (d : K) : Subgroup (ProjGenLinGroup (Fin 2) K) :=
  (pairStab d).map ProjGenLinGroup.mk

end

theorem main :
    ∀ (K : Type) [Field K] [Finite K], ringChar K ≠ 2 →
      (∀ d : K, d ≠ 0 → IsSquare d → Nat.card (nodalAut d) = 2 * (Nat.card K - 1)) ∧
      (∀ d : K, d ≠ 0 → ¬ IsSquare d → Nat.card (nodalAut d) = 2 * (Nat.card K + 1)) ∧
      (∃ d : K, d ≠ 0 ∧ ¬ IsSquare d) := by sorry

end OMA.S_mo_337817_c2
