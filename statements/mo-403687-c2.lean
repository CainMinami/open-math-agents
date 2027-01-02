-- corrects: mo-403687
import Mathlib

/-!
Subgroups of GL(n,q) transitive on non-zero vectors, https://mathoverflow.net/questions/403687
Credit: @pankajarm
Partial answer (construction plus a necessary condition): (1) the Singer group, the image of
`Lˣ` acting by multiplication on a finite field `L` viewed as a `K`-space, is transitive on
`L \ {0}` and has order exactly `|L| - 1`; (2) every subgroup of `GL_K(V)` (`V` finite,
nonzero) transitive on `V \ {0}` has order divisible by `|V| - 1`. The classification
(Hering's theorem, cited in the comments) is not covered.
-/

namespace OMA.S_mo_403687_c2

/-- Multiplication by a unit `u` of `L`, as a `K`-linear automorphism of `L`. -/
def mulLin (K L : Type) [Field K] [Field L] [Algebra K L] (u : Lˣ) : L ≃ₗ[K] L :=
  { LinearMap.mulLeft K (u : L) with
    invFun := fun x => ((u⁻¹ : Lˣ) : L) * x
    left_inv := fun x => by simp
    right_inv := fun x => by simp }

/-- The Singer map `Lˣ → GL_K(L)`, `u ↦ (x ↦ u * x)`. -/
def singer (K L : Type) [Field K] [Field L] [Algebra K L] : Lˣ →* (L ≃ₗ[K] L) where
  toFun := mulLin K L
  map_one' := by ext x; simp [mulLin]
  map_mul' u v := by ext x; simp [mulLin, mul_assoc]

theorem main :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Finite L],
      (∀ x y : L, x ≠ 0 → y ≠ 0 → ∃ g ∈ (singer K L).range, g x = y) ∧
      Nat.card (singer K L).range = Nat.card L - 1) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
      (G : Subgroup (V ≃ₗ[K] V)),
      (∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ G, g x = y) → (Nat.card V - 1) ∣ Nat.card G) := by
  sorry

end OMA.S_mo_403687_c2
