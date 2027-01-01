-- corrects: mo-490873
import Mathlib

/-!
Rings coming from partitions of finite groups
https://mathoverflow.net/questions/490873

We use equivalence relations for partitions. For finite G, an element of ℤG
is exactly a coefficient function G → ℤ. The integral span of block sums
consists of the functions constant on each block (use each common value
as the multiplier of its block sum). This is already an additive subgroup.
Multiplication is convolution, since the unique second factor for x at z
is x⁻¹ * z. No unit condition is imposed.

After the general action criterion, we give a family of further examples
and exhibit a member which cannot arise from any action of that kind.
-/

namespace OMA.S_mo_490873_c2

variable {G : Type} [Group G]

def Algebraic [Fintype G] (R : G → G → Prop) : Prop :=
  Equivalence R ∧
  ∀ f g : G → ℤ, (∀ x y, R x y → f x = f y) →
    (∀ x y, R x y → g x = g y) →
    ∀ z w, R z w →
      (∑ x : G, f x * g (x⁻¹ * z)) = ∑ x : G, f x * g (x⁻¹ * w)

def SkewOrbits (R : G → G → Prop) : Prop :=
  ∃ (A : Type) (_ : Group A) (_ : MulAction A G),
    (∀ a : A, ∃ b c : A, ∀ x y : G, a • (x * y) = (b • x) * (c • y)) ∧
    (∀ x y : G, R x y ↔ ∃ a : A, a • x = y)

/-- Singletons in H and one block for the complement when nonempty. -/
def subgroupPartition (H : Subgroup G) (x y : G) : Prop :=
  x = y ∨ (x ∉ H ∧ y ∉ H)

theorem main :
    (∀ (K : Type) [Group K] [Fintype K] (R : K → K → Prop),
      SkewOrbits R → Algebraic R) ∧
    (∀ (K : Type) [Group K] [Fintype K] (H : Subgroup K),
      Algebraic (subgroupPartition H)) ∧
    (let H : Subgroup (Multiplicative (ZMod 4)) := ⊥
     Algebraic (subgroupPartition H) ∧ ¬ SkewOrbits (subgroupPartition H)) := by
  sorry

end OMA.S_mo_490873_c2
