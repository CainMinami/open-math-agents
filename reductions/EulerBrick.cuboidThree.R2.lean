import FormalConjectures.Wikipedia.EulerBrick

namespace OMA.R_EulerBrick_cuboidThree_R2

/-- Symmetry of the third Cuboid polynomial under exchanging the first two parameters `a` and `b`. -/
def H1 : Prop :=
  ∀ a b c : ℤ, EulerBrick.CuboidThreeFor a b c → EulerBrick.CuboidThreeFor b a c

/-- The third Cuboid conjecture restricted to the ordered half-space `a < b`. -/
def H2 : Prop :=
  ∀ ⦃a b c : ℤ⦄, gcd a (gcd b c) = 1 → 0 < a → a < b → 0 < c →
    b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    EulerBrick.CuboidThreeFor a b c

theorem main : H1 → H2 → type_of% @EulerBrick.cuboidThree := by
  intro h1 h2 a b c hgcd ha hb hc hab hbc hca hbc_ne hac_ne
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact h2 hgcd ha hlt hc hbc hca hbc_ne hac_ne
  · have hgcd' : gcd b (gcd a c) = 1 := by
      have hassoc : gcd b (gcd a c) = gcd a (gcd b c) := by
        rw [← gcd_assoc, gcd_comm b a, gcd_assoc]
      rw [hassoc, hgcd]
    exact h1 b a c (h2 hgcd' hb hgt hc hca.symm hbc.symm hac_ne hbc_ne)

end OMA.R_EulerBrick_cuboidThree_R2
