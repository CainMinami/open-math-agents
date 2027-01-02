-- corrects: mo-337585
import Mathlib

/-!
On the action of S_3 on odd-dimensional sphere, https://mathoverflow.net/questions/337585
Credit: @pankajarm
The question asks for an easy proof that `S_3` has no free action on an odd-dimensional sphere. This is a partial
answer: it settles actions by isometries of the round unit sphere (linearity is not assumed), in any real inner product
space `E` with `E ≠ 0`, so for spheres of every dimension.
(1) In a free isometric action of any group `G`, each element `t` of order 2 acts as the antipodal map and is central.
(2) Hence `S_3` has no free isometric action on such a sphere.
(3) The order 6 alone is no obstruction: the cyclic group of order 6 acts freely and isometrically on the unit sphere
of `ℂ^k`, which is the sphere of dimension `2k - 1`.
The idea is that the normalised midpoint of `x` and `t x` would be a fixed point. Free actions by arbitrary
homeomorphisms (Milnor's theorem) are not covered.
-/

namespace OMA.S_mo_337585_c2

open Metric

/-- The group `G` acts on the unit sphere of `E` by isometries, and only `1` has a fixed point. -/
def FreeIsometric (G E : Type) [Group G] [NormedAddCommGroup E] [MulAction G (sphere (0 : E) 1)] : Prop :=
  (∀ g : G, Isometry fun x : sphere (0 : E) 1 => g • x) ∧
    ∀ (g : G) (x : sphere (0 : E) 1), g • x = x → g = 1

theorem main :
    (∀ (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
      [MulAction G (sphere (0 : E) 1)], FreeIsometric G E → ∀ t : G, t ^ 2 = 1 → t ≠ 1 →
        (∀ x : sphere (0 : E) 1, ((t • x : sphere (0 : E) 1) : E) = -(x : E)) ∧ ∀ g : G, t * g = g * t) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
      [MulAction (Equiv.Perm (Fin 3)) (sphere (0 : E) 1)], ¬ FreeIsometric (Equiv.Perm (Fin 3)) E) ∧
    (∀ k : ℕ, ∃ _ : MulAction (Multiplicative (ZMod 6)) (sphere (0 : EuclideanSpace ℂ (Fin k)) 1),
      FreeIsometric (Multiplicative (ZMod 6)) (EuclideanSpace ℂ (Fin k))) := by sorry

end OMA.S_mo_337585_c2
