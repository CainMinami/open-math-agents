-- corrects: mo-283324
import Mathlib

/-!
"Words Growth in Finite Groups", https://mathoverflow.net/questions/283324
Credit: @pankajarm
The question asks what is known about the sequence `b k`, the size of the ball of radius `k` in the Cayley graph of a
finite group `G` with a generating set `S`. `main` proves four general facts, valid for every such `G` and `S`.
(1) `b k < b (k + 1)` until the ball is all of `G`. (2) If `2 * b k > |G|`, then the ball of radius `2 k` is `G`.
(3) If the ball of radius `2 k` is not `G`, then `b (3 k + 1) ≥ 2 * b k`. (4) If the ball of radius `D` is `G` (for
example if `D` is the diameter), then `b (k + 1) - b k ≥ b k * (|G| - b k) / (D * |G|)` for all `k`, stated without
division.
This is a partial answer to an open-ended question: these are standard facts, (4) by the known averaging argument for
expansion in Cayley graphs; asymptotics for particular families of groups, such as the results on simple groups named by
YCor in the comments, are not treated.
-/

open scoped Pointwise

namespace OMA.S_mo_283324_c2

/-- The ball of radius `k` around `1`: products of `k` factors from `S`, `S⁻¹` and `1`. -/
def ball {G : Type} [Group G] [DecidableEq G] (S : Finset G) (k : ℕ) : Finset G :=
  (insert 1 (S ∪ S⁻¹)) ^ k

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ → ∀ k : ℕ,
      (ball S k ≠ Finset.univ → (ball S k).card < (ball S (k + 1)).card) ∧
      (Fintype.card G < 2 * (ball S k).card → ball S (2 * k) = Finset.univ) ∧
      (ball S (2 * k) ≠ Finset.univ → 2 * (ball S k).card ≤ (ball S (3 * k + 1)).card) ∧
      (∀ D : ℕ, ball S D = Finset.univ →
        ((ball S k).card : ℝ) * (Fintype.card G - (ball S k).card) ≤
          D * Fintype.card G * ((ball S (k + 1)).card - (ball S k).card)) := by sorry

end OMA.S_mo_283324_c2
