-- corrects: mo-306964
import Mathlib

/-!
Quotient by a non-free action of a Lie group and manifolds with corners, https://mathoverflow.net/questions/306964
Credit: @pankajarm
Two non-free actions of finite groups where the quotient has a boundary or corners, as the question expects. (1) The question's
example: the unit sphere `t² + ‖x‖² = 1` of `ℝ × E`, `E` a real normed space, modulo the reflection `t ↦ -t` is homeomorphic to
the closed unit ball of `E` by `(t, x) ↦ x`, and the fixed points are exactly the points lying over the boundary sphere
(`E` the Euclidean plane gives the disc). (2) The group of sign changes `{±1}ⁿ` acting on `ℝⁿ`: the orbit space is homeomorphic to the
corner `[0, ∞)ⁿ` by the smooth invariants `xᵢ²`, and a point with `k` zero coordinates has stabilizer of order `2ᵏ`.
This is a partial answer: these are homeomorphisms only, and general proper actions (orbifolds, stratified quotients, as in the
comments) are not covered.
-/

namespace OMA.S_mo_306964_c2

/-- The unit sphere of `ℝ × E`. -/
abbrev Sph (E : Type) [NormedAddCommGroup E] : Type := {p : ℝ × E // p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The reflection `(t, x) ↦ (-t, x)` of the sphere. -/
def refl {E : Type} [NormedAddCommGroup E] (p : Sph E) : Sph E :=
  ⟨(-p.1.1, p.1.2), by simpa using p.2⟩

/-- The sphere modulo the reflection. -/
abbrev SphMod (E : Type) [NormedAddCommGroup E] : Type := Quot fun p q : Sph E => q = refl p

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∃ e : SphMod E ≃ₜ Metric.closedBall (0 : E) 1,
        (∀ p : Sph E, (e (Quot.mk _ p) : E) = p.1.2) ∧
        ∀ p : Sph E, refl p = p ↔ (e (Quot.mk _ p) : E) ∈ Metric.sphere (0 : E) 1) ∧
    ∀ n : ℕ, ∃ e : MulAction.orbitRel.Quotient (Fin n → ℤˣ) (Fin n → ℝ) ≃ₜ {y : Fin n → ℝ // ∀ i, 0 ≤ y i},
      (∀ x i, (e (Quotient.mk _ x)).1 i = x i ^ 2) ∧
      ∀ x : Fin n → ℝ, Nat.card (MulAction.stabilizer (Fin n → ℤˣ) x) = 2 ^ Nat.card {i // x i = 0} := by sorry

end OMA.S_mo_306964_c2
