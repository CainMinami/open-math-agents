-- corrects: mo-343669
import Mathlib

/-!
Differential graded Lie algebra over an ordinary Lie algebra, https://mathoverflow.net/questions/343669
Credit: @pankajarm
A definition and what it unpacks to, over a field of characteristic `0` and for cohomological `ℤ`-gradings. A dg Lie algebra `L`
over `𝔤` is taken to be `L` with a dg Lie morphism `p : L → 𝔤`, where `𝔤` sits in degree `0` with zero differential (the
over-category reading). (1) A linear map `p` is such a morphism exactly when it kills every `Lⁱ` with `i ≠ 0`, kills `d(L⁻¹)` and
`[Lⁱ, L⁻ⁱ]` for `i ≠ 0`, and preserves brackets on `L⁰`. (2) If `Lⁱ = 0` for `i > 0`, then `H⁰(L) = L⁰ / d(L⁻¹)` is a Lie algebra
and the structures of a dg Lie algebra over `𝔤` on `L` are exactly the Lie algebra maps `H⁰(L) → 𝔤`.
Whether this definition is written down somewhere, as the question asks, is not answered; other readings of "over" exist.
-/

namespace OMA.S_mo_343669_c2

/-- A differential graded Lie algebra structure on a vector space `L`, graded by the subspaces `gr i`, with `d` of degree `1`. -/
structure DGLie (K L : Type) [Field K] [AddCommGroup L] [Module K L] where
  gr : ℤ → Submodule K L
  br : L →ₗ[K] L →ₗ[K] L
  d : L →ₗ[K] L
  internal : DirectSum.IsInternal gr
  br_mem : ∀ i j, ∀ x ∈ gr i, ∀ y ∈ gr j, br x y ∈ gr (i + j)
  d_mem : ∀ i, ∀ x ∈ gr i, d x ∈ gr (i + 1)
  d_d : ∀ x, d (d x) = 0
  skew : ∀ i j, ∀ x ∈ gr i, ∀ y ∈ gr j, br x y = -((-1 : K) ^ (i * j) • br y x)
  jacobi : ∀ i j, ∀ x ∈ gr i, ∀ y ∈ gr j, ∀ z,
    br x (br y z) = br (br x y) z + (-1 : K) ^ (i * j) • br y (br x z)
  leibniz : ∀ i, ∀ x ∈ gr i, ∀ y, d (br x y) = br (d x) y + (-1 : K) ^ i • br x (d y)

/-- `p : L → 𝔤` is a morphism of dg Lie algebras, for an ordinary Lie algebra `𝔤` placed in degree `0` with zero differential:
it respects degrees, brackets and differentials. Then `(L, p)` is a dg Lie algebra over `𝔤`. -/
def IsOver {K L : Type} [Field K] [AddCommGroup L] [Module K L] (D : DGLie K L)
    {g : Type} [LieRing g] [LieAlgebra K g] (p : L →ₗ[K] g) : Prop :=
  (∀ i, ∀ x ∈ D.gr i, p x ∈ (if i = 0 then ⊤ else ⊥ : Submodule K g)) ∧
  (∀ x y, p (D.br x y) = ⁅p x, p y⁆) ∧
  ∀ x, p (D.d x) = (0 : g →ₗ[K] g) (p x)

theorem main : ∀ (K L : Type) [Field K] [CharZero K] [AddCommGroup L] [Module K L] (D : DGLie K L),
    (∀ (g : Type) [LieRing g] [LieAlgebra K g] (p : L →ₗ[K] g),
      IsOver D p ↔
        (∀ i ≠ 0, ∀ x ∈ D.gr i, p x = 0) ∧
        (∀ x ∈ D.gr (-1), p (D.d x) = 0) ∧
        (∀ i ≠ 0, ∀ x ∈ D.gr i, ∀ y ∈ D.gr (-i), p (D.br x y) = 0) ∧
        (∀ x ∈ D.gr 0, ∀ y ∈ D.gr 0, p (D.br x y) = ⁅p x, p y⁆)) ∧
    ((∀ i > 0, D.gr i = ⊥) →
      ∃ (H : Type) (_ : LieRing H) (_ : LieAlgebra K H) (q : L →ₗ[K] H), IsOver D q ∧
        (∀ h : H, ∃ x ∈ D.gr 0, q x = h) ∧
        (∀ x ∈ D.gr 0, q x = 0 ↔ ∃ y ∈ D.gr (-1), D.d y = x) ∧
        ∀ (g : Type) [LieRing g] [LieAlgebra K g] (p : L →ₗ[K] g),
          IsOver D p ↔ ∃! f : H →ₗ⁅K⁆ g, ∀ x, f (q x) = p x) := by sorry

end OMA.S_mo_343669_c2
