-- corrects: arxiv-2102.07529
import Mathlib

/-!
# Canonical generators diagonalize the Bar-Natan Frobenius algebra

Source: https://arxiv.org/abs/2102.07529
Credit: @pankajarm; Taketo Sano (the paper); the canonical-generator idea goes back to Lee, Bar-Natan and Turner.

Background result. The Bar-Natan algebra `A = ℤ[X]/(X² - X)` (the case `h = 1`) is modelled as coefficient
vectors `u : Fin 2 → ℤ` (`u 0` of `1`, `u 1` of `X`), `A ⊗ A` as `Fin 2 → Fin 2 → ℤ`. With `a = X`,
`b = X - 1`: `{a, b}` is a `ℤ`-basis, `a² = a`, `b² = -b`, `ab = 0`, `Δa = a ⊗ a`, `Δb = b ⊗ b`, the merge
map `m` restricts to multiplication on pure tensors, and `ker m` is exactly the span of `a ⊗ b` and `b ⊗ a`.
This is the algebra behind the splitting into canonical cells; the conjectured spatial lift of the quantum
filtration and the refinement of the `s`-invariant are not covered.
-/

namespace OMA.S_arxiv_2102_07529_c2

/-- Product in `A`: `(u₀ + u₁X)(v₀ + v₁X)` with `X² = X`. -/
def mul (u v : Fin 2 → ℤ) : Fin 2 → ℤ := ![u 0 * v 0, u 0 * v 1 + u 1 * v 0 + u 1 * v 1]

/-- The merge map `m : A ⊗ A → A`. -/
def merge (t : Fin 2 → Fin 2 → ℤ) : Fin 2 → ℤ := ![t 0 0, t 0 1 + t 1 0 + t 1 1]

/-- The split map: `Δ1 = 1 ⊗ X + X ⊗ 1 - 1 ⊗ 1`, `ΔX = X ⊗ X`. -/
def split (u : Fin 2 → ℤ) : Fin 2 → Fin 2 → ℤ :=
  fun i j => u 0 * ![![-1, 1], ![1, 0]] i j + u 1 * ![![0, 0], ![0, 1]] i j

/-- The pure tensor `u ⊗ v`. -/
def tens (u v : Fin 2 → ℤ) : Fin 2 → Fin 2 → ℤ := fun i j => u i * v j

/-- The canonical generator `a = X`. -/
def ga : Fin 2 → ℤ := ![0, 1]

/-- The canonical generator `b = X - 1`. -/
def gb : Fin 2 → ℤ := ![-1, 1]

theorem main :
    (mul ga ga = ga ∧ mul gb gb = -gb ∧ mul ga gb = 0) ∧
    split ga = tens ga ga ∧ split gb = tens gb gb ∧
    (∀ u v : Fin 2 → ℤ, merge (tens u v) = mul u v) ∧
    (∀ u : Fin 2 → ℤ, ∃! p : ℤ × ℤ, u = p.1 • ga + p.2 • gb) ∧
    (∀ t : Fin 2 → Fin 2 → ℤ,
      merge t = 0 ↔ ∃ p q : ℤ, t = p • tens ga gb + q • tens gb ga) := by
  sorry

end OMA.S_arxiv_2102_07529_c2
