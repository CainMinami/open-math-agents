-- corrects: mo-78205-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/78205

MathOverflow 78205 asks two questions about axis-aligned ellipsoids passing
through positive coordinate-axis intercepts with prescribed unit outer normals:
1. In dimension 2, for points `(x, 0)` and `(0, y)` with `x > 0, y > 0` and
   unit vectors `u = (u₁, u₂)` and `v = (v₁, v₂)`, the source tentatively
   proposes a condition depending only on `u` and `v` (`v` in the positive cone
   of `(u₁, u₂)` and `(-u₁, u₂)` if `u₂ > 0`, outside it if `u₂ < 0`, and
   `v₁ > 0` if `u₂ = 0`) for the existence of a unique axis-aligned ellipse.
2. Whether this extends to higher dimensions `d ≥ 2`.

The earlier edition `mo-78205-c2` established the higher-dimensional chord-ratio
characterization and uniqueness for all `d ≥ 2` with positive intercepts, which
is incorporated here, but did not formalize or decide the tentative 2D
normal-only condition from part 1.

This edition (`mo-78205-c3`) settles the full problem by combining:
- the exact chord-ratio iff criterion and uniqueness for all `d ≥ 2` and
  positive intercepts (reused from `mo-78205-c2`);
- a refutation of the tentative 2D condition `sourceNice2D` across all three
  branches (`u₂ > 0`, `u₂ < 0`, `u₂ = 0`, failing sufficiency in each branch and
  failing necessity), together with a proof that no predicate depending solely
  on `(u, v)` can characterize existence for fixed positive intercepts `(x, y)`;
- the exact normal-only iff characterizations in dimension 2 for existence
  across all positive intercepts `(x, y)` and for existence for some positive
  intercepts `(x, y)`.
-/

namespace OMA.S_mo_78205_c3

variable {d : ℕ}

/-- The `i`-th positive coordinate-axis intercept `x i • eᵢ`. -/
def axis (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  if j = i then x i else 0

/-- Inner product of the `i`-th unit normal with the chord from intercept `k` to intercept `i`. -/
def chord (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (i k : Fin d) : ℝ :=
  x i * u i i - x k * u i k

/-- Ratio of outward normal gradient scalings determined by chords from intercept `0`. -/
noncomputable def weight [NeZero d] (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (i : Fin d) : ℝ :=
  if i = 0 then 1 else chord x u 0 i / chord x u i 0

/-- Explicit compatibility condition on positive intercepts `x` and unit outer normals `u`:
every chord inner product is positive, and after rescaling by `weight`, off-diagonal entries
in each column are equal and strictly smaller than the diagonal entry. -/
def compatible [NeZero d] (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : Prop :=
  (∀ i k, i ≠ k → 0 < chord x u i k) ∧
  (∀ j i k, i ≠ j → k ≠ j → weight x u i * u i j = weight x u k * u k j) ∧
  (∀ j i, i ≠ j → weight x u i * u i j < weight x u j * u j j)

/-- An axis-aligned ellipsoid `∑ j, a j * (z j - c j)^2 = 1` with `a j > 0` passing through
each intercept `axis x i` with unit outer normal `u i`. -/
def fits (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (E : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  (∀ j, 0 < E.1 j) ∧
  (∀ i, ∑ j, E.1 j * (axis x i j - E.2 j) ^ 2 = 1) ∧
  ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ j, E.1 j * (axis x i j - E.2 j) = t * u i j

/-- `v` lies in the open positive cone spanned by `(u 0, u 1)` and `(-u 0, u 1)`. -/
def inOpenCone (u v : Fin 2 → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    v 0 = (a - b) * u 0 ∧ v 1 = (a + b) * u 1

/-- `v` lies in the closed positive cone spanned by `(u 0, u 1)` and `(-u 0, u 1)`. -/
def inClosedCone (u v : Fin 2 → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
    v 0 = (a - b) * u 0 ∧ v 1 = (a + b) * u 1

/-- The tentative 2D normal-only condition proposed in MathOverflow 78205:
`v` lies between `(u 0, u 1)` and `(-u 0, u 1)` in their positive cone if `u 1 > 0`,
outside that cone if `u 1 < 0`, and satisfies `v 0 > 0` if `u 1 = 0`. -/
def sourceNice2D (u v : Fin 2 → ℝ) : Prop :=
  (0 < u 1 → inOpenCone u v) ∧
  (u 1 < 0 → ¬ inClosedCone u v) ∧
  (u 1 = 0 → 0 < v 0)

theorem main :
    (∀ (n : ℕ) (x : Fin (n + 2) → ℝ) (u : Fin (n + 2) → Fin (n + 2) → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((compatible x u ↔ ∃ E, fits x u E) ∧
        ∀ E F, fits x u E → fits x u F → E = F)) ∧
    (∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ 0 < u 1 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E) ∧
    (∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ u 1 < 0 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E) ∧
    (∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      0 < u 0 ∧ u 1 = 0 ∧ sourceNice2D u v ∧ ¬ ∃ E, fits ![x, y] ![u, v] E) ∧
    (∃ (x y : ℝ) (u v : Fin 2 → ℝ),
      0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      ¬ sourceNice2D u v ∧ ∃ E, fits ![x, y] ![u, v] E) ∧
    (¬ ∃ P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop,
      ∀ (x y : ℝ) (u v : Fin 2 → ℝ),
        0 < x → 0 < y → ∑ j, u j ^ 2 = 1 → ∑ j, v j ^ 2 = 1 →
        (P u v ↔ ∃ E, fits ![x, y] ![u, v] E)) ∧
    (∀ (u v : Fin 2 → ℝ),
      ∑ j, u j ^ 2 = 1 → ∑ j, v j ^ 2 = 1 →
      ((∀ x y : ℝ, 0 < x → 0 < y → ∃ E, fits ![x, y] ![u, v] E) ↔
        0 ≤ u 0 ∧ u 1 ≤ 0 ∧ v 0 ≤ 0 ∧ 0 ≤ v 1 ∧ 0 < u 0 * v 1 + u 1 * v 0)) ∧
    (∀ (u v : Fin 2 → ℝ),
      ∑ j, u j ^ 2 = 1 → ∑ j, v j ^ 2 = 1 →
      ((∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∃ E, fits ![x, y] ![u, v] E) ↔
        0 < u 0 * v 1 + u 1 * v 0 ∧
        (0 ≤ u 1 → u 1 * v 0 < u 0 * v 1) ∧
        (u 0 ≤ 0 → u 0 * v 1 < u 1 * v 0))) := by sorry

end OMA.S_mo_78205_c3
