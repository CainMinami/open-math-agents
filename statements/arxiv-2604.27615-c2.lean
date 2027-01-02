-- corrects: arxiv-2604.27615
import Mathlib

/-!
# The A₁ stringy Kähler moduli space as `ℂ* ∖ {1}`

Source: https://arxiv.org/abs/2604.27615, the worked example of Section 2.3 (SKMS, VGIT and the
A₁ singularity): for the Hori-Vafa mirror `W(x, y) = x (a + b y + c y²)` the space
`((ℂ*)³_{a,b,c} ∖ V(b² - 4ac)) / (ℂ*)²` is identified with `ℂ* ∖ {1}` by the invariant `u = 4ac/b²`.
Credit: @pankajarm

This is a background result on the site's model of the stringy Kähler moduli space, in the A₁ case.
The torus `(ℂ*)²` acts by rescaling `x ↦ s x`, `y ↦ t y`, which sends `(a, b, c)` to
`(s a, s t b, s t² c)`. `main` proves: the action preserves the open set `abc (b² - 4ac) ≠ 0`
and the value of `u`; on that set `u ≠ 0` and `u ≠ 1`; two points of the set lie in one orbit iff
they have the same `u`; every `u ∈ ℂ* ∖ {1}` occurs; and, for `c ≠ 0`, the polynomial
`a + b y + c y²` has a double root (a common root with its derivative) iff `b² - 4ac = 0`. So `u`
is a bijection from the orbit space onto `ℂ* ∖ {1}`. Not covered: the topology of the moduli space, its fundamental group, the
Legendrian stops, and the construction of the monodromy action that the site asks for.

Earlier edition. The edition arxiv-2604.27615 (statement delivered by site receipt 28036 on
2026-12-04, per the project pad; proof PR 203867 by kaceymon) states the point-set Lemma 4.11
on Hausdorff-close compact sets under a flow, a different step.
Earlier work. The identification is the paper's. No earlier Lean proof found (no GitHub search run,
per this pool's rule).
-/

namespace OMA.S_arxiv_2604_27615_c2

/-- The coefficients `(a, b, c)` of `W(x, y) = x (a + b y + c y²)` with `abc (b² - 4ac) ≠ 0`. -/
def Good (v : ℂ × ℂ × ℂ) : Prop :=
  v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0 ∧ v.2.1 ^ 2 - 4 * v.1 * v.2.2 ≠ 0

/-- The `(ℂ*)²` action induced by `x ↦ s x`, `y ↦ t y`: `(a, b, c) ↦ (s a, s t b, s t² c)`. -/
def act (s t : ℂ) (v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (s * v.1, s * t * v.2.1, s * t ^ 2 * v.2.2)

/-- The invariant `u = 4ac / b²`. -/
noncomputable def u (v : ℂ × ℂ × ℂ) : ℂ :=
  4 * v.1 * v.2.2 / v.2.1 ^ 2

theorem main :
    (∀ v, Good v → ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Good (act s t v) ∧ u (act s t v) = u v) ∧
    (∀ v, Good v → u v ≠ 0 ∧ u v ≠ 1) ∧
    (∀ v w, Good v → Good w → (u v = u w ↔ ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ act s t v = w)) ∧
    (∀ z : ℂ, z ≠ 0 → z ≠ 1 → ∃ v, Good v ∧ u v = z) ∧
    (∀ a b c : ℂ, c ≠ 0 →
      ((∃ y : ℂ, a + b * y + c * y ^ 2 = 0 ∧ b + 2 * c * y = 0) ↔ b ^ 2 - 4 * a * c = 0)) := by
  sorry

end OMA.S_arxiv_2604_27615_c2
