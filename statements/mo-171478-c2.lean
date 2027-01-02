-- corrects: mo-171478
import Mathlib

/-!
# Non-surjective strictly monotone continuous bounded operator without coercivity (MO 171478)

Source: https://mathoverflow.net/questions/171478
Credit: @yhay81

The parent statement `mo-171478` only asked for a weakly monotone (`0 ≤ ⟪f x - f y, x - y⟫`)
continuous bounded-on-balls map `f : H → H` that is neither coercive nor surjective, which
was trivially witnessed by the constant zero map `f = 0` on `ℝ`.

This corrected edition rules out the trivial constant-map witness by requiring strict
monotonicity (`∀ x y, x ≠ y → 0 < inner ℝ (f x - f y) (x - y)`), which in particular
forces `f` to be injective and non-constant, while remaining continuous, bounded on balls,
non-coercive, and non-surjective (witnessed by `f = Real.arctan` on `ℝ`).

Not covered: the Browder-Minty surjectivity theorem itself (which shows coercivity is
sufficient for surjectivity of demicontinuous monotone operators).
-/

namespace OMA.S_mo_171478_c2

def boundedOnBalls {H : Type} [NormedAddCommGroup H] (f : H → H) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ x : H, ‖x‖ ≤ R → ‖f x‖ ≤ M

def coercive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → H) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, ∀ x : H, R ≤ ‖x‖ → B ≤ inner ℝ (f x) x / ‖x‖

theorem main :
    ∃ (H : Type) (normed : NormedAddCommGroup H),
      letI := normed
      ∃ innerSpace : InnerProductSpace ℝ H,
      letI := innerSpace
      ∃ _ : CompleteSpace H, ∃ f : H → H,
        boundedOnBalls f ∧ Continuous f ∧
        (∀ x y : H, x ≠ y → 0 < inner ℝ (f x - f y) (x - y)) ∧
        ¬ coercive f ∧ ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_171478_c2
