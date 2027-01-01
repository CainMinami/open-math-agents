-- corrects: mo-323531
import Mathlib

/-!
MathOverflow 323531. A negative answer to the uniform rate question.

As in the source, start with a sequence satisfying both divergence hypotheses.
From its given crossing length estimates take the running minima of the lower
bounds and running maxima of the upper bounds. These are valid data fixed
before the rate is proposed. Even for these same four bounds, every proposed
decay factor fails eventually on some sequence satisfying all the hypotheses.
Thus no rule from general length estimates and qualitative divergence alone
works in general. This does not preclude rates for special sharper data.

Lengths bound the infimum of crossing lengths in each direction, since paths
with repeated detours cannot have a common finite upper bound.
-/

namespace OMA.S_mo_323531_c2
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

abbrev Curve (X : Type*) [TopologicalSpace X] := C(unitInterval, X)

/-- Extend the path to the real line, constantly beyond each endpoint. -/
noncomputable def extendCurve (c : Curve ℂ) (t : ℝ) : ℂ :=
  c (projIcc 0 1 zero_le_one t)

/-- Euclidean length with multiplicity, allowing infinite length. -/
noncomputable def curveLength (c : Curve ℂ) : ℝ≥0∞ :=
  eVariationOn (extendCurve c) univ

/-- The cumulative length of a rectifiable path defines its arc length measure. -/
noncomputable def arcLengthMeasure (c : Curve ℂ) (hc : curveLength c < ⊤) : Measure ℝ :=
  let hb : BoundedVariationOn (extendCurve c) univ := hc.ne
  let hv : Continuous (extendCurve c) := c.continuous.comp continuous_projIcc
  let F : StieltjesFunction ℝ :=
    { toFun := variationOnFromTo (extendCurve c) univ 0
      mono' := fun _ _ hxy =>
        variationOnFromTo.monotoneOn hb.locallyBoundedVariationOn (mem_univ _)
          (mem_univ _) (mem_univ _) hxy
      right_continuous' := fun _ =>
        hb.continuousWithinAt_variationOnFromTo_Ici hv.continuousWithinAt }
  F.measure

/-- Lebesgue area in real and imaginary coordinates. -/
noncomputable def planarArea : Measure (ℝ × ℝ) :=
  StieltjesFunction.id.measure.prod StieltjesFunction.id.measure

/-- The 2-modulus of a planar curve family. -/
noncomputable def curveModulus (Γ : Set (Curve ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ × ℝ → ℝ≥0∞) (_ : Measurable ρ)
    (_ : ∀ c ∈ Γ, ∀ hc : curveLength c < ⊤,
      1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ ((extendCurve c t).re, (extendCurve c t).im) ∂arcLengthMeasure c hc),
    ∫⁻ z, ρ z ^ 2 ∂planarArea

def rect (l h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc 0 l ∧ z.im ∈ Icc 0 h}

def verticalFamily (l h : ℝ) : Set (Curve ↥(rect l h)) :=
  {c | (c 0 : ℂ).im = 0 ∧ (c 1 : ℂ).im = h}

def horizontalFamily (l h : ℝ) : Set (Curve ↥(rect l h)) :=
  {c | (c 0 : ℂ).re = 0 ∧ (c 1 : ℂ).re = l}

def rectInclusion (l h : ℝ) : C(↥(rect l h), ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def imageFamily {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (Γ : Set (Curve X)) :
    Set (Curve ℂ) :=
  (fun c => f.comp c) '' Γ

/-- Geometric quasiconformal distortion with factor K. -/
def modulusDistortion (l h : ℝ) (f : C(↥(rect l h), ℂ)) (K : ℝ≥0) : Prop :=
  1 ≤ K ∧ ∀ Γ : Set (Curve ↥(rect l h)),
    curveModulus (imageFamily (rectInclusion l h) Γ) ≤
        (K : ℝ≥0∞) * curveModulus (imageFamily f Γ) ∧
    curveModulus (imageFamily f Γ) ≤
        (K : ℝ≥0∞) * curveModulus (imageFamily (rectInclusion l h) Γ)

noncomputable def dilatation (l h : ℝ) (f : C(↥(rect l h), ℂ)) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : modulusDistortion l h f K), (K : ℝ≥0∞)

/-- Lower and upper bounds on the infimal arc length for a joining family. -/
def lengthBounds (Γ : Set (Curve ℂ)) (L U : ℝ≥0) : Prop :=
  0 < L ∧ (L : ℝ≥0∞) ≤ (⨅ c : Γ, curveLength (c : Curve ℂ)) ∧
    (⨅ c : Γ, curveLength (c : Curve ℂ)) ≤ (U : ℝ≥0∞)

noncomputable def lower (a : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Finset.range (n+1)).inf' (by simp) a

noncomputable def upper (a : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Finset.range (n+1)).sup' (by simp) a

def hypotheses (l h : ℝ) (f : ℕ → C(↥(rect l h), ℂ))
    (Lv Uv Lh Uh : ℕ → ℝ≥0) : Prop :=
  (∀ n, Function.Injective (f n) ∧ ∃ K, modulusDistortion l h (f n) K) ∧
  Tendsto (fun n => dilatation l h (f n)) atTop (𝓝 ⊤) ∧
  Tendsto (fun n => curveModulus (imageFamily (f n) (verticalFamily l h))) atTop (𝓝 ⊤) ∧
  ∀ n, lengthBounds (imageFamily (f n) (verticalFamily l h)) (Lv n) (Uv n) ∧
    lengthBounds (imageFamily (f n) (horizontalFamily l h)) (Lh n) (Uh n)

theorem main :
    ∀ (l h : ℝ), 0 < l → 0 < h →
    ∀ (f : ℕ → C(↥(rect l h), ℂ)) (Lv Uv Lh Uh : ℕ → ℝ≥0),
    hypotheses l h f Lv Uv Lh Uh →
    ∀ b : ℕ → ℝ≥0, Tendsto b atTop (𝓝 0) →
    ∃ g : ℕ → C(↥(rect l h), ℂ),
      hypotheses l h g (lower Lv) (upper Uv) (lower Lh) (upper Uh) ∧
      ∀ᶠ n in atTop, (b n : ℝ≥0∞) * curveModulus (imageFamily (g n) (verticalFamily l h)) <
        curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h)) := by sorry

end OMA.S_mo_323531_c2
