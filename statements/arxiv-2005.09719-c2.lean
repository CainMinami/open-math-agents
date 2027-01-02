-- corrects: arxiv-2005.09719
import Mathlib

/-!
# Balance constants of convex sets in finite Weyl groups

Source: Christian Gaetz and Yibo Gao, *Balance constants for Coxeter groups*,
https://arxiv.org/abs/2005.09719v2, Section 1.3, Conjecture 1.2.

Quote: "Let W be any finite Weyl group and C ⊆ W a convex set which is not a singleton. Then
b(C) ≥ 1/3." For a reflection `t`, `δ_C(t)` is the proportion of `w ∈ C` with `ℓ(wt) < ℓ(w)`, and
`b(C)` is the maximum over `t` of `min(δ_C(t), 1 - δ_C(t))`.

**What was wrong.** The previous version stated Lemma 3.9, a fact on finite posets that the paper
proves. It contained no Coxeter group and no balance constant.

**What changed.** `main` is now Conjecture 1.2.

Notes.
* A finite Weyl group is a finite crystallographic Coxeter group (Section 2.1), that is, a finite
  Coxeter group whose numbers `m(s, s')` for `s ≠ s'` are `2`, `3`, `4` or `6`.
* Convex means left convex, the convention of Section 2.1: `C` contains every element on a shortest
  path, in the left Cayley graph, between two of its elements. The distance from `u` to `v` in this
  graph is `ℓ(v u⁻¹)`.
* `C` has at least two elements. The empty set is excluded, since `δ_C` is not defined for it.
* The number of reflections is finite, so `b(C) ≥ 1/3` says that some reflection `t` satisfies
  `1/3 ≤ δ_C(t) ≤ 2/3`. This is written without division.
* For the symmetric groups this is the 1/3-2/3 Conjecture on finite posets.
-/

namespace OMA.S_arxiv_2005_09719_c2

/-- `C` is convex for the distance `ℓ(v u⁻¹)` of the left Cayley graph. -/
def IsLeftConvex {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (C : Finset W) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ x : W,
    cs.length (x * u⁻¹) + cs.length (v * x⁻¹) = cs.length (v * u⁻¹) → x ∈ C

/-- The elements of `C` that have `t` as a right inversion. -/
noncomputable def withInversion {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (C : Finset W) (t : W) : Finset W :=
  C.filter fun w => cs.length (w * t) < cs.length w

/-- Conjecture 1.2 of arXiv:2005.09719. -/
theorem main :
    ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
      (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
      ∀ C : Finset W, 2 ≤ C.card → IsLeftConvex cs C →
        ∃ t : W, cs.IsReflection t ∧
          C.card ≤ 3 * (withInversion cs C t).card ∧
          3 * (withInversion cs C t).card ≤ 2 * C.card := by
  sorry

end OMA.S_arxiv_2005_09719_c2
