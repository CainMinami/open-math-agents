-- corrects: mo-457190
import Mathlib

/-!
# A rank-one criterion for weak product closure
https://mathoverflow.net/questions/457190

Choose two members at parameter zero. Their products must lie in the
image of f 0. Transport this product table to each parameter a.
All two-by-two minors must vanish, and at a nonzero pivot the column
and row must be scaled family members with compatible scales.
This tests only unary family membership and scalar identities, with
no unknown binary operation. No continuity in the input is needed.
-/

namespace OMA.S_mo_457190_c2

noncomputable def table (f : ℝ → ℝ → ℝ) (b c a x y : ℝ) : ℝ :=
  f a (Function.invFun (f 0) (f b x * f c y))

def RankOne (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y u v, T x y * T u v = T x v * T u y) ∧
  ∃ u v : ℝ, T u v ≠ 0

def Matches (f : ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v, T u v ≠ 0 → ∃ r s : ℝ, r * s = T u v ∧
    (∃ d, ∀ x, T x v = f d x * s) ∧
    (∃ e, ∀ y, T u y = r * f e y)

theorem main : ∀ f : ℝ → ℝ → ℝ, (∀ a, StrictMono (f a)) →
    (∀ x, Continuous (fun a => f a x)) →
    ((∃ (p q : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
        ∀ a x y, f a (F x y) = f (p a) x * f (q a) y) ↔
      ∃ b c : ℝ, (∀ x y, f b x * f c y ∈ Set.range (f 0)) ∧
        ∀ a, RankOne (table f b c a) ∧ Matches f (table f b c a)) := by sorry

end OMA.S_mo_457190_c2
