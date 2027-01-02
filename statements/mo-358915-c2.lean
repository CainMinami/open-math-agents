-- corrects: mo-358915
import Mathlib

/-!
How wealthy are canonical inner models?, https://mathoverflow.net/questions/358915
Credit: @pankajarm
On ω₁ (the ordinals below ω₁), from any diamond sequence d we get a family of diamond sequences
F X, indexed by all 2^ℵ₁ subsets X of ω₁, such that for X ≠ Y the sequences F X and F Y are
eventually different: F X a ≠ F Y a for every a above some countable ordinal. In particular they
never agree on a stationary set. So for every notion of sameness under which two sequences that are
the same must agree at unboundedly many places, one diamond gives 2^ℵ₁ different ones, in L too.
New against the previous edition, which shows only that they do not agree on a club.
This is a partial answer: notions of sameness that do not force such agreement (permutations of ω₁,
relative constructibility) are not treated. Coding pairs (A, X) is Yair Hayut's comment, where
disagreement is claimed on the non-trivial parts; the swap that makes all values differ is ours.
-/

namespace OMA.S_mo_358915_c2

/-- The set ω₁ of countable ordinals. -/
abbrev W := Set.Iio (Ordinal.omega 1 : Ordinal.{0})

/-- d is a diamond sequence. `IsStationary` is Mathlib's: it meets every closed cofinal set. -/
def Diamond (d : W → Set W) : Prop :=
  (∀ a, d a ⊆ Set.Iio a) ∧ ∀ A : Set W, IsStationary {a | A ∩ Set.Iio a = d a}

theorem main : ∀ d : W → Set W, Diamond d → ∃ F : Set W → W → Set W,
    (∀ X, Diamond (F X)) ∧
    (∀ X Y, X ≠ Y → ∃ c : W, ∀ a, c < a → F X a ≠ F Y a) ∧
    (∀ X Y, X ≠ Y → ¬ IsStationary {a | F X a = F Y a}) := by sorry

end OMA.S_mo_358915_c2
