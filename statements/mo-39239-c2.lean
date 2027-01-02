-- corrects: mo-39239
import Mathlib

/-!
Does Fermat hold in non-standard models?, https://mathoverflow.net/questions/39239
Credit: @pankajarm
Partial answer, about two kinds of non-standard models. (1) In the ultrapower of ℕ by a non-principal ultrafilter, which is
a non-standard model of arithmetic, Fermat for a fixed exponent `n` holds if and only if it holds in ℕ; so it holds there
whenever `3 ∣ n` or `4 ∣ n`. (2) Without induction it can fail: one discretely ordered commutative semiring with subtraction
of smaller elements (the axioms PA⁻), in which division with remainder by every standard `m ≥ 1` also works, has for every
`n ≥ 1` elements `x, y, z ≥ 1` with `x ^ n + y ^ n = z ^ n`. Whether PA itself proves Fermat is left open here.
Remark: Shepherdson's models, mentioned in the comments, satisfy open induction; the model in (2) is not claimed to.
-/

namespace OMA.S_mo_39239_c2

/-- Fermat's statement for the exponent `n`, for elements `≥ 1` of an ordered semiring `M`. -/
def Fermat (M : Type) [CommSemiring M] [LinearOrder M] (n : ℕ) : Prop :=
  ∀ x y z : M, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ^ n + y ^ n ≠ z ^ n

/-- The ultrapower of `ℕ` by a non-principal ultrafilter on `ℕ`. -/
abbrev NatStar : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ

theorem main :
    (∀ n : ℕ, Fermat NatStar n ↔ Fermat ℕ n) ∧
    (∀ n : ℕ, n ≠ 0 → 3 ∣ n ∨ 4 ∣ n → Fermat NatStar n) ∧
    (∃ ω : NatStar, ∀ k : ℕ, (k : NatStar) < ω) ∧
    ∃ (M : Type) (_ : CommSemiring M) (_ : LinearOrder M) (_ : IsStrictOrderedRing M),
      (∀ a b : M, a ≤ b ↔ ∃ c, b = a + c) ∧
      (∀ a : M, 0 < a → 1 ≤ a) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ a : M, ∃ q r : M, a = m * q + r ∧ r < m) ∧
      ∀ n : ℕ, 1 ≤ n → ¬ Fermat M n := by sorry

end OMA.S_mo_39239_c2
