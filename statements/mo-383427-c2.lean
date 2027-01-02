-- corrects: mo-383427
import Mathlib

/-!
Weighted translation semigroup, https://mathoverflow.net/questions/383427
Credit: @pankajarm
Partial answer: p = 1, where no regularity of a is needed, only 1/a ∈ L¹(0,1). Let A f = -(a f)'
with domain {f ∈ L¹ : a f ∈ W^{1,1}, (a f)(0) = 0}, a subdomain of D(A_m). We prove that for every
s > 0 and h ∈ L¹ the equation s f - A f = h has exactly one solution f in the domain, that
s‖f‖₁ ≤ ‖h‖₁, and that the domain is dense in L¹. These are the hypotheses of the Hille-Yosida
theorem for A to generate a contraction C₀-semigroup on L¹; that last step is not formalized.
The case p > 1 is not covered.
-/

namespace OMA.S_mo_383427_c2

open MeasureTheory Set

/-- `f` lies in the domain and `(a f)' = g`, i.e. `A f = -g`: both are integrable on `(0,1)` and
`a f` is the primitive of `g` vanishing at `0`. -/
def InDomain (a f g : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ IntervalIntegrable g volume 0 1 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, a x * f x = ∫ y in (0 : ℝ)..x, g y

theorem main :
    ∀ a : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) →
      IntervalIntegrable (fun x => 1 / a x) volume 0 1 →
      (∀ s : ℝ, 0 < s → ∀ h : ℝ → ℝ, IntervalIntegrable h volume 0 1 →
        ∃ f : ℝ → ℝ, InDomain a f (fun x => h x - s * f x) ∧
          s * (∫ x in (0 : ℝ)..1, |f x|) ≤ ∫ x in (0 : ℝ)..1, |h x| ∧
          ∀ f₁ : ℝ → ℝ, InDomain a f₁ (fun x => h x - s * f₁ x) → EqOn f₁ f (Icc 0 1)) ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → ∀ ε : ℝ, 0 < ε →
        ∃ f₁ g₁ : ℝ → ℝ, InDomain a f₁ g₁ ∧ ∫ x in (0 : ℝ)..1, |f x - f₁ x| ≤ ε) := by sorry

end OMA.S_mo_383427_c2
