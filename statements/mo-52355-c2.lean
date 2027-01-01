-- corrects: mo-52355
import Mathlib

/-!
# 有理函数的组合非负性

https://mathoverflow.net/questions/52355

将“正确”具体化为保留原候选的全部正例并作最小的半环扩张。
允许约分前的表示恰好给出这个扩张。任何这样的半环都被迫接纳
某些带负系数的多项式。所得非负性严格强于在非负实轴上各有定义处非负。
-/

namespace OMA.S_mo_52355_c2
open Polynomial

def good (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

noncomputable def embed : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

def reduced (f : RatFunc ℚ) : Prop :=
  ∃ p q : ℤ[X], good p ∧ good q ∧ q ≠ 0 ∧ IsRelPrime p q ∧ f = embed p / embed q

def positiveFraction (f : RatFunc ℚ) : Prop :=
  ∃ p q : ℤ[X], good p ∧ good q ∧ q ≠ 0 ∧ f = embed p / embed q

/-- 在任一分母不消失的表示中检验，涵盖可去奇点。 -/
def pointwise (f : RatFunc ℚ) : Prop :=
  ∀ u v : ℚ[X], v ≠ 0 →
    f = algebraMap ℚ[X] (RatFunc ℚ) u / algebraMap ℚ[X] (RatFunc ℚ) v →
    ∀ a : ℝ, 0 ≤ a → aeval a v ≠ 0 → 0 ≤ aeval a u / aeval a v

theorem main :
    (∃ S : Subsemiring (RatFunc ℚ), (∀ f, f ∈ S ↔ positiveFraction f) ∧
      (∀ f, reduced f → f ∈ S) ∧
      (∀ T : Subsemiring (RatFunc ℚ), (∀ f, reduced f → f ∈ T) → S ≤ T)) ∧
    (∀ T : Subsemiring (RatFunc ℚ), (∀ f, reduced f → f ∈ T) →
      ∃ p : ℤ[X], embed p ∈ T ∧ ¬ good p ∧ ¬ reduced (embed p)) ∧
    (∀ f, positiveFraction f → positiveFraction f⁻¹) ∧
    (∀ f, positiveFraction f → positiveFraction (-f) → f = 0) ∧
    (∀ f, positiveFraction f → pointwise f) ∧
    (∃ f, pointwise f ∧ ¬ positiveFraction f) := by sorry

end OMA.S_mo_52355_c2
