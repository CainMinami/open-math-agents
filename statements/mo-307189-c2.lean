-- corrects: mo-307189
import Mathlib

/-!
For the question at https://mathoverflow.net/questions/307189 we distinguish
eventual positivity from positivity in the limit. Nonconstancy is expressed
by a nonconstant germ at a regular point, ignoring isolated redefinitions.
The two complementary limits use proximity divided by the standard T at infinity.
In particular the lower limit of normalized proximity is the deficiency.
-/

namespace OMA.S_mo_307189_c2
open Filter Topology ValueDistribution MeromorphicOn

/-- Divisor counting preimages with multiplicities, including poles for infinity. -/
noncomputable def fiberDivisor (f : ℂ → ℂ) (a : WithTop ℂ) : Function.locallyFinsuppWithin (Set.univ : Set ℂ) ℤ :=
  a.recTopCoe (divisor f Set.univ)⁻ (fun b => (divisor (f · - b) Set.univ)⁺)

theorem main : ∀ f : ℂ → ℂ, Meromorphic f →
    (∃ z, AnalyticAt ℂ f z ∧ ¬ EventuallyConst f (𝓝[≠] z)) →
    ∀ a : WithTop ℂ,
    let n := fun r => logCounting f a r / characteristic f ⊤ r
    let m := fun r => proximity f a r / characteristic f ⊤ r
    ((∀ᶠ r in atTop, 0 < n r) ↔ fiberDivisor f a ≠ 0) ∧
    0 ≤ liminf n atTop ∧ limsup n atTop ≤ 1 ∧
    limsup n atTop = 1 - liminf m atTop ∧
    liminf n atTop = 1 - limsup m atTop ∧
    (∀ L : ℝ, Tendsto n atTop (𝓝 L) ↔ Tendsto m atTop (𝓝 (1 - L))) ∧
    ((∃ L : ℝ, 0 < L ∧ Tendsto n atTop (𝓝 L)) ↔
      ∃ d : ℝ, d < 1 ∧ Tendsto m atTop (𝓝 d)) := by sorry

end OMA.S_mo_307189_c2
