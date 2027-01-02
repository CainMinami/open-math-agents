-- corrects: mo-419222
import Mathlib

/-!
MathOverflow 419222. Pointwise absolute sums bounded by one still do not
suffice for interchange. A summable bound on the individual sup norms does.
-/
namespace OMA.S_mo_419222_c2

open Filter
open scoped ComplexOrder

noncomputable abbrev Bounded := lp (fun _ : NNReal => ℂ) ⊤

def IsBanachLimit (L : Bounded →L[ℂ] ℂ) : Prop :=
  (∀ f : Bounded, ∀ z : ℂ, Tendsto f atTop (nhds z) → L f = z) ∧
  (∀ f : Bounded, (∀ t, 0 ≤ f t) → 0 ≤ L f) ∧
  (∀ (a : NNReal) (f g : Bounded), (∀ t, g t = f (t + a)) → L g = L f)

theorem main : ∀ L : Bounded →L[ℂ] ℂ, IsBanachLimit L →
    (∃ f : ℕ → Bounded,
      (∀ t, HasSum (fun n => f n t) ((1 : Bounded) t)) ∧
      (∀ t, HasSum (fun n => ‖f n t‖) 1) ∧
      HasSum (fun n => L (f n)) 0 ∧
      ¬ HasSum (fun n => L (f n)) (L 1)) ∧
    (∀ (f : ℕ → Bounded) (g : ℕ → ℝ), Summable g →
      (∀ n t, ‖f n t‖ ≤ g n) →
      ∃ F : Bounded, (∀ t, HasSum (fun n => f n t) (F t)) ∧
        HasSum (fun n => L (f n)) (L F)) := by sorry

end OMA.S_mo_419222_c2
