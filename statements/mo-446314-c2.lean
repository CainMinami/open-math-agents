-- corrects: mo-446314
import Mathlib

/-!
# Direct domination of simple temporal point processes

MathOverflow 446314. The canonical coordinates are successive times on (0,∞),
with zeros after the last point if there are finitely many. Regularity includes
local finiteness. The natural history strictly before t is the sequence stopped
before t, with the same padding. Testing the compensator against every nonnegative
Borel function of time and this history expresses the conditional intensity in
the natural filtration. The question takes determination of the law by this
intensity as given (Daley and Vere-Jones, Vol. I, Proposition 7.2.IV).
Only the lower law needs this uniqueness. Rates need no uniform bound.

The joint probability law must have both specified marginals and simultaneous
inclusion of the actual points over the entire half-line.
-/

namespace OMA.S_mo_446314_c2

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

abbrev Times := ℕ → ℝ
abbrev Rate := ℝ × Times → ℝ≥0
abbrev Test := ℝ × Times → ℝ≥0∞

def Regular (x : Times) : Prop :=
  (∀ n, 0 ≤ x n) ∧
  (∀ n, 0 < x n → ∀ i < n, 0 < x i ∧ x i < x n) ∧
  ∀ T : ℝ, ∃ n : ℕ, ∀ i ≥ n, 0 < x i → T < x i

def past (x : Times) (t : ℝ) : Times := fun i => if x i < t then x i else 0

def Included (x y : Times) : Prop :=
  ∀ i, 0 < x i → ∃ j, y j = x i

def jumps (F : Test) (x : Times) : ℝ≥0∞ :=
  ∑' i, if 0 < x i then F (x i, past x (x i)) else 0

def compensator (r : Rate) (F : Test) (x : Times) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), F (t, past x t) * r (t, past x t)

def HasIntensity (P : Measure Times) (r : Rate) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, Regular x) ∧
  ∀ F : Test, Measurable F →
    (∫⁻ x, jumps F x ∂P) = ∫⁻ x, compensator r F x ∂P

def Ordered (a b : Rate) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x y, Regular x → Regular y →
    Included (past x t) (past y t) → a (t, past x t) ≤ b (t, past y t)

theorem main :
    ∀ (P Q : Measure Times) (a b : Rate), Measurable a → Measurable b →
    HasIntensity P a → HasIntensity Q b →
    (∀ R : Measure Times, HasIntensity R a → R = P) →
    Ordered a b →
    ∃ π : Measure (Times × Times), IsProbabilityMeasure π ∧
      π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      ∀ᵐ z ∂π, Included z.1 z.2 := by sorry

end
end OMA.S_mo_446314_c2
