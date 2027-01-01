-- corrects: mo-345594
import Mathlib

/-!
The family represents exp(-tT) for nonnegative time. The graph of T is defined
by the strong right derivative, so its domain need not be the whole space.
For the sequence example T multiplies coordinate n by n, with a stationary
zeroth mode and arbitrarily large rates on the other modes.
-/
namespace OMA.S_mo_345594_c2
open Set MeasureTheory
open scoped ZeroAtInfty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsC0 (S : ℝ → E →L[ℝ] E) : Prop :=
  (∀ x, S 0 x = x) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) ∧
  (∀ x, ContinuousOn (fun t => S t x) (Ici 0))

def Solves (S : ℝ → E →L[ℝ] E) (u v : E) : Prop :=
  HasDerivWithinAt (fun t => S t u) (-v) (Ici 0) 0

noncomputable def potential (S : ℝ → E →L[ℝ] E) (v : E) : E :=
  ∫ t in Ioi (0 : ℝ), S t v

def InvertsAt (S : ℝ → E →L[ℝ] E) (v : E) : Prop :=
  IntegrableOn (fun t => S t v) (Ioi 0) ∧ Solves S (potential S v) v

abbrev SeqSpace := C₀(ℕ, ℝ)

theorem main :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (S : ℝ → X →L[ℝ] X), IsC0 S → ∀ v : X,
      (∃ M a : ℝ, a < 0 ∧ ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ M * Real.exp (a * t)) →
      InvertsAt S v) ∧
    (∃ S : ℝ → SeqSpace →L[ℝ] SeqSpace, IsC0 S ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x n, S t x n = Real.exp (-(n : ℝ) * t) * x n) ∧
      ∀ v : SeqSpace, v 0 = 0 → InvertsAt S v ∧
        ∀ n : ℕ, (n : ℝ) * potential S v n = v n) := by sorry

end OMA.S_mo_345594_c2
