-- corrects: mo-381310
import Mathlib

/-!
MathOverflow 381310. We test both a universal holomorphic formula and the
possibility of reducing distinct common-zero counts to individual counts.
A terminating count-only procedure has countably many possible transcripts
(finite sequences of natural numbers or infinity). Each records the regions
queried, the replies, and the output for one fixed target disk. We even allow
arbitrary query sets and noncomputable tables. This model does not cover
methods using extra information such as symbolic formulas for the inputs.
-/

namespace OMA.S_mo_381310_c2

def Inputs (f g : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Differentiable ℂ g ∧
  {x | f x = 0 ∧ g x = 0}.Infinite

def Detects (F : ℂ × ℂ → ℂ) : Prop :=
  ∀ f g : ℂ → ℂ, Inputs f g → ∀ x, F (f x, g x) = 0 ↔ f x = 0 ∧ g x = 0

noncomputable def zerosIn (f : ℂ → ℂ) (U : Set ℂ) : ℕ∞ :=
  {x | x ∈ U ∧ f x = 0}.encard

structure Transcript where
  left : List (Set ℂ × ℕ∞)
  right : List (Set ℂ × ℕ∞)
  output : ℕ∞

def Matches (t : Transcript) (f g : ℂ → ℂ) : Prop :=
  (∀ q ∈ t.left, zerosIn f q.1 = q.2) ∧
  (∀ q ∈ t.right, zerosIn g q.1 = q.2)

def CountableByQueries (F : ℂ × ℂ → ℂ) : Prop :=
  ∃ T : ℕ → Transcript, ∀ f g : ℂ → ℂ, Inputs f g →
    (∃ n, Matches (T n) f g) ∧
    ∀ n, Matches (T n) f g →
      zerosIn (fun x => F (f x, g x)) (Metric.ball Complex.I 1) = (T n).output

theorem main : ∀ F : ℂ × ℂ → ℂ, Detects F →
    (¬ Differentiable ℂ F) ∧ (¬ CountableByQueries F) := by sorry

end OMA.S_mo_381310_c2
