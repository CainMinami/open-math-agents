-- corrects: mo-411878-c2
import Mathlib

/-!
MathOverflow source: https://mathoverflow.net/questions/411878/the-distribution-of-collision-stopping-time-in-2d-random-walk

The walk and its cylinder law are as in mo-411878-c2. The two diagonal coordinates
give a product of binomial coefficients for the probability of being together at
a fixed time. Dividing the resulting formal generating function by the return
generating function gives the first collision law. The coefficient recursion
below performs this division in increasing time order, using only the starting
point and explicit binomial coefficients. The law also includes the atom at
infinity. Collision occurs almost surely exactly when the starting coordinates
have the same parity.
-/

namespace OMA.S_mo_411878_c3
open MeasureTheory
open scoped ENNReal

abbrev Move := Fin 4 × Fin 4
abbrev Point := ℤ × ℤ

def step : Fin 4 → Point := ![(1,0), (-1,0), (0,1), (0,-1)]

def advance (x : Point) (d : Move) : Point :=
  x + (step d.2 - step d.1)

def gap (x : Point) (s : ℕ → Move) : ℕ → Point
  | 0 => x
  | n+1 => advance (gap x s n) (s n)

def firstHit (x : Point) (s : ℕ → Move) (n : ℕ) : Prop :=
  gap x s n = 0 ∧ ∀ k < n, gap x s k ≠ 0

def history (s : ℕ → Move) : ℕ → List Move
  | 0 => []
  | n+1 => s n :: history s n

/-- A binomial coefficient with an integer lower index. -/
def chooseInt (n : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 0 else n.choose k.toNat

/-- The number of length-`n` paired move sequences ending at gap zero. -/
def kernelCount (n : ℕ) (x : Point) : ℕ :=
  if (x.1 + x.2) % 2 = 0 then
    chooseInt (2*n) ((n : ℤ) + (x.1 + x.2)/2) *
      chooseInt (2*n) ((n : ℤ) + (x.1 - x.2)/2)
  else 0

noncomputable def kernel (n : ℕ) (x : Point) : ℝ≥0∞ :=
  ((16 : ℝ≥0∞)⁻¹)^n * kernelCount n x

/-- Coefficients of the quotient of the gap and return generating functions. -/
noncomputable def collisionMass (x : Point) (n : ℕ) : ℝ≥0∞ :=
  match n with
  | 0 => kernel 0 x
  | n+1 => kernel (n+1) x -
      ∑ j : Fin (n+1), collisionMass x j * kernel (n+1-j) 0
termination_by n
decreasing_by exact j.isLt

theorem main : ∀ (a b : ℤ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℕ → Move),
    (∀ l : List Move, MeasurableSet {ω | history (S ω) l.length = l} ∧
      μ {ω | history (S ω) l.length = l} = ((16 : ℝ≥0∞)⁻¹)^l.length) →
    (∀ n, μ {ω | firstHit (a,b) (S ω) n} = collisionMass (a,b) n) ∧
    (∀ z : ℝ≥0∞, z < 1 →
      (∑' n, collisionMass (a,b) n * z^n) =
        (∑' n, kernel n (a,b) * z^n) / (∑' n, kernel n 0 * z^n)) ∧
    μ {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} =
      (if (a+b) % 2 = 0 then 0 else 1) := by sorry

end OMA.S_mo_411878_c3
