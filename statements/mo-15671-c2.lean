-- corrects: mo-15671
import Mathlib

/-!
https://mathoverflow.net/questions/15671

A family of closed forms for formal series (no convergence restriction).
Concatenate the upper and lower parameter lists, add one lower parameter
1, and multiply the argument scales. The resulting series is characterized
uniquely by its normalized hypergeometric recurrence. The last identity
is the binomial example from the question.
-/
namespace OMA.S_mo_15671_c2

open PowerSeries
noncomputable section

def hadamard (f g : PowerSeries ℂ) : PowerSeries ℂ :=
  mk fun n => coeff n f * coeff n g

/-- Product of rising factorials over the parameter list. -/
def poch (A : List ℂ) (n : ℕ) : ℂ :=
  (A.map fun (a : ℂ) => ∏ k ∈ Finset.range n, (a + k)).prod

def factors (A : List ℂ) (n : ℕ) : ℂ :=
  (A.map fun (a : ℂ) => a + n).prod

/-- Lower parameters avoid the nonpositive integers. -/
def admissible (B : List ℂ) : Prop :=
  ∀ b ∈ B, ∀ n : ℕ, b + n ≠ 0

/-- Generalized hypergeometric series with argument zX. -/
def hyper (A B : List ℂ) (z : ℂ) : PowerSeries ℂ :=
  mk fun n => poch A n * z ^ n / (poch B n * (n.factorial : ℂ))

/-- Formal binomial expansion of (1-X)^a via falling factorials. -/
def binomialSeries (a : ℂ) : PowerSeries ℂ :=
  mk fun n => (∏ k ∈ Finset.range n, (a - k)) * (-1 : ℂ) ^ n / (n.factorial : ℂ)

def solves (A B : List ℂ) (z : ℂ) (f : PowerSeries ℂ) : Prop :=
  coeff 0 f = 1 ∧ ∀ n : ℕ,
    ((n : ℂ) + 1) * factors B n * coeff (n+1) f = z * factors A n * coeff n f

theorem main :
    (∀ (A B C D : List ℂ) (z w : ℂ), admissible B → admissible D →
      hadamard (hyper A B z) (hyper C D w) =
        hyper (A ++ C) (1 :: (B ++ D)) (z*w) ∧
      ∀ f : PowerSeries ℂ, solves (A ++ C) (1 :: (B ++ D)) (z*w) f ↔
        f = hadamard (hyper A B z) (hyper C D w)) ∧
    (∀ a b : ℂ, hadamard (binomialSeries a) (binomialSeries b) =
      hyper [-a, -b] [1] 1) := by
  sorry

end
end OMA.S_mo_15671_c2
