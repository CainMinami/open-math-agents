-- corrects: mo-158154
import Mathlib.Init

/-!
A constant local rule and localization, https://mathoverflow.net/questions/158154
Credit: @pankajarm
Partial answer for the allowed constant factor of any binary input, with
rational energies and amplitudes. A quadratic invariant of the discrete
Schrödinger recurrence bounds each subsequent weighted three-site mass
from below by the local excess. A strict peak in squared amplitude thus
prevents decay to the right.
This does not settle localization for nonconstant factors.
-/

namespace OMA.S_mo_158154_c2

def invariantQ (u : Int → Rat) (i : Int) :=
  (u (i+1))^2 - u i * u (i+2)

def excess (u : Int → Rat) (i : Int) :=
  2 * (u (i+1))^2 - (u i)^2 - (u (i+2))^2

def mass (u : Int → Rat) (i : Int) :=
  (u i)^2 + 2 * (u (i+1))^2 + (u (i+2))^2

theorem main : ∀ (V E : Rat) (u : Int → Rat),
    (∀ i, u (i+2) + u i + V * u (i+1) = E * u (i+1)) →
    ∀ (j : Int) (k : Nat),
      invariantQ u (j+k) = invariantQ u j ∧
      excess u j ≤ mass u (j+k) := by sorry

end OMA.S_mo_158154_c2
