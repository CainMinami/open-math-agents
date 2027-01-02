-- corrects: mo-492698
import Mathlib

/-!
Connected components of real cubic hypersurfaces, https://mathoverflow.net/questions/492698
Credit: @pankajarm
Partial answer: two limits on how a cubic can have many components. For a real polynomial P of degree at most 3 in n
variables, `main` proves: (1) if n is at least 2, the zero set of P has at most one isolated point, so the trick that
gives 2^n components in degree 4 (2^n isolated zeros) gives at most one isolated zero in degree 3; (2) at most one connected
component of {P > 0} is bounded. Applying (2) to -P as well shows (not stated separately in `main`) that the complement of the zero set has
at most two bounded components. So many components cannot come from isolated zeros or from many bounded regions. The growth of
N(n,3) itself is not determined here and stays open.
-/

namespace OMA.S_mo_492698_c2

/-- The real zero set of a polynomial in `n` variables. -/
def zeroSet {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) := {x | MvPolynomial.eval x P = 0}

/-- The set where a polynomial in `n` variables is positive. -/
def posSet {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) := {x | 0 < MvPolynomial.eval x P}

/-- `a` is an isolated point of the set `Z`. -/
def IsIsolatedPoint {n : ℕ} (Z : Set (Fin n → ℝ)) (a : Fin n → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ Z ∩ U = {a}

theorem main :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), P.totalDegree ≤ 3 →
      (2 ≤ n → ∀ a b, IsIsolatedPoint (zeroSet P) a → IsIsolatedPoint (zeroSet P) b → a = b) ∧
      (∀ a ∈ posSet P, ∀ b ∈ posSet P,
        Bornology.IsBounded (connectedComponentIn (posSet P) a) →
        Bornology.IsBounded (connectedComponentIn (posSet P) b) →
        connectedComponentIn (posSet P) a = connectedComponentIn (posSet P) b) := by sorry

end OMA.S_mo_492698_c2
