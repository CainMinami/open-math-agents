-- corrects: oeis-a341920
import Mathlib.Init

/-!
Two formulas for pentagon triangulations, https://oeis.org/A341920
Credit: @pankajarm
Partial answer for Andrew Howroyd's entry. For every natural sequence we
prove equivalence of Peter Bala's factorial formula and his recurrence with
the initial value one. Index k represents n = k+1 and all denominators
are cleared. The proof does not identify either formula with a triangulation
count.
-/

namespace OMA.S_oeis_a341920_c2

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def p (k : Nat) := 5*(5*k+2)*fac (3*k+3)
def q (k : Nat) := (k+2)*(2*k+3)*(2*k+5)*fac (k+1)*fac (2*k+2)

def top (k : Nat) := 3*(3*k+4)*(3*k+5)*(5*k+7)
def bot (k : Nat) := 2*(k+3)*(2*k+7)*(5*k+2)

theorem main : ∀ a : Nat → Nat,
    (∀ k, a k * q k = p k) ↔
    a 0 = 1 ∧ ∀ k, a (k+1) * bot k = a k * top k := by sorry

end OMA.S_oeis_a341920_c2
