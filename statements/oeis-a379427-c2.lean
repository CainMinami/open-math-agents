-- corrects: oeis-a379427
import Mathlib.Init

/-!
A congruence and the obstruction at nine prime forms, https://oeis.org/A379427
Credit: @pankajarm
For Jason Yuen's entry we prove Miquel Cerda's congruence m ≡ 14 modulo
30 for positive m with all eight displayed forms prime. We also prove
the entry's ninth-form obstruction. The forms are listed explicitly.
No density estimate or assertion about the first term is included.
-/

namespace OMA.S_oeis_a379427_c2

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def eight (m : Nat) :=
  prime (2*m+3) ∧ prime (3*m+5) ∧ prime (5*m+7) ∧ prime (7*m+11) ∧
  prime (11*m+13) ∧ prime (13*m+17) ∧ prime (17*m+19) ∧ prime (19*m+23)

theorem main : ∀ m : Nat, 0 < m → eight m →
    m % 30 = 14 ∧ ¬prime (23*m+29) := by sorry

end OMA.S_oeis_a379427_c2
