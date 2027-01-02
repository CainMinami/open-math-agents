-- corrects: oeis-a327343
import Mathlib

/-!
OEIS A327343, indexed directly by the Markoff number m.
For leading coefficient -m² the middle coefficient B is taken modulo 2m².
The discriminant forces B ≡ 3m (mod 2), so write B = 2t - 3m.
Then the form [-m², B, -k] has discriminant 9m² - 4 exactly when
t² - 3mt + 1 = m²k. The Bézout condition expresses primitivity.
-/

namespace OMA.S_oeis_a327343_c2

def representative (m : ℕ) (r : ZMod (m^2)) : Prop :=
  ∃ t k : ℤ, (t : ZMod (m^2)) = r ∧
    t^2 - 3 * m * t + 1 = (m : ℤ)^2 * k ∧
    ∃ u v w : ℤ, (m : ℤ)^2 * u + (2*t - 3*m) * v + k*w = 1

noncomputable def a (m : ℕ) : ℕ :=
  Set.ncard {r | representative m r}

def ordered (x y m : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ m ∧ x^2 + y^2 + m^2 = 3*x*y*m

theorem main : ∀ m x y : ℕ, ordered x y m → (a m = 1 ∨ a m = 2) →
    ∀ u v : ℕ, ordered u v m → x = u ∧ y = v := by sorry

end OMA.S_oeis_a327343_c2
