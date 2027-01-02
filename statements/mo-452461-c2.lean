-- corrects: mo-452461
import Mathlib

/-!
https://mathoverflow.net/questions/452461

An arithmetic description of all three sets of rational points. For each x,
the sign and a finite prime factor test decide exactly whether the fibre
is nonempty. Decode the least paired index representing the integral
squared radius to obtain one canonical point. Intersect lines of arbitrary
rational direction through it with the circle (zero direction keeps it).
The third equation uses the translated coordinate y + x²/2.
-/

namespace OMA.S_mo_452461_c2

def Good (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)

def radius (r : ℚ) : ℕ := r.num.natAbs * r.den

def firstPair (n : ℕ) (h : Good n) : ℕ × ℕ :=
  (Nat.find (show ∃ i : ℕ, n = i.unpair.1 ^ 2 + i.unpair.2 ^ 2 from by
    obtain ⟨a, b, e⟩ := Nat.eq_sq_add_sq_iff.mpr h
    exact ⟨Nat.pair a b, by simpa using e⟩)).unpair

def seed (r : ℚ) (h : Good (radius r)) : ℚ × ℚ :=
  let w := firstPair _ h
  (w.1 / (r.den : ℚ), w.2 / (r.den : ℚ))

def chord (s : ℚ × ℚ) (a b : ℚ) : ℚ × ℚ :=
  let t := 2 * (s.1 * a + s.2 * b) / (a ^ 2 + b ^ 2)
  (s.1 - t * a, s.2 - t * b)

def generates (r y z : ℚ) : Prop :=
  0 ≤ r ∧ ∃ h : Good (radius r), ∃ a b : ℚ, chord (seed r h) a b = (y, z)

theorem main :
    (∀ x y z : ℚ, y ^ 2 + z ^ 2 = x ^ 3 + 1 ↔ generates (x ^ 3 + 1) y z) ∧
    (∀ x y z : ℚ, y ^ 2 + z ^ 2 = x ^ 3 - 1 ↔ generates (x ^ 3 - 1) y z) ∧
    (∀ x y z : ℚ, y ^ 2 + x ^ 2 * y + z ^ 2 + 1 = 0 ↔
      generates (x ^ 4 / 4 - 1) (y + x ^ 2 / 2) z) := by sorry

end OMA.S_mo_452461_c2
