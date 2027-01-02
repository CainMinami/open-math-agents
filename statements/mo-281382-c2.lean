-- corrects: mo-281382
import Mathlib

/-!
# Minimum Schinzel circles (MathOverflow 281382)

We use positive radii and compare their squares. Translate one point to the origin,
so a rational center determines the entire output circle. Enumerate circumcenters
through the origin and two further points in the diameter box, including a separate
diameter construction for two points. Return all ties in this finite search.
For one point there is no minimum among positive radii.
-/

namespace OMA.S_mo_281382_c2

abbrev Point := ℤ × ℤ
abbrev Center := ℚ × ℚ

def pts (x y s : ℝ) : Set Point :=
  {p | (p.1 - x)^2 + (p.2 - y)^2 = s}

def radSq (c : Center) : ℚ := c.1^2 + c.2^2

def box (n : ℕ) : Finset Point :=
  let b : ℤ := 2 * 5^n
  let axis := (Finset.range (4 * 5^n + 1)).image fun (i : ℕ) => (i : ℤ) - b
  axis ×ˢ axis

def circum (p q : Point) : Center :=
  let a : ℚ := p.1
  let b : ℚ := p.2
  let u : ℚ := q.1
  let v : ℚ := q.2
  let d := 2 * (a*v - b*u)
  (((a^2+b^2)*v - (u^2+v^2)*b)/d, ((u^2+v^2)*a - (a^2+b^2)*u)/d)

def candidates (n : ℕ) : Finset Center :=
  (insert (1/2, 0) (((box n) ×ˢ (box n)).image fun t => circum t.1 t.2)).filter
    fun c => 0 < radSq c ∧ radSq c ≤ 5^n ∧
      ((box n).filter fun p => ((p.1 : ℚ) - c.1)^2 + ((p.2 : ℚ) - c.2)^2 = radSq c).card = n

def solve (n : ℕ) : Finset Center :=
  (candidates n).filter fun c => ∀ d ∈ candidates n, radSq c ≤ radSq d

theorem main :
    (∀ n : ℕ, 2 ≤ n → (solve n).Nonempty ∧
      ∀ c ∈ solve n, 0 < radSq c ∧ (pts c.1 c.2 (radSq c)).ncard = n ∧
        ∀ x y s : ℝ, 0 < s → (pts x y s).ncard = n → (radSq c : ℝ) ≤ s) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x y s : ℝ, 0 < s ∧ s < ε ∧ (pts x y s).ncard = 1) := by
  sorry

end OMA.S_mo_281382_c2
