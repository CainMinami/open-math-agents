-- corrects: mo-248049
import Mathlib

/-!
MathOverflow 248049. Both forms must be positive at admissible binary
points (in particular the all-zero point is excluded).

Use one mixed integer linear program. The real variable t scales the
products, and the denominator is normalized to one. The finite positive
gaps allow closed constraints even for arbitrary real input. Computing
tight gaps may require enumeration. For positive definite denominators
we also give the continuous generalized Rayleigh bound of answer 248909.
-/

namespace OMA.S_mo_248049_c2

noncomputable section

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Coeff (m : ℕ) := Fin m → Fin m → ℝ
abbrev Bits (m : ℕ) := Fin m → Bool

variable {m : ℕ}

def bit (u : Bool) : ℝ := if u then 1 else 0

def form (a : Coeff m) (x : Vec m) : ℝ :=
  ∑ i, ∑ j, a i j * x i * x j

def quad (a : Coeff m) (z : Bits m) : ℝ := form a (bit ∘ z)

def valid (a b : Coeff m) (z : Bits m) : Prop :=
  0 < quad a z ∧ 0 < quad b z

def ratio (a b : Coeff m) (z : Bits m) : ℝ := quad a z / quad b z

def obj (a y : Coeff m) : ℝ := ∑ i, ∑ j, a i j * y i j

def program (a b : Coeff m) (M ε : ℝ) (z : Bits m) (t : ℝ) (y : Coeff m) : Prop :=
  0 ≤ t ∧ t ≤ M ∧ obj b y = 1 ∧ ε ≤ obj a y ∧
  ∀ i j, 0 ≤ y i j ∧ y i j ≤ t ∧ y i j ≤ M * bit (z i) ∧
    y i j ≤ M * bit (z j) ∧ t - M * (2 - bit (z i) - bit (z j)) ≤ y i j

def best (a b : Coeff m) (z : Bits m) : Prop :=
  valid a b z ∧ ∀ w, valid a b w → ratio a b w ≤ ratio a b z

def rayleighBound (a b : Coeff m) : Prop :=
  (∀ x : Vec m, x ≠ 0 → 0 < form b x) →
    ∃ u : Vec m, ‖u‖ = 1 ∧
      (∀ x : Vec m, x ≠ 0 → form a x / form b x ≤ form a u / form b u) ∧
      ∀ z, valid a b z → ratio a b z ≤ form a u / form b u

theorem main : ∀ (m : ℕ) (a b : Coeff m)
    (_ha : ∀ i j, a i j = a j i) (_hb : ∀ i j, b i j = b j i)
    (_hne : ∃ z, valid a b z),
    rayleighBound a b ∧
    ∃ M ε : ℝ, 0 < M ∧ 0 < ε ∧
      (∀ z, valid a b z ↔ ∃ t y, program a b M ε z t y) ∧
      (∀ z t y, program a b M ε z t y → obj a y = ratio a b z) ∧
      (∃ z, best a b z) ∧
      ∀ z, best a b z ↔ ∃ t y, program a b M ε z t y ∧
        ∀ w s v, program a b M ε w s v → obj a v ≤ obj a y := by
  sorry

end
end OMA.S_mo_248049_c2
