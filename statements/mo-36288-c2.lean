-- corrects: mo-36288
import Mathlib.Init

/-!
Nilpotent matrices over polynomial rings, https://mathoverflow.net/questions/36288
Credit: @pankajarm
Partial classification for the square-zero matrices with only a possible
top-right entry a. Two such matrices are conjugate exactly when their entries
differ by multiplication by a unit. We use explicit arithmetic laws valid in
every commutative integral domain, including the integer polynomial rings in
the question. General nilpotent orbits are outside this family.
-/

namespace OMA.S_mo_36288_c2

abbrev Mat (R : Type) := R × R × R × R

variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R]

def laws (R : Type) [OfNat R 0] [OfNat R 1] [Add R] [Mul R] : Prop :=
  (∀ a : R, a + 0 = a) ∧ (∀ a : R, 0 + a = a) ∧
  (∀ a : R, a * 0 = 0) ∧ (∀ a : R, 0 * a = 0) ∧
  (∀ a : R, a * 1 = a) ∧ (∀ a : R, 1 * a = a) ∧
  (∀ a b : R, a * b = b * a) ∧
  (∀ a b c : R, a * b * c = a * (b * c)) ∧
  (∀ a b : R, a ≠ 0 → b * a = a → b = 1)

def mult (P Q : Mat R) : Mat R :=
  let (x,y,z,w) := P
  let (a,b,c,d) := Q
  (x*a+y*c, x*b+y*d, z*a+w*c, z*b+w*d)

def N (a : R) : Mat R := (0,a,0,0)

def conj (A B : Mat R) : Prop :=
  ∃ P Q : Mat R, mult P Q = (1,0,0,1) ∧ mult Q P = (1,0,0,1) ∧
    mult (mult P A) Q = B ∧ mult (mult Q B) P = A

theorem main : ∀ (R : Type) [OfNat R 0] [OfNat R 1] [Add R] [Mul R],
    laws R → ∀ a b : R, mult (N a) (N a) = (0,0,0,0) ∧
    (conj (N a) (N b) ↔ ∃ u v : R, u * v = 1 ∧ b = u * a) := by sorry

end OMA.S_mo_36288_c2
