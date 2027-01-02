-- corrects: mo-283201
import Mathlib

namespace OMA.S_mo_283201_c2

/-!
MathOverflow 283201. Work with the chosen SL₂ representative g = [p,m,n].
Nonsquare discriminant expresses irreducibility, and p prime with p ∤ Δ
already implies primitivity. For k = 1 the condition on r is precisely
m r + n = 0 mod p, so x = r y describes the original lattice. For k = 3
it describes the Hensel lift. ε records the orientation of the basis.

We compute narrow classes by giving proper equivalences to norm forms
and actual ideal equalities in a common quadratic order. In the basis
1, ω with ω² = Bω - N, the ideal (a,ω) for a dividing N has lattice
aℤ + ωℤ and normalized norm form [a,B,N/a]. All indices here are positive.
Reversing orientation negates the middle coefficient and gives the inverse
class (conjugate ideal). We use the convention ω = (B + √Δ)/2.
-/

def form (a b c x y : ℤ) := a*x^2 + b*x*y + c*y^2

def proper (f g : ℤ → ℤ → ℤ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*c = 1 ∧
    ∀ x y, f x y = g (a*x+b*y) (c*x+d*y)

/-- Equality (a,ω)² = (a²,ω) as lattices. The product is the integer
span of a², aω and ω², expressed in the order basis above. -/
def idealSquare (B N a : ℤ) : Prop :=
  ∀ x y : ℤ, (∃ i j l : ℤ, x = a^2*i - N*l ∧ y = a*j + B*l) ↔ a^2 ∣ x

theorem main :
    ∀ (p m n r u v w z A D C ε : ℤ) (k : ℕ),
    Prime p → 0 < p → ¬ p ∣ m^2 - 4*p*n →
    (∀ t : ℤ, m^2 - 4*p*n ≠ t^2) →
    (k = 1 ∨ k = 3) → p^k ∣ form p m n r 1 →
    (ε = 1 ∨ ε = -1) → u*z - w*v = ε*p^k →
    (∀ x y : ℤ, p^k ∣ x-r*y ↔ ∃ i j : ℤ, x = u*i+w*j ∧ y = v*i+z*j) →
    (∀ x y, form p m n (u*x+w*y) (v*x+z*y) = p^k * form A D C x y) →
    ∃ B T : ℤ,
      B^2 - 4*(p^(k+1)*T) = m^2 - 4*p*n ∧
      proper (form p m n) (form p B (p^k*T)) ∧
      proper (form A D C) (form (p^(k+1)) (ε*B) T) ∧
      idealSquare B (p^(k+1)*T) p ∧
      (k = 3 → idealSquare B (p^(k+1)*T) (p^2)) := by sorry

end OMA.S_mo_283201_c2
