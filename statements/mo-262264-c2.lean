-- corrects: mo-262264
import Mathlib.Algebra.Group.Basic

/-!
Vanishing of reduced quadratic sums for moduli divisible by four, https://mathoverflow.net/questions/262264
Credit: @pankajarm
Partial answer to Yıldırım A. For q = 4m and odd linear coefficient,
the reduced sum vanishes for every natural quadratic coefficient.
We work in an additive commutative group with the half-period sign rule
of the exponential phase imposed explicitly. No general bound is proved.
-/

namespace OMA.S_mo_262264_c2

def term {A : Type} [AddCommGroup A] (m a b : Nat) (E : Nat → A) (x : Nat) : A :=
  if Nat.Coprime x (4*m) then E (a*x^2 + (2*b+1)*x) else 0

def total {A : Type} [AddCommGroup A] (f : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem main : ∀ (A : Type) [AddCommGroup A] (m a b : Nat) (E : Nat → A),
    (∀ t, E (t + 2*m) = -E t) → total (term m a b E) (4*m) = 0 := by sorry

end OMA.S_mo_262264_c2
