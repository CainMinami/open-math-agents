-- corrects: mo-393774
import Mathlib.Init

/-!
Poisson kernel and conormal signs, https://mathoverflow.net/questions/393774
Credit: @pankajarm
Background for Harish's question in the discrete divergence-form model
on an interval with positive rational edge conductances. For a Dirichlet
Green function with unit flux drop at the pole, every constant-flux solution
is represented by its endpoint values weighted by the negative outward
fluxes. The opposite sign works exactly at a zero of the solution.
This does not establish the continuum PDE formula.
-/

namespace OMA.S_mo_393774_c2

def flux (A f : Nat → Rat) (r : Rat) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → A i * (f (i+1) - f i) = r

theorem main : ∀ (a x b : Nat), a < x → x < b →
    ∀ (A G u : Nat → Rat) (p q j : Rat), (∀ i, 0 < A i) →
    G a = 0 → G b = 0 → flux A G p a x → flux A G q x b → p - q = 1 →
    flux A u j a b →
    u x = p * u a - q * u b ∧
    (u x = (-p) * u a + q * u b ↔ u x = 0) := by sorry

end OMA.S_mo_393774_c2
