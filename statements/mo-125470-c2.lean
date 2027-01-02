-- corrects: mo-125470
import Mathlib.Init

/-!
Information retained by the reduced group algebra, https://mathoverflow.net/questions/125470
Credit: @pankajarm
Background for the observation by Martin about loss of information.
The cyclic and Klein groups of order four are distinguished by doubling,
yet both have exactly four characters with values in fourth roots of
unity. We give the two character tables and prove unique parametrization,
encoding roots by exponents modulo four. This concerns the underlying
character sets only, without constructing the reduced group algebras.
-/

namespace OMA.S_mo_125470_c2

abbrev Four := Fin 4

def op (g : Fin 2) (x y : Four) : Four :=
  if g = 0 then x + y else
    ⟨(x.val + y.val) % 2 + 2 * ((x.val / 2 + y.val / 2) % 2), by omega⟩

def tab (g : Fin 2) (k x : Four) : Four :=
  if g = 0 then k * x else
    ⟨2 * ((k.val * x.val + (k.val / 2) * (x.val / 2)) % 2), by omega⟩

def character (g : Fin 2) (f : Four → Four) : Prop :=
  ∀ x y : Four, f (op g x y) = f x + f y

theorem main :
    (∃ x, op 0 x x ≠ 0) ∧ (∀ x, op 1 x x = 0) ∧
    ∀ g : Fin 2, (∀ k, character g (tab g k)) ∧
      (∀ k l, tab g k = tab g l → k = l) ∧
      (∀ f, character g f → ∃ k, tab g k = f) := by sorry

end OMA.S_mo_125470_c2
