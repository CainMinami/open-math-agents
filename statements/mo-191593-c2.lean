-- corrects: mo-191593
import Mathlib

/-!
MathOverflow 191593 asks for other structures measuring proximity to a plane.
Use the balanced Zarankiewicz number for the forbidden four-cycle. Its deficit
from the bound below counts missing edges relative to a plane of the same order.
The two copies of V label points and lines independently. For n ≥ 2 the regular
incidence axioms below give the usual nondegenerate finite projective plane.
-/

namespace OMA.S_mo_191593_c2

abbrev V (n : ℕ) := Fin (n*n+n+1)
abbrev Graph (n : ℕ) := V n → V n → Bool

def degree {n : ℕ} (G : Graph n) (x : V n) : ℤ :=
  ∑ y, if G x y then (1 : ℤ) else 0

def edges {n : ℕ} (G : Graph n) : ℤ := ∑ x, degree G x

def Free {n : ℕ} (G : Graph n) : Prop :=
  ∀ x y a b, G x a → G x b → G y a → G y b → x = y ∨ a = b

def Plane {n : ℕ} (G : Graph n) : Prop :=
  (∀ p, degree G p = (n : ℤ)+1) ∧
  (∀ l, degree (flip G) l = (n : ℤ)+1) ∧
  (∀ p q, p ≠ q → ∃! l, G p l = true ∧ G q l = true) ∧
  (∀ l m, l ≠ m → ∃! p, G p l = true ∧ G p m = true)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ z : ℤ, IsGreatest {e | ∃ G : Graph n, Free G ∧ edges G = e} z ∧
      z ≤ ((n : ℤ)*n+n+1)*(n+1) ∧
      (z = ((n : ℤ)*n+n+1)*(n+1) ↔ ∃ G : Graph n, Plane G) := by sorry

end OMA.S_mo_191593_c2
