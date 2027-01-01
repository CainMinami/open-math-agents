-- corrects: mo-86662
import Mathlib

/-!
MathOverflow 86662, https://mathoverflow.net/questions/86662

The proposed absence of further constraints fails even for monic quadratics.
We give an arithmetic criterion for every quadratic X² - tX + d. At t = 0
it is Tom Goodwillie's sum of two squares condition (comment 222952).
The example X² - 3 separates general integer matrices from symmetric ones
even among polynomials splitting over the reals.
-/

namespace OMA.S_mo_86662_c2

open Polynomial

theorem main :
    (∀ t d : ℤ,
      (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
        A.IsSymm ∧ A.charpoly = X ^ 2 - C t * X + C d) ↔
      ∃ a b : ℤ, d = a * (t - a) - b ^ 2) ∧
    (let p : Polynomial ℤ := X ^ 2 - C 3
     p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
     (∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.charpoly = p) ∧
     ¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.IsSymm ∧ A.charpoly = p) := by sorry

end OMA.S_mo_86662_c2
